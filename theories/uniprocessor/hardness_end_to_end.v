(** * The uniprocessor reduction, over Prosa schedules

    This file composes the preceding ones into

        scp_yes A k  <->  infeasible (cencode A k),

    where [infeasible] says that the synchronous periodic release of the
    constructed task system has no ideal-uniprocessor schedule that meets all
    deadlines. This is the hardness result of Ekberg and Yi (ECRTS 2015). The
    partitioned reduction does not use the statement itself, but it uses the
    lemmas on the way to it: the translation into Prosa tasks, and the legality
    of the synchronous release.

    The ingredients:
    - [scp_reduction.scp_iff_dbf_overload]: [scp_yes A k] iff the demand bound
      function of [encode A k] exceeds the interval length somewhere;
    - [prosa_bridge.dbf_total_bridge]: that function is Prosa's;
    - [realization.dbf_overload_infeasible_unconditional]: an overload rules out every
      schedule of the synchronous release;
    - [feasibility.dbf_condition_implies_feasible_edf]: without an overload a
      schedule exists.

    [scp_reduction.v] works with triples of numbers, the other files with
    Prosa's [concrete_task]. [cencode] translates: it copies deadlines and
    periods and numbers the tasks, so that the resulting list has no
    duplicates. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
Require Import prosa.behavior.all.
Require Import prosa.model.aggregate.workload.
Require Import prosa.model.task.concept.
Require Import prosa.model.task.arrival.curves.
Require Import prosa.model.task.arrivals.
Require Import prosa.analysis.definitions.demand_bound_function.
Require Import prosa.analysis.definitions.schedulability.
Require Import prosa.analysis.facts.behavior.arrivals.
Require Import prosa.implementation.definitions.task.
Require Import prosa.implementation.definitions.extrapolated_arrival_curve.
Require Import prosa.model.processor.ideal.
Require Import prosa.model.task.absolute_deadline.
Require Import prosa.implementation.readiness.basic.
Require Import prosa.model.preemption.fully_preemptive.
From PartitionedEDF.uniprocessor Require Import scp_reduction prosa_bridge
  realization feasibility witness_horizon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set SsrOldRewriteGoalsOrder.

(** ** The concrete-task encoding of [encode A k]

    We turn each [scp_reduction] task [(1, d, p)] into a Prosa [ctask] whose
    [task_id] is its position in the flattened sequence (guaranteeing distinct
    ids), and whose deadline/period are copied verbatim. *)

(** A single [scp_reduction] task at index [i] as a concrete task. *)
Definition ctask_of (i : nat) (t : scp_reduction.task) : concrete_task :=
  ctask i (scp_reduction.tdl t) (scp_reduction.tper t).

(** The concrete encoding: [encode A k] with running indices as task
    identifiers. *)
Definition cencode (A : seq (nat * nat)) (k : nat) : seq concrete_task :=
  let ts := encode A k in
  [seq ctask_of i.1 i.2 | i <- zip (iota 0 (size ts)) ts].

(** *** Structural facts about [cencode] *)

Lemma size_cencode (A : seq (nat * nat)) (k : nat) :
  size (cencode A k) = size (encode A k).
Proof.
  by rewrite /cencode size_map size_zip size_iota minnn.
Qed.

(** The [i]-th concrete task is [ctask_of i (nth … (encode A k) i)]. *)
Lemma nth_cencode (A : seq (nat * nat)) (k : nat) (i : nat) :
  i < size (encode A k) ->
  nth (ctask 0 1 1) (cencode A k) i
  = ctask_of i (nth (0,0,0) (encode A k) i).
Proof.
  move=> Hi.
  rewrite /cencode (nth_map (0, (0,0,0))); last by rewrite size_zip size_iota minnn.
  by rewrite nth_zip ?size_iota // nth_iota //= add0n.
Qed.

(** Every concrete task in [cencode A k] is a [ctask] for some index and some
    [(d,p)] taken from a task of [encode A k]; in particular it is [Sporadic]
    with the period of the corresponding block task, unit cost, deadline [d]. *)
Lemma cencode_taskP (A : seq (nat * nat)) (k : nat) (c : concrete_task) :
  c \in cencode A k ->
  exists i, i < size (encode A k)
            /\ let t := nth (0,0,0) (encode A k) i in
               c = ctask i (scp_reduction.tdl t) (scp_reduction.tper t).
Proof.
  move=> /(nthP (ctask 0 1 1)) [i Hi Heq].
  rewrite size_cencode in Hi.
  exists i; split => //=.
  by rewrite -Heq nth_cencode.
Qed.

(** ** Per-task positivity facts for [encode A k]

    Every task in [encode A k] sits in some block of a pair [(a,b) ∈ A], hence is
    unit-cost with period [b·n > 0] and a strictly positive deadline. *)

Section EncodePositivity.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Let n := size A.
  Lemma encode_pos_n : 0 < n.
  Proof. rewrite /n; apply: (leq_trans (ltnW Hk) Hkn). Qed.

  (** A task of [encode A k] belongs to a block of some [(a,b) ∈ A]. *)
  Lemma mem_encode_block (t : scp_reduction.task) :
    t \in encode A k ->
    exists a b, (a, b) \in A /\ 0 < b /\ a < b /\ t \in block n k a b.
  Proof.
    rewrite /encode -/n => /flatten_mapP[[a b] Hab Hin].
    have [Hb Hab2] : 0 < (a, b).2 /\ (a, b).1 < (a, b).2 by apply: Hpairs.
    move: Hb Hab2 => /= Hb Hab2.
    by exists a, b.
  Qed.

  (** Every task of [encode A k] has period [b·n > 0]. *)
  Lemma encode_tper_pos (t : scp_reduction.task) :
    t \in encode A k -> 0 < scp_reduction.tper t.
  Proof.
    move=> Hin.
    have [a [b [_ [Hb [_ Htb]]]]] := mem_encode_block Hin.
    have [_ ->] := block_taskP Htb.
    by rewrite muln_gt0 Hb encode_pos_n.
  Qed.

  (** Every task of [encode A k] has a strictly positive deadline. *)
  Lemma encode_tdl_pos (t : scp_reduction.task) :
    t \in encode A k -> 0 < scp_reduction.tdl t.
  Proof.
    move=> Hin.
    have [a [b [_ [Hb [Hab Htb]]]]] := mem_encode_block Hin.
    have Hn := encode_pos_n.
    move: Htb; rewrite /block => /mapP[y].
    rewrite mem_index_iota => /andP[Hy1 _] ->.
    rewrite /scp_reduction.tdl /=.
    case: (boolP (y == a.+1)) => _.
    - (* hard-point deadline a*n + k - 1 ≥ k - 1 ≥ 1 *)
      have : 1 <= k - 1 by lia.
      lia.
    - (* ordinary deadline y*n ≥ 1*n > 0 *)
      by rewrite muln_gt0 Hy1 Hn.
  Qed.

End EncodePositivity.

(** ** The model hypotheses hold for [cencode A k]

    [realization.v] and [feasibility.v] assume a [seq concrete_task] in which
    every task is [Sporadic] with positive period and positive deadline, and
    which has no duplicates. *)

Section CencodeModelHyps.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  (** *** Every concrete task is [Sporadic]. *)
  Lemma cencode_sporadic :
    forall c, c \in cencode A k -> exists p, concrete_task_arrival c = Sporadic p.
  Proof.
    move=> c /cencode_taskP[i [_ /= ->]].
    by eexists; rewrite /ctask /=.
  Qed.

  (** *** Every concrete task has a positive period. *)
  Lemma cencode_pos_period :
    forall c, c \in cencode A k -> 0 < realization.per c.
  Proof.
    move=> c Hc.
    have Hc' := Hc.
    move: Hc' => /cencode_taskP[i [Hi /= Heq]].
    have Hmem : nth (0,0,0) (encode A k) i \in encode A k by apply: mem_nth.
    have Hp := encode_tper_pos Hpairs Hk Hkn Hmem.
    by rewrite Heq /realization.per /ctask /=.
  Qed.

  (** *** Every concrete task has a positive deadline. *)
  Lemma cencode_pos_deadline :
    forall c, c \in cencode A k -> 0 < task_deadline c.
  Proof.
    move=> c /cencode_taskP[i [Hi /= Heq]].
    have Hmem : nth (0,0,0) (encode A k) i \in encode A k by apply: mem_nth.
    have Hd := encode_tdl_pos Hpairs Hk Hkn Hmem.
    by rewrite Heq /ctask /=.
  Qed.

  (** *** [cencode A k] has no duplicates.

      The [task_id] of the [i]-th task is exactly [i], so the [task_id]-image of
      [cencode A k] is [iota 0 (size (encode A k))]. *)
  Lemma map_task_id_cencode :
    [seq task_id c | c <- cencode A k] = iota 0 (size (encode A k)).
  Proof.
    apply: (@eq_from_nth _ 0).
    - by rewrite size_map size_cencode size_iota.
    - move=> i; rewrite size_map size_cencode => Hi.
      rewrite (nth_map (ctask 0 1 1)); last by rewrite size_cencode.
      by rewrite nth_cencode // /ctask_of /ctask /= nth_iota // add0n.
  Qed.

  Lemma cencode_uniq : uniq (cencode A k).
  Proof.
    apply: (@map_uniq _ _ task_id).
    by rewrite map_task_id_cencode iota_uniq.
  Qed.

End CencodeModelHyps.

(** ** The two demand bound functions agree

    [prosa_bridge.dbf_total_bridge] applied to [encode A k] and [cencode A k]:
    the two lists are index-aligned, every task is unit-cost with matching
    deadline and [Sporadic] period. *)

Section DbfBridge.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  (** Every task of [encode A k] has unit cost. *)
  Lemma encode_tcost_one (t : scp_reduction.task) :
    t \in encode A k -> scp_reduction.tcost t = 1.
  Proof.
    move=> Hin.
    have [a [b [_ [_ [_ Htb]]]]] := mem_encode_block Hpairs Hin.
    by have [-> _] := block_taskP Htb.
  Qed.

  Lemma dbf_bridge (l : nat) :
    dbf (encode A k) l = total_demand_bound_function (cencode A k) l.
  Proof.
    rewrite /dbf.
    apply: (dbf_total_bridge (ts := encode A k) (cts := cencode A k)).
    - by rewrite size_cencode.
    - move=> i Hi /=.
      have Hmem : nth (0,0,0) (encode A k) i \in encode A k by apply: mem_nth.
      have Hp := encode_tper_pos Hpairs Hk Hkn Hmem.
      have Hd := encode_tdl_pos Hpairs Hk Hkn Hmem.
      have Hc := encode_tcost_one Hmem.
      by rewrite nth_cencode // /ctask_of /ctask
              /scp_reduction.tper /scp_reduction.tdl /scp_reduction.tcost /=.
  Qed.

End DbfBridge.

(** ** Infeasibility

    A concrete task set [ts] is [infeasible] iff its synchronous release
    [syn_arr ts] (every task releases a job at time 0 and then once per period)
    has no ideal-uniprocessor schedule that takes its jobs from [syn_arr ts],
    runs jobs only after they arrive, never executes completed jobs, and meets
    every job's absolute deadline. *)
Definition infeasible (ts : seq concrete_task) : Prop :=
  ~ exists sched : schedule (ideal.processor_state concrete_job),
      jobs_come_from_arrival_sequence sched (syn_arr ts)
      /\ jobs_must_arrive_to_execute sched
      /\ completed_jobs_dont_execute sched
      /\ all_deadlines_of_arrivals_met (syn_arr ts) sched.

(** ** An overload implies infeasibility *)
Section Necessity.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Theorem dbf_overload_implies_infeasible_encode :
    (exists l, l < dbf (encode A k) l) ->
    infeasible (cencode A k).
  Proof.
    move=> [l Hl].
    rewrite /infeasible.
    have OVER : l < total_demand_bound_function (cencode A k) l
      by rewrite -dbf_bridge.
    exact: (dbf_overload_infeasible_unconditional
              (@cencode_sporadic A k)
              (cencode_pos_period Hpairs Hk Hkn)
              (cencode_pos_deadline Hpairs Hk Hkn)
              (cencode_uniq A k)
              OVER).
  Qed.

End Necessity.

(** ** The synchronous release [syn_arr (cencode A k)] is legal

    [feasibility.v] has four hypotheses on the arrival sequence:
    [valid_arrival_sequence], [all_jobs_from_taskset],
    [taskset_respects_max_arrivals] (minimum separation), and
    [arrivals_have_valid_job_costs]. All four hold. *)

Section SynArrValid.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Let ts := cencode A k.

  (** A [syn_job t s] is a job of task [tsk] iff [t == tsk]. *)
  Lemma job_of_task_syn (tsk t : concrete_task) (s : instant) :
    job_of_task tsk (realization.syn_job t s) = (t == tsk).
  Proof. by rewrite /job_of_task /realization.syn_job. Qed.

  (** *** Per-instant: at [s], [syn_arr ts] holds exactly one job of [tsk]
      whenever [tsk ∈ ts] releases at [s], and none otherwise. *)
  Lemma syn_count_at (tsk : concrete_task) (s : instant) :
    tsk \in ts ->
    size [seq j <- syn_arr ts s | job_of_task tsk j] = (realization.releases tsk s).
  Proof.
    move=> Hin.
    rewrite /syn_arr size_filter count_map count_filter.
    (* Count over [ts] of [t == tsk && releases t s]. *)
    rewrite (eq_count (a2 := fun t => (t == tsk) && realization.releases t s)); last first.
    { move=> t; rewrite /predI /preim /=.
      by rewrite job_of_task_syn andbC. }
    (* As [ts] is uniq with [tsk ∈ ts], the count of [t == tsk] is 1, gated by
       [releases tsk s]. *)
    case: (boolP (realization.releases tsk s)) => Hrel.
    - (* gate open: the conjunct reduces to [t == tsk] on [ts]. *)
      rewrite (eq_in_count (a2 := fun t => t == tsk)); last first.
      { move=> t _; case: (boolP (t == tsk)) => [Heq | _]; last by [].
        by rewrite (eqP Heq) Hrel andbT. }
      rewrite (count_uniq_mem tsk (cencode_uniq A k)) Hin.
      by case: (realization.releases tsk s) Hrel.
    - (* gate closed: the conjunct is constantly false on [ts]. *)
      rewrite (eq_in_count (a2 := pred0)); first by rewrite count_pred0.
      move=> t _; case: (boolP (t == tsk)) => [Heq | _]; last by [].
      by rewrite (eqP Heq) (negbTE Hrel) andbF.
  Qed.

  (** Size of a filtered [\big[cat]]-indexed concatenation = sum of per-chunk
      filtered sizes (the [F := fun _ => 1] instance of [sum_bigcat_nat], shifted
      to the [t1..t2] index range). *)
  Lemma size_filter_bigcat (P : pred concrete_job) (t1 t2 : instant)
        (L : nat -> seq concrete_job) :
    size [seq j <- \big[cat/[::]]_(t1 <= s < t2) L s | P j]
    = \sum_(t1 <= s < t2) size [seq j <- L s | P j].
  Proof.
    case: (leqP t1 t2) => [LE | LT]; last first.
    { rewrite !big_geq; [by [] | exact: ltnW | exact: ltnW]. }
    rewrite -(subnKC LE).
    elim: (t2 - t1) => [|d IH].
    - by rewrite addn0 !big_geq // size_filter.
    - rewrite addnS !big_nat_recr //=; try by rewrite leq_addr.
      by rewrite filter_cat size_cat IH.
  Qed.

  (** *** The number of task-[tsk] arrivals of [syn_arr ts] over <<[t1, t2)>>
      equals the number of release instants (multiples of [per tsk]) there. *)
  Lemma number_of_task_arrivals_syn (tsk : concrete_task) (t1 t2 : instant) :
    tsk \in ts ->
    number_of_task_arrivals (syn_arr ts) tsk t1 t2
    = \sum_(t1 <= s < t2) (realization.releases tsk s).
  Proof.
    move=> Hin.
    rewrite /number_of_task_arrivals /task_arrivals_between /arrivals_between.
    rewrite size_filter_bigcat.
    apply: eq_big_nat => s _.
    by rewrite (syn_count_at s Hin).
  Qed.

  (** *** Counting bound: the number of multiples of [p > 0] in <<[t1, t2)>> is at
      most [⌈(t2 - t1)/p⌉ = (t2 - t1 + p - 1) %/ p]. *)
  (** Exact count of multiples of [p] in <<[1, n+1)>> = [n %/ p]. *)
  Lemma count_dvd_1 (p n : nat) :
    \sum_(1 <= s < n.+1) (p %| s) = n %/ p.
  Proof. by rewrite divn_count_dvd. Qed.

  (** Count of multiples of [p > 0] in <<[t1, t2)>> bounded by [⌈(t2-t1)/p⌉]. *)
  Lemma count_multiples_window_leq (p t1 t2 : nat) :
    0 < p ->
    \sum_(t1 <= s < t2) (p %| s) <= (t2 - t1 + p - 1) %/ p.
  Proof.
    move=> Hp.
    case: (leqP t1 t2) => [LE | LT]; last by rewrite big_geq // ltnW.
    case: (posnP t1) => [Ht1 | Ht1].
    - (* [t1 = 0]: the count over [0,t2) is the [s=0] term (1) plus [count[1,t2)]. *)
      subst t1; rewrite subn0.
      case: (posnP t2) => [-> | Ht2]; first by rewrite big_geq.
      rewrite (@big_ltn _ _ _ 0 t2) // dvdn0 add1n.
      rewrite -{1}(prednK Ht2) (@count_dvd_1 p t2.-1).
      (* [⌊(t2-1)/p⌋ + 1 ≤ ⌈t2/p⌉ = (t2+p-1)/p]: equality. *)
      have D1 := divn_eq t2.-1 p; have R1 := ltn_pmod t2.-1 Hp.
      have D2 := divn_eq (t2 + p - 1) p; have R2 := ltn_pmod (t2 + p - 1) Hp.
      move: D1 R1 D2 R2.
      set q1 := t2.-1 %/ p; set r1 := t2.-1 %% p.
      set q2 := (t2 + p - 1) %/ p; set r2 := (t2 + p - 1) %% p.
      move=> D1 R1 D2 R2; nia.
    - (* [t1 ≥ 1]: the count over [t1,t2) is [count[1,t2) - count[1,t1)]. *)
      have SPLIT : \sum_(1 <= s < t2) (p %| s)
                 = \sum_(1 <= s < t1) (p %| s) + \sum_(t1 <= s < t2) (p %| s).
      { by rewrite -(@big_cat_nat _ _ _ t1). }
      have Ht2 : 0 < t2 by apply: leq_trans Ht1 LE.
      have E2 : \sum_(1 <= s < t2) (p %| s) = t2.-1 %/ p
        by rewrite -{1}(prednK Ht2) (@count_dvd_1 p t2.-1).
      have E1 : \sum_(1 <= s < t1) (p %| s) = t1.-1 %/ p
        by rewrite -{1}(prednK Ht1) (@count_dvd_1 p t1.-1).
      have VAL : \sum_(t1 <= s < t2) (p %| s) = t2.-1 %/ p - t1.-1 %/ p.
      { move: SPLIT; rewrite E1 E2.
        move: (\sum_(t1 <= s < t2) (p %| s)) => S HS; lia. }
      rewrite VAL.
      (* [⌊(t2-1)/p⌋ - ⌊(t1-1)/p⌋ ≤ ⌈(t2-t1)/p⌉]. *)
      have D1 := divn_eq t2.-1 p; have R1 := ltn_pmod t2.-1 Hp.
      have D0 := divn_eq t1.-1 p; have R0 := ltn_pmod t1.-1 Hp.
      have D2 := divn_eq (t2 - t1 + p - 1) p; have R2 := ltn_pmod (t2 - t1 + p - 1) Hp.
      move: D1 R1 D0 R0 D2 R2.
      set qa := t2.-1 %/ p; set ra := t2.-1 %% p.
      set qb := t1.-1 %/ p; set rb := t1.-1 %% p.
      set qc := (t2 - t1 + p - 1) %/ p; set rc := (t2 - t1 + p - 1) %% p.
      move=> D1 R1 D0 R0 D2 R2; nia.
  Qed.

  (** *** [syn_arr ts] respects each task's arrival curve.

      For [tsk ∈ ts] ([Sporadic] with period [p = per tsk > 0]), the number of
      [tsk]-arrivals of [syn_arr ts] over <<[t1, t2)>> is the number of multiples
      of [p] there, which is at most [⌈(t2-t1)/p⌉ = max_arrivals tsk (t2-t1)]. *)
  Lemma syn_respects_curve :
    taskset_respects_max_arrivals (syn_arr ts) ts.
  Proof.
    move=> tsk Hin t1 t2.
    have Hp := cencode_pos_period Hpairs Hk Hkn Hin.
    have [q Harr] := cencode_sporadic Hin.
    have Hper : per tsk = q by rewrite /per Harr.
    rewrite number_of_task_arrivals_syn //.
    rewrite /realization.releases.
    apply: (leq_trans (count_multiples_window_leq t1 t2 Hp)).
    (* [max_arrivals tsk Δ = ⌈Δ/p⌉] via the concrete curve. *)
    rewrite /max_arrivals /concrete_max_arrivals_instance /concrete_max_arrivals.
    rewrite /get_arrival_curve_prefix Harr.
    rewrite extrap_inter_ceil; last by rewrite -Hper.
    by rewrite Hper.
  Qed.

  (** *** Every job of [syn_arr ts] has its task in [ts]. *)
  Lemma syn_jobs_from_ts :
    all_jobs_from_taskset (syn_arr ts) ts.
  Proof.
    move=> j [s].
    rewrite /syn_arr => /mapP[tsk Htsk ->].
    by move: Htsk; rewrite mem_filter => /andP[_].
  Qed.

  (** *** Every job of [syn_arr ts] has a valid cost: [job_cost ≤ task_cost
      (job_task)], in fact with equality. *)
  Lemma syn_valid_costs :
    arrivals_have_valid_job_costs (syn_arr ts).
  Proof.
    move=> j [s].
    rewrite /syn_arr => /mapP[tsk _ ->].
    by rewrite /valid_job_cost /realization.syn_job /=.
  Qed.

  (** *** [syn_arr ts] is a valid arrival sequence. *)
  Lemma syn_arr_valid :
    valid_arrival_sequence (syn_arr ts).
  Proof.
    split.
    - exact: (@syn_consistent ts).
    - exact: (syn_uniq (cencode_uniq A k)).
  Qed.

End SynArrValid.

(** ** Without an overload, the task system is feasible

    The schedule is the EDF schedule of [feasibility.v] for the legal release
    [syn_arr (cencode A k)].

    Two [job_deadline] instances are involved. [feasibility.v] uses
    [job_arrival j + task_deadline (job_task j)]; [infeasible] uses the record
    field [concrete_job_deadline]. They agree on every job of [syn_arr ts]
    ([syn_job_deadline_agree]). *)

Section Sufficiency.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Let ts := cencode A k.

  (** The readiness and preemption models of [feasibility.v]. *)
  #[local] Existing Instance basic_ready_instance.
  #[local] Existing Instance fully_preemptive_job_model.

  (** The two job-deadline notions coincide on [syn_arr ts] jobs. *)
  Lemma syn_job_deadline_agree (j : concrete_job) :
    (exists t, j \in syn_arr ts t) ->
    job_arrival j + task_deadline (job_task j) = concrete_job_deadline j.
  Proof.
    move=> [t]; rewrite /syn_arr => /mapP[tsk _ ->].
    by rewrite /realization.syn_job /=.
  Qed.

  (** The EDF schedule from [feasibility.v], for the legal release [syn_arr ts],
      with Prosa's [absolute_deadline] instance. *)
  Lemma syn_feasible_edf :
    (forall t : nat, total_demand_bound_function ts t <= t) ->
    exists sched : schedule (ideal.processor_state concrete_job),
      valid_schedule_of_arrivals sched (syn_arr ts)
      /\ schedulability.all_deadlines_of_arrivals_met
           (H0 := job_deadline_from_task_deadline _ _) (syn_arr ts) sched.
  Proof.
    move=> DBF.
    apply: (dbf_condition_implies_feasible_edf
              (ts := ts) (arr_seq := syn_arr ts)
              (syn_arr_valid A k)
              (@syn_jobs_from_ts A k)
              (syn_respects_curve Hpairs Hk Hkn)
              (@syn_valid_costs A k)
              (cencode_pos_deadline Hpairs Hk Hkn)
              DBF).
  Qed.

End Sufficiency.

(** ** The end-to-end theorem *)

Section EndToEnd.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  #[local] Existing Instance basic_ready_instance.
  #[local] Existing Instance fully_preemptive_job_model.

  (** *** Without an overload, [cencode A k] is not [infeasible].

      [syn_feasible_edf] gives a schedule of [syn_arr (cencode A k)] that meets
      all deadlines under one [job_deadline] instance, and hence under the
      other. *)
  Theorem no_overload_implies_feasible_encode :
    (forall l, dbf (encode A k) l <= l) ->
    ~ infeasible (cencode A k).
  Proof.
    move=> NOOVER.
    have DBF : forall t, total_demand_bound_function (cencode A k) t <= t.
    { move=> t; rewrite -(dbf_bridge Hpairs Hk Hkn); exact: NOOVER. }
    have [sched [VALID MET2]] := syn_feasible_edf Hpairs Hk Hkn DBF.
    move=> INFEAS; apply: INFEAS.
    exists sched; split; [| split; [| split]].
    - by have [HC _] := VALID.
    - by case: VALID => _ [].
    - by case: VALID => _ [].
    - (* Transport the predicate across the two job-deadline instances. *)
      move=> j ARRj.
      have AGREE := syn_job_deadline_agree (A := A) (k := k) (j := j) ARRj.
      have := MET2 j ARRj.
      rewrite /job_meets_deadline /completed_by.
      rewrite /job_deadline /job_deadline_from_task_deadline AGREE.
      by [].
  Qed.

  (** *** The equivalence *)
  Theorem scp_iff_encode_infeasible :
    scp_yes A k <-> infeasible (cencode A k).
  Proof.
    split.
    - (* A yes-instance gives an overload, hence infeasibility. *)
      move=> Hscp.
      apply: dbf_overload_implies_infeasible_encode => //.
      by apply/(scp_iff_dbf_overload Hpairs Hk Hkn).
    - (* Conversely, decide whether there is an overload below the horizon of
         [witness_horizon.v]. If there is, [scp_yes] holds; if not, the demand
         criterion holds and the EDF schedule contradicts [INFEAS]. *)
      move=> INFEAS.
      apply/(scp_iff_dbf_overload Hpairs Hk Hkn).
      have Hpos := encode_periods_pos Hpairs Hk Hkn.
      have HU := encode_U_le_one Hpairs Hk Hkn.
      apply/(overloads_below_correct Hpos HU).
      case: (boolP (overloads_below (encode A k))) => // NOB.
      exfalso.
      have NOOVER : forall l, dbf (encode A k) l <= l.
      { apply/(dbf_criterion_decidable Hpos HU); exact: NOB. }
      have NOTINF := no_overload_implies_feasible_encode NOOVER.
      exact: (NOTINF INFEAS).
  Qed.

End EndToEnd.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions dbf_bridge.
Print Assumptions dbf_overload_implies_infeasible_encode.
Print Assumptions syn_respects_curve.
Print Assumptions no_overload_implies_feasible_encode.
Print Assumptions scp_iff_encode_infeasible.
