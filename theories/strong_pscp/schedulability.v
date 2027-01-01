(** * From the demand criterion to feasibility of every part

    PAPER: the hardness half of Theorem 12 at [m = 2], in its feasibility form
    (Section B.7.2, [pedf_sigma2_hard_sched]).

    [pedf_rider_reduction.pedf_feasible] asks that every bin of a partition
    satisfies the demand criterion. This file replaces the criterion by a
    statement about Prosa schedules.

    - [uni_edf_schedulable cb] (§4): for every legal sporadic release of the
      concrete task set [cb], some valid ideal-uniprocessor schedule meets every
      deadline. A release is legal if it is a valid arrival sequence, takes its
      jobs from [cb], respects each task's minimum separation, and gives each job
      a cost within its task's WCET. Despite the name, this is uniprocessor
      feasibility. [edf_strict.v] states the theorems for Prosa's EDF schedule
      itself and proves the two equivalent per processor.

    - [uni_sched_syn cb] (§4): the synchronous release [syn_arr cb] has a schedule
      that meets all deadlines. This is the statement that
      [hardness_end_to_end.infeasible] negates.

    - [uni_sched_iff_dbf] (§4): both are equivalent to the demand criterion, for
      unit-cost sporadic tasks with positive periods and deadlines.

    - [pedf_sigma2_hard_sched], [pedf_sigma2_hard_sched_syn] (§6): the theorem for
      partitioned EDF on two processors over these two predicates.

    - [pedf_sigma2_hard_sched_concrete] (§7): the same, where the whole system is
      one Prosa task set and the bins are bins of its tasks.

    - §8: both answers occur for the scheduling predicate, on two small systems.

    The translation [cenc] into Prosa tasks gives every task cost 1. So the
    partition-level predicate [pedf_edf_schedulable ts m] describes [ts] only if
    [ts] has unit costs, as every constructed task system has.
    [pedf_edf_schedulable_needs_unit_cost] (§5) shows that the condition cannot be
    dropped. *)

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
  realization feasibility hardness_end_to_end.
From PartitionedEDF.transformation Require Import pedf_rider_reduction.
From PartitionedEDF.strong_pscp Require Import source pool hardness supply.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
(* Rocq >= 9.2 lists the side conditions of [rewrite] first; keep the old order. *)
Set SsrOldRewriteGoalsOrder.

(** ** §1 Concrete tasks for an arbitrary list of abstract tasks

    [cenc] is [hardness_end_to_end.cencode] for an arbitrary list of tasks
    ([cenc_cencode]). *)

Definition cenc (ts : seq task) : seq concrete_task :=
  [seq ctask_of i.1 i.2 | i <- zip (iota 0 (size ts)) ts].

Lemma cenc_cencode (A : seq (nat * nat)) (k : nat) :
  cenc (encode A k) = cencode A k.
Proof. by []. Qed.

Lemma size_cenc (ts : seq task) : size (cenc ts) = size ts.
Proof. by rewrite /cenc size_map size_zip size_iota minnn. Qed.

Lemma nth_cenc (ts : seq task) (i : nat) :
  i < size ts ->
  nth (ctask 0 1 1) (cenc ts) i = ctask_of i (nth (0,0,0) ts i).
Proof.
  move=> Hi.
  rewrite /cenc (nth_map (0, (0,0,0))); last by rewrite size_zip size_iota minnn.
  by rewrite nth_zip ?size_iota // nth_iota //= add0n.
Qed.

(** Every task of [cenc ts] is [ctask_of i t] for the [i]-th task [t] of [ts]. *)
Lemma cenc_taskP (ts : seq task) (c : concrete_task) :
  c \in cenc ts ->
  exists i, i < size ts /\ c = ctask_of i (nth (0,0,0) ts i).
Proof.
  move=> /(nthP (ctask 0 1 1)) [i Hi Heq].
  rewrite size_cenc in Hi.
  by exists i; split=> //; rewrite -Heq nth_cenc.
Qed.

(** The [task_id] of the [i]-th concrete task is [i], so [cenc ts] has no
    duplicates, even if [ts] has. In particular the identical riders become
    distinct Prosa tasks. *)
Lemma map_task_id_cenc (ts : seq task) :
  [seq task_id c | c <- cenc ts] = iota 0 (size ts).
Proof.
  apply: (@eq_from_nth _ 0).
  - by rewrite size_map size_cenc size_iota.
  - move=> i; rewrite size_map size_cenc => Hi.
    rewrite (nth_map (ctask 0 1 1)); last by rewrite size_cenc.
    by rewrite nth_cenc // /ctask_of /ctask /= nth_iota // add0n.
Qed.

Lemma cenc_uniq (ts : seq task) : uniq (cenc ts).
Proof.
  by apply: (@map_uniq _ _ task_id); rewrite map_task_id_cenc iota_uniq.
Qed.

(** ** §2 The model hypotheses for [cenc ts], and the demand bound function

    If every task of [ts] has unit cost, positive period and positive deadline,
    then [cenc ts] consists of sporadic tasks with positive periods and deadlines,
    without duplicates. *)

Section CencModel.

  Variable ts : seq task.
  Hypothesis H_cost : forall t, t \in ts -> tcost t = 1.
  Hypothesis H_per : forall t, t \in ts -> 0 < tper t.
  Hypothesis H_dl : forall t, t \in ts -> 0 < tdl t.

  Lemma cenc_sporadic :
    forall c, c \in cenc ts -> exists p, concrete_task_arrival c = Sporadic p.
  Proof. by move=> c /cenc_taskP[i [_ ->]]; eexists; rewrite /ctask_of /ctask. Qed.

  Lemma cenc_pos_period :
    forall c, c \in cenc ts -> 0 < realization.per c.
  Proof.
    move=> c /cenc_taskP[i [Hi ->]].
    by rewrite /realization.per /ctask_of /ctask /=; apply/H_per/mem_nth.
  Qed.

  Lemma cenc_pos_deadline :
    forall c, c \in cenc ts -> 0 < task_deadline c.
  Proof.
    move=> c /cenc_taskP[i [Hi ->]].
    by rewrite /ctask_of /ctask /=; apply/H_dl/mem_nth.
  Qed.

  (** The [dbf] of [ts] is Prosa's [total_demand_bound_function] of [cenc ts]. *)
  Lemma cenc_dbf_bridge (l : nat) :
    dbf ts l = total_demand_bound_function (cenc ts) l.
  Proof.
    rewrite /dbf.
    apply: (dbf_total_bridge (ts := ts) (cts := cenc ts)).
    - by rewrite size_cenc.
    - move=> i Hi /=.
      have Hmem : nth (0,0,0) ts i \in ts by apply: mem_nth.
      have Hp := H_per Hmem; have Hd := H_dl Hmem; have Hc := H_cost Hmem.
      by rewrite nth_cenc // /ctask_of /ctask /tper /tdl /tcost /=.
  Qed.

End CencModel.

(** ** §3 The synchronous release of any concrete task set is legal *)

(** The number of multiples of [p > 0] in <<[t1, t2)>> is at most
    [⌈(t2-t1)/p⌉]. The lemma in [hardness_end_to_end.v] carries two premises from
    its section that the statement does not need; they are discharged here. *)
Lemma count_multiples_window_leqW (p t1 t2 : nat) :
  0 < p -> \sum_(t1 <= s < t2) (p %| s) <= (t2 - t1 + p - 1) %/ p.
Proof.
  exact: (@count_multiples_window_leq [:: (0,1); (0,1)] 2 (ltnSn 1) (leqnn 2) p t1 t2).
Qed.

Section SynLegal.

  Variable cts : seq concrete_task.
  Hypothesis H_sporadic : forall c, c \in cts -> exists p, concrete_task_arrival c = Sporadic p.
  Hypothesis H_pos_period : forall c, c \in cts -> 0 < realization.per c.
  Hypothesis H_uniq : uniq cts.

  (** At instant [s], [syn_arr cts] has exactly one job of [tsk ∈ cts] if [tsk]
    releases at [s], and none otherwise. *)
  Lemma syn_count_at_gen (tsk : concrete_task) (s : instant) :
    tsk \in cts ->
    size [seq j <- syn_arr cts s | job_of_task tsk j] = (realization.releases tsk s).
  Proof.
    move=> Hin.
    rewrite /syn_arr size_filter count_map count_filter.
    rewrite (eq_count (a2 := fun t => (t == tsk) && realization.releases t s));
      last by move=> t; rewrite /predI /preim /= job_of_task_syn andbC.
    case: (boolP (realization.releases tsk s)) => Hrel.
    - rewrite (eq_in_count (a2 := fun t => t == tsk)); last first.
      { move=> t _; case: (boolP (t == tsk)) => [Heq | _]; last by [].
        by rewrite (eqP Heq) Hrel andbT. }
      rewrite (count_uniq_mem tsk H_uniq) Hin.
      by case: (realization.releases tsk s) Hrel.
    - rewrite (eq_in_count (a2 := pred0)); first by rewrite count_pred0.
      move=> t _; case: (boolP (t == tsk)) => [Heq | _]; last by [].
      by rewrite (eqP Heq) (negbTE Hrel) andbF.
  Qed.

  Lemma number_of_task_arrivals_syn_gen (tsk : concrete_task) (t1 t2 : instant) :
    tsk \in cts ->
    number_of_task_arrivals (syn_arr cts) tsk t1 t2
    = \sum_(t1 <= s < t2) (realization.releases tsk s).
  Proof.
    move=> Hin.
    rewrite /number_of_task_arrivals /task_arrivals_between /arrivals_between.
    rewrite size_filter_bigcat.
    by apply: eq_big_nat => s _; rewrite (syn_count_at_gen s Hin).
  Qed.

  (** *** The four conditions for a legal release *)

  Lemma syn_respects_curve_gen : taskset_respects_max_arrivals (syn_arr cts) cts.
  Proof.
    move=> tsk Hin t1 t2.
    have Hp := H_pos_period Hin.
    have [q Harr] := H_sporadic Hin.
    have Hper : realization.per tsk = q by rewrite /realization.per Harr.
    rewrite number_of_task_arrivals_syn_gen // /realization.releases.
    apply: (leq_trans (count_multiples_window_leqW t1 t2 Hp)).
    rewrite /max_arrivals /concrete_max_arrivals_instance /concrete_max_arrivals.
    rewrite /get_arrival_curve_prefix Harr.
    by rewrite extrap_inter_ceil ?Hper // -Hper.
  Qed.

  Lemma syn_jobs_from_ts_gen : all_jobs_from_taskset (syn_arr cts) cts.
  Proof.
    move=> j [s].
    rewrite /syn_arr => /mapP[tsk Htsk ->].
    by move: Htsk; rewrite mem_filter => /andP[_].
  Qed.

  Lemma syn_valid_costs_gen : arrivals_have_valid_job_costs (syn_arr cts).
  Proof.
    move=> j [s].
    rewrite /syn_arr => /mapP[tsk _ ->].
    by rewrite /valid_job_cost /realization.syn_job /=.
  Qed.

  Lemma syn_arr_valid_gen : valid_arrival_sequence (syn_arr cts).
  Proof.
    split; [exact: (@syn_consistent cts) | exact: (syn_uniq H_uniq)].
  Qed.

  (** The field [concrete_job_deadline] of a job of [syn_arr] is its arrival plus its
    task's relative deadline. *)
  Lemma syn_job_deadline_agree_gen (j : concrete_job) :
    (exists t, j \in syn_arr cts t) ->
    job_arrival j + task_deadline (job_task j) = concrete_job_deadline j.
  Proof.
    move=> [t]; rewrite /syn_arr => /mapP[tsk _ ->].
    by rewrite /realization.syn_job /=.
  Qed.

End SynLegal.

(** ** §4 One processor: three equivalent conditions

    [uni_edf_schedulable] quantifies over every legal release, [uni_sched_syn] is
    about the synchronous release only. The first implies the second by §3. The
    demand criterion implies the first, and the second implies the demand
    criterion. *)

Section UniPred.

  #[local] Existing Instance basic_ready_instance.
  #[local] Existing Instance fully_preemptive_job_model.

  (** Feasibility of the task set [cb] on one processor: every legal sporadic
      release of [cb] has an ideal-uniprocessor schedule that is valid (jobs come
      from the arrival sequence and only ready jobs run) and in which every
      arriving job completes by its absolute deadline
      [job_arrival j + task_deadline (job_task j)]. *)
  Definition uni_edf_schedulable (cb : seq concrete_task) : Prop :=
    forall arr_seq : arrival_sequence concrete_job,
      valid_arrival_sequence arr_seq ->
      all_jobs_from_taskset arr_seq cb ->
      taskset_respects_max_arrivals arr_seq cb ->
      arrivals_have_valid_job_costs arr_seq ->
      exists sched : schedule (ideal.processor_state concrete_job),
        valid_schedule_of_arrivals sched arr_seq
        /\ schedulability.all_deadlines_of_arrivals_met
             (H0 := job_deadline_from_task_deadline _ _) arr_seq sched.

End UniPred.

(** The synchronous release has a schedule that meets all deadlines. *)
Definition uni_sched_syn (cb : seq concrete_task) : Prop :=
  exists sched : schedule (ideal.processor_state concrete_job),
    jobs_come_from_arrival_sequence sched (syn_arr cb)
    /\ jobs_must_arrive_to_execute sched
    /\ completed_jobs_dont_execute sched
    /\ all_deadlines_of_arrivals_met (syn_arr cb) sched.

(** [infeasible] is the negation of [uni_sched_syn]. *)
Lemma infeasibleE (cb : seq concrete_task) :
  infeasible cb <-> ~ uni_sched_syn cb.
Proof. by split=> H; apply: H. Qed.

Section UniBin.

  Variable cb : seq concrete_task.
  Hypothesis H_sporadic : forall c, c \in cb -> exists p, concrete_task_arrival c = Sporadic p.
  Hypothesis H_pos_period : forall c, c \in cb -> 0 < realization.per c.
  Hypothesis H_pos_deadline : forall c, c \in cb -> 0 < task_deadline c.
  Hypothesis H_uniq : uniq cb.

  #[local] Existing Instance basic_ready_instance.
  #[local] Existing Instance fully_preemptive_job_model.

  (** *** The demand criterion gives a schedule for every legal release *)
  Theorem dbf_implies_uni_edf_schedulable :
    (forall t : nat, total_demand_bound_function cb t <= t) ->
    uni_edf_schedulable cb.
  Proof.
    move=> DBF arr_seq V1 V2 V3 V4.
    exact: (dbf_condition_implies_feasible_edf V1 V2 V3 V4 H_pos_deadline DBF).
  Qed.

  (** *** Feasibility for every release implies it for the synchronous one

      The two [JobDeadline] instances agree on the jobs of [syn_arr]. *)
  Lemma uni_edf_schedulable_syn :
    uni_edf_schedulable cb -> uni_sched_syn cb.
  Proof.
    move=> SCHED.
    have [sched [VALID MET]] :=
      SCHED (syn_arr cb) (syn_arr_valid_gen H_uniq) (@syn_jobs_from_ts_gen cb)
            (syn_respects_curve_gen H_sporadic H_pos_period H_uniq)
            (@syn_valid_costs_gen cb).
    exists sched; split; [| split; [| split]].
    - by have [HC _] := VALID.
    - by case: VALID => _ [].
    - by case: VALID => _ [].
    - move=> j ARRj.
      have AGREE := syn_job_deadline_agree_gen (cts := cb) (j := j) ARRj.
      have := MET j ARRj.
      by rewrite /job_meets_deadline /completed_by
                 /job_deadline /job_deadline_from_task_deadline AGREE.
  Qed.

  (** *** A schedule of the synchronous release implies the demand criterion

      By contraposition: an overload rules out every such schedule. *)
  Lemma uni_sched_syn_dbf :
    uni_sched_syn cb -> forall t : nat, total_demand_bound_function cb t <= t.
  Proof.
    move=> SCHED t; case: (leqP (total_demand_bound_function cb t) t) => // OVER.
    exfalso.
    exact: (dbf_overload_infeasible_unconditional
              H_sporadic H_pos_period H_pos_deadline H_uniq OVER SCHED).
  Qed.

  (** *** The equivalence *)
  Theorem uni_sched_iff_dbf :
    [/\ (uni_edf_schedulable cb <-> forall t : nat, total_demand_bound_function cb t <= t),
        (uni_sched_syn cb <-> forall t : nat, total_demand_bound_function cb t <= t)
      & (uni_edf_schedulable cb <-> uni_sched_syn cb)].
  Proof.
    have S2W := uni_edf_schedulable_syn.
    have W2D := uni_sched_syn_dbf.
    have D2S := dbf_implies_uni_edf_schedulable.
    split; first by split=> [H | H]; [exact/W2D/S2W | exact: D2S].
    - by split=> [H | H]; [exact: W2D | exact/S2W/D2S].
    - by split=> [H | H]; [exact: S2W | exact/D2S/W2D].
  Qed.

End UniBin.

(** ** §5 Partitions

    [pedf_edf_schedulable ts m] uses the same partitions as [pedf_feasible ts m]
    and asks that the Prosa task set [cenc b] of every bin [b] is
    [uni_edf_schedulable].

    [cenc] keeps deadlines and periods and gives every task cost 1. So the
    predicate describes [ts] only if [ts] has unit costs; the theorems below
    assume this ([H_cost]). *)

Definition pedf_edf_schedulable (ts : seq task) (m : nat) : Prop :=
  exists bins : seq (seq task),
    [/\ perm_eq (flatten bins) ts, size bins = m
      & forall b, b \in bins -> uni_edf_schedulable (cenc b)].

Definition pedf_sched_syn (ts : seq task) (m : nat) : Prop :=
  exists bins : seq (seq task),
    [/\ perm_eq (flatten bins) ts, size bins = m
      & forall b, b \in bins -> uni_sched_syn (cenc b)].

(** *** The unit-cost condition is necessary

    The task [(C,D,T) = (2,1,1)] is not feasible on one processor, but [cenc]
    turns it into [(1,1,1)], which is. *)
Remark pedf_edf_schedulable_needs_unit_cost :
  ~ pedf_feasible [:: Task 2 1 1] 1 /\ pedf_edf_schedulable [:: Task 2 1 1] 1.
Proof.
  (* The tasks [(1,1,1)] and [(2,1,1)] have the same image under [cenc]. *)
  have Ecenc : cenc [:: Task 2 1 1] = cenc [:: Task 1 1 1] by [].
  have Hc : forall t, t \in [:: Task 1 1 1] -> tcost t = 1.
  { by move=> t; rewrite inE => /eqP ->. }
  have Hp : forall t, t \in [:: Task 1 1 1] -> 0 < tper t.
  { by move=> t; rewrite inE => /eqP ->. }
  have Hd : forall t, t \in [:: Task 1 1 1] -> 0 < tdl t.
  { by move=> t; rewrite inE => /eqP ->. }
  have Hdbf1 : forall l, dbf [:: Task 1 1 1] l = l.
  { move=> l; rewrite /dbf big_seq1 /task_dem /tdl /tper /tcost /=.
    case: l => [|l] //=.
    have -> : l.+1 - 1 = l by lia.
    by rewrite divn1 muln1 addn1. }
  have Hdbf2 : dbf [:: Task 2 1 1] 1 = 2.
  { by rewrite /dbf big_seq1 /task_dem /tdl /tper /tcost /= div0n. }
  split.
  - move=> [bins [P Sz Hf]]; move: P Hf.
    have [b ->] : exists b, bins = [:: b].
    { by case: bins Sz => [|b [|c s]] // _; exists b. }
    rewrite /= cats0 => Pb Hf.
    have Hbmem : b \in [:: b] by apply: mem_head.
    by move: (Hf b Hbmem 1); rewrite (dbf_perm 1 Pb) Hdbf2.
  - exists [:: [:: Task 2 1 1]]; split=> //.
    move=> b; rewrite inE => /eqP ->; rewrite Ecenc.
    apply: (dbf_implies_uni_edf_schedulable (cenc_pos_deadline Hd)) => l.
    by rewrite -(cenc_dbf_bridge Hc Hp Hd l) Hdbf1.
Qed.

Section Partition.

  Variable ts : seq task.
  Hypothesis H_cost : forall t, t \in ts -> tcost t = 1.
  Hypothesis H_per : forall t, t \in ts -> 0 < tper t.
  Hypothesis H_dl : forall t, t \in ts -> 0 < tdl t.

  (** A task of a bin of a partition of [ts] is a task of [ts]. *)
  Lemma mem_of_bin (bins : seq (seq task)) (b : seq task) (t : task) :
    perm_eq (flatten bins) ts -> b \in bins -> t \in b -> t \in ts.
  Proof.
    by move=> P Hb Ht; rewrite -(perm_mem P); apply/flattenP; exists b.
  Qed.

  (** Every bin inherits the conditions on its tasks. *)
  Lemma bin_shape (bins : seq (seq task)) (b : seq task) :
    perm_eq (flatten bins) ts -> b \in bins ->
    [/\ forall t, t \in b -> tcost t = 1,
        forall t, t \in b -> 0 < tper t
      & forall t, t \in b -> 0 < tdl t].
  Proof.
    move=> P Hb; split=> t Ht.
    - exact/H_cost/(mem_of_bin P Hb Ht).
    - exact/H_per/(mem_of_bin P Hb Ht).
    - exact/H_dl/(mem_of_bin P Hb Ht).
  Qed.

  (** *** Both scheduling predicates are equivalent to the demand criterion *)
  Theorem pedf_edf_schedulable_iff_feasible (m : nat) :
    pedf_edf_schedulable ts m <-> pedf_feasible ts m.
  Proof.
    split.
    - move=> [bins [P Sz Hsched]]; exists bins; split=> // b Hb l.
      have [Hc Hp Hd] := bin_shape P Hb.
      rewrite (cenc_dbf_bridge Hc Hp Hd l).
      apply: (uni_sched_syn_dbf (@cenc_sporadic b) (cenc_pos_period Hp)
                                (cenc_pos_deadline Hd) (cenc_uniq b)).
      by apply: (uni_edf_schedulable_syn (@cenc_sporadic b) (cenc_pos_period Hp)
                                         (cenc_uniq b) (Hsched b Hb)).
    - move=> [bins [P Sz Hfeas]]; exists bins; split=> // b Hb.
      have [Hc Hp Hd] := bin_shape P Hb.
      apply: (dbf_implies_uni_edf_schedulable (cenc_pos_deadline Hd)) => l.
      by rewrite -(cenc_dbf_bridge Hc Hp Hd l); exact: (Hfeas b Hb).
  Qed.

  Theorem pedf_sched_syn_iff_feasible (m : nat) :
    pedf_sched_syn ts m <-> pedf_feasible ts m.
  Proof.
    split.
    - move=> [bins [P Sz Hsched]]; exists bins; split=> // b Hb l.
      have [Hc Hp Hd] := bin_shape P Hb.
      rewrite (cenc_dbf_bridge Hc Hp Hd l).
      by apply: (uni_sched_syn_dbf (@cenc_sporadic b) (cenc_pos_period Hp)
                                   (cenc_pos_deadline Hd) (cenc_uniq b) (Hsched b Hb)).
    - move=> [bins [P Sz Hfeas]]; exists bins; split=> // b Hb.
      have [Hc Hp Hd] := bin_shape P Hb.
      apply: (uni_edf_schedulable_syn (@cenc_sporadic b) (cenc_pos_period Hp)
                                      (cenc_uniq b)).
      apply: (dbf_implies_uni_edf_schedulable (cenc_pos_deadline Hd)) => l.
      by rewrite -(cenc_dbf_bridge Hc Hp Hd l); exact: (Hfeas b Hb).
  Qed.

End Partition.

(** ** §6 The constructed task system *)

Section RiderShape.

  Variable A : seq (nat * nat).
  Variable k m : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Lemma size_A_pos : 0 < size A.
  Proof. by apply: leq_trans Hkn; apply: ltnW. Qed.

  (** A task of [rider_encode A k m] is a block task of [encode A k], with unit cost
      and positive deadline and period, or a rider [(1, |A|, |A|)]. *)
  Lemma rider_encode_memP (t : task) :
    t \in rider_encode A k m ->
    t \in encode A k \/ t = Task 1 (size A) (size A).
  Proof.
    rewrite /rider_encode mem_cat => /orP[Hin|]; first by left.
    by rewrite mem_nseq => /andP[_ /eqP ->]; right.
  Qed.

  Lemma rider_encode_cost (t : task) : t \in rider_encode A k m -> tcost t = 1.
  Proof.
    move=> /rider_encode_memP[Hin|->]; last by [].
    exact: (encode_tcost_one Hpairs Hin).
  Qed.

  Lemma rider_encode_per (t : task) : t \in rider_encode A k m -> 0 < tper t.
  Proof.
    move=> /rider_encode_memP[Hin|->]; last exact: size_A_pos.
    exact: (encode_tper_pos Hpairs Hk Hkn Hin).
  Qed.

  Lemma rider_encode_dl (t : task) : t \in rider_encode A k m -> 0 < tdl t.
  Proof.
    move=> /rider_encode_memP[Hin|->]; last exact: size_A_pos.
    exact: (encode_tdl_pos Hpairs Hk Hkn Hin).
  Qed.

  (** For the constructed system, feasibility of every part is equivalent to the
      demand criterion for every part. *)
  Theorem rider_sched_iff_feasible (m' : nat) :
    pedf_edf_schedulable (rider_encode A k m) m'
    <-> pedf_feasible (rider_encode A k m) m'.
  Proof.
    exact: (pedf_edf_schedulable_iff_feasible
              (@rider_encode_cost) (@rider_encode_per) (@rider_encode_dl) m').
  Qed.

  Theorem rider_sched_syn_iff_feasible (m' : nat) :
    pedf_sched_syn (rider_encode A k m) m'
    <-> pedf_feasible (rider_encode A k m) m'.
  Proof.
    exact: (pedf_sched_syn_iff_feasible
              (@rider_encode_cost) (@rider_encode_per) (@rider_encode_dl) m').
  Qed.

End RiderShape.

(** *** The theorem for feasibility of every part

    [edf_strict.pedf_sigma2_hard_sched_strict] is the same for Prosa's EDF
    schedule. *)

Theorem pedf_sigma2_hard_sched nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_edf_schedulable
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard Hps Hwf)).
  exact: (rider_sched_iff_feasible 2 (encodeA_wf Hps) (kk_gt1 nx ny phi)
                                   (K_le_size_encodeA nx ny phi pr) 2).
Qed.

(** Without a premise on the supply: for every well-formed formula there is a
    prime supply for which the constructed task system can be partitioned onto
    two processors, with every part feasible, exactly when the formula is
    true. *)
Corollary pedf_sigma2_hard_sched_exists nx ny phi :
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (pedf_edf_schedulable
          (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
        <-> sigma2_yes nx ny phi).
Proof.
  move=> Hwf; have [pr Hps] := prime_supply_core_exists nx ny phi.
  by exists pr; split=> //; exact: pedf_sigma2_hard_sched Hps Hwf.
Qed.

Theorem pedf_sigma2_hard_sched_syn nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_sched_syn
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard Hps Hwf)).
  exact: (rider_sched_syn_iff_feasible 2 (encodeA_wf Hps) (kk_gt1 nx ny phi)
                                       (K_le_size_encodeA nx ny phi pr) 2).
Qed.

(** ** §7 The same for one Prosa task set

    §5 partitions the abstract tasks and translates each bin. Here the whole
    system is translated first, and the concrete tasks are partitioned. The two
    agree. To prove it, a partition of the abstract tasks is lifted to one of the
    concrete tasks, where equal abstract tasks correspond to different concrete
    ones ([lift_partition]). *)

(** The inverse of [ctask_of] on unit-cost tasks: [(1, deadline, period)]. *)
Definition stask_of (c : concrete_task) : task :=
  Task 1 (task_deadline c) (realization.per c).

Lemma stask_of_ctask_of (i : nat) (t : task) :
  tcost t = 1 -> stask_of (ctask_of i t) = t.
Proof. by case: t => [[c d] p] /=; rewrite /tcost /= => ->. Qed.

Lemma map_stask_cenc (ts : seq task) :
  (forall t, t \in ts -> tcost t = 1) -> [seq stask_of c | c <- cenc ts] = ts.
Proof.
  move=> Hc; apply: (@eq_from_nth _ (0,0,0)).
  - by rewrite size_map size_cenc.
  - move=> i; rewrite size_map size_cenc => Hi.
    rewrite (nth_map (ctask 0 1 1)); last by rewrite size_cenc.
    by rewrite nth_cenc // stask_of_ctask_of //; apply/Hc/mem_nth.
Qed.

(** The tasks of [cenc ts] have unit cost. *)
Lemma cenc_cost (ts : seq task) (c : concrete_task) :
  c \in cenc ts -> task_cost c = 1.
Proof. by move=> /cenc_taskP[i [_ ->]]. Qed.

(** *** The demand bound function of a list of concrete tasks *)
Lemma stask_dbf_bridge (cb : seq concrete_task) (l : nat) :
  (forall c, c \in cb -> exists p, concrete_task_arrival c = Sporadic p) ->
  (forall c, c \in cb -> 0 < realization.per c) ->
  (forall c, c \in cb -> 0 < task_deadline c) ->
  (forall c, c \in cb -> task_cost c = 1) ->
  dbf [seq stask_of c | c <- cb] l = total_demand_bound_function cb l.
Proof.
  move=> Hsp Hp Hd Hc; rewrite /dbf.
  apply: (dbf_total_bridge (ts := [seq stask_of c | c <- cb]) (cts := cb)).
  - by rewrite size_map.
  - move=> i; rewrite size_map => Hi /=.
    have Hmem : nth (ctask 0 1 1) cb i \in cb by apply: mem_nth.
    have [q Hq] := Hsp _ Hmem.
    rewrite (nth_map (ctask 0 1 1) (0,0,0) stask_of Hi) /stask_of /=.
    rewrite /tcost /tdl /tper /=.
    split; first exact: Hp.
    split; first exact: Hd.
    split; first by [].
    split; first by [].
    split; last exact: Hc.
    by rewrite Hq /realization.per Hq.
Qed.

(** *** Lifting a partition along a map

    If the flattening of [bs] is a permutation of [map f s], then [s] can be split
    into parts whose images under [f] are the parts of [bs]. *)
(** Two lists of lists with the same shape and the same flattening are equal. *)
Lemma reshape_eq (T : Type) (u v : seq (seq T)) :
  shape u = shape v -> flatten u = flatten v -> u = v.
Proof. by move=> Hs Hf; rewrite -[u]flattenK -[v]flattenK Hs Hf. Qed.

Lemma lift_partition (T1 T2 : eqType) (x0 : T1) (f : T1 -> T2)
      (s : seq T1) (bs : seq (seq T2)) :
  perm_eq (flatten bs) [seq f x | x <- s] ->
  exists cs : seq (seq T1),
    [/\ perm_eq (flatten cs) s, size cs = size bs
      & [seq [seq f x | x <- c] | c <- cs] = bs].
Proof.
  move=> P.
  (* [Is]: the list of indices of the permutation *)
  have [Is PIs Hfl] := perm_iotaP (f x0) P.
  have PIs' : perm_eq Is (iota 0 (size s)) by move: PIs; rewrite size_map.
  have Iok : forall i, i \in Is -> i < size s.
  { move=> i Hi.
    have Hii : i \in iota 0 (size s) by rewrite -(perm_mem PIs').
    by move: Hii; rewrite mem_iota add0n => /andP[_ H]. }
  (* cut [Is] to the shape of [bs] *)
  have Ssh : sumn (shape bs) = size Is by rewrite -size_flatten Hfl size_map.
  have ShJs : shape (reshape (shape bs) Is) = shape bs
    by apply: reshapeKl; rewrite Ssh.
  have FlJs : flatten (reshape (shape bs) Is) = Is
    by apply: reshapeKr; rewrite Ssh.
  have JsIn : forall c, c \in reshape (shape bs) Is ->
                        forall i, i \in c -> i < size s
    by move=> c Hc i Hi; apply: Iok; rewrite -FlJs; apply/flattenP; exists c.
  exists [seq [seq nth x0 s i | i <- c] | c <- reshape (shape bs) Is]; split.
  - rewrite -map_flatten FlJs.
    by apply/(perm_iotaP x0); exists Is.
  - by rewrite size_map size_reshape /shape size_map.
  - have EX : [seq [seq f x | x <- c]
              | c <- [seq [seq nth x0 s i | i <- c]
                     | c <- reshape (shape bs) Is]]
            = [seq [seq nth (f x0) [seq f x | x <- s] i | i <- c]
              | c <- reshape (shape bs) Is].
    { rewrite -map_comp; apply/eq_in_map => c Hc /=.
      rewrite -map_comp; apply/eq_in_map => i Hi /=.
      by rewrite (nth_map x0) //; apply: (JsIn c). }
    rewrite EX; apply: reshape_eq.
    + rewrite -[X in _ = X]ShJs /shape -map_comp.
      by apply: eq_map => c /=; rewrite size_map.
    + by rewrite -map_flatten FlJs -Hfl.
Qed.

(** *** Partitions of the concrete tasks *)

Definition pedf_sched_concrete (cts : seq concrete_task) (m : nat) : Prop :=
  exists cbins : seq (seq concrete_task),
    [/\ perm_eq (flatten cbins) cts, size cbins = m
      & forall cb, cb \in cbins -> uni_edf_schedulable cb].

Section GlobalPartition.

  Variable ts : seq task.
  Hypothesis H_cost : forall t, t \in ts -> tcost t = 1.
  Hypothesis H_per : forall t, t \in ts -> 0 < tper t.
  Hypothesis H_dl : forall t, t \in ts -> 0 < tdl t.

  (** Every task of a bin is a task of [cenc ts], and every bin has no
      duplicates. *)
  Lemma cbin_mem (cbins : seq (seq concrete_task)) (cb : seq concrete_task)
        (c : concrete_task) :
    perm_eq (flatten cbins) (cenc ts) -> cb \in cbins -> c \in cb ->
    c \in cenc ts.
  Proof.
    by move=> P Hcb Hc; rewrite -(perm_mem P); apply/flattenP; exists cb.
  Qed.

  Lemma cbin_uniq (cbins : seq (seq concrete_task)) (cb : seq concrete_task) :
    perm_eq (flatten cbins) (cenc ts) -> cb \in cbins -> uniq cb.
  Proof.
    move=> P Hcb.
    have U : uniq (flatten cbins) by rewrite (perm_uniq P); exact: cenc_uniq.
    have PF : perm_eq (flatten cbins) (cb ++ flatten (rem cb cbins))
      by exact: (perm_flatten (perm_to_rem Hcb)).
    by move: U; rewrite (perm_uniq PF) cat_uniq => /and3P[].
  Qed.

  (** The model hypotheses, for any bin of such a partition. *)
  Lemma cbin_model (cbins : seq (seq concrete_task)) (cb : seq concrete_task) :
    perm_eq (flatten cbins) (cenc ts) -> cb \in cbins ->
    [/\ (forall c, c \in cb -> exists p, concrete_task_arrival c = Sporadic p),
        (forall c, c \in cb -> 0 < realization.per c),
        (forall c, c \in cb -> 0 < task_deadline c),
        (forall c, c \in cb -> task_cost c = 1)
      & uniq cb].
  Proof.
    move=> P Hcb; split; last exact: (cbin_uniq P Hcb).
    - by move=> c Hc; apply/cenc_sporadic/(cbin_mem P Hcb Hc).
    - by move=> c Hc; apply: (cenc_pos_period H_per (cbin_mem P Hcb Hc)).
    - by move=> c Hc; apply: (cenc_pos_deadline H_dl (cbin_mem P Hcb Hc)).
    - by move=> c Hc; apply/cenc_cost/(cbin_mem P Hcb Hc).
  Qed.

  (** *** The two forms agree *)
  Theorem pedf_sched_concrete_iff_feasible (m : nat) :
    pedf_sched_concrete (cenc ts) m <-> pedf_feasible ts m.
  Proof.
    split.
    - move=> [cbins [P Sz Hsched]].
      exists [seq [seq stask_of c | c <- cb] | cb <- cbins]; split.
      + rewrite -map_flatten -(map_stask_cenc H_cost).
        exact: perm_map.
      + by rewrite size_map.
      + move=> b /mapP[cb Hcb ->] l.
        have [Hsp Hp Hd Hc U] := cbin_model P Hcb.
        rewrite (stask_dbf_bridge l Hsp Hp Hd Hc).
        by apply: (uni_sched_syn_dbf Hsp Hp Hd U);
           apply: (uni_edf_schedulable_syn Hsp Hp U (Hsched cb Hcb)).
    - move=> [bins [P Sz Hfeas]].
      have P' : perm_eq (flatten bins) [seq stask_of c | c <- cenc ts]
        by rewrite (map_stask_cenc H_cost).
      have [cs [PC SzC HC]] := lift_partition (ctask 0 1 1) P'.
      exists cs; split; [exact: PC | by rewrite SzC | ].
      move=> cb Hcb.
      have [Hsp Hp Hd Hc U] := cbin_model PC Hcb.
      have Hb : [seq stask_of c | c <- cb] \in bins
        by rewrite -HC; apply: map_f.
      apply: (dbf_implies_uni_edf_schedulable Hd) => l.
      by rewrite -(stask_dbf_bridge l Hsp Hp Hd Hc); exact: (Hfeas _ Hb).
  Qed.

End GlobalPartition.

(** *** The theorem for one Prosa task set *)

Theorem pedf_sigma2_hard_sched_concrete nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_sched_concrete
     (cenc (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2)) 2
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard Hps Hwf)).
  have Hpairs := encodeA_wf Hps.
  have Hk := kk_gt1 nx ny phi.
  have Hkn := K_le_size_encodeA nx ny phi pr.
  exact: (pedf_sched_concrete_iff_feasible
            (@rider_encode_cost _ _ 2 Hpairs)
            (@rider_encode_per _ _ 2 Hpairs Hk Hkn)
            (@rider_encode_dl _ _ 2 Hpairs Hk Hkn) 2).
Qed.

(** ** §8 Both answers occur

    Independently of the reduction: the task [(1,1,1)] alone is schedulable, and
    two copies of it are not schedulable on one processor but can be partitioned
    onto two. *)

Lemma size1P (T : Type) (s : seq T) : size s = 1 -> exists x, s = [:: x].
Proof. by case: s => [|x [|y s]] // _; exists x. Qed.

Section AntiVacuity.

  Local Notation u1 := (Task 1 1 1).

  Lemma dbf_unit (l : nat) : dbf [:: u1] l = l.
  Proof.
    rewrite /dbf big_seq1 /task_dem /tdl /tper /tcost /=.
    case: l => [|l] //=.
    have -> : l.+1 - 1 = l by lia.
    by rewrite divn1 muln1 addn1.
  Qed.

  Lemma dbf_two_units (l : nat) : dbf [:: u1; u1] l = l + l.
  Proof.
    rewrite /dbf big_cons -/(dbf [:: u1] l) dbf_unit
            /task_dem /tdl /tper /tcost /=.
    case: l => [|l] //=.
    have -> : l.+1 - 1 = l by lia.
    by rewrite divn1 muln1 addn1.
  Qed.

  (** The conditions on the tasks, for a list of copies of [u1]. *)
  Lemma unit_shape (b : seq task) :
    (forall t, t \in b -> t = u1) ->
    [/\ forall t, t \in b -> tcost t = 1,
        forall t, t \in b -> 0 < tper t
      & forall t, t \in b -> 0 < tdl t].
  Proof. by move=> H; split=> t /H ->. Qed.

  Lemma unit_mem1 (t : task) : t \in [:: u1] -> t = u1.
  Proof. by rewrite inE => /eqP. Qed.

  Lemma unit_mem2 (t : task) : t \in [:: u1; u1] -> t = u1.
  Proof. by rewrite !inE => /orP[] /eqP. Qed.

  (** *** One task of utilization 1 is schedulable *)
  Lemma unit_schedulable : uni_edf_schedulable (cenc [:: u1]).
  Proof.
    have [Hc Hp Hd] := unit_shape unit_mem1.
    apply: (dbf_implies_uni_edf_schedulable (cenc_pos_deadline Hd)) => l.
    by rewrite -(cenc_dbf_bridge Hc Hp Hd l) dbf_unit.
  Qed.

  (** A bin with two copies of [u1] is not schedulable: its demand at 1 is 2. *)
  Lemma two_units_bin_not_schedulable (b : seq task) :
    perm_eq b [:: u1; u1] -> ~ uni_edf_schedulable (cenc b).
  Proof.
    move=> Pb SCHED.
    have Hmem : forall t, t \in b -> t = u1.
    { move=> t Ht; have := perm_mem Pb t; rewrite Ht !inE.
      by move/esym/orP => [] /eqP. }
    have [Hc Hp Hd] := unit_shape Hmem.
    have SYN := uni_edf_schedulable_syn (@cenc_sporadic b) (cenc_pos_period Hp)
                  (cenc_uniq b) SCHED.
    have DBF := uni_sched_syn_dbf (@cenc_sporadic b) (cenc_pos_period Hp)
                  (cenc_pos_deadline Hd) (cenc_uniq b) SYN.
    by move: (DBF 1); rewrite -(cenc_dbf_bridge Hc Hp Hd 1) (dbf_perm 1 Pb)
                              dbf_two_units.
  Qed.

  (** *** Two copies on one processor are not schedulable *)
  Lemma two_units_not_schedulable : ~ uni_edf_schedulable (cenc [:: u1; u1]).
  Proof. exact: (two_units_bin_not_schedulable (perm_refl _)). Qed.

  (** *** Partitions: two processors suffice, one does not *)
  Lemma two_units_partitionable : pedf_edf_schedulable [:: u1; u1] 2.
  Proof.
    exists [:: [:: u1]; [:: u1]]; split=> //.
    by move=> b; rewrite !inE => /orP[] /eqP ->; exact: unit_schedulable.
  Qed.

  Lemma two_units_not_partitionable_on_one :
    ~ pedf_edf_schedulable [:: u1; u1] 1.
  Proof.
    move=> [bins [P Sz Hs]].
    have [b Hb] := size1P Sz.
    move: P Hs; rewrite Hb /= cats0 => Pb Hs.
    by apply: (two_units_bin_not_schedulable Pb); apply: Hs; exact: mem_head.
  Qed.

End AntiVacuity.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check pedf_sigma2_hard_sched.
Print Assumptions pedf_sigma2_hard_sched.

Check pedf_sigma2_hard_sched_syn.
Print Assumptions pedf_sigma2_hard_sched_syn.

Check pedf_sigma2_hard_sched_exists.
Print Assumptions pedf_sigma2_hard_sched_exists.

Check pedf_sigma2_hard_sched_concrete.
Print Assumptions pedf_sigma2_hard_sched_concrete.

Check uni_sched_iff_dbf.
Print Assumptions uni_sched_iff_dbf.

Check pedf_edf_schedulable_iff_feasible.
Print Assumptions pedf_edf_schedulable_iff_feasible.
Check pedf_sched_syn_iff_feasible.
Print Assumptions pedf_sched_syn_iff_feasible.

Check pedf_edf_schedulable_needs_unit_cost.
Print Assumptions pedf_edf_schedulable_needs_unit_cost.

Check cenc_dbf_bridge.
Print Assumptions cenc_dbf_bridge.
Check cenc_cencode.
Print Assumptions cenc_cencode.

Check unit_schedulable.
Print Assumptions unit_schedulable.
Check two_units_not_schedulable.
Print Assumptions two_units_not_schedulable.
Check two_units_partitionable.
Print Assumptions two_units_partitionable.
Check two_units_not_partitionable_on_one.
Print Assumptions two_units_not_partitionable_on_one.

Check pedf_sched_concrete_iff_feasible.
Print Assumptions pedf_sched_concrete_iff_feasible.
Check lift_partition.
Print Assumptions lift_partition.
