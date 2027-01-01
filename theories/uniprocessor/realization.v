(** * The synchronous periodic release realizes the demand bound function

    [necessity.v] assumes an arrival sequence whose demand of jobs with deadline
    ≤ [t] over [0, t) is at least the task set's demand bound function at [t].
    Prosa shows that legal arrival sequences do not exceed the demand bound
    function; the converse, that some sequence attains it, is proved here. The
    sequence is the synchronous periodic release [syn_arr]: every task releases
    a job at [0, T, 2T, ...] with cost equal to its WCET.

    It is built over Prosa's [concrete_task] and [concrete_job], whose parameter
    instances already exist. [prosa_bridge.v] gives the closed form of the
    demand bound function for concrete [Sporadic] tasks. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
Require Import prosa.behavior.all.
Require Import prosa.model.aggregate.workload.
Require Import prosa.analysis.definitions.demand_bound_function.
Require Import prosa.analysis.definitions.request_bound_function.
Require Import prosa.analysis.facts.model.rbf.
Require Import prosa.analysis.facts.behavior.arrivals.
Require Import prosa.implementation.definitions.task.
Require Import prosa.implementation.definitions.extrapolated_arrival_curve.
From PartitionedEDF.uniprocessor Require Import scp_reduction prosa_bridge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set SsrOldRewriteGoalsOrder.

(** Prosa's [concrete_job] has [JobArrival], [JobCost] and [JobTask] instances
    but no [JobDeadline] instance. This one returns the job's deadline field. *)
#[global,program] Instance ConcreteJobDeadline : JobDeadline concrete_job :=
  { job_deadline := concrete_job_deadline }.

(** ** Sums over a [\big[cat]]-indexed concatenation *)

(** A concatenation [\big[cat/[::]]_(0 <= i < n) L i] equals the [flatten] of the
    mapped list, which lets us reuse [big_flatten]. *)
Lemma bigcat_flatten (T : Type) (n : nat) (L : nat -> seq T) :
  \big[cat/[::]]_(0 <= i < n) L i = flatten [seq L i | i <- iota 0 n].
Proof.
  elim: n => [|n IH]; first by rewrite big_geq.
  rewrite big_nat_recr // IH.
  have -> : iota 0 n.+1 = iota 0 n ++ [:: n] by rewrite -addn1 iotaD.
  by rewrite map_cat flatten_cat /= cats0.
Qed.

(** Summing a function over a [\big[cat]]-indexed concatenation equals the double
    sum (over the index, then over each chunk). *)
Lemma sum_bigcat_nat (T : eqType) (n : nat) (L : nat -> seq T)
                     (P : pred T) (F : T -> nat) :
  \sum_(j <- \big[cat/[::]]_(0 <= i < n) L i | P j) F j
  = \sum_(0 <= i < n) \sum_(j <- L i | P j) F j.
Proof. by rewrite bigcat_flatten big_flatten /= big_map /index_iota subn0. Qed.

(** ** Counting multiples *)

(** Number of multiples of [p] in the interval <<[0, M.+1)>> (i.e. divisible
    naturals [s ≤ M]) is [M %/ p + 1], for [p > 0]. *)
Lemma count_multiples_leq (p M : nat) :
  0 < p ->
  \sum_(0 <= s < M.+1 | p %| s) 1 = M %/ p + 1.
Proof.
  move=> Hp.
  rewrite big_mkcond /=.
  elim: M => [|M IH].
  - by rewrite big_nat1 dvdn0 /= div0n.
  - rewrite big_nat_recr //=.
    case: (boolP (p %| M.+1)) => Hdvd.
    + rewrite IH addn1.
      move: Hdvd => /eqP; rewrite /dvdn => Hmod.
      have HM : M %/ p + 1 = M.+1 %/ p.
      { have := divn_eq M.+1 p. rewrite Hmod addn0 => Heq.
        have := divn_eq M p.
        have Hr := ltn_pmod M Hp.
        move: Heq; set qM1 := M.+1 %/ p; set qM := M %/ p; set rM := M %% p.
        move=> Heq HeqM. nia. }
      by rewrite HM addn1.
    + rewrite IH addn0.
      move: Hdvd; rewrite /dvdn => Hmod.
      have HM : M.+1 %/ p = M %/ p.
      { have := divn_eq M.+1 p.
        have := divn_eq M p.
        have Hr1 := ltn_pmod M.+1 Hp.
        have Hr2 := ltn_pmod M Hp.
        set qM1 := M.+1 %/ p; set qM := M %/ p; set rM1 := M.+1 %% p; set rM := M %% p.
        move=> Heq1 Heq2.
        have Hr1pos : 0 < rM1 by rewrite lt0n Hmod.
        nia. }
      by rewrite HM.
Qed.

(** ** The synchronous arrival sequence over concrete tasks *)

Section Realization.

  (** Consider a set of concrete sporadic tasks with positive periods and positive
      deadlines, without duplicates (so the generated jobs are distinct). *)
  Variable ts : seq concrete_task.

  (** The period extracted from a concrete task's [Sporadic] arrival bound (0 for
      any non-[Sporadic] bound — those are excluded by [H_sporadic] below). *)
  Definition per (tsk : concrete_task) : nat :=
    match concrete_task_arrival tsk with
    | Sporadic p => p
    | Periodic p => p
    | ArrivalPrefix _ => 0
    end.

  Hypothesis H_sporadic : forall tsk, tsk \in ts -> exists p, concrete_task_arrival tsk = Sporadic p.
  Hypothesis H_pos_period : forall tsk, tsk \in ts -> 0 < per tsk.
  Hypothesis H_pos_deadline : forall tsk, tsk \in ts -> 0 < task_deadline tsk.
  Hypothesis H_uniq_ts : uniq ts.

  (** The synchronous job released by [tsk] at time [t]: cost [task_cost tsk],
      deadline [t + task_deadline tsk], identified by its task and arrival time. *)
  Definition syn_job (tsk : concrete_task) (t : instant) : concrete_job :=
    {| concrete_job_id := task_id tsk
    ;  concrete_job_arrival := t
    ;  concrete_job_cost := task_cost tsk
    ;  concrete_job_deadline := t + task_deadline tsk
    ;  concrete_job_task := tsk |}.

  (** [tsk] releases a job at time [t] iff [t] is a multiple of its period. *)
  Definition releases (tsk : concrete_task) (t : instant) : bool := per tsk %| t.

  (** The arrival sequence: at each instant [t], one job for every task whose
      period divides [t]. *)
  Definition syn_arr (t : instant) : seq concrete_job :=
    [seq syn_job tsk t | tsk <- ts & releases tsk t].

  (** *** Closed form of the per-task demand bound function *)

  (** For a concrete sporadic task with period [p > 0] and deadline [d > 0],
      [task_demand_bound_function tsk t] has the explicit form
      [((t - d) %/ p + 1) * c] once [d ≤ t], and [0] otherwise. This is exactly
      [scp_reduction]'s [task_dem], identified via [prosa_bridge.task_dem_bridge]. *)
  Lemma task_dbf_closed (tsk : concrete_task) (t : instant) :
    tsk \in ts ->
    task_demand_bound_function tsk t
    = if task_deadline tsk <= t
      then ((t - task_deadline tsk) %/ per tsk + 1) * task_cost tsk
      else 0.
  Proof.
    move=> Hin.
    have Hp := H_pos_period Hin.
    have Hd := H_pos_deadline Hin.
    have [q Harr] := H_sporadic Hin.
    have Hper : per tsk = q by rewrite /per Harr.
    rewrite Hper in Hp.
    (* Recompute [task_demand_bound_function] directly from the concrete curve. *)
    rewrite /task_demand_bound_function scalar_rbf_def.
    rewrite /max_arrivals /concrete_max_arrivals_instance /concrete_max_arrivals.
    rewrite /get_arrival_curve_prefix Harr.
    rewrite extrap_inter_ceil // Hper.
    case: (boolP (task_deadline tsk <= t)) => Hdl.
    - rewrite mulnC; congr (_ * _).
      by rewrite dbf_shift_identity.
    - move: Hdl; rewrite -ltnNge => Hld.
      have -> : t - (task_deadline tsk - 1) + q - 1 = q - 1 by lia.
      by rewrite divn_small //; lia.
  Qed.

  (** *** Per-task demand count *)

  (** Count of release times of [tsk] in <<[0, t)>> whose job has deadline ≤ [t].
      Equals [(t - d) %/ p + 1] once [d ≤ t], and [0] otherwise. *)
  Lemma per_task_count (tsk : concrete_task) (t : instant) :
    tsk \in ts ->
    \sum_(0 <= s < t | releases tsk s && (s + task_deadline tsk <= t)) 1
    = if task_deadline tsk <= t
      then (t - task_deadline tsk) %/ per tsk + 1
      else 0.
  Proof.
    move=> Hin.
    have Hp := H_pos_period Hin.
    have Hd := H_pos_deadline Hin.
    set p := per tsk; set d := task_deadline tsk.
    rewrite /releases -/p.
    case: (boolP (d <= t)) => Hdl.
    - (* The qualifying [s] are exactly the multiples of [p] in <<[0, (t-d).+1)>>,
         since [s + d <= t ⟺ s < (t - d).+1] and [(t - d).+1 <= t] (as [d > 0]). *)
      rewrite -(count_multiples_leq (p := p) (t - d) Hp).
      rewrite [in RHS](big_nat_widen _ _ t); last by lia.
      apply: eq_bigl => s.
      by have -> : (s + d <= t) = (s < (t - d).+1) by lia.
    - (* No qualifying [s]: [s + d <= t] is false for all [s] since [t < d]. *)
      rewrite big_nat_cond big1 // => s /andP[_ /andP[_ Hsd]].
      by move: Hdl; rewrite -ltnNge => Hld; lia.
  Qed.

  (** The deadline-≤-t demand contributed by a single task [tsk] over <<[0, t)>>,
      computed directly over the time-indexed releases, equals
      [task_demand_bound_function tsk t]. *)
  Lemma per_task_demand (tsk : concrete_task) (t : instant) :
    tsk \in ts ->
    \sum_(0 <= s < t | releases tsk s && (s + task_deadline tsk <= t)) task_cost tsk
    = task_demand_bound_function tsk t.
  Proof.
    move=> Hin.
    transitivity ((\sum_(0 <= s < t | releases tsk s && (s + task_deadline tsk <= t)) 1)
                  * task_cost tsk).
    { by rewrite big_distrl /= mul1n. }
    rewrite (@per_task_count tsk t Hin).
    rewrite (@task_dbf_closed tsk t Hin).
    by case: (task_deadline tsk <= t); rewrite // mul0n.
  Qed.

  (** *** Bridging to Prosa's [workload_of_jobs] over [arrivals_between] *)

  (** The deadline-≤-t workload of the jobs released by [syn_arr] at a single
      instant [s] is the cost-sum of those tasks releasing at [s] whose job's
      deadline is ≤ [t]. *)
  Lemma syn_workload_at (s t : instant) :
    workload_of_jobs (fun j => job_deadline j <= t) (syn_arr s)
    = \sum_(tsk <- ts | releases tsk s && (s + task_deadline tsk <= t)) task_cost tsk.
  Proof.
    rewrite /workload_of_jobs /syn_arr big_map big_filter_cond.
    by apply: eq_big => tsk //=.
  Qed.

  (** The full deadline-≤-t workload over <<[0, t)>> equals the task set's total
      demand bound function at [t]. *)
  Lemma syn_realizes_dbf (t : instant) :
    workload_of_jobs (fun j => job_deadline j <= t)
                     (arrivals_between syn_arr 0 t)
    = total_demand_bound_function ts t.
  Proof.
    rewrite /workload_of_jobs /arrivals_between.
    rewrite sum_bigcat_nat.
    under eq_bigr => s _ do rewrite -/(workload_of_jobs _ (syn_arr s)) syn_workload_at.
    (* Exchange the order of summation: time-outer to task-outer. *)
    rewrite (exchange_big_dep predT) //=.
    rewrite /total_demand_bound_function.
    apply: eq_big_seq => tsk Hin.
    rewrite -(@per_task_demand tsk t Hin).
    by apply: eq_bigl => s /=.
  Qed.

  (** *** Validity of [syn_arr] *)

  (** [syn_arr] has consistent arrival times: every job it contains at instant [s]
      indeed has arrival time [s]. *)
  Lemma syn_consistent : consistent_arrival_times syn_arr.
  Proof.
    move=> j s; rewrite /arrives_at /syn_arr => /mapP[tsk _ ->].
    by [].
  Qed.

  (** [syn_job _ s] is injective in its task argument (jobs differ by their task
      field). *)
  Lemma syn_job_inj (s : instant) : injective (syn_job^~ s).
  Proof. by move=> t1 t2 [] // ->. Qed.

  (** [syn_arr] is duplicate-free at every instant. *)
  Lemma syn_uniq : arrival_sequence_uniq syn_arr.
  Proof.
    move=> s; rewrite /syn_arr map_inj_uniq; last exact: syn_job_inj.
    exact: filter_uniq.
  Qed.

End Realization.

(** ** Necessity of the demand criterion, without the hypothesis

    [necessity.v], applied to [syn_arr] on Prosa's ideal uniprocessor. *)

From PartitionedEDF.uniprocessor Require Import necessity.
Require Import prosa.analysis.definitions.schedulability.
Require Import prosa.model.processor.ideal.
Require Import prosa.analysis.facts.model.ideal.schedule.

Section UnconditionalNecessity.

  (** Consider a constrained-deadline sporadic task set of concrete tasks. *)
  Variable ts : seq concrete_task.
  Hypothesis H_sporadic : forall tsk, tsk \in ts -> exists p, concrete_task_arrival tsk = Sporadic p.
  Hypothesis H_pos_period : forall tsk, tsk \in ts -> 0 < per tsk.
  Hypothesis H_pos_deadline : forall tsk, tsk \in ts -> 0 < task_deadline tsk.
  Hypothesis H_uniq_ts : uniq ts.

  (** The platform is Prosa's ideal uniprocessor. *)
  #[local] Existing Instance ideal.processor_state.

  (** If the total demand bound function exceeds [t] at some interval length [t],
      then no ideal-uniprocessor schedule of [syn_arr ts] meets all deadlines. *)
  Theorem dbf_overload_infeasible_unconditional :
    forall t : instant,
      t < total_demand_bound_function ts t ->
      ~ exists sched : schedule (ideal.processor_state concrete_job),
          jobs_come_from_arrival_sequence sched (syn_arr ts)
          /\ jobs_must_arrive_to_execute sched
          /\ completed_jobs_dont_execute sched
          /\ all_deadlines_of_arrivals_met (syn_arr ts) sched.
  Proof.
    move=> t LT EX.
    move: EX; apply: (dbf_overload_implies_infeasible
              (PState := ideal.processor_state concrete_job)
              ideal_proc_model_provides_unit_service
              ideal_proc_model_is_a_uniprocessor_model
              (syn_arr ts)
              (syn_consistent (ts := ts))
              (syn_uniq H_uniq_ts)
              ts _ t LT).
    move=> t'.
    by rewrite (syn_realizes_dbf H_sporadic H_pos_period H_pos_deadline H_uniq_ts).
  Qed.

End UnconditionalNecessity.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions syn_realizes_dbf.
Print Assumptions dbf_overload_infeasible_unconditional.
