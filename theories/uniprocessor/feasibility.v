(** * The demand criterion is sufficient: EDF meets every deadline

    Let [ts] be a set of sporadic tasks with positive relative deadlines, and
    [arr_seq] a legal release of [ts]. If

        forall t, total_demand_bound_function ts t <= t,

    then the EDF schedule of [arr_seq] on the ideal uniprocessor meets every
    deadline ([dbf_condition_implies_edf_all_met]). This is the sufficiency half
    of the processor-demand criterion of S. Baruah, A. Mok and L. Rosier,
    "Preemptively scheduling hard-real-time sporadic tasks on one processor",
    RTSS 1990. Prosa v0.7 has a theorem of this kind
    ([results/schedulability/edf/pdc.v]); the proof here is independent of it
    and is about one concrete schedule.

    That schedule is [edf_sched]: Prosa's executable uniprocessor scheduler
    [uni_schedule] with the EDF policy, basic readiness and the
    fully-preemptive job model. Prosa proves it valid and work-conserving.

    The proof is by contraposition. Suppose job [jm] misses its deadline [tm],
    and take the busy-interval prefix of [jm] that ends just after [tm].

    1. [edf_busy_window_runs_only_hep]: every job scheduled in it has a
       deadline no later than that of [jm].
    2. [edf_busy_window_hep_service]: so the window up to [tm], of length [Δ],
       gives exactly [Δ] units of service to such jobs.
    3. [edf_window_workload_gt_service]: these jobs request more than they are
       served, because one of them is still pending at the end.

    Hence a window exists whose demand exceeds its length
    ([edf_missed_job_implies_overload_window]), and by Prosa's bound on the
    demand of a window the demand bound function exceeds that length too.

    The statement has to be about EDF. A valid, work-conserving schedule that
    orders jobs badly can miss a deadline without any overloaded window: release
    J1 (cost 1, deadline 2) and J2 (cost 1, deadline 1) at time 0 and run J1
    first.

    The proof is constructive. *)

From mathcomp Require Import boot order.
Require Import prosa.behavior.all.
Require Import prosa.model.aggregate.workload.
Require Import prosa.model.task.concept.
Require Import prosa.model.task.arrival.curves.
Require Import prosa.analysis.definitions.demand_bound_function.
Require Import prosa.analysis.definitions.schedulability.
Require Import prosa.analysis.facts.behavior.arrivals.
Require Import prosa.analysis.facts.model.dbf.
Require Import prosa.analysis.facts.model.cumulative_cost.
Require Import prosa.model.task.absolute_deadline.
Require Import prosa.implementation.readiness.basic.
Require Import prosa.model.processor.ideal.
Require Import prosa.analysis.facts.model.ideal.schedule.
Require Import prosa.model.schedule.work_conserving.
(* The EDF uniprocessor scheduler, its validity and work conservation. *)
Require Import prosa.model.preemption.fully_preemptive.
Require Import prosa.analysis.facts.preemption.task.preemptive.
Require Import prosa.analysis.facts.readiness.basic.
Require Import prosa.implementation.priority.edf.
Require Import prosa.analysis.facts.priority.edf.
Require Import prosa.implementation.facts.ideal_uni.prio_aware.
(* Busy intervals, priority at preemption points, EDF priority facts, and the
   accounting of service. *)
Require Import prosa.analysis.facts.busy_interval.existence.
Require Import prosa.analysis.facts.busy_interval.hep_at_pt.
Require Import prosa.analysis.facts.model.service_of_jobs.
Require Import prosa.analysis.facts.behavior.completion.
Require Import prosa.analysis.facts.behavior.service.
Require Import prosa.model.schedule.priority_driven.
Require Import prosa.model.priority.classes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set SsrOldRewriteGoalsOrder.

Section EDFSufficiency.

  (** Consider any sporadic task model: tasks with cost, deadline, and an arrival
      curve [max_arrivals]; jobs with task, arrival, cost, and absolute
      deadline. *)
  Context {Task : TaskType}.
  Context `{TaskCost Task}.
  Context `{TD : TaskDeadline Task}.
  Context `{MaxArrivals Task}.
  Context {Job : JobType}.
  Context `{JobTask Job Task}.
  Context `{JobArrival Job}.
  Context `{JobCost Job}.

  (** Absolute deadlines are [job_arrival j + task_deadline (job_task j)], by
      Prosa's [job_deadline_from_task_deadline] instance, which
      [absolute_deadline] brings into scope. *)

  (** Use the basic (Liu & Layland) readiness model: pending jobs are always
      ready. *)
  #[local] Existing Instance basic_ready_instance.

  (** Use the fully-preemptive job model. *)
  #[local] Existing Instance fully_preemptive_job_model.
  #[local] Existing Instance EDF.

  (** Consider a task set [ts] ... *)
  Variable ts : seq Task.

  (** ... and any valid arrival sequence of [ts] that respects the arrival
      curves and has valid job costs. *)
  Variable arr_seq : arrival_sequence Job.
  Hypothesis H_arr_valid : valid_arrival_sequence arr_seq.
  Hypothesis H_jobs_from_ts : all_jobs_from_taskset arr_seq ts.
  Hypothesis H_respects_curve : taskset_respects_max_arrivals arr_seq ts.
  Hypothesis H_valid_costs : arrivals_have_valid_job_costs arr_seq.

  (** Every task has a positive relative deadline. This is necessary: a task with
      relative deadline [0] and cost [1] misses its deadline whenever it
      releases a job, but a window of length [0] contains no arrivals, so no
      window is overloaded. *)
  Hypothesis H_pos_deadline : forall tsk, tsk \in ts -> 0 < task_deadline tsk.

  (** Prosa's demand bound for an explicit window [t1,t2): the demand of jobs with
      deadline ≤ [t2] arriving in [t1,t2) is at most
      [total_demand_bound_function ts (t2 - t1)]. *)
  Lemma window_demand_le_dbf (t1 t2 : instant) :
    workload_of_jobs (fun j => job_deadline j <= t2) (arrivals_between arr_seq t1 t2)
    <= total_demand_bound_function ts (t2 - t1).
  Proof.
    case: (leqP t1 t2) => [LE | LT].
    - (* The scalar WCETs and the arrival curves induce a sound RBF, which is
         what Prosa (>= 0.7) states its demand bound over. *)
      have RBF : taskset_respects_max_request_bound arr_seq ts.
      { apply: taskset_respects_arrival_curve_to_max_rbf H_respects_curve.
        - exact: taskset_trivial_cumulative_cost_valid.
        - exact: taskset_trivial_cumulative_cost_bound_respected. }
      have BND := total_demand_within_le_total_dbf
                    arr_seq H_arr_valid ts RBF H_jobs_from_ts t1 (t2 - t1).
      rewrite /total_demand_within (subnKC LE) in BND.
      exact: BND.
    - (* t2 < t1: the window is empty, so the workload is 0. *)
      rewrite /arrivals_between big_geq; last exact: ltnW.
      by rewrite /workload_of_jobs big_nil.
  Qed.

  (** *** The EDF schedule

      Prosa's ideal-uniprocessor scheduler with the EDF policy, basic readiness
      and the fully-preemptive job model. It is valid and work-conserving for
      every valid arrival sequence. *)
  Let edf_sched : schedule (ideal.processor_state Job) := uni_schedule arr_seq.

  (** Basic readiness is non-clairvoyant. *)
  Local Lemma edf_nonclairvoyant :
    nonclairvoyant_readiness (@basic_ready_instance Job (ideal.processor_state Job) _ _).
  Proof. by apply: basic_readiness_nonclairvoyance; exact: basic_readiness_spec. Qed.

  Lemma edf_sched_valid : valid_schedule_of_arrivals edf_sched arr_seq.
  Proof.
    exact: (uni_schedule_valid arr_seq edf_nonclairvoyant).
  Qed.

  Lemma edf_sched_work_conserving : work_conserving arr_seq edf_sched.
  Proof.
    exact: (uni_schedule_work_conserving arr_seq H_arr_valid edf_nonclairvoyant).
  Qed.

  (** *** Basic facts about [edf_sched]

      Consequences of validity, the processor model, basic readiness and the EDF
      policy, in the form in which Prosa's busy-interval lemmas expect them. *)

  (** [edf_sched] respects the EDF policy at every preemption point. *)
  Lemma edf_sched_respects_policy :
    respects_JLFP_policy arr_seq edf_sched (EDF Job).
  Proof.
    apply: (schedule_respects_policy arr_seq H_arr_valid edf_nonclairvoyant).
    - by move=> t; exact: EDF_is_total.
    - by move=> t; exact: EDF_is_transitive.
  Qed.

  (** Basic readiness is work-bearing. *)
  Lemma edf_sched_work_bearing : work_bearing_readiness basic_ready_instance arr_seq edf_sched.
  Proof.
    apply: basic_readiness_is_work_bearing_readiness.
    - exact: basic_readiness_spec.
    - exact: EDF_is_reflexive.
  Qed.

  (** The ideal-uniprocessor processor model is a unit-service, ideal-progress
      uniprocessor. *)
  Lemma edf_uni : uniprocessor_model (ideal.processor_state Job).
  Proof. exact: ideal_proc_model_is_a_uniprocessor_model. Qed.
  Lemma edf_unit : unit_service_proc_model (ideal.processor_state Job).
  Proof. exact: ideal_proc_model_provides_unit_service. Qed.
  Lemma edf_progress : ideal_progress_proc_model (ideal.processor_state Job).
  Proof. exact: ideal_proc_model_ensures_ideal_progress. Qed.

  (** Components of validity, named for convenience. *)
  Lemma edf_jobs_come_from_arr_seq :
    jobs_come_from_arrival_sequence edf_sched arr_seq.
  Proof. by have [? ?] := edf_sched_valid. Qed.

  Lemma edf_jobs_must_arrive : jobs_must_arrive_to_execute edf_sched.
  Proof.
    by case: edf_sched_valid => _ [].
  Qed.

  Lemma edf_completed_jobs_dont_execute :
    completed_jobs_dont_execute edf_sched.
  Proof.
    by case: edf_sched_valid => _ [].
  Qed.

  (** *** From a deadline miss to an overloaded window *)

  (** Names for the busy-interval notions specialised to [edf_sched]. *)
  Let qt (j : Job) (t : instant) := quiet_time arr_seq edf_sched j t.

  (** *** Step 1: within an EDF busy window only jobs with deadline ≤ [job_deadline j] run

      If [[t1, t2)] is a busy-interval prefix of a positive-cost job [j], then
      every job scheduled at any instant of [[t1, t2)] has higher-or-equal
      priority than [j], i.e., under EDF, a deadline [≤ job_deadline j]. This is
      Prosa's lemma about preemption points; here every instant is one. *)
  Lemma edf_busy_window_runs_only_hep
        (j : Job) (t1 t2 t : instant) (js : Job) :
    arrives_in arr_seq j ->
    job_cost_positive j ->
    busy_interval_prefix arr_seq edf_sched j t1 t2 ->
    t1 <= t < t2 ->
    scheduled_at edf_sched js t ->
    hep_job js j.
  Proof.
    move=> ARRj POSj PREFIX RANGE SCHED.
    apply: (@scheduled_at_preemption_time_implies_higher_or_equal_priority
              _ _ _ arr_seq H_arr_valid _ edf_uni edf_sched edf_sched_valid
              (EDF Job) EDF_is_transitive _ _ edf_sched_work_bearing
              edf_sched_respects_policy
              j ARRj POSj t1 t2 PREFIX t RANGE _ js SCHED).
    (* Under the fully-preemptive job model every instant is a preemption time:
       both branches of [preemption_time] are [true] since [job_preemptable] is
       constantly [true]. *)
    rewrite /preemption_time.
    by case: (scheduled_job_at arr_seq edf_sched t).
  Qed.

  (** *** Step 2: the EDF busy window gives exactly [Δ] units of service to such jobs

      With [t1] quiet, no quiet time in [(t1, t1+Δ]], and a busy-interval prefix
      of [j] containing the window, the cumulative service over [[t1, t1+Δ)] to
      jobs of priority [≥ j] that arrived in [[t1, t1+Δ)] equals [Δ]: the
      processor is never idle, only higher-or-equal-priority jobs run, and those
      released before [t1] get no service. *)
  Lemma edf_busy_window_hep_service
        (j : Job) (t1 : instant) (t2 : instant) (Δ : duration) :
    arrives_in arr_seq j ->
    job_cost_positive j ->
    busy_interval_prefix arr_seq edf_sched j t1 t2 ->
    qt j t1 ->
    (forall t, t1 < t <= t1 + Δ -> ~ qt j t) ->
    t1 + Δ <= t2 ->
    service_of_higher_or_equal_priority_jobs
      edf_sched (arrivals_between arr_seq t1 (t1 + Δ)) j t1 (t1 + Δ) = Δ.
  Proof.
    move=> ARRj POSj PREFIX QT NQT WIN.
    (* Step 1: lift the service of HEP jobs released in [t1, t1+Δ) to those
       released in [0, t1+Δ) — released-before-t1 HEP jobs get no service. *)
    rewrite (hep_jobs_receive_no_service_before_quiet_time
               arr_seq H_arr_valid edf_sched edf_completed_jobs_dont_execute
               j t1 QT Δ).
    (* Step 2: that HEP service equals total service minus non-HEP service. *)
    rewrite /service_of_higher_or_equal_priority_jobs.
    rewrite (service_of_jobs_negate_pred edf_sched).
    (* The non-HEP service in the window is 0: every scheduled job is HEP. *)
    have NHEP0 :
      service_of_jobs edf_sched (fun jo => ~~ hep_job jo j)
        (arrivals_between arr_seq 0 (t1 + Δ)) t1 (t1 + Δ) = 0.
    { rewrite service_of_jobs_sum_over_time_interval.
      rewrite big1_seq // => t /andP [_]; rewrite mem_index_iota => /andP [GE LT].
      apply: service_of_jobs_nsched_or_unsat => jo _.
      apply/negP => /andP [NHEP SCHED].
      have : hep_job jo j.
      { apply: (edf_busy_window_runs_only_hep ARRj POSj PREFIX _ SCHED).
        apply/andP; split => //.
        exact: leq_trans LT WIN. }
      by rewrite (negbTE NHEP). }
    rewrite NHEP0 subn0.
    (* Step 3: total service in the busy window equals Δ. *)
    exact: (no_idle_time_within_non_quiet_time_interval
              arr_seq H_arr_valid edf_sched edf_jobs_come_from_arr_seq
              edf_jobs_must_arrive edf_sched_work_bearing j
              edf_sched_work_conserving
              t1 Δ NQT edf_uni (unit_service_model_implies_unit_service_schedule edf_sched edf_unit)
              edf_progress).
  Qed.

  (** *** Step 3: a non-quiet window requests more such work than it serves

      If [t1] is quiet and no instant of [(t1, t1+Δ]] is quiet, then strictly
      more higher-or-equal-priority work (w.r.t. [j]) is released in
      [[t1, t1+Δ)] than is served there. The witness is a job [j0] that arrived
      in the window and is not complete at its end: its cost exceeds its
      service, and no other job is served more than its cost. *)
  Lemma edf_window_workload_gt_service
        (j : Job) (t1 : instant) (Δ : duration) :
    0 < Δ ->
    qt j t1 ->
    (forall t, t1 < t <= t1 + Δ -> ~ qt j t) ->
    service_of_higher_or_equal_priority_jobs
      edf_sched (arrivals_between arr_seq t1 (t1 + Δ)) j t1 (t1 + Δ)
    < workload_of_hep_jobs arr_seq j t1 (t1 + Δ).
  Proof.
    move=> POS QT NQT.
    have LE : t1 <= t1 + Δ by rewrite leq_addr.
    (* A pending, not-yet-complete HEP job [j0] released in the window. *)
    have NQTend : ~ qt j (t1 + Δ).
    { apply: NQT; apply/andP; split; last by rewrite leqnn.
      by rewrite -{1}[t1]addn0 ltn_add2l. }
    have [j0 [ARR0 [/andP [GE0 LT0] [HP0 NCOMP0]]]] :=
      not_quiet_implies_exists_pending_job
        arr_seq H_arr_valid edf_sched j t1 (t1 + Δ) LE QT NQTend.
    have IN0 : j0 \in arrivals_between arr_seq t1 (t1 + Δ).
    { apply: (arrived_between_implies_in_arrivals
                arr_seq (proj1 H_arr_valid)) => //.
      by apply/andP; split. }
    have UNIQ : uniq (arrivals_between arr_seq t1 (t1 + Δ)).
    { exact: (arrivals_uniq arr_seq (proj1 H_arr_valid) (proj2 H_arr_valid)). }
    rewrite /service_of_higher_or_equal_priority_jobs /service_of_jobs
            /workload_of_hep_jobs /workload_of_jobs.
    rewrite [in X in _ < X]big_mkcond [in X in X < _]big_mkcond //=.
    move: HP0 => /= HP0.
    rewrite (bigD1_seq j0) //= (bigD1_seq j0) //= HP0.
    rewrite -add1n addnA [1 + _]addnC addn1.
    apply: leq_add; last first.
    { apply: leq_sum => j1 _.
      case: ifP => // _.
      apply: (cumulative_service_le_job_cost edf_sched
                edf_completed_jobs_dont_execute j1
                (unit_service_model_implies_unit_service_schedule edf_sched edf_unit)). }
    rewrite (ignore_service_before_arrival edf_sched j0 edf_jobs_must_arrive
               t1 (t1 + Δ) GE0 (ltnW LT0)).
    rewrite -(ignore_service_before_arrival edf_sched j0 edf_jobs_must_arrive
               0 (t1 + Δ) (leq0n _) (ltnW LT0)).
    rewrite ltnNge; apply/negP => COMP.
    by move: NCOMP0; rewrite /completed_by COMP.
  Qed.

  (** *** A missed deadline implies an overloaded window

      If job [jm] misses its deadline in [edf_sched], then there is a window
      [[t1, t2)] over which the demand of jobs with deadline [≤ t2] arriving in
      [[t1, t2)] strictly exceeds the window length [t2 - t1]. *)
  Lemma edf_missed_job_implies_overload_window (jm : Job) :
    arrives_in arr_seq jm ->
    ~ completed_by edf_sched jm (job_deadline jm) ->
    exists t1 t2 : instant,
      t2 - t1
        < workload_of_jobs (fun j => job_deadline j <= t2)
                           (arrivals_between arr_seq t1 t2).
  Proof.
    move=> ARRm NMET.
    set tm := job_deadline jm.
    (* The missed job has positive cost (else it is trivially complete). *)
    have POSm : job_cost_positive jm.
    { rewrite /job_cost_positive lt0n; apply/eqP => Z.
      by apply: NMET; rewrite /completed_by Z. }
    (* It is pending at its (unmet) deadline [tm]. *)
    have PENDm : pending edf_sched jm tm.
    { apply/andP; split.
      - (* arrived: [job_arrival jm <= job_deadline jm] *)
        rewrite /has_arrived /tm /job_deadline /job_deadline_from_task_deadline.
        exact: leq_addr.
      - by apply/negP. }
    (* A busy-interval prefix [[t1, tm.+1)] of [jm] starting at the latest quiet
       time, with [jm] released within it. *)
    have [t1 [PREFIX /andP [GEt1 LEt1]]] :=
      exists_busy_interval_prefix arr_seq H_arr_valid edf_sched jm ARRm
        EDF_is_reflexive tm PENDm.
    (* Window length: from [t1] to [tm]. *)
    set Δ := tm - t1.
    have T1LE : t1 <= tm by exact: (leq_trans GEt1 LEt1).
    have SUM : t1 + Δ = tm by rewrite /Δ subnKC.
    (* The prefix is quiet at [t1] and non-quiet throughout [(t1, tm]]. *)
    move: (PREFIX) => [_ [QT1 [NQTmid _]]].
    have NQT : forall t, t1 < t <= t1 + Δ -> ~ qt jm t.
    { move=> t /andP [G L]; rewrite SUM in L; apply: NQTmid.
      by apply/andP; split; last by rewrite ltnS. }
    (* Strictness needs a non-empty window: [Δ > 0], i.e. [t1 < tm].  This holds
       because [tm] is non-quiet (a non-complete HEP job is pending there) while
       [t1] is quiet, so [t1 <> tm]. *)
    (* [jm]'s absolute deadline exceeds its arrival, since its relative deadline
       is positive. *)
    have INts : job_task jm \in ts by apply: H_jobs_from_ts.
    have POSd : 0 < task_deadline (job_task jm) by apply: H_pos_deadline INts.
    have ARRLTtm : job_arrival jm < tm.
    { rewrite /tm /job_deadline /job_deadline_from_task_deadline.
      rewrite -{1}[job_arrival jm]addn0 ltn_add2l.
      exact: POSd. }
    have NQTm : ~ qt jm tm.
    { move=> QTm; apply: NMET.
      (* [jm] arrived strictly before [tm] and is HEP to itself, so quietness at
         [tm] forces its completion by [tm]. *)
      exact: (QTm jm ARRm (EDF_is_reflexive jm) ARRLTtm). }
    have POSΔ : 0 < Δ.
    { rewrite /Δ subn_gt0 ltnNge; apply/negP => LEtm.
      have : t1 = tm by apply/eqP; rewrite eqn_leq T1LE LEtm.
      by move=> E; apply: NQTm; rewrite -E. }
    (* Assemble: service = Δ (step 2) and workload > service (step 3). *)
    have SERV := edf_busy_window_hep_service (j := jm) (t1 := t1) (t2 := tm.+1)
                   (Δ := Δ) ARRm POSm PREFIX QT1 NQT.
    feed SERV; first by rewrite SUM.
    have WL := edf_window_workload_gt_service (j := jm) (t1 := t1) (Δ := Δ)
                 POSΔ QT1 NQT.
    exists t1, tm.
    rewrite -SUM in WL SERV |- *.
    rewrite SERV in WL.
    (* Rewrite [workload_of_hep_jobs] into the deadline predicate via EDF. *)
    rewrite -/Δ.
    move: WL; rewrite /workload_of_hep_jobs /workload_of_jobs.
    rewrite (eq_bigl (fun jo => job_deadline jo <= t1 + Δ)); last first.
    { move=> jo; rewrite EDF_hep_job /tm SUM. exact: erefl. }
    by rewrite SUM.
  Qed.

  (** *** If no window is overloaded, every deadline is met *)
  Lemma edf_no_overload_implies_all_met :
    (forall t1 t2 : instant,
        workload_of_jobs (fun j => job_deadline j <= t2)
                         (arrivals_between arr_seq t1 t2) <= t2 - t1) ->
    all_deadlines_of_arrivals_met arr_seq edf_sched.
  Proof.
    move=> NOOVER j ARRj; rewrite /job_meets_deadline.
    apply/negPn/negP => /negP NMET.
    have [t1 [t2 OVER]] := edf_missed_job_implies_overload_window (jm := j) ARRj NMET.
    by move: (NOOVER t1 t2); rewrite leqNgt OVER.
  Qed.

  (** If [dbf t <= t] for every [t], no window is overloaded, so [edf_sched] meets
      every deadline. *)
  Lemma dbf_condition_implies_edf_all_met :
    (forall t : duration, total_demand_bound_function ts t <= t) ->
    all_deadlines_of_arrivals_met arr_seq edf_sched.
  Proof.
    move=> DBF; apply: edf_no_overload_implies_all_met => t1 t2.
    apply: leq_trans (window_demand_le_dbf t1 t2) _.
    exact: DBF.
  Qed.

  (** *** Feasibility

      If [dbf t <= t] for every [t], a valid schedule that meets every deadline
      exists, namely [edf_sched]. *)
  Theorem dbf_condition_implies_feasible_edf :
    (forall t : duration, total_demand_bound_function ts t <= t) ->
    exists sched : schedule (ideal.processor_state Job),
      valid_schedule_of_arrivals sched arr_seq
      /\ all_deadlines_of_arrivals_met arr_seq sched.
  Proof.
    move=> DBF; exists edf_sched; split.
    - exact: edf_sched_valid.
    - exact: dbf_condition_implies_edf_all_met.
  Qed.

End EDFSufficiency.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions window_demand_le_dbf.
Print Assumptions edf_sched_valid.
Print Assumptions edf_sched_work_conserving.
Print Assumptions edf_missed_job_implies_overload_window.
Print Assumptions edf_no_overload_implies_all_met.
Print Assumptions dbf_condition_implies_edf_all_met.
Print Assumptions dbf_condition_implies_feasible_edf.
