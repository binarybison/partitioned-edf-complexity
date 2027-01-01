(** * Demand, supply, and infeasibility from excess demand

    On a uniprocessor that serves one unit per instant, the jobs that arrive in
    [0, t) and have deadlines at or before [t] need their whole workload served
    within [0, t), which holds at most [t] units.

    - [demand_le_supply]: if every arriving job meets its deadline, that
      workload is at most [t].
    - [overdemand_implies_infeasible]: if that workload exceeds [t] for some
      [t], no valid schedule meets all deadlines.

    Both are assembled from Prosa's service and workload facts. *)

From mathcomp Require Import boot order.
Require Import prosa.behavior.all.
Require Import prosa.model.aggregate.workload.
Require Import prosa.model.aggregate.service_of_jobs.
Require Import prosa.analysis.definitions.schedulability.
Require Import prosa.analysis.facts.behavior.completion.
Require Import prosa.analysis.facts.behavior.arrivals.
Require Import prosa.analysis.facts.model.service_of_jobs.

Section DemandSupplyPigeonhole.

  (** Consider any tasks and jobs (with arrival, cost, and deadline). *)
  Context {Task : TaskType}.
  Context {Job : JobType}.
  Context `{JobTask Job Task}.
  Context `{JobArrival Job}.
  Context `{JobCost Job}.
  Context `{JobDeadline Job}.

  (** Consider any unit-service uniprocessor model. *)
  Context {PState : ProcessorState Job}.
  Hypothesis H_unit_service : unit_service_proc_model PState.
  Hypothesis H_uniprocessor : uniprocessor_model PState.

  (** Consider any arrival sequence with consistent, duplicate-free arrivals. *)
  Variable arr_seq : arrival_sequence Job.
  Hypothesis H_arr_consistent : consistent_arrival_times arr_seq.
  Hypothesis H_arr_uniq : arrival_sequence_uniq arr_seq.

  (** The hypotheses on the schedule are quantified inside each statement, not
      fixed as section variables, so that [overdemand_implies_infeasible] can
      speak about all schedules. *)

  (** In any valid schedule in which every arriving job meets its deadline, the
      demand of all jobs with deadline ≤ [t] arriving in [0, t) is at most [t]. *)
  Theorem demand_le_supply :
    forall (sched : schedule PState),
      jobs_come_from_arrival_sequence sched arr_seq ->
      jobs_must_arrive_to_execute sched ->
      completed_jobs_dont_execute sched ->
      all_deadlines_of_arrivals_met arr_seq sched ->
      forall t : instant,
        workload_of_jobs (fun j => job_deadline j <= t) (arrivals_between arr_seq 0 t) <= t.
  Proof.
    move=> sched H_jobs_from_arr H_must_arrive H_completed_dont_execute H_deadlines_met t.
    set P : pred Job := fun j => job_deadline j <= t.
    (* Arrivals in a prefix are duplicate-free. *)
    have UNIQ : uniq (arrivals_between arr_seq 0 t) by apply: arrivals_uniq.
    (* Every such job (deadline ≤ t) is completed by t. *)
    have COMPL : forall j,
        j \in arrivals_between arr_seq 0 t -> P j -> completed_by sched j t.
    { move=> j IN Pj.
      have ARR : arrives_in arr_seq j by apply: in_arrivals_implies_arrived; exact: IN.
      have MEET : completed_by sched j (job_deadline j) by exact: (H_deadlines_met j ARR).
      apply: completion_monotonic; last exact: MEET.
      exact: Pj. }
    (* Demand = service of these jobs over [0, t). *)
    have EQ : workload_of_jobs P (arrivals_between arr_seq 0 t)
              = service_of_jobs sched P (arrivals_between arr_seq 0 t) 0 t
      by apply: all_jobs_have_completed_impl_workload_eq_service.
    (* Service over [0, t) is ≤ t (supply bound). *)
    have LE : service_of_jobs sched P (arrivals_between arr_seq 0 t) 0 t <= t - 0
      by apply: service_of_jobs_le_length_of_interval'.
    by rewrite EQ; move: LE; rewrite subn0.
  Qed.

  (** Contrapositive. If at some [t] the demand of the jobs with deadline ≤ [t]
      arriving in [0, t) exceeds [t], then no valid schedule of [arr_seq] meets
      all deadlines. *)
  Corollary overdemand_implies_infeasible :
    forall t : instant,
      t < workload_of_jobs (fun j => job_deadline j <= t) (arrivals_between arr_seq 0 t) ->
      ~ exists sched : schedule PState,
          jobs_come_from_arrival_sequence sched arr_seq
          /\ jobs_must_arrive_to_execute sched
          /\ completed_jobs_dont_execute sched
          /\ all_deadlines_of_arrivals_met arr_seq sched.
  Proof.
    move=> t LT [sched [Hcome [Harr [Hcomp Hmet]]]].
    have LE := demand_le_supply sched Hcome Harr Hcomp Hmet t.
    by move: LT; rewrite ltnNge LE.
  Qed.

End DemandSupplyPigeonhole.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions demand_le_supply.
Print Assumptions overdemand_implies_infeasible.
