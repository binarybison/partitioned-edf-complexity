(** * The demand criterion is necessary

    If the total demand bound function exceeds the interval length at some [t],
    then no valid schedule meets all deadlines. The statement is about a given
    arrival sequence that realizes the demand bound function at every [t]
    ([H_realizes_dbf]). [realization.v] constructs such a sequence, the
    synchronous periodic release, and removes the hypothesis. *)

From mathcomp Require Import boot order.
Require Import prosa.behavior.all.
Require Import prosa.model.aggregate.workload.
Require Import prosa.analysis.definitions.demand_bound_function.
Require Import prosa.analysis.definitions.schedulability.
Require Import prosa.analysis.facts.behavior.arrivals.
From PartitionedEDF.uniprocessor Require Import demand_supply.

Section EDFNecessity.

  Context {Task : TaskType}.
  Context {Job : JobType}.
  Context `{JobTask Job Task}.
  Context `{JobArrival Job}.
  Context `{JobCost Job}.
  Context `{JobDeadline Job}.
  Context `{TaskCost Task}.
  Context `{TaskDeadline Task}.
  Context `{MaxArrivals Task}.

  (** Any unit-service uniprocessor. *)
  Context {PState : ProcessorState Job}.
  Hypothesis H_unit_service : unit_service_proc_model PState.
  Hypothesis H_uniprocessor : uniprocessor_model PState.

  (** Any consistent, duplicate-free arrival sequence ... *)
  Variable arr_seq : arrival_sequence Job.
  Hypothesis H_arr_consistent : consistent_arrival_times arr_seq.
  Hypothesis H_arr_uniq : arrival_sequence_uniq arr_seq.

  (** ... of a task set [ts]. *)
  Variable ts : seq Task.

  (** [arr_seq] realizes the demand bound function: its demand of jobs with
      deadline ≤ [t] over [0, t) is at least the task set's dbf at [t]. *)
  Hypothesis H_realizes_dbf :
    forall t : instant,
      total_demand_bound_function ts t
      <= workload_of_jobs (fun j => job_deadline j <= t) (arrivals_between arr_seq 0 t).

  (** An overloaded demand bound function implies infeasibility. *)
  Theorem dbf_overload_implies_infeasible :
    forall t : instant,
      t < total_demand_bound_function ts t ->
      ~ exists sched : schedule PState,
          jobs_come_from_arrival_sequence sched arr_seq
          /\ jobs_must_arrive_to_execute sched
          /\ completed_jobs_dont_execute sched
          /\ all_deadlines_of_arrivals_met arr_seq sched.
  Proof.
    move=> t LT.
    apply: overdemand_implies_infeasible => //.
    exact: leq_trans LT (H_realizes_dbf t).
  Qed.

End EDFNecessity.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions dbf_overload_implies_infeasible.
