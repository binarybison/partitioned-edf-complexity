(** * The demand bound function is Prosa's

    [scp_reduction.v] defines its own demand bound function [dbf]. This file
    proves that it equals Prosa's [total_demand_bound_function] on the
    corresponding concrete sporadic tasks.

    Prosa's arrival curve of a [Sporadic p] task is the staircase
    [extrapolated_arrival_curve (inter_arrival_to_prefix p)], which equals
    [⌈Δ/p⌉]. With the identity [⌈(ℓ-d+1)/p⌉ = ⌊(ℓ-d)/p⌋+1] this matches the
    per-task demand [task_dem]. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
Require Import prosa.implementation.definitions.extrapolated_arrival_curve.
Require Import prosa.implementation.definitions.task.
Require Import prosa.analysis.definitions.demand_bound_function.
Require Import prosa.analysis.definitions.request_bound_function.
Require Import prosa.analysis.facts.model.rbf.
From PartitionedEDF.uniprocessor Require Import scp_reduction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set SsrOldRewriteGoalsOrder.

(** The singleton inter-arrival prefix has a unit step at every positive instant. *)
Lemma value_at_inter (p t : nat) :
  value_at (inter_arrival_to_prefix p) t = (0 < t).
Proof.
  rewrite /value_at /step_at /inter_arrival_to_prefix /steps_of /=.
  by case: t => [|t] //=.
Qed.

(** Raw closed form of the concrete arrival curve (all [p]). *)
Lemma extrap_inter_raw (p t : nat) :
  extrapolated_arrival_curve (inter_arrival_to_prefix p) t
  = t %/ p + (0 < t %% p).
Proof.
  rewrite /extrapolated_arrival_curve /horizon_of /inter_arrival_to_prefix /=.
  rewrite !value_at_inter.
  case: p => [|p].
  - by rewrite divn0 modn0 /= muln0.
  - by rewrite muln1.
Qed.

(** Ceiling closed form for [p > 0]: the curve is [⌈t/p⌉]. *)
Lemma extrap_inter_ceil (p t : nat) :
  0 < p ->
  extrapolated_arrival_curve (inter_arrival_to_prefix p) t = (t + p - 1) %/ p.
Proof.
  move=> Hp.
  rewrite extrap_inter_raw.
  have Hd := divn_eq t p.
  have Hr := ltn_pmod t Hp.
  have HdR := divn_eq (t + p - 1) p.
  have HrR := ltn_pmod (t + p - 1) Hp.
  move: Hd Hr HdR HrR.
  set q := t %/ p; set r := t %% p.
  set qR := (t + p - 1) %/ p; set rR := (t + p - 1) %% p.
  move=> Hd Hr HdR HrR.
  case: (boolP (0 < r)) => Hmod.
  - rewrite addn1; nia.
  - rewrite addn0; nia.
Qed.

(** A concrete Prosa Sporadic unit-cost task with deadline [d], period [p]. *)
Definition ctask (id d p : nat) : concrete_task :=
  {| concrete_task_id := id; concrete_task_cost := 1; concrete_task_arrival := Sporadic p;
     concrete_task_deadline := d; concrete_task_priority := 0 |}.

(** The shift identity. *)
Lemma dbf_shift_identity (d p l : nat) :
  0 < p -> 0 < d -> d <= l ->
  (l - (d - 1) + p - 1) %/ p = (l - d) %/ p + 1.
Proof.
  move=> Hp Hd Hdl.
  have -> : l - (d - 1) + p - 1 = (l - d) + p by lia.
  by rewrite divnDr ?dvdnn // divnn Hp.
Qed.

(** Per-task bridge: [scp_reduction]'s [task_dem] equals Prosa's
    [task_demand_bound_function] for a unit-cost Sporadic task. *)
Lemma task_dem_bridge (id d p l : nat) :
  0 < p -> 0 < d ->
  task_dem (1, d, p) l = task_demand_bound_function (ctask id d p) l.
Proof.
  move=> Hp Hd.
  rewrite /task_demand_bound_function scalar_rbf_def /=.
  rewrite /max_arrivals /concrete_max_arrivals_instance /concrete_max_arrivals /=.
  rewrite /get_arrival_curve_prefix /=.
  rewrite extrap_inter_ceil // mul1n.
  rewrite /task_dem /tdl /tper /tcost /=.
  case: (boolP (d <= l)) => Hdl.
  - by rewrite muln1 dbf_shift_identity.
  - move: Hdl; rewrite -ltnNge => Hld.
    have -> : l - (d - 1) + p - 1 = p - 1 by lia.
    by rewrite divn_small //; lia.
Qed.

(** Task sets: [dbf] equals Prosa's [total_demand_bound_function] for any
    index-aligned concrete task set that agrees pointwise (cost 1, same
    deadline and period). *)
Lemma dbf_total_bridge (ts : seq (nat * nat * nat)) (cts : seq concrete_task) (l : nat) :
  size ts = size cts ->
  (forall i, i < size ts ->
     let t := nth (0,0,0) ts i in let c := nth (ctask 0 1 1) cts i in
     0 < t.2 /\ 0 < t.1.2 /\ t.1.1 = 1 /\
     task_deadline c = t.1.2 /\ concrete_task_arrival c = Sporadic t.2 /\ task_cost c = 1) ->
  \sum_(t <- ts) task_dem t l = total_demand_bound_function cts l.
Proof.
  move=> Hsz Hmatch.
  rewrite /total_demand_bound_function.
  rewrite !(big_nth (0,0,0)) !(big_nth (ctask 0 1 1)) /= -Hsz.
  rewrite !big_mkord.
  apply: eq_bigr => i _.
  move: (Hmatch i (ltn_ord i)) => /= [Hp [Hd [Hcost [Hdl [Harr Hccost]]]]].
  move: Hp Hd Hcost Hdl Harr Hccost.
  set t := nth (0,0,0) ts i.
  set c := nth (ctask 0 1 1) cts i.
  case: t => [[tc td] tp] /=.
  move=> Hp Hd Hcost Hdl Harr Hccost; subst tc.
  rewrite (task_dem_bridge (concrete_task_id c) (d := td) (p := tp) l) //.
  rewrite /task_demand_bound_function scalar_rbf_def /=.
  rewrite Hdl Hccost [RHS]mulnC.
  congr (_ * _).
  rewrite /max_arrivals /concrete_max_arrivals_instance /concrete_max_arrivals.
  by rewrite /get_arrival_curve_prefix Harr.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions extrap_inter_ceil.
Print Assumptions task_dem_bridge.
Print Assumptions dbf_total_bridge.
