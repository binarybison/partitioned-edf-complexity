(** * Both answers occur on formulas with an existential variable

    PAPER: the second pair of witnesses of Section B.7.2.

    The formulas [phi0] and [phi1] used in [supply.v] have no existential variable,
    so their graphs have no variable anchors, pair-splitting gadgets or helpers.
    This file uses two formulas with one existential variable [x] and one universal
    variable [y]:

      - [phiA = (x ∧ y) ∨ (x ∧ ¬y)], for which [∃x ∀y] is true, with [x] true;
      - [phiB = x ∧ y], for which it is false.

    Their graphs have 26 and 24 vertices, with [k = 4] in both cases. *)

From HB Require Import structures.
From mathcomp Require Import boot order.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import partitioned_scp pscp_crt
  pscp_link pedf_rider_reduction pedf_sigma2_capstone.
From PartitionedEDF.strong_pscp Require Import source graph pool hardness
  supply.
From PartitionedEDF.strong_pscp Require schedulability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 The instances *)

(** ∃x ∀y ((x ∧ y) ∨ (x ∧ ¬y)), which is true. *)
Definition phiA : dnf := [:: [:: (0, true); (1, true)]; [:: (0, true); (1, false)]].

(** ∃x ∀y (x ∧ y), which is false. *)
Definition phiB : dnf := [:: [:: (0, true); (1, true)]].

Lemma dnf_wf_phiA : dnf_wf 1 1 phiA.
Proof. by vm_compute. Qed.

Lemma dnf_wf_phiB : dnf_wf 1 1 phiB.
Proof. by vm_compute. Qed.

Lemma sigma2_yes_phiA : sigma2_yes 1 1 phiA.
Proof.
exists (fun _ => true) => ay.
by rewrite /dnf_eval /sat_term /sat_lit /split_asg /=; case: (ay 1).
Qed.

(** With [x] false, [phiA] is false for every [y]. *)
Lemma phiA_needs_x : forall ay, ~~ dnf_eval phiA (split_asg 1 (fun _ => false) ay).
Proof. by move=> ay; rewrite /dnf_eval /sat_term /sat_lit /split_asg /= ?andbF. Qed.

Lemma sigma2_no_phiB : ~ sigma2_yes 1 1 phiB.
Proof.
by case=> ax /(_ (fun _ => false)); rewrite /dnf_eval /sat_term /sat_lit /split_asg /= ?andbF.
Qed.

(** ** §2 PARTITIONED-SCP *)

Corollary strong_pscp_hard_nonvacuous_nx1 :
  exists pr, prime_supply_core 1 1 phiA pr
    /\ (partitioned_scp_yes (encodeA 1 1 phiA pr) (kk 1 1 phiA) 2
        <-> sigma2_yes 1 1 phiA)
    /\ partitioned_scp_yes (encodeA 1 1 phiA pr) (kk 1 1 phiA) 2.
Proof.
have [pr ps] := prime_supply_core_exists 1 1 phiA.
have H := strong_pscp_hard ps dnf_wf_phiA.
by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_phiA.
Qed.

Corollary strong_pscp_hard_nonvacuous_nx1_no :
  exists pr, prime_supply_core 1 1 phiB pr
    /\ (partitioned_scp_yes (encodeA 1 1 phiB pr) (kk 1 1 phiB) 2
        <-> sigma2_yes 1 1 phiB)
    /\ ~ partitioned_scp_yes (encodeA 1 1 phiB pr) (kk 1 1 phiB) 2.
Proof.
have [pr ps] := prime_supply_core_exists 1 1 phiB.
have H := strong_pscp_hard ps dnf_wf_phiB.
by exists pr; split=> //; split=> // hy; apply: sigma2_no_phiB; apply/H.
Qed.

(** ** §3 Partitioned EDF, with the demand criterion *)

Corollary pedf_sigma2_hard_nonvacuous_nx1 :
  exists pr, prime_supply_core 1 1 phiA pr
    /\ (pedf_feasible (rider_encode (encodeA 1 1 phiA pr) (kk 1 1 phiA) 2) 2
        <-> sigma2_yes 1 1 phiA)
    /\ pedf_feasible (rider_encode (encodeA 1 1 phiA pr) (kk 1 1 phiA) 2) 2.
Proof.
have [pr ps] := prime_supply_core_exists 1 1 phiA.
have H := pedf_sigma2_hard ps dnf_wf_phiA.
by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_phiA.
Qed.

Corollary pedf_sigma2_hard_nonvacuous_nx1_no :
  exists pr, prime_supply_core 1 1 phiB pr
    /\ (pedf_feasible (rider_encode (encodeA 1 1 phiB pr) (kk 1 1 phiB) 2) 2
        <-> sigma2_yes 1 1 phiB)
    /\ ~ pedf_feasible (rider_encode (encodeA 1 1 phiB pr) (kk 1 1 phiB) 2) 2.
Proof.
have [pr ps] := prime_supply_core_exists 1 1 phiB.
have H := pedf_sigma2_hard ps dnf_wf_phiB.
by exists pr; split=> //; split=> // hy; apply: sigma2_no_phiB; apply/H.
Qed.

(** ** §4 Partitioned EDF, over Prosa schedules *)

Corollary pedf_sigma2_hard_sched_nonvacuous_nx1 :
  exists pr, prime_supply_core 1 1 phiA pr
    /\ (schedulability.pedf_edf_schedulable
          (rider_encode (encodeA 1 1 phiA pr) (kk 1 1 phiA) 2) 2
        <-> sigma2_yes 1 1 phiA)
    /\ schedulability.pedf_edf_schedulable
         (rider_encode (encodeA 1 1 phiA pr) (kk 1 1 phiA) 2) 2.
Proof.
have [pr ps] := prime_supply_core_exists 1 1 phiA.
have H := schedulability.pedf_sigma2_hard_sched ps dnf_wf_phiA.
by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_phiA.
Qed.

Corollary pedf_sigma2_hard_sched_nonvacuous_nx1_no :
  exists pr, prime_supply_core 1 1 phiB pr
    /\ (schedulability.pedf_edf_schedulable
          (rider_encode (encodeA 1 1 phiB pr) (kk 1 1 phiB) 2) 2
        <-> sigma2_yes 1 1 phiB)
    /\ ~ schedulability.pedf_edf_schedulable
           (rider_encode (encodeA 1 1 phiB pr) (kk 1 1 phiB) 2) 2.
Proof.
have [pr ps] := prime_supply_core_exists 1 1 phiB.
have H := schedulability.pedf_sigma2_hard_sched ps dnf_wf_phiB.
by exists pr; split=> //; split=> // hy; apply: sigma2_no_phiB; apply/H.
Qed.

(** ** §5 The full prime supply *)

Example supply_ok_phiA : supply_ok 1 1 phiA.
Proof. by vm_compute. Qed.

Example supply_ok_phiB : supply_ok 1 1 phiB.
Proof. by vm_compute. Qed.

Corollary strong_pscp_hard_poly_nonvacuous_nx1 :
  exists pr, prime_supply_spec 1 1 phiA pr
    /\ partitioned_scp_yes (encodeA 1 1 phiA pr) (kk 1 1 phiA) 2
    /\ (forall i, bv 1 1 phiA pr i
                  <= (pool_size 1 1 phiA * (pool_size 1 1 phiA).*2) ^ 7).
Proof.
have [pr ps] := prime_supply_spec_exists supply_ok_phiA.
have [H Hb] := strong_pscp_hard_poly ps dnf_wf_phiA.
by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_phiA.
Qed.

Corollary strong_pscp_hard_poly_nonvacuous_nx1_no :
  exists pr, prime_supply_spec 1 1 phiB pr
    /\ ~ partitioned_scp_yes (encodeA 1 1 phiB pr) (kk 1 1 phiB) 2
    /\ (forall i, bv 1 1 phiB pr i
                  <= (pool_size 1 1 phiB * (pool_size 1 1 phiB).*2) ^ 7).
Proof.
have [pr ps] := prime_supply_spec_exists supply_ok_phiB.
have [H Hb] := strong_pscp_hard_poly ps dnf_wf_phiB.
by exists pr; split=> //; split=> // hy; apply: sigma2_no_phiB; apply/H.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check sigma2_yes_phiA.
Print Assumptions sigma2_yes_phiA.
Check phiA_needs_x.
Print Assumptions phiA_needs_x.
Check sigma2_no_phiB.
Print Assumptions sigma2_no_phiB.

Check strong_pscp_hard_nonvacuous_nx1.
Print Assumptions strong_pscp_hard_nonvacuous_nx1.
Check strong_pscp_hard_nonvacuous_nx1_no.
Print Assumptions strong_pscp_hard_nonvacuous_nx1_no.

Check pedf_sigma2_hard_nonvacuous_nx1.
Print Assumptions pedf_sigma2_hard_nonvacuous_nx1.
Check pedf_sigma2_hard_nonvacuous_nx1_no.
Print Assumptions pedf_sigma2_hard_nonvacuous_nx1_no.

Check pedf_sigma2_hard_sched_nonvacuous_nx1.
Print Assumptions pedf_sigma2_hard_sched_nonvacuous_nx1.
Check pedf_sigma2_hard_sched_nonvacuous_nx1_no.
Print Assumptions pedf_sigma2_hard_sched_nonvacuous_nx1_no.

Check strong_pscp_hard_poly_nonvacuous_nx1.
Print Assumptions strong_pscp_hard_poly_nonvacuous_nx1.
Check strong_pscp_hard_poly_nonvacuous_nx1_no.
Print Assumptions strong_pscp_hard_poly_nonvacuous_nx1_no.
