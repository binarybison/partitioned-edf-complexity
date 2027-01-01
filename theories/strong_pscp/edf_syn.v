(** * Synchronous periodic tasks, and EDF on every fixed number of processors

    PAPER: the hardness half of Theorem 12 for synchronous periodic tasks, and for
    sporadic tasks at every fixed [m >= 2].

    A synchronous periodic task system has one release: every task releases a job
    at [0, T, 2T, ...] with cost equal to its WCET. This is
    [realization.syn_arr].

    - [uni_edf_syn cb] (§1): Prosa's EDF schedule of [syn_arr cb] meets every
      absolute deadline.
    - [uni_edf_syn_iff_dbf], [uni_edf_syn_iff_strict] (§2): on one processor this
      is equivalent to the demand criterion and to [uni_edf_strict].
    - [pedf_edf_syn] (§3): partitions with every bin [uni_edf_syn].
    - [pedf_sigma2_hard_sched_edf_syn],
      [pedf_sigma2_hard_sched_edf_syn_fixed_m] (§4): the theorems for synchronous
      periodic tasks.
    - [pedf_sigma2_hard_sched_strict_fixed_m] (§4): the theorem for sporadic tasks
      and Prosa's EDF schedule, for every fixed [m >= 2]. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
Require Import prosa.behavior.all.
Require Import prosa.model.aggregate.workload.
Require Import prosa.model.task.concept.
Require Import prosa.model.task.arrival.curves.
Require Import prosa.model.task.arrivals.
Require Import prosa.analysis.definitions.demand_bound_function.
Require Import prosa.analysis.definitions.schedulability.
Require Import prosa.implementation.definitions.task.
Require Import prosa.model.processor.ideal.
Require Import prosa.model.task.absolute_deadline.
Require Import prosa.implementation.readiness.basic.
Require Import prosa.model.preemption.fully_preemptive.
Require Import prosa.implementation.priority.edf.
Require Import prosa.model.schedule.work_conserving.
Require Import prosa.model.schedule.priority_driven.
Require Import prosa.implementation.definitions.ideal_uni_scheduler.
From PartitionedEDF.uniprocessor Require Import scp_reduction prosa_bridge
  realization feasibility hardness_end_to_end.
From PartitionedEDF.transformation Require Import pedf_rider_reduction.
From PartitionedEDF.strong_pscp Require Import source pool forced colouring
  hardness supply schedulability edf_strict fixed_m.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 One processor *)

Section SynPred.

  #[local] Existing Instance basic_ready_instance.
  #[local] Existing Instance fully_preemptive_job_model.

  (** Prosa's EDF schedule of the synchronous periodic release of [cb] meets every
      arriving job's absolute deadline. *)
  Definition uni_edf_syn (cb : seq concrete_task) : Prop :=
    schedulability.all_deadlines_of_arrivals_met
      (H0 := job_deadline_from_task_deadline _ _) (syn_arr cb)
      (edf_uni_schedule (syn_arr cb)).

End SynPred.

(** ** §2 Equivalence with the demand criterion *)

Section UniBinSyn.

  Variable cb : seq concrete_task.
  Hypothesis H_sporadic : forall c, c \in cb -> exists p, concrete_task_arrival c = Sporadic p.
  Hypothesis H_pos_period : forall c, c \in cb -> 0 < realization.per c.
  Hypothesis H_pos_deadline : forall c, c \in cb -> 0 < task_deadline c.
  Hypothesis H_uniq : uniq cb.

  #[local] Existing Instance basic_ready_instance.
  #[local] Existing Instance fully_preemptive_job_model.

  (** Schedulability for every legal release implies it for the synchronous one. *)
  Lemma uni_edf_strict_syn : uni_edf_strict cb -> uni_edf_syn cb.
  Proof.
    move=> STRICT.
    exact: (STRICT (syn_arr cb) (syn_arr_valid_gen H_uniq) (@syn_jobs_from_ts_gen cb)
              (syn_respects_curve_gen H_sporadic H_pos_period H_uniq)
              (@syn_valid_costs_gen cb)).
  Qed.

  (** The EDF schedule of the synchronous release is a schedule that meets all
      deadlines. *)
  Lemma uni_edf_syn_sched_syn : uni_edf_syn cb -> uni_sched_syn cb.
  Proof.
    move=> MET.
    have [VALID _ _] := edf_uni_schedule_is_edf (syn_arr_valid_gen H_uniq).
    exists (edf_uni_schedule (syn_arr cb)); split; [| split; [| split]].
    - by have [HC _] := VALID.
    - by case: VALID => _ [].
    - by case: VALID => _ [].
    - move=> j ARRj.
      have AGREE := syn_job_deadline_agree_gen (cts := cb) (j := j) ARRj.
      have := MET j ARRj.
      by rewrite /job_meets_deadline /completed_by
                 /job_deadline /job_deadline_from_task_deadline AGREE.
  Qed.

  Theorem uni_edf_syn_iff_dbf :
    uni_edf_syn cb <-> (forall t : nat, total_demand_bound_function cb t <= t).
  Proof.
    split=> [MET | DBF].
    - exact: (uni_sched_syn_dbf H_sporadic H_pos_period H_pos_deadline H_uniq
                                (uni_edf_syn_sched_syn MET)).
    - exact/uni_edf_strict_syn/(dbf_implies_uni_edf_strict H_pos_deadline DBF).
  Qed.

  (** On one processor, EDF on the synchronous release and EDF on every legal
      sporadic release coincide. *)
  Theorem uni_edf_syn_iff_strict : uni_edf_syn cb <-> uni_edf_strict cb.
  Proof.
    have [X2D _ _ _ _] :=
      uni_sched_iff_dbf_strict H_sporadic H_pos_period H_pos_deadline H_uniq.
    apply: (iff_trans uni_edf_syn_iff_dbf).
    exact: (iff_sym X2D).
  Qed.

End UniBinSyn.

(** ** §3 Partitions

    The partitions are those of [pedf_feasible]. As in [schedulability.v] §5,
    [cenc] gives every task cost 1, so the equivalence assumes unit costs. *)

Definition pedf_edf_syn (ts : seq task) (m : nat) : Prop :=
  exists bins : seq (seq task),
    [/\ perm_eq (flatten bins) ts, size bins = m
      & forall b, b \in bins -> uni_edf_syn (cenc b)].

Section PartitionSyn.

  Variable ts : seq task.
  Hypothesis H_cost : forall t, t \in ts -> tcost t = 1.
  Hypothesis H_per : forall t, t \in ts -> 0 < tper t.
  Hypothesis H_dl : forall t, t \in ts -> 0 < tdl t.

  Theorem pedf_edf_syn_iff_feasible (m : nat) :
    pedf_edf_syn ts m <-> pedf_feasible ts m.
  Proof.
    split.
    - move=> [bins [P Sz Hsyn]]; exists bins; split=> // b Hb l.
      have [Hc Hp Hd] := bin_shape H_cost H_per H_dl P Hb.
      rewrite (cenc_dbf_bridge Hc Hp Hd l).
      have [S2D _] := uni_edf_syn_iff_dbf (@cenc_sporadic b) (cenc_pos_period Hp)
                                          (cenc_pos_deadline Hd) (cenc_uniq b).
      exact: (S2D (Hsyn b Hb)).
    - move=> [bins [P Sz Hfeas]]; exists bins; split=> // b Hb.
      have [Hc Hp Hd] := bin_shape H_cost H_per H_dl P Hb.
      have [_ D2S] := uni_edf_syn_iff_dbf (@cenc_sporadic b) (cenc_pos_period Hp)
                                          (cenc_pos_deadline Hd) (cenc_uniq b).
      apply: D2S => l.
      by rewrite -(cenc_dbf_bridge Hc Hp Hd l); exact: (Hfeas b Hb).
  Qed.

  (** At the partition level too, the synchronous periodic and the sporadic
      predicates coincide. *)
  Theorem pedf_edf_syn_iff_strict (m : nat) :
    pedf_edf_syn ts m <-> pedf_edf_strict ts m.
  Proof.
    apply: (iff_trans (pedf_edf_syn_iff_feasible m)).
    exact: (iff_sym (pedf_edf_strict_iff_feasible H_cost H_per H_dl m)).
  Qed.

End PartitionSyn.

(** ** §4 The theorems *)

(** Synchronous periodic tasks on two processors. *)
Theorem pedf_sigma2_hard_sched_edf_syn nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_edf_syn
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard Hps Hwf)).
  have Hpairs := encodeA_wf Hps.
  have Hk := kk_gt1 nx ny phi.
  have Hkn := K_le_size_encodeA nx ny phi pr.
  exact: (pedf_edf_syn_iff_feasible
            (@rider_encode_cost _ _ 2 Hpairs)
            (@rider_encode_per _ _ 2 Hpairs Hk Hkn)
            (@rider_encode_dl _ _ 2 Hpairs Hk Hkn) 2).
Qed.

Corollary pedf_sigma2_hard_sched_edf_syn_exists nx ny phi :
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (pedf_edf_syn
          (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
        <-> sigma2_yes nx ny phi).
Proof.
  move=> Hwf; have [pr Hps] := prime_supply_core_exists nx ny phi.
  by exists pr; split=> //; exact: pedf_sigma2_hard_sched_edf_syn Hps Hwf.
Qed.

(** Synchronous periodic tasks, for every fixed [m >= 2]. *)
Theorem pedf_sigma2_hard_sched_edf_syn_fixed_m m :
  2 <= m ->
  forall nx ny phi pr,
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_edf_syn
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hm nx ny phi pr Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard_fixed_m Hm Hps Hwf)).
  exact: (pedf_edf_syn_iff_feasible
            (@fixed_m_cost _ _ _ _ Hps m) (@fixed_m_per _ _ _ _ Hps m)
            (@fixed_m_dl _ _ _ _ Hps m) m).
Qed.

Corollary pedf_sigma2_hard_sched_edf_syn_fixed_m_exists m :
  2 <= m ->
  forall nx ny phi,
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (pedf_edf_syn
          (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
        <-> sigma2_yes nx ny phi).
Proof.
  move=> Hm nx ny phi Hwf; have [pr Hps] := prime_supply_core_exists nx ny phi.
  by exists pr; split=> //; exact: (pedf_sigma2_hard_sched_edf_syn_fixed_m Hm Hps Hwf).
Qed.

(** Sporadic tasks, for every fixed [m >= 2]. *)
Theorem pedf_sigma2_hard_sched_strict_fixed_m m :
  2 <= m ->
  forall nx ny phi pr,
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_edf_strict
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hm nx ny phi pr Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard_fixed_m Hm Hps Hwf)).
  exact: (pedf_edf_strict_iff_feasible
            (@fixed_m_cost _ _ _ _ Hps m) (@fixed_m_per _ _ _ _ Hps m)
            (@fixed_m_dl _ _ _ _ Hps m) m).
Qed.

(** ** §5 The definitions, and assumptions

    Each [Print Assumptions] below reports "Closed under the global context". *)

Print uni_edf_syn.
Print pedf_edf_syn.

Check uni_edf_syn_iff_dbf.
Print Assumptions uni_edf_syn_iff_dbf.
Check uni_edf_syn_iff_strict.
Print Assumptions uni_edf_syn_iff_strict.
Check pedf_edf_syn_iff_feasible.
Print Assumptions pedf_edf_syn_iff_feasible.
Check pedf_edf_syn_iff_strict.
Print Assumptions pedf_edf_syn_iff_strict.
Check pedf_sigma2_hard_sched_edf_syn.
Print Assumptions pedf_sigma2_hard_sched_edf_syn.
Check pedf_sigma2_hard_sched_edf_syn_exists.
Print Assumptions pedf_sigma2_hard_sched_edf_syn_exists.
Check pedf_sigma2_hard_sched_edf_syn_fixed_m.
Print Assumptions pedf_sigma2_hard_sched_edf_syn_fixed_m.
Check pedf_sigma2_hard_sched_edf_syn_fixed_m_exists.
Print Assumptions pedf_sigma2_hard_sched_edf_syn_fixed_m_exists.
Check pedf_sigma2_hard_sched_strict_fixed_m.
Print Assumptions pedf_sigma2_hard_sched_strict_fixed_m.
