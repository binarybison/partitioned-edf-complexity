(** * The theorem for Prosa's EDF schedule

    PAPER: the hardness half of Theorem 12 for sporadic tasks at [m = 2]
    ([pedf_sigma2_hard_sched_strict]).

    [schedulability.uni_edf_schedulable] says that some schedule meets every
    deadline. Here the schedule is the one Prosa's EDF scheduler produces.

    - [edf_uni_schedule arr_seq] (§1): Prosa's ideal-uniprocessor scheduler
      [uni_schedule], run on [arr_seq] with the EDF policy, basic readiness and
      the fully-preemptive job model. [edf_uni_schedule_is_edf] proves that it
      is a valid, work-conserving schedule that respects the EDF policy at every
      instant. Ties between deadlines are broken by the scheduler.

    - [uni_edf_strict cb] (§1): for every legal sporadic release of [cb], this
      schedule meets every absolute deadline
      [job_arrival j + task_deadline (job_task j)].

    - [uni_sched_iff_dbf_strict] (§2): for unit-cost sporadic tasks with positive
      periods and deadlines, [uni_edf_strict], [uni_edf_schedulable],
      [uni_sched_syn] and the demand criterion are equivalent.

    - [pedf_edf_strict] (§3): partitions of the task system with every bin
      [uni_edf_strict]. As in [schedulability.v], this describes task systems
      with unit costs.

    - [pedf_sigma2_hard_sched_strict] (§4): the theorem for two processors;
      [pedf_sigma2_hard_sched_strict_concrete] (§5) for one Prosa task set.

    - [headline_instance_model] (§6): every constructed task is a sporadic task
      with unit cost, positive period and constrained deadline, [0 < D <= T].

    - §7: both answers occur.

    ** Prosa definitions used

    - [uni_schedule]: [implementation/definitions/ideal_uni_scheduler.v], on top
      of [generic_schedule] in [implementation/definitions/generic_scheduler.v].
      At each instant it runs a backlogged job of highest priority.
    - [EDF]: [implementation/priority/edf.v], [hep_job j1 j2 := job_deadline j1 <=
      job_deadline j2].
    - [job_deadline_from_task_deadline]: [model/task/absolute_deadline.v],
      [job_deadline j := job_arrival j + task_deadline (job_task j)].
    - [basic_ready_instance]: [implementation/readiness/basic.v].
    - [fully_preemptive_job_model]: [model/preemption/fully_preemptive.v].
    - [all_deadlines_of_arrivals_met]: [analysis/definitions/schedulability.v].

    ** The deadline instance

    [realization.v] declares a global [JobDeadline] instance that returns the
    record field [concrete_job_deadline]. A legal release does not constrain this
    field. So [edf_uni_schedule] and the deadline check name the instance
    [job_deadline_from_task_deadline] explicitly. The end of the file prints the
    definitions with implicit arguments shown. *)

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
  hardness supply schedulability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 The EDF schedule of an arrival sequence, and the strict predicate *)

Section StrictPred.

  #[local] Existing Instance basic_ready_instance.
  #[local] Existing Instance fully_preemptive_job_model.

  (** Prosa's EDF uniprocessor schedule of [arr_seq], with every instance
      explicit. *)
  Definition edf_uni_schedule (arr_seq : arrival_sequence concrete_job)
    : schedule (ideal.processor_state concrete_job) :=
    @uni_schedule concrete_job _ _ arr_seq
      (@basic_ready_instance concrete_job (ideal.processor_state concrete_job) _ _)
      (@fully_preemptive_job_model concrete_job)
      (@EDF concrete_job (@job_deadline_from_task_deadline concrete_job concrete_task _ _ _)).

  (** Schedulability of [cb] by EDF on one processor: under every legal sporadic
      release of [cb], the EDF schedule of that release meets every arriving job's
      absolute deadline [job_arrival j + task_deadline (job_task j)]. *)
  Definition uni_edf_strict (cb : seq concrete_task) : Prop :=
    forall arr_seq : arrival_sequence concrete_job,
      valid_arrival_sequence arr_seq ->
      all_jobs_from_taskset arr_seq cb ->
      taskset_respects_max_arrivals arr_seq cb ->
      arrivals_have_valid_job_costs arr_seq ->
      schedulability.all_deadlines_of_arrivals_met
        (H0 := job_deadline_from_task_deadline _ _) arr_seq
        (edf_uni_schedule arr_seq).

  (** *** [edf_uni_schedule arr_seq] is an EDF schedule of [arr_seq]

      For every valid arrival sequence it is a valid schedule (jobs come from
      [arr_seq], only ready jobs run), it is work-conserving, and at every
      preemption point, which here is every instant, the scheduled job has EDF
      priority over every backlogged job. *)
  Lemma edf_uni_schedule_is_edf (arr_seq : arrival_sequence concrete_job) :
    valid_arrival_sequence arr_seq ->
    [/\ valid_schedule_of_arrivals (edf_uni_schedule arr_seq) arr_seq,
        work_conserving arr_seq (edf_uni_schedule arr_seq)
      & respects_JLFP_policy arr_seq (edf_uni_schedule arr_seq)
          (@EDF concrete_job (@job_deadline_from_task_deadline concrete_job concrete_task _ _ _))].
  Proof.
    move=> V; split.
    - exact: (@edf_sched_valid concrete_task _ concrete_job _ _ _ arr_seq).
    - exact: (@edf_sched_work_conserving concrete_task _ concrete_job _ _ _ arr_seq V).
    - exact: (@edf_sched_respects_policy concrete_task _ concrete_job _ _ _ arr_seq V).
  Qed.

  (** *** Schedulability by EDF implies feasibility *)
  Lemma uni_edf_strict_schedulable (cb : seq concrete_task) :
    uni_edf_strict cb -> uni_edf_schedulable cb.
  Proof.
    move=> STRICT arr_seq V1 V2 V3 V4.
    exists (edf_uni_schedule arr_seq); split.
    - by have [VAL _ _] := edf_uni_schedule_is_edf V1.
    - exact: (STRICT arr_seq V1 V2 V3 V4).
  Qed.

End StrictPred.

(** ** §2 One processor: EDF meets all deadlines iff the demand criterion holds *)

Section UniBinStrict.

  Variable cb : seq concrete_task.
  Hypothesis H_sporadic : forall c, c \in cb -> exists p, concrete_task_arrival c = Sporadic p.
  Hypothesis H_pos_period : forall c, c \in cb -> 0 < realization.per c.
  Hypothesis H_pos_deadline : forall c, c \in cb -> 0 < task_deadline c.
  Hypothesis H_uniq : uniq cb.

  (** *** Under the demand criterion the EDF schedule of every legal release meets
      every deadline *)
  Theorem dbf_implies_uni_edf_strict :
    (forall t : nat, total_demand_bound_function cb t <= t) ->
    uni_edf_strict cb.
  Proof.
    move=> DBF arr_seq V1 V2 V3 V4.
    exact: (dbf_condition_implies_edf_all_met V1 V2 V3 V4 H_pos_deadline DBF).
  Qed.

  (** *** The converse, by way of feasibility and the synchronous release *)
  Lemma uni_edf_strict_dbf :
    uni_edf_strict cb -> forall t : nat, total_demand_bound_function cb t <= t.
  Proof.
    move=> STRICT.
    apply: (uni_sched_syn_dbf H_sporadic H_pos_period H_pos_deadline H_uniq).
    apply: (uni_edf_schedulable_syn H_sporadic H_pos_period H_uniq).
    exact: uni_edf_strict_schedulable.
  Qed.

  Theorem uni_edf_strict_iff_dbf :
    uni_edf_strict cb <-> (forall t : nat, total_demand_bound_function cb t <= t).
  Proof.
    by split; [exact: uni_edf_strict_dbf | exact: dbf_implies_uni_edf_strict].
  Qed.

  (** *** The four equivalent conditions *)
  Theorem uni_sched_iff_dbf_strict :
    [/\ (uni_edf_strict cb <-> forall t : nat, total_demand_bound_function cb t <= t),
        (uni_edf_schedulable cb <-> forall t : nat, total_demand_bound_function cb t <= t),
        (uni_sched_syn cb <-> forall t : nat, total_demand_bound_function cb t <= t),
        (uni_edf_strict cb <-> uni_edf_schedulable cb)
      & (uni_edf_strict cb <-> uni_sched_syn cb)].
  Proof.
    have [S2D Y2D _] := uni_sched_iff_dbf H_sporadic H_pos_period H_pos_deadline H_uniq.
    have X2D := uni_edf_strict_iff_dbf.
    split=> //.
    - by split=> H; [apply/S2D/X2D | apply/X2D/S2D].
    - by split=> H; [apply/Y2D/X2D | apply/X2D/Y2D].
  Qed.

End UniBinStrict.

(** ** §3 Partitions

    The partitions are those of [pedf_feasible]. *)

Definition pedf_edf_strict (ts : seq task) (m : nat) : Prop :=
  exists bins : seq (seq task),
    [/\ perm_eq (flatten bins) ts, size bins = m
      & forall b, b \in bins -> uni_edf_strict (cenc b)].

(** The unit-cost condition is necessary here too; see [schedulability.v] §5. *)
Remark pedf_edf_strict_needs_unit_cost :
  ~ pedf_feasible [:: Task 2 1 1] 1 /\ pedf_edf_strict [:: Task 2 1 1] 1.
Proof.
  split; first exact: (proj1 pedf_edf_schedulable_needs_unit_cost).
  have Ecenc : cenc [:: Task 2 1 1] = cenc [:: Task 1 1 1] by [].
  have Hc : forall t, t \in [:: Task 1 1 1] -> tcost t = 1.
  { by move=> t; rewrite inE => /eqP ->. }
  have Hp : forall t, t \in [:: Task 1 1 1] -> 0 < tper t.
  { by move=> t; rewrite inE => /eqP ->. }
  have Hd : forall t, t \in [:: Task 1 1 1] -> 0 < tdl t.
  { by move=> t; rewrite inE => /eqP ->. }
  exists [:: [:: Task 2 1 1]]; split=> //.
  move=> b; rewrite inE => /eqP ->; rewrite Ecenc.
  apply: (dbf_implies_uni_edf_strict (cenc_pos_deadline Hd)) => l.
  by rewrite -(cenc_dbf_bridge Hc Hp Hd l) dbf_unit.
Qed.

Section PartitionStrict.

  Variable ts : seq task.
  Hypothesis H_cost : forall t, t \in ts -> tcost t = 1.
  Hypothesis H_per : forall t, t \in ts -> 0 < tper t.
  Hypothesis H_dl : forall t, t \in ts -> 0 < tdl t.

  Theorem pedf_edf_strict_iff_feasible (m : nat) :
    pedf_edf_strict ts m <-> pedf_feasible ts m.
  Proof.
    split.
    - move=> [bins [P Sz Hstrict]]; exists bins; split=> // b Hb l.
      have [Hc Hp Hd] := bin_shape H_cost H_per H_dl P Hb.
      rewrite (cenc_dbf_bridge Hc Hp Hd l).
      exact: (uni_edf_strict_dbf (@cenc_sporadic b) (cenc_pos_period Hp)
                                 (cenc_pos_deadline Hd) (cenc_uniq b) (Hstrict b Hb)).
    - move=> [bins [P Sz Hfeas]]; exists bins; split=> // b Hb.
      have [Hc Hp Hd] := bin_shape H_cost H_per H_dl P Hb.
      apply: (dbf_implies_uni_edf_strict (cenc_pos_deadline Hd)) => l.
      by rewrite -(cenc_dbf_bridge Hc Hp Hd l); exact: (Hfeas b Hb).
  Qed.

  (** At the partition level, EDF schedulability and feasibility coincide. *)
  Theorem pedf_edf_strict_iff_schedulable (m : nat) :
    pedf_edf_strict ts m <-> pedf_edf_schedulable ts m.
  Proof.
    apply: (iff_trans (pedf_edf_strict_iff_feasible m)).
    exact: (iff_sym (pedf_edf_schedulable_iff_feasible H_cost H_per H_dl m)).
  Qed.

End PartitionStrict.

(** ** §4 The theorem for two processors *)

Theorem pedf_sigma2_hard_sched_strict nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_edf_strict
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard Hps Hwf)).
  have Hpairs := encodeA_wf Hps.
  have Hk := kk_gt1 nx ny phi.
  have Hkn := K_le_size_encodeA nx ny phi pr.
  exact: (pedf_edf_strict_iff_feasible
            (@rider_encode_cost _ _ 2 Hpairs)
            (@rider_encode_per _ _ 2 Hpairs Hk Hkn)
            (@rider_encode_dl _ _ 2 Hpairs Hk Hkn) 2).
Qed.

Corollary pedf_sigma2_hard_sched_strict_exists nx ny phi :
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (pedf_edf_strict
          (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
        <-> sigma2_yes nx ny phi).
Proof.
  move=> Hwf; have [pr Hps] := prime_supply_core_exists nx ny phi.
  by exists pr; split=> //; exact: pedf_sigma2_hard_sched_strict Hps Hwf.
Qed.

(** ** §5 The same for one Prosa task set *)

Definition pedf_strict_concrete (cts : seq concrete_task) (m : nat) : Prop :=
  exists cbins : seq (seq concrete_task),
    [/\ perm_eq (flatten cbins) cts, size cbins = m
      & forall cb, cb \in cbins -> uni_edf_strict cb].

Section GlobalPartitionStrict.

  Variable ts : seq task.
  Hypothesis H_cost : forall t, t \in ts -> tcost t = 1.
  Hypothesis H_per : forall t, t \in ts -> 0 < tper t.
  Hypothesis H_dl : forall t, t \in ts -> 0 < tdl t.

  (** On every bin of a partition of [cenc ts] the two predicates coincide. *)
  Theorem pedf_strict_concrete_iff_sched_concrete (m : nat) :
    pedf_strict_concrete (cenc ts) m <-> pedf_sched_concrete (cenc ts) m.
  Proof.
    split=> -[cbins [P Sz H]]; exists cbins; split=> // cb Hcb;
      have [Hsp Hp Hd _ U] := cbin_model H_per H_dl P Hcb;
      have [_ _ _ X2S _] := uni_sched_iff_dbf_strict Hsp Hp Hd U.
    - exact/X2S/H.
    - exact/X2S/H.
  Qed.

  Theorem pedf_strict_concrete_iff_feasible (m : nat) :
    pedf_strict_concrete (cenc ts) m <-> pedf_feasible ts m.
  Proof.
    apply: (iff_trans (pedf_strict_concrete_iff_sched_concrete m)).
    exact: (pedf_sched_concrete_iff_feasible H_cost H_per H_dl m).
  Qed.

End GlobalPartitionStrict.

Theorem pedf_sigma2_hard_sched_strict_concrete nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_strict_concrete
     (cenc (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2)) 2
   <-> sigma2_yes nx ny phi).
Proof.
  move=> Hps Hwf.
  apply: (iff_trans _ (pedf_sigma2_hard Hps Hwf)).
  have Hpairs := encodeA_wf Hps.
  have Hk := kk_gt1 nx ny phi.
  have Hkn := K_le_size_encodeA nx ny phi pr.
  exact: (pedf_strict_concrete_iff_feasible
            (@rider_encode_cost _ _ 2 Hpairs)
            (@rider_encode_per _ _ 2 Hpairs Hk Hkn)
            (@rider_encode_dl _ _ 2 Hpairs Hk Hkn) 2).
Qed.

(** ** §6 The constructed tasks are constrained-deadline sporadic tasks

    With [n = |A|]: the block tasks of [(a,b)] have period [b·n] and deadline
    [y·n] with [1 <= y <= b], or, for the hard point,
    [a·n + k − 1 <= a·n + n <= b·n]; riders have [D = T = n]. *)

Section RiderModel.

  Variable A : seq (nat * nat).
  Variable k m : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Lemma encode_constrained (t : task) : t \in encode A k -> tdl t <= tper t.
  Proof.
    move=> /(mem_encode_block Hpairs) [a [b [_ [_ [Hab Htb]]]]].
    move: Htb; rewrite /block => /mapP[y].
    rewrite mem_index_iota => /andP[_ Hyb] ->.
    rewrite /tdl /tper /=.
    case: (y == a.+1).
    - have H : a.+1 * size A <= b * size A by rewrite leq_mul2r Hab orbT.
      move: H; rewrite mulSn; set an := a * size A; set bn := b * size A.
      by lia.
    - by rewrite leq_mul2r -ltnS Hyb orbT.
  Qed.

  Lemma rider_encode_constrained (t : task) :
    t \in rider_encode A k m -> tdl t <= tper t.
  Proof.
    move=> /rider_encode_memP[Hin|->]; last by rewrite /tdl /tper.
    exact: encode_constrained.
  Qed.

  (** Unit cost, [0 < D <= T], [0 < T]. *)
  Lemma rider_encode_model (t : task) :
    t \in rider_encode A k m ->
    [/\ tcost t = 1, 0 < tdl t, tdl t <= tper t & 0 < tper t].
  Proof.
    move=> Hin; split.
    - exact: (rider_encode_cost Hpairs Hin).
    - exact: (rider_encode_dl Hpairs Hk Hkn Hin).
    - exact: rider_encode_constrained.
    - exact: (rider_encode_per Hpairs Hk Hkn Hin).
  Qed.

  (** The same for the Prosa tasks: each is [Sporadic] with its period as minimum
      separation, has unit WCET, and a positive constrained deadline. *)
  Lemma cenc_rider_encode_model (c : concrete_task) :
    c \in cenc (rider_encode A k m) ->
    [/\ concrete_task_arrival c = Sporadic (realization.per c),
        task_cost c = 1,
        0 < task_deadline c,
        task_deadline c <= realization.per c
      & 0 < realization.per c].
  Proof.
    move=> /cenc_taskP[i [Hi ->]].
    have [Hc Hd Hdp Hp] := rider_encode_model (mem_nth (0,0,0) Hi).
    by rewrite /ctask_of /ctask /realization.per /=; split.
  Qed.

End RiderModel.

(** The same for the instance built from a formula. *)
Corollary headline_instance_model nx ny phi pr :
  prime_supply_core nx ny phi pr ->
  (forall t, t \in rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ->
     [/\ tcost t = 1, 0 < tdl t, tdl t <= tper t & 0 < tper t])
  /\ (forall c, c \in cenc (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) ->
     [/\ concrete_task_arrival c = Sporadic (realization.per c),
         task_cost c = 1,
         0 < task_deadline c,
         task_deadline c <= realization.per c
       & 0 < realization.per c]).
Proof.
  move=> Hps.
  have Hpairs := encodeA_wf Hps.
  have Hk := kk_gt1 nx ny phi.
  have Hkn := K_le_size_encodeA nx ny phi pr.
  split=> [t | c].
  - exact: (@rider_encode_model _ _ 2 Hpairs Hk Hkn).
  - exact: (@cenc_rider_encode_model _ _ 2 Hpairs Hk Hkn).
Qed.

(** ** §7 Both answers occur

    On one processor, a task of utilization 1 is schedulable and two copies of it
    are not. The theorem's left-hand side is true on [phi0] and false on
    [phi1]. *)

Section AntiVacuityStrict.

  Local Notation u1 := (Task 1 1 1).

  Lemma unit_strict : uni_edf_strict (cenc [:: u1]).
  Proof.
    have [Hc Hp Hd] := unit_shape unit_mem1.
    apply: (dbf_implies_uni_edf_strict (cenc_pos_deadline Hd)) => l.
    by rewrite -(cenc_dbf_bridge Hc Hp Hd l) dbf_unit.
  Qed.

  Lemma two_units_not_strict : ~ uni_edf_strict (cenc [:: u1; u1]).
  Proof. by move=> /uni_edf_strict_schedulable; exact: two_units_not_schedulable. Qed.

End AntiVacuityStrict.

Corollary pedf_sigma2_hard_sched_strict_nonvacuous :
  exists pr, prime_supply_core 0 1 phi0 pr
    /\ (pedf_edf_strict (rider_encode (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2) 2
        <-> sigma2_yes 0 1 phi0)
    /\ pedf_edf_strict (rider_encode (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2) 2.
Proof.
  have [pr ps] := prime_supply_core_exists 0 1 phi0.
  have H := pedf_sigma2_hard_sched_strict ps dnf_wf_example.
  by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_example.
Qed.

Corollary pedf_sigma2_hard_sched_strict_nonvacuous_no :
  exists pr, prime_supply_core 0 1 phi1 pr
    /\ (pedf_edf_strict (rider_encode (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2) 2
        <-> sigma2_yes 0 1 phi1)
    /\ ~ pedf_edf_strict (rider_encode (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2) 2.
Proof.
  have [pr ps] := prime_supply_core_exists 0 1 phi1.
  have H := pedf_sigma2_hard_sched_strict ps dnf_wf_no.
  by exists pr; split=> //; split=> // hy; apply: sigma2_no_example; apply/H.
Qed.

(** ** §8 The definitions, with implicit arguments shown, and assumptions

    Each [Print Assumptions] below reports "Closed under the global context". *)

Set Printing Implicit.
Print edf_uni_schedule.
Print uni_edf_strict.
Check edf_uni_schedule_is_edf.
Unset Printing Implicit.

Check pedf_sigma2_hard_sched_strict.
Print Assumptions pedf_sigma2_hard_sched_strict.

Check pedf_sigma2_hard_sched_strict_exists.
Print Assumptions pedf_sigma2_hard_sched_strict_exists.

Check pedf_sigma2_hard_sched_strict_concrete.
Print Assumptions pedf_sigma2_hard_sched_strict_concrete.

Check uni_sched_iff_dbf_strict.
Print Assumptions uni_sched_iff_dbf_strict.

Check uni_edf_strict_iff_dbf.
Print Assumptions uni_edf_strict_iff_dbf.

Check uni_edf_strict_schedulable.
Print Assumptions uni_edf_strict_schedulable.

Check edf_uni_schedule_is_edf.
Print Assumptions edf_uni_schedule_is_edf.

Check pedf_edf_strict_iff_feasible.
Print Assumptions pedf_edf_strict_iff_feasible.

Check pedf_edf_strict_iff_schedulable.
Print Assumptions pedf_edf_strict_iff_schedulable.

Check pedf_strict_concrete_iff_feasible.
Print Assumptions pedf_strict_concrete_iff_feasible.

Check pedf_edf_strict_needs_unit_cost.
Print Assumptions pedf_edf_strict_needs_unit_cost.

Check rider_encode_constrained.
Print Assumptions rider_encode_constrained.

Check rider_encode_model.
Print Assumptions rider_encode_model.

Check cenc_rider_encode_model.
Print Assumptions cenc_rider_encode_model.

Check headline_instance_model.
Print Assumptions headline_instance_model.

Check unit_strict.
Print Assumptions unit_strict.
Check two_units_not_strict.
Print Assumptions two_units_not_strict.

Check pedf_sigma2_hard_sched_strict_nonvacuous.
Print Assumptions pedf_sigma2_hard_sched_strict_nonvacuous.
Check pedf_sigma2_hard_sched_strict_nonvacuous_no.
Print Assumptions pedf_sigma2_hard_sched_strict_nonvacuous_no.
