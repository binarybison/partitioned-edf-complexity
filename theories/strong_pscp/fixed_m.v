(** * Every fixed number of processors [m >= 2]

    PAPER: the step from [m = 2] to every fixed [m >= 2] in the proof of
    Theorem 12 ([blocker_pad_correct]).

    Add [m - 2] copies of the blocker task [u1 := (C, D, T) = (1, 1, 1)]. It has
    [dbf [:: u1] l = l], so

      (a) the bin [[:: u1]] is feasible, and
      (b) a feasible bin that contains [u1] contains nothing else: with another
          task [t] of positive cost, the demand at [l = tdl t] exceeds [l].

    Hence in a feasible [m]-partition of [ts ++ nseq c u1] the blockers occupy [c]
    bins alone and the other [m - c] bins partition [ts]. Conversely, a feasible
    [(m - c)]-partition of [ts] extends by [c] bins (§2).

    [blocker_pad_correct] (§3) holds for every [ts] with positive costs and
    deadlines, even if [ts] contains [u1]. §5 and §6 apply it to the constructed
    task system. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import pedf_rider_reduction.
From PartitionedEDF.strong_pscp Require Import source pool hardness supply
  schedulability forced colouring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 The blocker and its two facts *)

(** The blocker: unit cost, deadline and period. *)
Definition u1 : task := Task 1 1 1.

Lemma task_dem_u1 (l : nat) : task_dem u1 l = l.
Proof.
rewrite /task_dem /u1 /tdl /tper /tcost /=.
case: l => [|l] //=.
have -> : l.+1 - 1 = l by lia.
by rewrite divn1 muln1 addn1.
Qed.

Lemma dbf_u1 (l : nat) : dbf [:: u1] l = l.
Proof. by rewrite /dbf big_seq1 task_dem_u1. Qed.

(** (a) The bin with one blocker is feasible. *)
Lemma feasible_u1 : feasible [:: u1].
Proof. by move=> l; rewrite dbf_u1. Qed.

(** A task with positive cost demands at least one unit at its own deadline. *)
Lemma task_dem_at_dl (t : task) : 0 < tcost t -> 0 < task_dem t (tdl t).
Proof. by move=> Hc; rewrite /task_dem leqnn subnn div0n add0n mul1n. Qed.

(** (b) A feasible bin that contains the blocker contains nothing else. *)
Lemma feasible_u1_bin (b : seq task) :
  feasible b -> u1 \in b ->
  (forall t : task, t \in b -> 0 < tcost t /\ 0 < tdl t) ->
  b = [:: u1].
Proof.
move=> Hf Hu Hpos.
move: (perm_to_rem Hu); case E: (rem u1 b) => [|t r] P.
- have [x Ex] := size1P (perm_size P).
  by move: Hu; rewrite Ex inE => /eqP ->.
- exfalso.
  have Ht : t \in b by rewrite (perm_mem P) in_cons mem_head orbT.
  have [Hc _] := Hpos t Ht.
  have Hdt := task_dem_at_dl Hc.
  move: (Hf (tdl t)); rewrite (dbf_perm (tdl t) P) /dbf !big_cons task_dem_u1.
  lia.
Qed.

(** Flattening [n] bins [[:: x]] gives [n] copies of [x]. *)
Lemma flatten_nseq1 (T : Type) (n : nat) (x : T) :
  flatten (nseq n [:: x]) = nseq n x.
Proof. by elim: n => //= n ->. Qed.

(** The number of blockers in a list of blockers. *)
Lemma count_u1_nseq (n : nat) : count_mem u1 (nseq n u1) = n.
Proof.
rewrite count_nseq; have -> : pred1 u1 u1 = true by exact: eqxx.
by rewrite mul1n.
Qed.

(** [pedf_feasible] depends on the tasks only up to permutation. *)
Lemma pedf_feasible_perm (s1 s2 : seq task) (m : nat) :
  perm_eq s1 s2 -> pedf_feasible s1 m -> pedf_feasible s2 m.
Proof.
move=> P [bins [Pb Sz Hf]]; exists bins; split=> //.
exact: perm_trans Pb P.
Qed.

Lemma pedf_feasible_permE (s1 s2 : seq task) (m : nat) :
  perm_eq s1 s2 -> (pedf_feasible s1 m <-> pedf_feasible s2 m).
Proof.
by move=> P; split; apply: pedf_feasible_perm; rewrite // perm_sym.
Qed.

(** ** §2 Removing blockers

    If [ts] contains no blocker and has positive costs and deadlines, a feasible
    [m]-partition of [ts ++ nseq c u1] exists iff [c <= m] and a feasible
    [(m - c)]-partition of [ts] exists. *)

Section Strip.

  Variable ts : seq task.
  Hypothesis H_notin : u1 \notin ts.
  Hypothesis H_pos : forall t : task, t \in ts -> 0 < tcost t /\ 0 < tdl t.

  Lemma pos_pad (c : nat) (t : task) :
    t \in ts ++ nseq c u1 -> 0 < tcost t /\ 0 < tdl t.
  Proof.
    rewrite mem_cat => /orP[/H_pos //|].
    by rewrite mem_nseq => /andP[_ /eqP ->].
  Qed.

  Lemma blocker_strip (c m : nat) :
    pedf_feasible (ts ++ nseq c u1) m <-> c <= m /\ pedf_feasible ts (m - c).
  Proof.
    split.
    - move=> [bins [P Sz Hf]].
      (* every bin with a blocker is [[:: u1]] *)
      have Hsing : forall b, b \in bins -> u1 \in b -> b = [:: u1].
      { move=> b Hb Hu; apply: feasible_u1_bin => //; first exact: Hf.
        move=> t Ht; apply: (@pos_pad c); rewrite -(perm_mem P).
        by apply/flattenP; exists b. }
      pose rest := filter (predC (pred1 [:: u1])) bins.
      pose cnt := count (pred1 [:: u1]) bins.
      have Eones : filter (pred1 [:: u1]) bins = nseq cnt [:: u1].
      { by rewrite /cnt -size_filter; apply/all_pred1P; exact: filter_all. }
      (* the flattening is [cnt] blockers and the flattening of the rest *)
      have Pf : perm_eq (flatten bins) (nseq cnt u1 ++ flatten rest).
      { rewrite -flatten_nseq1 -Eones -flatten_cat; apply: perm_flatten.
        by rewrite perm_sym; apply: permEl; exact: perm_filterC. }
      (* no bin of the rest contains a blocker *)
      have Hnr : u1 \notin flatten rest.
      { apply/negP => /flattenP[b Hb Hu].
        move: Hb; rewrite mem_filter => /andP[HnQ Hb].
        by move: HnQ; rewrite /= (Hsing b Hb Hu) eqxx. }
      have P2 : perm_eq (nseq cnt u1 ++ flatten rest) (ts ++ nseq c u1)
        by rewrite -(permPl Pf).
      (* counting blockers on both sides: there are exactly [c] such bins *)
      have Ecnt : cnt = c.
      { have /permP/(_ (pred1 u1)) := P2.
        rewrite !count_cat !count_u1_nseq.
        by rewrite (count_memPn Hnr) (count_memPn H_notin) addn0 add0n. }
      have Prest : perm_eq (flatten rest) ts.
      { by move: P2; rewrite Ecnt perm_catC perm_cat2r. }
      have Hsz : cnt + size rest = m.
      { by rewrite /rest size_filter /cnt count_predC Sz. }
      split; first by rewrite -Hsz Ecnt leq_addr.
      exists rest; split.
      + exact: Prest.
      + by rewrite -Hsz Ecnt addKn.
      + by move=> b; rewrite mem_filter => /andP[_ Hb]; exact: Hf.
    - move=> [Hcm [bins [P Sz Hf]]].
      exists (bins ++ nseq c [:: u1]); split.
      + by rewrite flatten_cat flatten_nseq1 perm_cat2r.
      + by rewrite size_cat size_nseq Sz subnK.
      + move=> b; rewrite mem_cat => /orP[/Hf //|].
        by rewrite mem_nseq => /andP[_ /eqP ->]; exact: feasible_u1.
  Qed.

End Strip.

(** ** §3 The padding lemma

    Split [ts] into its blockers and the rest, and apply §2 on both sides. *)

Lemma split_u1 (ts : seq task) :
  perm_eq ts (filter (predC (pred1 u1)) ts ++ nseq (count_mem u1 ts) u1).
Proof.
have E : filter (pred1 u1) ts = nseq (count_mem u1 ts) u1.
{ by rewrite -size_filter; apply/all_pred1P; exact: filter_all. }
rewrite -E perm_sym perm_catC; apply: permEl; exact: perm_filterC.
Qed.

(** The case of [ts'] without blockers and [j] blockers. *)
Lemma blocker_pad_core (ts' : seq task) (j m : nat) :
  2 <= m -> u1 \notin ts' ->
  (forall t : task, t \in ts' -> 0 < tcost t /\ 0 < tdl t) ->
  (pedf_feasible (ts' ++ nseq (j + (m - 2)) u1) m
   <-> pedf_feasible (ts' ++ nseq j u1) 2).
Proof.
move=> Hm Hnot Hpos.
apply: (iff_trans (blocker_strip Hnot Hpos _ _)).
apply: iff_sym; apply: (iff_trans (blocker_strip Hnot Hpos _ _)).
have -> : m - (j + (m - 2)) = 2 - j by lia.
by split=> -[H1 H2]; split=> //; lia.
Qed.

Theorem blocker_pad_correct (ts : seq task) (m : nat) :
  2 <= m ->
  (forall t : task, t \in ts -> 0 < tcost t /\ 0 < tdl t) ->
  (pedf_feasible (ts ++ nseq (m - 2) u1) m <-> pedf_feasible ts 2).
Proof.
move=> Hm Hpos.
have Pts := split_u1 ts.
have Hnot : u1 \notin filter (predC (pred1 u1)) ts.
{ by rewrite mem_filter negb_and /=. }
have Hpos' : forall t : task, t \in filter (predC (pred1 u1)) ts ->
                       0 < tcost t /\ 0 < tdl t.
{ by move=> t; rewrite mem_filter => /andP[_ /Hpos]. }
have Ppad : perm_eq (ts ++ nseq (m - 2) u1)
                    (filter (predC (pred1 u1)) ts
                     ++ nseq (count_mem u1 ts + (m - 2)) u1).
{ by rewrite nseqD catA perm_cat2r. }
apply: (iff_trans (pedf_feasible_permE m Ppad)).
apply: (iff_trans (@blocker_pad_core _ (count_mem u1 ts) m Hm Hnot Hpos')).
by apply: pedf_feasible_permE; rewrite perm_sym.
Qed.

(** The special case where [ts] contains no blocker. *)
Corollary blocker_pad_correct_notin (ts : seq task) (m : nat) :
  2 <= m -> u1 \notin ts ->
  (forall t : task, t \in ts -> 0 < tcost t /\ 0 < tdl t) ->
  (pedf_feasible (ts ++ nseq (m - 2) u1) m <-> pedf_feasible ts 2).
Proof. by move=> Hm _; exact: blocker_pad_correct. Qed.

(** ** §4 The padded instance

    Its size, unit costs, positive periods, and constrained deadlines. *)

Section PaddedShape.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Lemma size_A_gt1 : 1 < size A.
  Proof. exact: leq_trans Hk Hkn. Qed.

  (** Every task of the encoding has period at least [|A|]. *)
  Lemma rider_encode_per_ge (m : nat) (t : task) :
    t \in rider_encode A k m -> size A <= tper t.
  Proof using.
    clear Hpairs Hk Hkn.
    move=> /rider_encode_shapeP
            [[a [b [y [_ /andP[Hy0 Hyb] _ ->]]]] | [a [b [_ Hab ->]]] | ->];
      rewrite /tper /=.
    - by rewrite leq_pmull //; lia.
    - by rewrite leq_pmull //; lia.
    - by [].
  Qed.

  (** Constrained deadlines. *)
  Lemma rider_encode_constrained (m : nat) (t : task) :
    t \in rider_encode A k m -> tdl t <= tper t.
  Proof using Hkn.
    clear Hpairs Hk.
    move=> /rider_encode_shapeP
            [[a [b [y [_ /andP[Hy0 Hyb] _ ->]]]] | [a [b [_ Hab ->]]] | ->];
      rewrite /tdl /tper /=.
    - exact: (leq_mul Hyb (leqnn _)).
    - have H : a.+1 * size A <= b * size A by exact: (leq_mul Hab (leqnn _)).
      move: H; rewrite mulSn; lia.
    - by [].
  Qed.

  (** The blocker is not a task of the encoding, since [1 < |A|]. *)
  Lemma u1_notin_rider_encode (m : nat) : u1 \notin rider_encode A k m.
  Proof.
    apply/negP => /rider_encode_per_ge.
    by rewrite /u1 /tper /= leqNgt size_A_gt1.
  Qed.

  (** The padded instance, task by task. *)
  Lemma padded_memP (m c : nat) (t : task) :
    t \in rider_encode A k m ++ nseq c u1 ->
    t \in rider_encode A k m \/ t = u1.
  Proof.
    rewrite mem_cat => /orP[H|]; first by left.
    by rewrite mem_nseq => /andP[_ /eqP ->]; right.
  Qed.

  Lemma padded_cost (m c : nat) (t : task) :
    t \in rider_encode A k m ++ nseq c u1 -> tcost t = 1.
  Proof. by move=> /padded_memP[/(rider_encode_cost Hpairs)|->]. Qed.

  Lemma padded_per (m c : nat) (t : task) :
    t \in rider_encode A k m ++ nseq c u1 -> 0 < tper t.
  Proof. by move=> /padded_memP[/(rider_encode_per Hpairs Hk Hkn)|->]. Qed.

  Lemma padded_dl (m c : nat) (t : task) :
    t \in rider_encode A k m ++ nseq c u1 -> 0 < tdl t.
  Proof. by move=> /padded_memP[/(rider_encode_dl Hpairs Hk Hkn)|->]. Qed.

  Lemma padded_constrained (m c : nat) (t : task) :
    t \in rider_encode A k m ++ nseq c u1 -> tdl t <= tper t.
  Proof using Hkn. by move=> /padded_memP[/rider_encode_constrained|->]. Qed.

  (** The size: [Σ bᵢ] block tasks, [(m−1)·|A|] riders, [c] blockers. *)
  Lemma padded_size (m c : nat) :
    size (rider_encode A k m ++ nseq c u1)
    = \sum_(ab <- A) ab.2 + (m - 1) * size A + c.
  Proof. by rewrite size_cat rider_encode_size size_nseq. Qed.

  (** Exactly [c] tasks are blockers. *)
  Lemma padded_count_u1 (m c : nat) :
    count_mem u1 (rider_encode A k m ++ nseq c u1) = c.
  Proof.
    by rewrite count_cat (count_memPn (u1_notin_rider_encode m)) add0n
               count_u1_nseq.
  Qed.

End PaddedShape.

(** *** The instance built from a formula *)

Section HeadlineShape.

  Variables (nx ny : nat) (phi : dnf) (pr : pname -> nat).
  Hypothesis Hps : prime_supply_core nx ny phi pr.

  Local Notation EA := (encodeA nx ny phi pr).
  Local Notation K := (kk nx ny phi).

  Lemma fixed_m_cost (m : nat) (t : task) :
    t \in rider_encode EA K 2 ++ nseq (m - 2) u1 -> tcost t = 1.
  Proof. exact: (padded_cost (encodeA_wf Hps)). Qed.

  Lemma fixed_m_per (m : nat) (t : task) :
    t \in rider_encode EA K 2 ++ nseq (m - 2) u1 -> 0 < tper t.
  Proof.
    exact: (padded_per (encodeA_wf Hps) (kk_gt1 nx ny phi)
                       (K_le_size_encodeA nx ny phi pr)).
  Qed.

  Lemma fixed_m_dl (m : nat) (t : task) :
    t \in rider_encode EA K 2 ++ nseq (m - 2) u1 -> 0 < tdl t.
  Proof.
    exact: (padded_dl (encodeA_wf Hps) (kk_gt1 nx ny phi)
                      (K_le_size_encodeA nx ny phi pr)).
  Qed.

  Lemma fixed_m_constrained (m : nat) (t : task) :
    t \in rider_encode EA K 2 ++ nseq (m - 2) u1 -> tdl t <= tper t.
  Proof. exact: (padded_constrained (K_le_size_encodeA nx ny phi pr)). Qed.

  Lemma fixed_m_pos (t : task) :
    t \in rider_encode EA K 2 -> 0 < tcost t /\ 0 < tdl t.
  Proof.
    move=> Ht; rewrite (rider_encode_cost (encodeA_wf Hps) Ht); split=> //.
    exact: (rider_encode_dl (encodeA_wf Hps) (kk_gt1 nx ny phi)
                            (K_le_size_encodeA nx ny phi pr) Ht).
  Qed.

End HeadlineShape.

(** The instance for [m] processors has [Σ bᵢ + |A| + (m − 2)] tasks. Each has unit
    cost, positive period, and a positive constrained deadline. Exactly [m − 2] of
    them are blockers. *)
Theorem fixed_m_instance_shape nx ny phi pr m :
  prime_supply_core nx ny phi pr ->
  let ts := rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1 in
  [/\ size ts = size (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) + (m - 2),
      size ts = \sum_(ab <- encodeA nx ny phi pr) ab.2
                + size (encodeA nx ny phi pr) + (m - 2),
      count_mem u1 ts = m - 2
    & forall t : task, t \in ts ->
        [/\ tcost t = 1, 0 < tper t, 0 < tdl t & tdl t <= tper t]].
Proof.
move=> Hps ts; split.
- by rewrite /ts size_cat size_nseq.
- by rewrite /ts padded_size mul1n.
- exact: (padded_count_u1 (kk_gt1 nx ny phi) (K_le_size_encodeA nx ny phi pr)).
- move=> t Ht; split.
  + exact: (fixed_m_cost Hps Ht).
  + exact: (fixed_m_per Hps Ht).
  + exact: (fixed_m_dl Hps Ht).
  + exact: (fixed_m_constrained Ht).
Qed.

(** For [m = 2] nothing is added. *)
Remark fixed_m_at_2 (ts : seq task) : ts ++ nseq (2 - 2) u1 = ts.
Proof. exact: cats0. Qed.

(** ** §5 The theorem with the demand criterion *)

Theorem pedf_sigma2_hard_fixed_m m :
  2 <= m ->
  forall nx ny phi pr,
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_feasible
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
   <-> sigma2_yes nx ny phi).
Proof.
move=> Hm nx ny phi pr Hps Hwf.
apply: (iff_trans _ (pedf_sigma2_hard Hps Hwf)).
by apply: blocker_pad_correct => //; exact: (fixed_m_pos Hps).
Qed.

(** The same without a premise on the supply. *)
Corollary pedf_sigma2_hard_fixed_m_exists m :
  2 <= m ->
  forall nx ny phi,
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (pedf_feasible
          (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
        <-> sigma2_yes nx ny phi).
Proof.
move=> Hm nx ny phi Hwf; have [pr Hps] := prime_supply_core_exists nx ny phi.
by exists pr; split=> //; exact: (pedf_sigma2_hard_fixed_m Hm Hps Hwf).
Qed.

(** ** §6 The theorem over Prosa schedules *)

Theorem pedf_sigma2_hard_sched_fixed_m m :
  2 <= m ->
  forall nx ny phi pr,
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_edf_schedulable
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
   <-> sigma2_yes nx ny phi).
Proof.
move=> Hm nx ny phi pr Hps Hwf.
apply: (iff_trans _ (pedf_sigma2_hard_fixed_m Hm Hps Hwf)).
exact: (pedf_edf_schedulable_iff_feasible
          (@fixed_m_cost _ _ _ _ Hps m) (@fixed_m_per _ _ _ _ Hps m)
          (@fixed_m_dl _ _ _ _ Hps m) m).
Qed.

Corollary pedf_sigma2_hard_sched_fixed_m_exists m :
  2 <= m ->
  forall nx ny phi,
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (pedf_edf_schedulable
          (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
        <-> sigma2_yes nx ny phi).
Proof.
move=> Hm nx ny phi Hwf; have [pr Hps] := prime_supply_core_exists nx ny phi.
by exists pr; split=> //; exact: (pedf_sigma2_hard_sched_fixed_m Hm Hps Hwf).
Qed.

(** The same for the synchronous release. *)
Theorem pedf_sigma2_hard_sched_syn_fixed_m m :
  2 <= m ->
  forall nx ny phi pr,
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_sched_syn
     (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2 ++ nseq (m - 2) u1) m
   <-> sigma2_yes nx ny phi).
Proof.
move=> Hm nx ny phi pr Hps Hwf.
apply: (iff_trans _ (pedf_sigma2_hard_fixed_m Hm Hps Hwf)).
exact: (pedf_sched_syn_iff_feasible
          (@fixed_m_cost _ _ _ _ Hps m) (@fixed_m_per _ _ _ _ Hps m)
          (@fixed_m_dl _ _ _ _ Hps m) m).
Qed.

(** The same for one Prosa task set. *)
Theorem pedf_sigma2_hard_sched_concrete_fixed_m m :
  2 <= m ->
  forall nx ny phi pr,
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_sched_concrete
     (cenc (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2
            ++ nseq (m - 2) u1)) m
   <-> sigma2_yes nx ny phi).
Proof.
move=> Hm nx ny phi pr Hps Hwf.
apply: (iff_trans _ (pedf_sigma2_hard_fixed_m Hm Hps Hwf)).
exact: (pedf_sched_concrete_iff_feasible
          (@fixed_m_cost _ _ _ _ Hps m) (@fixed_m_per _ _ _ _ Hps m)
          (@fixed_m_dl _ _ _ _ Hps m) m).
Qed.

(** ** §7 Both answers occur, for every [m >= 2] *)

Corollary pedf_sigma2_hard_fixed_m_nonvacuous m :
  2 <= m ->
  exists pr, prime_supply_core 0 1 phi0 pr
    /\ pedf_feasible
         (rider_encode (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2 ++ nseq (m - 2) u1) m
    /\ pedf_edf_schedulable
         (rider_encode (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2 ++ nseq (m - 2) u1) m.
Proof.
move=> Hm; have [pr Hps] := prime_supply_core_exists 0 1 phi0.
exists pr; split=> //; split.
- by apply/(pedf_sigma2_hard_fixed_m Hm Hps dnf_wf_example); exact: sigma2_yes_example.
- by apply/(pedf_sigma2_hard_sched_fixed_m Hm Hps dnf_wf_example);
     exact: sigma2_yes_example.
Qed.

Corollary pedf_sigma2_hard_fixed_m_nonvacuous_no m :
  2 <= m ->
  exists pr, prime_supply_core 0 1 phi1 pr
    /\ ~ pedf_feasible
           (rider_encode (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2 ++ nseq (m - 2) u1) m
    /\ ~ pedf_edf_schedulable
           (rider_encode (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2 ++ nseq (m - 2) u1) m.
Proof.
move=> Hm; have [pr Hps] := prime_supply_core_exists 0 1 phi1.
exists pr; split=> //; split=> H; apply: sigma2_no_example.
- by apply/(pedf_sigma2_hard_fixed_m Hm Hps dnf_wf_no).
- by apply/(pedf_sigma2_hard_sched_fixed_m Hm Hps dnf_wf_no).
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print u1.

Check blocker_pad_correct.
Print Assumptions blocker_pad_correct.
Check blocker_strip.
Print Assumptions blocker_strip.
Check feasible_u1_bin.
Print Assumptions feasible_u1_bin.

Check u1_notin_rider_encode.
Print Assumptions u1_notin_rider_encode.
Check rider_encode_constrained.
Print Assumptions rider_encode_constrained.
Check fixed_m_instance_shape.
Print Assumptions fixed_m_instance_shape.

Check pedf_sigma2_hard_fixed_m.
Print Assumptions pedf_sigma2_hard_fixed_m.
Check pedf_sigma2_hard_fixed_m_exists.
Print Assumptions pedf_sigma2_hard_fixed_m_exists.

Check pedf_sigma2_hard_sched_fixed_m.
Print Assumptions pedf_sigma2_hard_sched_fixed_m.
Check pedf_sigma2_hard_sched_fixed_m_exists.
Print Assumptions pedf_sigma2_hard_sched_fixed_m_exists.
Check pedf_sigma2_hard_sched_syn_fixed_m.
Print Assumptions pedf_sigma2_hard_sched_syn_fixed_m.
Check pedf_sigma2_hard_sched_concrete_fixed_m.
Print Assumptions pedf_sigma2_hard_sched_concrete_fixed_m.

Check pedf_sigma2_hard_fixed_m_nonvacuous.
Print Assumptions pedf_sigma2_hard_fixed_m_nonvacuous.
Check pedf_sigma2_hard_fixed_m_nonvacuous_no.
Print Assumptions pedf_sigma2_hard_fixed_m_nonvacuous_no.
