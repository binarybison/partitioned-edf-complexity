(** * Correctness of the reduction to PARTITIONED-SCP and to partitioned EDF

    PAPER: Theorem 11(i) and (iii) ([strong_pscp_hard]; [encodeA_wf], [kk_gt1],
    [K_le_size_encodeA]), and its composition with Theorem 10.

    For every well-formed formula ([dnf_wf]) and every prime supply with
    [prime_supply_core]:

    - [strong_pscp_hard]: the congruences [encodeA] form a yes-instance of
      PARTITIONED-SCP on two parts iff the formula is true;
    - [pedf_sigma2_hard]: the task system [rider_encode (encodeA ...) (kk ...) 2]
      is partitioned-feasible on two processors, in the sense of the demand
      criterion, iff the formula is true.

    The steps are: the formula is true iff the graph has a valid colouring
    ([colouring.v]); iff the graph, as an instance of GENERALIZED GRAPH COLORING,
    is a yes-instance (§2); iff the congruences are a yes-instance of
    PARTITIONED-SCP ([partitioned_scp.v], with [pool.realization]); iff the task
    system is feasible ([pedf_rider_reduction.v]). *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import partitioned_scp pscp_crt
  pscp_link pedf_rider_reduction pedf_sigma2_capstone.
From PartitionedEDF.strong_pscp Require Import source graph pool budget0_rule
  forced colouring.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 The graph without loops

    [partitioned_scp.v] is stated for an irreflexive edge relation, while
    [intended] is reflexive. [Eoff] is [intended] off the diagonal. *)

Definition Eoff (nx ny : nat) (phi : dnf) : rel 'I_(NV nx ny phi) :=
  fun i j => (i != j) && intended nx ny phi i j.
Arguments Eoff : clear implicits.

Lemma Eoff_sym nx ny phi : symmetric (Eoff nx ny phi).
Proof. by move=> i j; rewrite /Eoff (@intended_sym nx ny phi i j) (eq_sym i j). Qed.

Lemma Eoff_irr nx ny phi : irreflexive (Eoff nx ny phi).
Proof. by move=> i; rewrite /Eoff eqxx. Qed.

Lemma Eoff_off nx ny phi (i j : 'I_(NV nx ny phi)) :
  i != j -> Eoff nx ny phi i j = intended nx ny phi i j.
Proof. by move=> ne; rewrite /Eoff ne. Qed.

(** The cliques of [Eoff] are the cliques of [intended]. *)
Lemma clique_EoffP nx ny phi (S : {set 'I_(NV nx ny phi)}) :
  partitioned_scp.clique (Eoff nx ny phi) S <-> clique (intended nx ny phi) S.
Proof.
split=> H u v uS vS ne.
- by rewrite -(Eoff_off ne); exact: (H u v uS vS ne).
- by rewrite (Eoff_off ne); exact: (H u v uS vS ne).
Qed.

(** ** §2 Valid colourings and GENERALIZED GRAPH COLORING

    [valid] says that every monochromatic clique has fewer than [k] vertices,
    [ggc_yes] that no colour class contains a clique of exactly [k]. They agree
    because a clique with at least [k] vertices contains one with exactly [k]. *)

Lemma valid_ggc nx ny phi :
  (exists c : 'I_(NV nx ny phi) -> bool, valid (intended nx ny phi) (kk nx ny phi) c)
  <-> ggc_yes (Eoff nx ny phi) (kk nx ny phi).
Proof.
split.
- move=> [c Hv]; exists [set i | c i]; split.
  + move=> [S /andP[Ssub /eqP Sk] Scl].
    have hcl : clique (intended nx ny phi) S by apply/clique_EoffP.
    have hmono : forall u, u \in S -> c u = true.
      by move=> u uS; move: (subsetP Ssub u uS); rewrite inE.
    have heq : {in S &, forall u v, c u = c v}.
      by move=> u v uS vS; rewrite (hmono u uS) (hmono v vS).
    by move: (Hv S hcl heq); rewrite Sk ltnn.
  + move=> [S /andP[Ssub /eqP Sk] Scl].
    have hcl : clique (intended nx ny phi) S by apply/clique_EoffP.
    have hmono : forall u, u \in S -> c u = false.
      move=> u uS; move: (subsetP Ssub u uS); rewrite !inE.
      by case: (c u).
    have heq : {in S &, forall u v, c u = c v}.
      by move=> u v uS vS; rewrite (hmono u uS) (hmono v vS).
    by move: (Hv S hcl heq); rewrite Sk ltnn.
- move=> [cs [H1 H2]]; exists (fun i => i \in cs).
  apply/(@validP _ (intended nx ny phi) (kk nx ny phi) (kk_gt0 nx ny phi)).
  move=> b S Scl Smono; rewrite ltnNge; apply/negP => hk.
  have [S' /andP[S'sub /eqP S'k] _] := subset_of_card hk.
  have hcl' : partitioned_scp.clique (Eoff nx ny phi) S'.
    by apply/clique_EoffP; exact: (cliqueS S'sub Scl).
  have hsub : forall u, u \in S' -> u \in S := fun u uS' => subsetP S'sub u uS'.
  case: b Smono => Smono.
  + apply: H1; exists S'; last exact: hcl'.
    rewrite S'k eqxx andbT; apply/subsetP => u uS'.
    exact: (Smono u (hsub u uS')).
  + apply: H2; exists S'; last exact: hcl'.
    rewrite S'k eqxx andbT; apply/subsetP => u uS'.
    by rewrite inE (Smono u (hsub u uS')).
Qed.

(** ** §3 The constructed instance

    [encodeA] is the list of congruences, in the order of the vertices. *)

Definition encodeA (nx ny : nat) (phi : dnf) (pr : pname -> nat)
  : seq (nat * nat) :=
  [seq (av nx ny phi pr i, bv nx ny phi pr i) | i <- enum 'I_(NV nx ny phi)].

Lemma size_encodeA nx ny phi pr : size (encodeA nx ny phi pr) = NV nx ny phi.
Proof. by rewrite /encodeA size_map size_enum_ord. Qed.

(** It is the list [Aseq av bv setT] of [pscp_link.v]. *)
Lemma AseqT_encodeA nx ny phi pr :
  Aseq (av nx ny phi pr) (bv nx ny phi pr) [set: 'I_(NV nx ny phi)]
  = encodeA nx ny phi pr.
Proof. by rewrite /Aseq /encodeA enum_setT enumT. Qed.

(** [k] is at most the number of congruences: there are [2k-2] anchors and
    [k >= 2]. *)
Lemma kk_le_NV nx ny phi : kk nx ny phi <= NV nx ny phi.
Proof.
have hA : #|Anch nx ny phi| <= #|'I_(NV nx ny phi)| := max_card _.
rewrite card_ord Anch_card in hA.
have h1 := kk_gt1 nx ny phi.
lia.
Qed.

(** ** §4 The reduction *)

Section Reduction.

Variables (nx ny : nat) (phi : dnf) (pr : pname -> nat).
Hypothesis ps : prime_supply_core nx ny phi pr.
Hypothesis wf : dnf_wf nx ny phi.

Local Notation N := (NV nx ny phi).
Local Notation A := (av nx ny phi pr).
Local Notation B := (bv nx ny phi pr).
Local Notation K := (kk nx ny phi).

(** *** §4.1 The premises of [ggc_iff_partitioned_scp] *)

(** Off the diagonal, the compatibility graph of the congruences is [Eoff]. *)
Lemma Hcompat_realized (i j : 'I_N) : i != j -> compat A B i j = Eoff nx ny phi i j.
Proof. by move=> ne; rewrite /compat (realization ps wf i j) (Eoff_off ne). Qed.

(** The moduli are positive, as the Chinese remainder theorem requires. *)
Lemma bv_pos (i : 'I_N) : 0 < B i.
Proof. exact: (bv_gt0 i ps). Qed.

Lemma av_ltn (i : 'I_N) : A i < B i.
Proof. exact: (av_lt i ps). Qed.

Lemma gen_crt_realized (S : {set 'I_N}) :
  cosolvable A B S <-> pairwise_compat A B S.
Proof.
have [Hf Hb] := @gen_crt_general N A B S bv_pos.
split.
- by move=> Hco i j iS jS; exact: (Hf Hco i j iS jS).
- by move=> Hpw; apply: Hb => i j iS jS; exact: (Hpw i j iS jS).
Qed.

(** *** §4.2 The chain of equivalences *)

(** From colourings to congruences on vertex sets. *)
Lemma ggc_pscp2 : ggc_yes (Eoff nx ny phi) K <-> partitioned_scp_yes2 A B K.
Proof. exact: (@ggc_iff_partitioned_scp N (Eoff nx ny phi) A B Hcompat_realized gen_crt_realized K). Qed.

(** From vertex sets to lists, by [pscp_link.v]. *)
Lemma pscp2_seq :
  partitioned_scp_yes2 A B K
  <-> (exists c : {set 'I_N},
         ~ scp_yes (Aseq A B c) K /\ ~ scp_yes (Aseq A B (~: c)) K).
Proof.
have VK : forall U : {set 'I_N}, vscp A B U K <-> scp_yes (Aseq A B U) K.
  move=> U; have [Hf Hb] := @vscp_iff_scp_yes N A B U K av_ltn.
  by split=> [Hv|Hs]; [exact: (Hf Hv) | exact: (Hb Hs)].
by split=> -[c [H1 H2]]; exists c; split=> H;
   [apply: H1 | apply: H2 | apply: H1 | apply: H2]; apply/VK.
Qed.

(** From a set and its complement to a partition of the list [encodeA]. *)
Lemma seq_pscp_encodeA :
  (exists c : {set 'I_N},
      ~ scp_yes (Aseq A B c) K /\ ~ scp_yes (Aseq A B (~: c)) K)
  <-> partitioned_scp_yes (encodeA nx ny phi pr) K 2.
Proof. by rewrite -AseqT_encodeA; exact: (@pscp2_finset_seq N A B K). Qed.

(** *** §4.3 PARTITIONED-SCP *)

Theorem strong_pscp_hard_sec :
  partitioned_scp_yes (encodeA nx ny phi pr) K 2 <-> sigma2_yes nx ny phi.
Proof.
have E1 := seq_pscp_encodeA.
have E2 := pscp2_seq.
have E3 := ggc_pscp2.
have E4 := valid_ggc nx ny phi.
have E5 := colouring_iff_gen nx ny phi.
split=> H.
- exact: (iffLR E5 (iffRL E4 (iffRL E3 (iffRL E2 (iffRL E1 H))))).
- exact: (iffLR E1 (iffLR E2 (iffLR E3 (iffLR E4 (iffRL E5 H))))).
Qed.

(** *** §4.4 The premises of [pedf_rider_correct] *)

(** Every congruence of [encodeA] has [a < b]. *)
Lemma encodeA_wf :
  forall ab, ab \in encodeA nx ny phi pr -> 0 < ab.2 /\ ab.1 < ab.2.
Proof.
move=> ab /mapP[i _ ->] /=.
by split; [exact: bv_pos | exact: av_ltn].
Qed.

(** [k] is at most the number of congruences. *)
Lemma K_le_size_encodeA : K <= size (encodeA nx ny phi pr).
Proof. by rewrite size_encodeA; exact: kk_le_NV. Qed.

(** *** §4.5 Partitioned EDF *)

Theorem pedf_sigma2_hard_sec :
  pedf_feasible (rider_encode (encodeA nx ny phi pr) K 2) 2
  <-> sigma2_yes nx ny phi.
Proof.
apply: (iff_trans _ strong_pscp_hard_sec).
apply: pedf_rider_correct.
- exact: encodeA_wf.
- exact: kk_gt1.
- exact: K_le_size_encodeA.
- by [].
Qed.

End Reduction.

(** ** §5 The theorems *)

Theorem strong_pscp_hard nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (partitioned_scp_yes (encodeA nx ny phi pr) (kk nx ny phi) 2
   <-> sigma2_yes nx ny phi).
Proof. exact: strong_pscp_hard_sec. Qed.

Theorem pedf_sigma2_hard nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  (pedf_feasible (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
   <-> sigma2_yes nx ny phi).
Proof. exact: pedf_sigma2_hard_sec. Qed.

(** *** §5.1 Correctness together with the modulus bound

    The bound needs the full supply [prime_supply_spec]; correctness needs only
    the core. *)

Theorem strong_pscp_hard_poly nx ny phi pr :
  prime_supply_spec nx ny phi pr -> dnf_wf nx ny phi ->
  (partitioned_scp_yes (encodeA nx ny phi pr) (kk nx ny phi) 2
   <-> sigma2_yes nx ny phi)
  /\ (forall i, bv nx ny phi pr i
                <= (pool_size nx ny phi * (pool_size nx ny phi).*2) ^ 7).
Proof.
move=> ps wf; split; first exact: (strong_pscp_hard (prime_supply_coreW ps) wf).
by move=> i; exact: bv_poly ps.
Qed.

(** ** §6 Both answers occur

    The graph of [phi0 = y ∨ ¬y] is a yes-instance of GENERALIZED GRAPH COLORING
    and that of [phi1 = y ∨ y] is not. [supply.v] gives the same for the two
    theorems above. *)

Corollary ggc_both_answers :
  ggc_yes (Eoff 0 1 phi0) (kk 0 1 phi0)
  /\ ~ ggc_yes (Eoff 0 1 phi1) (kk 0 1 phi1).
Proof.
have [Hyes Hno] := valid_both_answers.
split; first exact: (iffLR (valid_ggc 0 1 phi0) Hyes).
by move=> H; apply: Hno; exact: (iffRL (valid_ggc 0 1 phi1) H).
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check strong_pscp_hard.
Print Assumptions strong_pscp_hard.

Check pedf_sigma2_hard.
Print Assumptions pedf_sigma2_hard.

Check strong_pscp_hard_poly.
Print Assumptions strong_pscp_hard_poly.

Check clique_EoffP.
Print Assumptions clique_EoffP.
Check valid_ggc.
Print Assumptions valid_ggc.
Check kk_le_NV.
Print Assumptions kk_le_NV.
Check ggc_both_answers.
Print Assumptions ggc_both_answers.
