(** * GENERALIZED GRAPH COLORING and partitioned EDF, instance by instance

    §1 and §2 relate two formulations of PARTITIONED-SCP on two parts: a set of
    vertices and its complement ([partitioned_scp.v]), and a two-way partition
    of a list of congruences ([partitioned_scp_yes] of
    [pedf_rider_reduction.v]). Different vertices may carry equal congruences,
    so a partition of the list has to be pulled back to a partition of the
    indices; [perm_cat_map_split] does this. [strong_pscp/hardness.v] uses the
    result, [pscp2_finset_seq].

    §3 composes the RTSS 2021 reduction ([partitioned_scp_complete.v]) with
    [pedf_rider_correct]. The result is an equivalence of instances, not a
    hardness proof; see the header of §3. The strong hardness theorem of the
    paper does not use §3. *)

From mathcomp Require Import boot order.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import partitioned_scp
  pscp_construction pscp_crt pscp_link partitioned_scp_complete
  pedf_rider_reduction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 Splitting a multiset along a map *)

(** Any 2-partition (up to permutation) of the multiset [map f s] is induced by a
    2-partition of the index list [s]. Each element of [p1] is matched to one
    occurrence of a preimage, which is then removed from [s]. *)
Lemma perm_cat_map_split (T1 T2 : eqType) (f : T1 -> T2)
    (p1 p2 : seq T2) (s : seq T1) :
  perm_eq (p1 ++ p2) (map f s) ->
  exists s1 s2 : seq T1,
    [/\ perm_eq s (s1 ++ s2), perm_eq p1 (map f s1) & perm_eq p2 (map f s2)].
Proof.
elim: p1 s => [|y p1 IH] s /= P.
- exists [::], s; split.
  + exact: perm_refl.
  + exact: perm_refl.
  + exact: P.
- have Hy : y \in map f s by rewrite -(perm_mem P) mem_head.
  have [x xs fx] := mapP Hy.
  have Ps : perm_eq (map f s) (y :: map f (rem x s)).
    by rewrite fx -map_cons; apply/perm_map/perm_to_rem.
  have {}P : perm_eq (p1 ++ p2) (map f (rem x s)).
    by move: (perm_trans P Ps); rewrite perm_cons.
  have [s1 [s2 [Q0 Q1 Q2]]] := IH _ P.
  exists (x :: s1), s2; split=> //.
  + apply: (perm_trans (perm_to_rem xs)).
    by rewrite cat_cons perm_cons.
  + by rewrite /= -fx perm_cons.
Qed.

(** [scp_hits] is invariant under permutation of the instance, ... *)
Lemma scp_hits_perm (A1 A2 : seq (nat * nat)) (x : nat) :
  perm_eq A1 A2 -> scp_hits A1 x = scp_hits A2 x.
Proof. by move=> /permP P; rewrite /scp_hits P. Qed.

(** ... and so is [scp_yes]. *)
Lemma scp_yes_perm (A1 A2 : seq (nat * nat)) (k : nat) :
  perm_eq A1 A2 -> (scp_yes A1 k <-> scp_yes A2 k).
Proof.
by move=> P; split=> -[x Hx]; exists x; move: Hx; rewrite (scp_hits_perm x P).
Qed.

(** ** §2 The two formulations of PARTITIONED-SCP agree at m = 2 *)

(** A set and its complement together enumerate the full index list. *)
Lemma enum_setC_perm (T : finType) (c : {set T}) :
  perm_eq (enum c ++ enum (~: c)) (enum [set: T]).
Proof.
apply: uniq_perm; last by move=> i; rewrite mem_cat !mem_enum !inE orbN.
- rewrite cat_uniq !enum_uniq andbT /=.
  apply/hasPn => i Hi; move: Hi.
  by rewrite !mem_enum inE.
- exact: enum_uniq.
Qed.

(** Conversely, any 2-partition of [enum setT] is, up to permutation, the
    enumeration of a set and its complement. *)
Lemma perm_enumT_split (T : finType) (s1 s2 : seq T) :
  perm_eq (enum [set: T]) (s1 ++ s2) ->
  perm_eq (enum [set x in s1]) s1 /\ perm_eq (enum (~: [set x in s1])) s2.
Proof.
move=> P.
have Hu : uniq (s1 ++ s2) by rewrite -(perm_uniq P) enum_uniq.
have Hmem : forall i, (i \in s1) || (i \in s2).
  by move=> i; rewrite -mem_cat -(perm_mem P) mem_enum inE.
move: Hu; rewrite cat_uniq => /and3P[U1 /hasPn Hdis U2].
split.
- apply: uniq_perm => // [|i]; first exact: enum_uniq.
  by rewrite mem_enum inE.
- apply: uniq_perm => // [|i]; first exact: enum_uniq.
  rewrite mem_enum !inE; apply/idP/idP => [Hn|Hi2].
  + by have := Hmem i; rewrite (negbTE Hn).
  + by apply: Hdis.
Qed.

(** Some set [c] of vertices has neither [c] nor its complement in SCP iff the
    list [Aseq a bb setT] is a yes-instance of [partitioned_scp_yes] at m = 2. *)
Lemma pscp2_finset_seq (n : nat) (a bb : 'I_n -> nat) (k : nat) :
  (exists c : {set 'I_n},
      ~ scp_yes (Aseq a bb c) k /\ ~ scp_yes (Aseq a bb (~: c)) k)
  <-> partitioned_scp_yes (Aseq a bb setT) k 2.
Proof.
split.
- move=> [c [Hc HcC]].
  exists [:: Aseq a bb c; Aseq a bb (~: c)]; split.
  + rewrite /= cats0 /Aseq -map_cat.
    exact/perm_map/enum_setC_perm.
  + by [].
  + by move=> p; rewrite !inE => /orP[/eqP -> | /eqP ->].
- move=> [parts [Pperm Psize Pno]].
  case: parts Psize Pperm Pno => [|p1 [|p2 [|p3 parts]]] // _ Pperm Pno.
  move: Pperm; rewrite /= cats0 {1}/Aseq => /perm_cat_map_split.
  move=> [s1 [s2 [Q0 Q1 Q2]]].
  have [R1 R2] := perm_enumT_split Q0.
  have Hp1 : perm_eq p1 (Aseq a bb [set x in s1]).
    rewrite /Aseq; apply: (perm_trans Q1); apply: perm_map.
    by rewrite perm_sym.
  have Hp2 : perm_eq p2 (Aseq a bb (~: [set x in s1])).
    rewrite /Aseq; apply: (perm_trans Q2); apply: perm_map.
    by rewrite perm_sym.
  exists [set x in s1]; split=> Hyes.
  + by apply: (Pno p1 (mem_head _ _)); apply/(scp_yes_perm k Hp1).
  + apply: (Pno p2); first by rewrite in_cons mem_head orbT.
    by apply/(scp_yes_perm k Hp2).
Qed.

Print Assumptions perm_cat_map_split.
Print Assumptions scp_hits_perm.
Print Assumptions scp_yes_perm.
Print Assumptions enum_setC_perm.
Print Assumptions perm_enumT_split.
Print Assumptions pscp2_finset_seq.

(** ** §3 GENERALIZED GRAPH COLORING and partitioned EDF

    For a graph [E] on [n] vertices and [1 < k <= n], [ggc_yes E k] holds iff the
    task system [rider_encode (Aseq a bb setT) k 2], built from the congruences
    of the RTSS 2021 construction, is partitioned-feasible on two processors.

    This is not a hardness result. The task system has [Σ_i b_i] tasks, and
    [b i = ∏_(j ≠ i) p i j] is a product of [n-1] distinct primes, so its size is
    exponential in [n]. Strong hardness needs polynomially bounded moduli, which
    the construction in [strong_pscp/] provides.

    The premises are the graph with its symmetry, and a supply of distinct
    primes, one per pair of vertices. *)

Section Sigma2Hard.

(** A graph on [n] vertices, given by a symmetric edge relation. *)
Variable n : nat.
Variable E : rel 'I_n.
Hypothesis Esym : symmetric E.

(** Distinct primes, one per unordered pair of vertices. *)
Variable p : 'I_n -> 'I_n -> nat.
Hypothesis p_prime : forall i j, i != j -> prime (p i j).
Hypothesis p_sym   : forall i j, p i j = p j i.
Hypothesis p_inj   : forall i x j y, i != x -> j != y -> p i x = p j y ->
                     (i == j) && (x == y) || (i == y) && (x == j).

(** For each vertex [i] the system [x ≡ r E i j (mod p i j)], [j ≠ i], has a
    solution below [b p i]. The moduli are distinct primes, hence pairwise
    coprime, so [pscp_crt.crt_seq] applies; the modulus at [j = i] is set to
    [1]. Reducing the solution mod [b p i] keeps every residue. *)
Lemma crt_solve_from_primes :
  exists a : 'I_n -> nat,
    (forall i, a i < b p i) /\
    (forall i j, i != j -> a i %% p i j = r E i j).
Proof.
have b_gt0 i : 0 < b p i.
  rewrite /b; apply: prodn_cond_gt0 => x xi.
  by apply/prime_gt0/p_prime; rewrite eq_sym.
have r_lt i j : i != j -> r E i j < p i j.
  move=> ij; apply: leq_ltn_trans (prime_gt1 (p_prime ij)).
  by rewrite /r; case: ifP => //; case: ifP.
have key i : exists ai : nat,
    ai < b p i /\ (forall j, i != j -> ai %% p i j = r E i j).
  have m_gt0 (x : 'I_n) : 0 < (if x == i then 1 else p i x).
    have [_|xi] := eqVneq x i => //.
    by apply/prime_gt0/p_prime; rewrite eq_sym.
  have compat (x y : 'I_n) :
      r E i x == r E i y
        %[mod gcdn (if x == i then 1 else p i x) (if y == i then 1 else p i y)].
    have [_|xi] := eqVneq x i; first by rewrite gcd1n !modn1.
    have [_|yi] := eqVneq y i; first by rewrite gcdn1 !modn1.
    have [->|xy] := eqVneq x y; first by [].
    have ix : i != x by rewrite eq_sym.
    have iy : i != y by rewrite eq_sym.
    have cop : coprime (p i x) (p i y).
      rewrite (prime_coprime _ (p_prime ix)).
      rewrite (dvdn_prime2 (p_prime ix) (p_prime iy)).
      apply/negP => /eqP epq.
      case/orP: (p_inj ix iy epq) => /andP[_ /eqP e].
      - by rewrite e eqxx in xy.
      - by rewrite e eqxx in xi.
    by move: cop; rewrite /coprime => /eqP ->; rewrite !modn1.
  have [x0 Hx0] := @crt_seq _ (fun x : 'I_n => r E i x)
      (fun x : 'I_n => if x == i then 1 else p i x) (ord_enum n)
      m_gt0 (fun x y _ _ => compat x y).
  exists (x0 %% b p i); split; first by rewrite ltn_mod b_gt0.
  move=> j ij.
  have ji : j != i by rewrite eq_sym.
  have dvd : p i j %| b p i by rewrite (b_split p ij) dvdn_mulr.
  rewrite (modn_dvdm x0 dvd).
  have := Hx0 j (mem_ord_enum j).
  rewrite (negbTE ji) => /eqP ->.
  by rewrite modn_small ?r_lt.
have [a Ha] := fin_all_exists key.
by exists a; split=> [i|i j ij]; [case: (Ha i) | case: (Ha i) => _ /(_ j ij)].
Qed.

(** There is one congruence per vertex. *)
Lemma size_AseqT (a bb : 'I_n -> nat) : size (Aseq a bb setT) = n.
Proof. by rewrite /Aseq size_map -cardE cardsT card_ord. Qed.

(** The equivalence, by [thm2_complete], then [pscp2_finset_seq], then
    [pedf_rider_correct]. *)
Theorem ggc_iff_pedf_rider_m2 (k : nat) :
  1 < k -> k <= n ->
  exists a bb : 'I_n -> nat,
    (forall i, a i < bb i) /\
    (ggc_yes E k <-> pedf_feasible (rider_encode (Aseq a bb setT) k 2) 2).
Proof.
move=> Hk Hkn.
have [a [bb [Hab Hiff]]] :=
  thm2_complete Esym p_prime p_sym p_inj crt_solve_from_primes k.
exists a, bb; split=> //.
have Hpairs : forall ab, ab \in Aseq a bb setT -> 0 < ab.2 /\ ab.1 < ab.2.
  move=> ab; rewrite /Aseq => /mapP[i _ ->] /=.
  by split; [apply: leq_ltn_trans (leq0n (a i)) (Hab i) | exact: Hab].
have Hks : k <= size (Aseq a bb setT) by rewrite size_AseqT.
apply: (iff_trans Hiff).
apply: (iff_trans (pscp2_finset_seq a bb k)).
exact: (iff_sym (pedf_rider_correct (m:=2) Hpairs Hk Hks isT)).
Qed.

End Sigma2Hard.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check crt_solve_from_primes.
Print Assumptions crt_solve_from_primes.
Check ggc_iff_pedf_rider_m2.
Print Assumptions ggc_iff_pedf_rider_m2.
