(** * SCP over vertex sets and over lists of congruences

    [partitioned_scp.v] states SCP over a set of vertices ([vscp]),
    [scp_reduction.v] over a list of pairs ([scp_yes]). The two agree if the
    residues are reduced, [a i < b i]. This is necessary: [vscp] compares
    [x %% b i] with [a i %% b i], and [scp_hits] compares it with [a i]. *)
From mathcomp Require Import boot order.
From PartitionedEDF.uniprocessor Require Import scp_reduction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section SeqLink.
Variable n : nat.
Variable a b : 'I_n -> nat.

Definition Aseq (U : {set 'I_n}) : seq (nat * nat) := [seq (a i, b i) | i <- enum U].

(** [scp_hits] over the list of congruences is the cardinality of the set of
    satisfied ones. *)
Lemma scp_hits_Aseq (U : {set 'I_n}) (x : nat) :
  scp_hits (Aseq U) x = #|[set i in U | x %% b i == a i]|.
Proof.
by rewrite /scp_hits /Aseq count_map -sum1_count big_enum_cond sum1dep_card.
Qed.

(** Every cardinality [k ≤ #|H|] is realized by some subset of [H]. *)
Lemma subset_of_card (H : {set 'I_n}) k :
  k <= #|H| -> exists2 S : {set 'I_n}, (S \subset H) && (#|S| == k) & True.
Proof.
elim: k H => [|k IH] H Hk.
- exists set0; last by [].
  by apply/andP; split; [exact: sub0set | rewrite cards0].
- have H0 : 0 < #|H| by apply: leq_trans Hk.
  move/card_gt0P: H0 => [i iH].
  have Hk' : k <= #|H :\ i| by move: Hk; rewrite (cardsD1 i H) iH add1n ltnS.
  case: (IH _ Hk') => S /andP[SH' /eqP Sk] _.
  have iNS : i \notin S.
    apply/negP => iS; move/subsetP: SH' => /(_ i iS).
    by rewrite !inE eqxx.
  exists (i |: S); last by [].
  apply/andP; split.
  + rewrite subUset sub1set iH /=.
    by apply: (subset_trans SH'); exact: subsetDl.
  + by rewrite cardsU1 iNS /= add1n Sk.
Qed.

(** The two formulations of SCP agree. *)
Lemma vscp_iff_scp_yes (U : {set 'I_n}) (k : nat) :
  (forall i, a i < b i) ->
  (exists2 S : {set 'I_n}, (S \subset U) && (#|S| == k)
       & exists x, forall i, i \in S -> x == a i %[mod b i])
  <-> scp_yes (Aseq U) k.
Proof.
move=> Hab; split.
- case=> S /andP[SU /eqP Sk] [x Hx].
  exists x; rewrite scp_hits_Aseq -Sk.
  apply: subset_leq_card; apply/subsetP => i iS.
  rewrite inE.
  have iU : i \in U by move/subsetP: SU; apply.
  rewrite iU /=.
  by move: (Hx i iS); rewrite (modn_small (Hab i)).
- case=> x; rewrite scp_hits_Aseq => Hk.
  have [S /andP[SH /eqP Sk] _] := subset_of_card Hk.
  exists S.
  + apply/andP; split; last by rewrite Sk eqxx.
    apply: (subset_trans SH); apply/subsetP => i.
    by rewrite inE => /andP[iU _].
  + exists x => i iS.
    have iH : i \in [set i0 in U | x %% b i0 == a i0] by move/subsetP: SH; apply.
    move: iH; rewrite inE => /andP[_ Hxi].
    by rewrite (modn_small (Hab i)).
Qed.

End SeqLink.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check vscp_iff_scp_yes.
Print Assumptions vscp_iff_scp_yes.
Print Assumptions subset_of_card.
