(** * The counting rule

    PAPER: Lemma 15 (the counting rule, [budget0_rule]) and Corollary 4(a)
    ([miss1_forces], [missEmpty_excludes]).

    The setting is a finite compatibility graph with a set [A] of anchors that is
    a clique of size [2k-2], in which every other vertex [w] is compatible with
    all anchors outside a set [miss w]. (The paper calls the other vertices
    free; the comments here also say non-anchor.) A colouring with two colours
    is valid if it has no monochromatic [k]-clique.

    The rule: a colouring [c] is valid iff

      (i)   the anchors split evenly:  [#|A_true| = #|A_false| = k-1];  and
      (ii)  for every colour [b] and every clique [T] of non-anchors, all
            coloured [b]:  [#|T| <= #|A_b :&: \bigcup_(w in T) miss w|].

    For the forward direction, apply validity to the clique
    [T :|: (A_b :\: missU T)]. For the converse, split a monochromatic clique
    [S] into [(S :\: A) :|: (S :&: A)]; the anchor part avoids
    [missU (S :\: A)].

    Nothing here mentions congruences. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §0 Vocabulary, shared with [gadgets.v] *)

Section Vocabulary.

Variable V : finType.
Implicit Types (S T : {set V}) (compat : rel V) (c : V -> bool).

(** A clique of the compatibility relation. Reflexivity is not assumed, so the
    condition [u != v] is explicit, as in [partitioned_scp.v]. *)
Definition clique compat S : Prop :=
  {in S &, forall u v, u != v -> compat u v}.

(** [S] is monochromatic of colour [b]. *)
Definition mono c (b : bool) S : Prop := forall v, v \in S -> c v = b.

(** The anchors of colour [b]. *)
Definition Acol (A : {set V}) c (b : bool) : {set V} := A :&: [set v | c v == b].

(** [missU miss T = ⋃_{w ∈ T} miss w]: the anchors collectively missed by [T]. *)
Definition missU (miss : V -> {set V}) T : {set V} := \bigcup_(w in T) miss w.

Lemma cliqueS compat S T : T \subset S -> clique compat S -> clique compat T.
Proof. by move=> sub cl u v uT vT; apply: cl; apply: (subsetP sub). Qed.

Lemma monoS c b S T : T \subset S -> mono c b S -> mono c b T.
Proof. by move=> sub m v vT; apply: m; apply: (subsetP sub). Qed.

Lemma AcolE (A : {set V}) c b x : (x \in Acol A c b) = (x \in A) && (c x == b).
Proof. by rewrite !inE. Qed.

Lemma Acol_sub (A : {set V}) c b : Acol A c b \subset A.
Proof. exact: subsetIl. Qed.

Lemma Acol_in (A : {set V}) c b x : x \in A -> c x = b -> x \in Acol A c b.
Proof. by move=> xA cx; rewrite AcolE xA cx eqxx. Qed.

(** The two colour classes of the anchors partition them. *)
Lemma card_Acol_sum (A : {set V}) c : #|Acol A c true| + #|Acol A c false| = #|A|.
Proof.
have -> : Acol A c false = A :\: [set v | c v == true].
  by apply/setP=> x; rewrite !inE; case: (c x); rewrite /= ?andbF ?andbT.
exact: cardsID.
Qed.

Lemma missU_sup (miss : V -> {set V}) T w :
  w \in T -> miss w \subset missU miss T.
Proof. by move=> wT; apply/subsetP=> x xw; apply/bigcupP; exists w. Qed.

Lemma missU1 (miss : V -> {set V}) w : missU miss [set w] = miss w.
Proof. by rewrite /missU big_set1. Qed.

Lemma missU2 (miss : V -> {set V}) w1 w2 :
  missU miss [set w1; w2] = miss w1 :|: miss w2.
Proof. by rewrite /missU bigcup_setU !big_set1. Qed.

End Vocabulary.

Arguments clique {V} compat S.
Arguments mono {V} c b S.
Arguments Acol {V} A c b.
Arguments missU {V} miss T.

(** ** §1 The Rule *)

Section BudgetZeroRule.

Variable V : finType.

(** The compatibility relation. For congruences it is
    [compat i j := a i == a j %[mod gcdn (b i) (b j)]]. *)
Variable compat : rel V.
Hypothesis compat_sym : symmetric compat.

(** The anchors, the sets of missed anchors, and the clique size. *)
Variable A : {set V}.
Variable miss : V -> {set V}.
Variable k : nat.

Hypothesis k_gt0 : 0 < k.
Hypothesis A_clique : clique compat A.
Hypothesis A_card : #|A| = 2 * k - 2.

(** Every non-anchor misses only anchors. The proofs below do not need this, since
    the rule intersects with [A_b] anyway. *)
Hypothesis miss_sub : forall w, w \notin A -> miss w \subset A.

(** A non-anchor is compatible with exactly the anchors it does not miss. *)
Hypothesis compat_anchor :
  forall w u, w \notin A -> u \in A -> compat w u = (u \notin miss w).

Variable c : V -> bool.

(** Validity: every monochromatic clique has fewer than [k] vertices. *)
Definition valid : Prop :=
  forall S : {set V}, clique compat S -> {in S &, forall u v, c u = c v} -> #|S| < k.

(** The Rule's inequality, quantified over colours and non-anchor cliques. *)
Definition rule_ineq : Prop :=
  forall (b : bool) (T : {set V}),
    T \subset ~: A -> clique compat T -> mono c b T ->
    #|T| <= #|Acol A c b :&: missU miss T|.

(** *** §1.1 Validity with the colour named *)

Lemma validP :
  valid <-> (forall (b : bool) (S : {set V}), clique compat S -> mono c b S -> #|S| < k).
Proof.
split=> [Hv b S cS mS|Hv S cS eS].
  by apply: Hv => // u v uS vS; rewrite (mS u uS) (mS v vS).
have [->|/set0Pn[x xS]] := eqVneq S set0; first by rewrite cards0.
by apply: (Hv (c x)) => // v vS; apply: eS.
Qed.

(** *** §1.2 The extension clique used in the forward direction

    Given a monochromatic non-anchor clique [T] of colour [b], add every anchor
    of colour [b] that no vertex of [T] misses. *)

Lemma clique_ext (b : bool) (T : {set V}) :
  T \subset ~: A -> clique compat T ->
  clique compat (T :|: (Acol A c b :\: missU miss T)).
Proof.
move=> TA cT u v.
have anchor_of : forall x, x \in Acol A c b :\: missU miss T ->
    (x \in A) /\ (x \notin missU miss T).
  by move=> x; rewrite in_setD AcolE => /andP[xM /andP[xA _]].
have nonanchor_of : forall x, x \in T -> x \notin A.
  by move=> x xT; have := subsetP TA _ xT; rewrite in_setC.
have cross : forall x y, x \in T -> y \in Acol A c b :\: missU miss T -> compat x y.
  move=> x y xT yD; have [yA yM] := anchor_of _ yD.
  rewrite (compat_anchor (nonanchor_of _ xT) yA).
  by apply: contra yM => yx; apply: (subsetP (missU_sup miss xT)).
rewrite !in_setU => /orP[uT|uD] /orP[vT|vD] ne.
- exact: cT.
- exact: cross.
- by rewrite compat_sym; apply: cross.
- have [uA _] := anchor_of _ uD; have [vA _] := anchor_of _ vD.
  exact: A_clique.
Qed.

Lemma card_ext (b : bool) (T : {set V}) :
  T \subset ~: A ->
  #|T :|: (Acol A c b :\: missU miss T)| = #|T| + #|Acol A c b :\: missU miss T|.
Proof.
move=> TA; rewrite cardsU.
suff -> : T :&: (Acol A c b :\: missU miss T) = set0 by rewrite cards0 subn0.
apply/setP=> x; rewrite !inE; apply/negP=> /andP[xT /andP[_ /andP[xA _]]].
by have := subsetP TA _ xT; rewrite in_setC xA.
Qed.

(** *** §1.3 The Rule *)

Theorem budget0_rule :
  valid <->
  [/\ #|Acol A c true| = k - 1,
      #|Acol A c false| = k - 1 &
      rule_ineq].
Proof.
split=> [Hv|[Ht Hf Hr]].
- (* Forward: validity forces the even split and the inequality. *)
  have Hanchor : forall b, #|Acol A c b| <= k - 1.
    move=> b; have := (proj1 validP Hv) b (Acol A c b).
    move=> /(_ (cliqueS (Acol_sub A c b) A_clique)).
    have mb : mono c b (Acol A c b) by move=> v; rewrite AcolE => /andP[_ /eqP].
    by move=> /(_ mb); lia.
  have Hsum := card_Acol_sum A c.
  have Ht : #|Acol A c true| = k - 1 by move: (Hanchor true) (Hanchor false); lia.
  have Hf : #|Acol A c false| = k - 1 by move: (Hanchor true) (Hanchor false); lia.
  have Hb : forall b0 : bool, #|Acol A c b0| = k - 1 by case.
  split; [exact: Ht | exact: Hf |].
  move=> b T TA cT mT.
  (* The extension clique is monochromatic of colour [b] and hence small. *)
  have cS := @clique_ext b T TA cT.
  have mS : mono c b (T :|: (Acol A c b :\: missU miss T)).
    move=> v; rewrite in_setU => /orP[vT|]; first exact: mT.
    by rewrite in_setD AcolE => /andP[_ /andP[_ /eqP]].
  have := (proj1 validP Hv) b _ cS mS; rewrite (@card_ext b T TA).
  have Hsplit := cardsID (missU miss T) (Acol A c b).
  by move: Hsplit; rewrite (Hb b); lia.
- (* Converse: the inequality bounds every monochromatic clique. *)
  have Hb : forall b0 : bool, #|Acol A c b0| = k - 1 by case.
  apply/validP => b S cS mS.
  set T := S :\: A; set B := S :&: A.
  have TA : T \subset ~: A by apply/subsetP=> x; rewrite in_setD in_setC => /andP[->].
  have cT : clique compat T by apply: cliqueS cS; exact: subsetDl.
  have mT : mono c b T by apply: monoS mS; exact: subsetDl.
  have Hineq := Hr b T TA cT mT.
  (* The anchor part of [S] is coloured [b] and misses nothing missed by [T]. *)
  have HB : B \subset Acol A c b :\: missU miss T.
    apply/subsetP=> x; rewrite in_setI => /andP[xS xA].
    rewrite in_setD (Acol_in xA (mS x xS)) andbT.
    apply/negP => /bigcupP[w wT xw].
    have wS : w \in S by move: wT; rewrite in_setD => /andP[_].
    have wA : w \notin A by move: wT; rewrite in_setD => /andP[->].
    have ne : w != x by apply: contraNneq wA => ->.
    by have := cS w x wS xS ne; rewrite (compat_anchor wA xA) xw.
  have Hcard : #|B| + #|Acol A c b :&: missU miss T| <= #|Acol A c b|.
    have := cardsID (missU miss T) (Acol A c b).
    by have := subset_leq_card HB; lia.
  have HS : #|S| = #|B| + #|T| by rewrite /B /T; apply/esym; exact: cardsID.
  by move: Hcard Hineq HS; rewrite (Hb b); lia.
Qed.

(** *** §1.4 Two corollaries

    A non-anchor that misses exactly one anchor has the colour of that anchor. A
    non-anchor that misses no anchor of colour [b] is not coloured [b]. Both are
    the rule at the singleton clique [T = [set w]]. *)

Lemma rule_singleton (b : bool) (w : V) :
  rule_ineq -> w \notin A -> c w = b -> 0 < #|Acol A c b :&: miss w|.
Proof.
move=> Hr wA cw.
have T1 : [set w] \subset ~: A by rewrite sub1set in_setC.
have cT : clique compat [set w] by move=> u v; rewrite !inE => /eqP-> /eqP-> /[!eqxx].
have mT : mono c b [set w] by move=> v; rewrite inE => /eqP->.
by have := Hr b _ T1 cT mT; rewrite missU1 cards1.
Qed.

(** A single missed anchor forces the colour. *)
Corollary miss1_forces (w u : V) :
  valid -> w \notin A -> u \in A -> miss w = [set u] -> c w = c u.
Proof.
move=> Hv wA uA mw; have [_ _ Hr] := proj1 budget0_rule Hv.
have := @rule_singleton (c w) w Hr wA erefl; rewrite mw.
rewrite card_gt0 => /set0Pn[x]; rewrite in_setI AcolE in_set1.
by move=> /andP[/andP[_ /eqP <-] /eqP ->].
Qed.

(** No missed anchor of a colour excludes the colour. *)
Corollary missEmpty_excludes (w : V) (b : bool) :
  valid -> w \notin A -> Acol A c b :&: miss w = set0 -> c w != b.
Proof.
move=> Hv wA e0; have [_ _ Hr] := proj1 budget0_rule Hv.
apply/eqP => cw; have := @rule_singleton b w Hr wA cw.
by rewrite e0 cards0.
Qed.

End BudgetZeroRule.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check budget0_rule.
Print Assumptions budget0_rule.
Print Assumptions miss1_forces.
Print Assumptions missEmpty_excludes.
