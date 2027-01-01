(** * The two gadgets

    PAPER: Lemma 16 (must-equal gadget, [eq_gadget]) and Lemma 17
    (pair-splitting gadget, [pair_gadget], [pair_gadget_unique]).

      - The must-equal gadget [z_u -- y -- z_v] with [miss z_u = {u}],
        [miss y = {u,v}], [miss z_v = {v}] can be coloured in accordance with
        the counting rule iff [u] and [v] have the same colour.

      - The pair-splitting gadget on [z, z', w, w', w̃, w̃'] over the variable
        anchors [γ⁰, γ¹] and two reference anchors [π], [ρ] of different colours
        can be so coloured iff [γ⁰] and [γ¹] have different colours, and then the
        colouring is unique.

    Both are proved by finite case analysis in the setting of [budget0_rule.v].
    [local_ok G c] is the inequality of the rule for every clique of vertices of
    the gadget [G].

    Two tools shorten the case analyses. [bipartite_le2]: a clique inside the
    union of two independent sets has at most two vertices; both gadget graphs
    are bipartite. [local_ok_pairs]: with cliques of at most two vertices,
    [local_ok] is one condition on single vertices and one on pairs. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.strong_pscp Require Import budget0_rule.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Gadgets.

Variable V : finType.
Variable compat : rel V.
Hypothesis compat_sym : symmetric compat.
Variable A : {set V}.
Variable miss : V -> {set V}.

(** ** §1 Independent sets and the bipartite clique bound *)

Definition indep (P : {set V}) : Prop :=
  {in P &, forall x y, x != y -> ~~ compat x y}.

Lemma indep1 (x : V) : indep [set x].
Proof. by move=> a b /set1P-> /set1P-> /negP[]; apply/eqP. Qed.

Lemma indep2 (x1 x2 : V) : ~~ compat x1 x2 -> indep [set x1; x2].
Proof.
move=> H12 a b; rewrite !inE => /orP[/eqP->|/eqP->] /orP[/eqP->|/eqP->] ne;
  try by rewrite eqxx in ne.
- exact: H12.
- by rewrite compat_sym.
Qed.

Lemma indep3 (x1 x2 x3 : V) :
  ~~ compat x1 x2 -> ~~ compat x1 x3 -> ~~ compat x2 x3 -> indep [set x1; x2; x3].
Proof.
move=> H12 H13 H23 a b; rewrite !inE.
move=> /orP[/orP[/eqP->|/eqP->]|/eqP->] /orP[/orP[/eqP->|/eqP->]|/eqP->] ne;
  try by rewrite eqxx in ne.
- exact: H12.
- exact: H13.
- by rewrite compat_sym.
- exact: H23.
- by rewrite compat_sym.
- by rewrite compat_sym.
Qed.

Lemma indep_le1 (P T : {set V}) : indep P -> clique compat T -> #|T :&: P| <= 1.
Proof.
move=> iP cT; apply/card_le1_eqP => x y; rewrite !in_setI.
move=> /andP[xT xP] /andP[yT yP]; apply/eqP; apply: contraT => ne.
by have := iP y x yP xP ne; rewrite (cT y x yT xT ne).
Qed.

Lemma bipartite_le2 (P Q T : {set V}) :
  indep P -> indep Q -> T \subset P :|: Q -> clique compat T -> #|T| <= 2.
Proof.
move=> iP iQ TPQ cT.
have -> : T = (T :&: P) :|: (T :&: Q) by rewrite -setIUr; apply/esym/setIidPl.
have := indep_le1 iP cT; have := indep_le1 iQ cT.
by rewrite cardsU; lia.
Qed.

(** ** §2 The rule restricted to a gadget *)

(** The inequality of the rule, for cliques inside a gadget [G]. *)
Definition local_ok (G : {set V}) (cc : V -> bool) : Prop :=
  forall (b : bool) (T : {set V}),
    T \subset G -> clique compat T -> mono cc b T ->
    #|T| <= #|Acol A cc b :&: missU miss T|.

Lemma clique1 (x : V) : clique compat [set x].
Proof. by move=> a b /set1P-> /set1P-> /negP[]; apply/eqP. Qed.

Lemma mono1 (cc : V -> bool) (x : V) : mono cc (cc x) [set x].
Proof. by move=> t /set1P->. Qed.

Lemma clique2 (x1 x2 : V) : compat x1 x2 -> clique compat [set x1; x2].
Proof.
move=> H12 a b; rewrite !inE => /orP[/eqP->|/eqP->] /orP[/eqP->|/eqP->] ne;
  try by rewrite eqxx in ne.
- exact: H12.
- by rewrite compat_sym.
Qed.

Lemma mono2 (cc : V -> bool) (b : bool) (x1 x2 : V) :
  cc x1 = b -> cc x2 = b -> mono cc b [set x1; x2].
Proof. by move=> c1 c2 t; rewrite !inE => /orP[/eqP->|/eqP->]. Qed.

(** *** Bounds on the number of anchors [A_b :&: X] *)

Lemma AcolI_gt0 (cc : V -> bool) (b : bool) (X : {set V}) (t : V) :
  t \in A -> cc t = b -> t \in X -> 0 < #|Acol A cc b :&: X|.
Proof.
move=> tA ct tX; rewrite card_gt0; apply/set0Pn; exists t.
by rewrite in_setI tX andbT; apply: Acol_in.
Qed.

Lemma AcolI_ge2 (cc : V -> bool) (b : bool) (X : {set V}) (t1 t2 : V) :
  t1 \in A -> t2 \in A -> t1 != t2 -> cc t1 = b -> cc t2 = b ->
  t1 \in X -> t2 \in X -> 2 <= #|Acol A cc b :&: X|.
Proof.
move=> t1A t2A ne c1 c2 t1X t2X.
have sub : [set t1; t2] \subset Acol A cc b :&: X.
  apply/subsetP=> x /set2P[->|->];
    by rewrite in_setI ?t1X ?t2X andbT; apply: Acol_in.
by have := subset_leq_card sub; rewrite cards2 ne.
Qed.

(** If every element of [X] is either [t] or of the other colour, the size is at
    most 1. *)
Lemma AcolI_le1 (cc : V -> bool) (b : bool) (X : {set V}) (t : V) :
  X \subset t |: [set x | cc x != b] -> #|Acol A cc b :&: X| <= 1.
Proof.
move=> sub; have sub1 : Acol A cc b :&: X \subset [set t].
  apply/subsetP=> x; rewrite in_setI AcolE in_set1 => /andP[/andP[_ /eqP cx] xX].
  by have := subsetP sub x xX; rewrite !inE cx eqxx orbF.
by have := subset_leq_card sub1; rewrite cards1.
Qed.

(** With cliques of size at most two, [local_ok] has only two obligations. *)
Lemma local_ok_pairs (G : {set V}) (cc : V -> bool) :
  (forall T : {set V}, T \subset G -> clique compat T -> #|T| <= 2) ->
  (forall x, x \in G -> 0 < #|Acol A cc (cc x) :&: miss x|) ->
  (forall (b : bool) (x1 x2 : V), x1 \in G -> x2 \in G -> x1 != x2 ->
      cc x1 = b -> cc x2 = b ->
      2 <= #|Acol A cc b :&: (miss x1 :|: miss x2)|) ->
  local_ok G cc.
Proof.
move=> Htri Hone Hpair b T TG cT mT.
have T2 := Htri T TG cT.
have [T0|Tn0] := eqVneq #|T| 0; first by rewrite T0.
have [T1|Tn1] := eqVneq #|T| 1.
  have /cards1P[x Tx] : #|T| == 1 by rewrite T1.
  have xG : x \in G by apply: (subsetP TG); rewrite Tx set11.
  have <- : cc x = b by apply: mT; rewrite Tx set11.
  by rewrite T1 Tx missU1; apply: Hone.
have Tcard : #|T| == 2 by move: T2 Tn0 Tn1; case: #|T| => [|[|[|n]]].
have /cards2P[x [t [ne Txt]]] := Tcard.
have xG : x \in G by apply: (subsetP TG); rewrite Txt !inE eqxx.
have tG : t \in G by apply: (subsetP TG); rewrite Txt !inE eqxx orbT.
have cx : cc x = b by apply: mT; rewrite Txt !inE eqxx.
have ct : cc t = b by apply: mT; rewrite Txt !inE eqxx orbT.
by rewrite (eqP Tcard) Txt missU2; apply: Hpair.
Qed.

(** *** The three ways the local rule is used *)

Lemma local_one (G : {set V}) (cc : V -> bool) (x : V) :
  local_ok G cc -> x \in G -> 0 < #|Acol A cc (cc x) :&: miss x|.
Proof.
move=> Hl xG.
have := Hl (cc x) [set x] _ (@clique1 x) (@mono1 cc x).
by rewrite sub1set missU1 cards1 => /(_ xG).
Qed.

(** A vertex missing exactly one anchor takes that anchor's colour. *)
Lemma local_single (G : {set V}) (cc : V -> bool) (x t : V) :
  local_ok G cc -> x \in G -> miss x = [set t] -> cc x = cc t.
Proof.
move=> Hl xG mx; have := local_one Hl xG; rewrite mx card_gt0.
by move=> /set0Pn[s]; rewrite in_setI AcolE in_set1 => /andP[/andP[_ /eqP cs] /eqP e];
   rewrite -cs e.
Qed.

(** A vertex missing two anchors of the same colour takes that colour. *)
Lemma local_pair (G : {set V}) (cc : V -> bool) (x t1 t2 : V) :
  local_ok G cc -> x \in G -> miss x = [set t1; t2] -> cc t1 = cc t2 ->
  cc x = cc t1.
Proof.
move=> Hl xG mx e12; have := local_one Hl xG; rewrite mx card_gt0.
move=> /set0Pn[s]; rewrite in_setI AcolE !inE.
by move=> /andP[/andP[_ /eqP cs] /orP[/eqP e|/eqP e]]; rewrite -cs e ?e12.
Qed.

(** A monochromatic edge that misses at most one anchor of its colour is
    impossible. *)
Lemma no_mono_edge (G : {set V}) (cc : V -> bool) (x1 x2 t : V) :
  local_ok G cc -> x1 \in G -> x2 \in G -> x1 != x2 -> compat x1 x2 ->
  cc x1 = cc x2 ->
  (miss x1 :|: miss x2) \subset t |: [set x | cc x != cc x1] ->
  False.
Proof.
move=> Hl x1G x2G ne cp e12 sub.
have subG : [set x1; x2] \subset G by rewrite subUset sub1set x1G sub1set x2G.
have := Hl (cc x1) [set x1; x2] subG (clique2 cp) (@mono2 cc (cc x1) x1 x2 erefl (esym e12)).
rewrite cards2 ne missU2 => H.
by have := leq_trans H (AcolI_le1 sub); rewrite ltnn.
Qed.

(** Two colours: a value differing from [b] equals whatever else differs from [b]. *)
Lemma bool3 (a b c : bool) : a != b -> c != b -> a = c.
Proof. by case: a; case: b; case: c. Qed.

(** Distinctness of vertices, read off the [miss] map. *)
Lemma neq_of_miss (x t s : V) : s \in miss x -> s \notin miss t -> x != t.
Proof. by move=> sx st; apply: contraNneq st => <-. Qed.

(** ** §3 The must-equal gadget *)

Section MustEqual.

Variables u v zu y zv : V.

Hypothesis uA : u \in A.
Hypothesis vA : v \in A.
Hypothesis uv : u != v.

Hypothesis zuNA : zu \notin A.
Hypothesis yNA : y \notin A.
Hypothesis zvNA : zv \notin A.

Hypothesis Mzu : miss zu = [set u].
Hypothesis My  : miss y  = [set u; v].
Hypothesis Mzv : miss zv = [set v].

(** The two edges and the one non-edge of the gadget. *)
Hypothesis Ezuy : compat zu y.
Hypothesis Eyzv : compat y zv.
Hypothesis NEzuzv : ~~ compat zu zv.

Definition Geq : {set V} := [set zu; y; zv].

Lemma zu_Geq : zu \in Geq. Proof. by rewrite !inE eqxx. Qed.
Lemma y_Geq : y \in Geq. Proof. by rewrite !inE eqxx orbT. Qed.
Lemma zv_Geq : zv \in Geq. Proof. by rewrite !inE eqxx orbT. Qed.

Lemma Geq_notA : Geq \subset ~: A.
Proof.
apply/subsetP=> x; rewrite !inE.
by move=> /orP[/orP[/eqP->|/eqP->]|/eqP->].
Qed.

(** The three vertices are pairwise distinct, by their [miss] sets. *)
Lemma D_zu_y : zu != y.
Proof.
rewrite eq_sym; apply: (@neq_of_miss _ _ v).
- by rewrite My !inE eqxx orbT.
- by rewrite Mzu !inE eq_sym.
Qed.

Lemma D_y_zv : y != zv.
Proof.
apply: (@neq_of_miss _ _ u); first by rewrite My !inE eqxx.
by rewrite Mzv !inE.
Qed.

Lemma D_zu_zv : zu != zv.
Proof.
apply: (@neq_of_miss _ _ u); first by rewrite Mzu !inE eqxx.
by rewrite Mzv !inE.
Qed.

Lemma Geq_tri (T : {set V}) : T \subset Geq -> clique compat T -> #|T| <= 2.
Proof.
move=> TG; apply: (@bipartite_le2 [set y] [set zu; zv]) (@indep1 y) (indep2 NEzuzv) _.
apply: subset_trans TG _; apply/subsetP=> x.
by rewrite !inE => /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite eqxx ?orbT.
Qed.

(** If [u] and [v] agree, the uniform colouring satisfies the rule. *)
Lemma eq_gadget_complete (cc : V -> bool) :
  cc u = cc v -> cc zu = cc u -> cc y = cc u -> cc zv = cc u -> local_ok Geq cc.
Proof.
move=> Euv Pzu Py Pzv; apply: local_ok_pairs; first exact: Geq_tri.
- move=> x; rewrite !inE => /orP[/orP[/eqP->|/eqP->]|/eqP->];
    rewrite ?Mzu ?My ?Mzv ?Pzu ?Py ?Pzv;
    first [ by apply: (@AcolI_gt0 cc _ _ u); rewrite ?in_setU ?in_set2 ?in_set1 ?eqxx
          | by apply: (@AcolI_gt0 cc _ _ v);
               rewrite ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT // -Euv ].
- move=> b x1 x2; rewrite !inE.
  move=> /orP[/orP[/eqP->|/eqP->]|/eqP->] /orP[/orP[/eqP->|/eqP->]|/eqP->] ne c1 c2;
    try by rewrite eqxx in ne.
  all: rewrite ?Pzu ?Py ?Pzv in c1 c2.
  all: rewrite ?Mzu ?My ?Mzv.
  all: by apply: (@AcolI_ge2 cc _ _ u v);
          rewrite ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT -?Euv //.
Qed.

(** A colouring that satisfies the rule gives [u] and [v] the same colour. *)
Lemma eq_gadget_sound (cc : V -> bool) : local_ok Geq cc -> cc u = cc v.
Proof.
move=> Hl.
have Czu : cc zu = cc u := local_single Hl zu_Geq Mzu.
have Czv : cc zv = cc v := local_single Hl zv_Geq Mzv.
apply: contraTeq isT => ne; exfalso.
have [Ey|Ey] := eqVneq (cc y) (cc u).
- (* [y] in [u]'s colour: the edge [z_u ~ y] sees only [u] in that colour. *)
  apply: (@no_mono_edge Geq cc zu y u Hl zu_Geq y_Geq D_zu_y Ezuy).
    by rewrite Czu Ey.
  apply/subsetP=> x; rewrite Mzu My !inE Czu.
  move=> /orP[/eqP->|/orP[/eqP->|/eqP->]]; rewrite ?eqxx //=.
  by rewrite (eq_sym (cc v) (cc u)) ne orbT.
- (* [y] in [v]'s colour: the edge [y ~ z_v] sees only [v] in that colour. *)
  have Eyv : cc y = cc v by apply: (bool3 Ey); rewrite eq_sym.
  apply: (@no_mono_edge Geq cc y zv v Hl y_Geq zv_Geq D_y_zv Eyzv).
    by rewrite Eyv Czv.
  apply/subsetP=> x; rewrite My Mzv !inE Eyv.
  move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
  by rewrite ne orbT.
Qed.

(** The gadget lemma. *)
Theorem eq_gadget (c : V -> bool) :
  (exists c' : V -> bool,
     (forall x, x \notin Geq -> c' x = c x) /\ local_ok Geq c')
  <-> c u = c v.
Proof.
have anchor_off : forall t, t \in A -> t \notin Geq.
  move=> t tA; apply/negP => tG.
  by have := subsetP Geq_notA t tG; rewrite in_setC tA.
have uG := anchor_off _ uA; have vG := anchor_off _ vA.
split=> [[c' [Hoff Hl]]|E].
- by rewrite -(Hoff u uG) -(Hoff v vG); apply: eq_gadget_sound Hl.
- exists (fun x => if x \in Geq then c u else c x); split=> [x xG|].
    by rewrite (negbTE xG).
  apply: eq_gadget_complete;
    by rewrite /= ?zu_Geq ?y_Geq ?zv_Geq ?(negbTE uG) ?(negbTE vG) // -E.
Qed.

End MustEqual.

(** ** §4 The pair-splitting gadget

    Anchors: the variable pair [g0], [g1] and two reference anchors [pi], [rho]
    of different colours.  Vertices: [z] (misses [g0]), [z'] (misses [g1]),
    [w] (misses [rho, g0]), [w'] (misses [rho, g1]), [wt] (misses [pi, g0]),
    [wt'] (misses [pi, g1]).  Edges: exactly [w ~ w'], [wt ~ wt'], [w ~ z],
    [wt ~ z], [w' ~ z'], [wt' ~ z'], which form the 6-cycle
    [w - w' - z' - wt' - wt - z - w], bipartite with parts
    [P = {w, wt, z'}] and [Q = {w', wt', z}]. *)

Section PairSplitting.

Variables pi rho g0 g1 : V.
Variables z z' w w' wt wt' : V.

Hypothesis piA : pi \in A.
Hypothesis rhoA : rho \in A.
Hypothesis g0A : g0 \in A.
Hypothesis g1A : g1 \in A.

Hypothesis pi_rho : pi != rho.
Hypothesis pi_g0 : pi != g0.
Hypothesis pi_g1 : pi != g1.
Hypothesis rho_g0 : rho != g0.
Hypothesis rho_g1 : rho != g1.
Hypothesis g0_g1 : g0 != g1.

Hypothesis zNA : z \notin A.
Hypothesis z'NA : z' \notin A.
Hypothesis wNA : w \notin A.
Hypothesis w'NA : w' \notin A.
Hypothesis wtNA : wt \notin A.
Hypothesis wt'NA : wt' \notin A.

Hypothesis Mz : miss z = [set g0].
Hypothesis Mz' : miss z' = [set g1].
Hypothesis Mw : miss w = [set rho; g0].
Hypothesis Mw' : miss w' = [set rho; g1].
Hypothesis Mwt : miss wt = [set pi; g0].
Hypothesis Mwt' : miss wt' = [set pi; g1].

(** The six edges. *)
Hypothesis Eww' : compat w w'.
Hypothesis Ewtwt' : compat wt wt'.
Hypothesis Ewz : compat w z.
Hypothesis Ewtz : compat wt z.
Hypothesis Ew'z' : compat w' z'.
Hypothesis Ewt'z' : compat wt' z'.

(** The non-edges inside each side of the bipartition. *)
Hypothesis NEwwt : ~~ compat w wt.
Hypothesis NEwz' : ~~ compat w z'.
Hypothesis NEwtz' : ~~ compat wt z'.
Hypothesis NEw'wt' : ~~ compat w' wt'.
Hypothesis NEw'z : ~~ compat w' z.
Hypothesis NEwt'z : ~~ compat wt' z.

Definition Ppair : {set V} := [set w; wt; z'].
Definition Qpair : {set V} := [set w'; wt'; z].
Definition Gpair : {set V} := Ppair :|: Qpair.

Lemma w_G : w \in Gpair. Proof. by rewrite /Gpair /Ppair !inE eqxx. Qed.
Lemma wt_G : wt \in Gpair. Proof. by rewrite /Gpair /Ppair !inE eqxx orbT. Qed.
Lemma z'_G : z' \in Gpair. Proof. by rewrite /Gpair /Ppair !inE eqxx orbT. Qed.
Lemma w'_G : w' \in Gpair. Proof. by rewrite /Gpair /Qpair !inE eqxx !orbT. Qed.
Lemma wt'_G : wt' \in Gpair. Proof. by rewrite /Gpair /Qpair !inE eqxx !orbT. Qed.
Lemma z_G : z \in Gpair. Proof. by rewrite /Gpair /Qpair !inE eqxx !orbT. Qed.

Lemma Gpair_notA : Gpair \subset ~: A.
Proof.
apply/subsetP=> x; rewrite /Gpair /Ppair /Qpair !inE.
by move=> /orP[/orP[/orP[/eqP->|/eqP->]|/eqP->]|/orP[/orP[/eqP->|/eqP->]|/eqP->]].
Qed.

Lemma Gpair_tri (T : {set V}) : T \subset Gpair -> clique compat T -> #|T| <= 2.
Proof.
move=> TG; apply: (@bipartite_le2 Ppair Qpair) => //.
- by apply: indep3.
- by apply: indep3.
Qed.

(** Vertex distinctness, read off the [miss] map. *)
Lemma D_z_z' : z != z'.
Proof. by apply: (@neq_of_miss _ _ g0); rewrite ?Mz ?Mz' !inE ?eqxx // g0_g1. Qed.
Lemma D_w_z : w != z.
Proof. by apply: (@neq_of_miss _ _ rho); rewrite ?Mw ?Mz !inE ?eqxx // rho_g0. Qed.
Lemma D_w_z' : w != z'.
Proof. by apply: (@neq_of_miss _ _ rho); rewrite ?Mw ?Mz' !inE ?eqxx // rho_g1. Qed.
Lemma D_w'_z : w' != z.
Proof. by apply: (@neq_of_miss _ _ rho); rewrite ?Mw' ?Mz !inE ?eqxx // rho_g0. Qed.
Lemma D_w'_z' : w' != z'.
Proof. by apply: (@neq_of_miss _ _ rho); rewrite ?Mw' ?Mz' !inE ?eqxx // rho_g1. Qed.
Lemma D_wt_z : wt != z.
Proof. by apply: (@neq_of_miss _ _ pi); rewrite ?Mwt ?Mz !inE ?eqxx // pi_g0. Qed.
Lemma D_wt_z' : wt != z'.
Proof. by apply: (@neq_of_miss _ _ pi); rewrite ?Mwt ?Mz' !inE ?eqxx // pi_g1. Qed.
Lemma D_wt'_z : wt' != z.
Proof. by apply: (@neq_of_miss _ _ pi); rewrite ?Mwt' ?Mz !inE ?eqxx // pi_g0. Qed.
Lemma D_wt'_z' : wt' != z'.
Proof. by apply: (@neq_of_miss _ _ pi); rewrite ?Mwt' ?Mz' !inE ?eqxx // pi_g1. Qed.
Lemma D_w_w' : w != w'.
Proof.
apply: (@neq_of_miss _ _ g0); first by rewrite Mw !inE eqxx orbT.
by rewrite Mw' !inE negb_or eq_sym rho_g0 /= g0_g1.
Qed.
Lemma D_wt_wt' : wt != wt'.
Proof.
apply: (@neq_of_miss _ _ g0); first by rewrite Mwt !inE eqxx orbT.
by rewrite Mwt' !inE negb_or eq_sym pi_g0 /= g0_g1.
Qed.
Lemma D_wt_w : wt != w.
Proof.
apply: (@neq_of_miss _ _ pi); first by rewrite Mwt !inE eqxx.
by rewrite Mw !inE negb_or pi_rho pi_g0.
Qed.
Lemma D_wt_w' : wt != w'.
Proof.
apply: (@neq_of_miss _ _ pi); first by rewrite Mwt !inE eqxx.
by rewrite Mw' !inE negb_or pi_rho pi_g1.
Qed.
Lemma D_wt'_w : wt' != w.
Proof.
apply: (@neq_of_miss _ _ pi); first by rewrite Mwt' !inE eqxx.
by rewrite Mw !inE negb_or pi_rho pi_g0.
Qed.
Lemma D_wt'_w' : wt' != w'.
Proof.
apply: (@neq_of_miss _ _ pi); first by rewrite Mwt' !inE eqxx.
by rewrite Mw' !inE negb_or pi_rho pi_g1.
Qed.

(** *** §4.1 If the pair is split, a colouring exists *)

Lemma pair_gadget_complete (cc : V -> bool) :
  cc pi != cc rho -> cc g0 != cc g1 ->
  cc z = cc g0 -> cc z' = cc g1 ->
  cc w = cc rho -> cc w' = cc rho -> cc wt = cc pi -> cc wt' = cc pi ->
  local_ok Gpair cc.
Proof.
move=> Dpr Dg Pz Pz' Pw Pw' Pwt Pwt'.
have rho_pi : rho != pi by rewrite eq_sym.
have g0_pi : g0 != pi by rewrite eq_sym.
have g1_pi : g1 != pi by rewrite eq_sym.
have g0_rho : g0 != rho by rewrite eq_sym.
have g1_rho : g1 != rho by rewrite eq_sym.
have g1_g0 : g1 != g0 by rewrite eq_sym.
(* The two cases, as colour equations on [g0], [g1]. *)
have H : (cc g0 = cc rho /\ cc g1 = cc pi) \/ (cc g0 = cc pi /\ cc g1 = cc rho).
  by move: Dpr Dg; case: (cc pi); case: (cc rho); case: (cc g0); case: (cc g1);
     rewrite //=; [right | left | left | right].
case: H => [[E0 E1]|[E0 E1]].
all: (apply: local_ok_pairs; [ by apply: Gpair_tri
     | move=> x; rewrite /Gpair /Ppair /Qpair !inE;
        move=> /orP[/orP[/orP[/eqP->|/eqP->]|/eqP->]|/orP[/orP[/eqP->|/eqP->]|/eqP->]];
        rewrite ?Mz ?Mz' ?Mw ?Mw' ?Mwt ?Mwt' ?Pz ?Pz' ?Pw ?Pw' ?Pwt ?Pwt';
        first [ by apply: (@AcolI_gt0 cc _ _ pi);
                  rewrite ?in_setU ?in_set2 ?in_set1 ?eqxx
              | by apply: (@AcolI_gt0 cc _ _ rho);
                  rewrite ?in_setU ?in_set2 ?in_set1 ?eqxx
              | by apply: (@AcolI_gt0 cc _ _ g0);
                  rewrite ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT
              | by apply: (@AcolI_gt0 cc _ _ g1);
                  rewrite ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT ]
     | move=> b x1 x2; rewrite /Gpair /Ppair /Qpair !inE;
        move=> /orP[/orP[/orP[/eqP->|/eqP->]|/eqP->]|/orP[/orP[/eqP->|/eqP->]|/eqP->]]
               /orP[/orP[/orP[/eqP->|/eqP->]|/eqP->]|/orP[/orP[/eqP->|/eqP->]|/eqP->]]
               ne c1 c2;
        try (by rewrite eqxx in ne);
        rewrite ?Pz ?Pz' ?Pw ?Pw' ?Pwt ?Pwt' ?E0 ?E1 in c1 c2;
        rewrite ?Mz ?Mz' ?Mw ?Mw' ?Mwt ?Mwt';
        first [ by apply: (@AcolI_ge2 cc _ _ pi rho);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ rho pi);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ pi g0);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ g0 pi);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ pi g1);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ g1 pi);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ rho g0);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ g0 rho);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ rho g1);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ g1 rho);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ g0 g1);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT //
              | by apply: (@AcolI_ge2 cc _ _ g1 g0);
                  rewrite ?E0 ?E1 ?in_setU ?in_set2 ?in_set1 ?eqxx ?orbT // ] ]).
Qed.

(** *** §4.2 If a colouring exists, the pair is split *)

Lemma pair_gadget_sound (cc : V -> bool) :
  cc pi != cc rho -> local_ok Gpair cc -> cc g0 != cc g1.
Proof.
move=> Dpr Hl; apply: contraT => /negPn/eqP Eg; exfalso.
have Cz : cc z = cc g0 := local_single Hl z_G Mz.
have Cz' : cc z' = cc g1 := local_single Hl z'_G Mz'.
have [Epi|Epi] := eqVneq (cc pi) (cc g0).
- (* [rho] is off-colour; [w], [w'] are pushed onto [rho], and [w ~ w'] fails. *)
  have Drho : cc rho != cc g0 by rewrite -Epi eq_sym.
  have Cw : cc w = cc rho.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc w = cc z by rewrite Cz; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc w z g0 Hl w_G z_G D_w_z Ewz Ewc).
    apply/subsetP=> x; rewrite Mw Mz !inE Ewc Cz.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite Drho orbT.
  have Cw' : cc w' = cc rho.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc w' = cc z' by rewrite Cz' -Eg; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc w' z' g1 Hl w'_G z'_G D_w'_z' Ew'z' Ewc).
    apply/subsetP=> x; rewrite Mw' Mz' !inE Ewc Cz'.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite -Eg Drho orbT.
  apply: (@no_mono_edge Gpair cc w w' rho Hl w_G w'_G D_w_w' Eww').
    by rewrite Cw Cw'.
  apply/subsetP=> x; rewrite Mw Mw' !inE Cw.
  move=> /orP[/orP[/eqP->|/eqP->]|/orP[/eqP->|/eqP->]]; rewrite ?eqxx ?orbT //=.
  + by rewrite (eq_sym (cc g0) (cc rho)) Drho orbT.
  + by rewrite -Eg (eq_sym (cc g0) (cc rho)) Drho orbT.
- (* [pi] is off-colour; symmetric, with [wt], [wt'] and the edge [wt ~ wt']. *)
  have Dpi : cc pi != cc g0 by [].
  have Erho : cc rho = cc g0.
    by apply: (@bool3 (cc rho) (cc pi) (cc g0)); rewrite eq_sym //.
  have Cwt : cc wt = cc pi.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc wt = cc z by rewrite Cz; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc wt z g0 Hl wt_G z_G D_wt_z Ewtz Ewc).
    apply/subsetP=> x; rewrite Mwt Mz !inE Ewc Cz.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite Dpi orbT.
  have Cwt' : cc wt' = cc pi.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc wt' = cc z' by rewrite Cz' -Eg; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc wt' z' g1 Hl wt'_G z'_G D_wt'_z' Ewt'z' Ewc).
    apply/subsetP=> x; rewrite Mwt' Mz' !inE Ewc Cz'.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite -Eg Dpi orbT.
  apply: (@no_mono_edge Gpair cc wt wt' pi Hl wt_G wt'_G D_wt_wt' Ewtwt').
    by rewrite Cwt Cwt'.
  apply/subsetP=> x; rewrite Mwt Mwt' !inE Cwt.
  move=> /orP[/orP[/eqP->|/eqP->]|/orP[/eqP->|/eqP->]]; rewrite ?eqxx ?orbT //=.
  + by rewrite (eq_sym (cc g0) (cc pi)) Dpi orbT.
  + by rewrite -Eg (eq_sym (cc g0) (cc pi)) Dpi orbT.
Qed.

(** *** §4.3 The colouring is unique *)

Lemma pair_gadget_unique (cc : V -> bool) :
  cc pi != cc rho -> local_ok Gpair cc ->
  [/\ cc z = cc g0, cc z' = cc g1, cc w = cc rho & cc w' = cc rho]
  /\ (cc wt = cc pi /\ cc wt' = cc pi).
Proof.
move=> Dpr Hl.
have Dg := pair_gadget_sound Dpr Hl.
have Cz : cc z = cc g0 := local_single Hl z_G Mz.
have Cz' : cc z' = cc g1 := local_single Hl z'_G Mz'.
have H : (cc g0 = cc rho /\ cc g1 = cc pi) \/ (cc g0 = cc pi /\ cc g1 = cc rho).
  by move: Dpr Dg; case: (cc pi); case: (cc rho); case: (cc g0); case: (cc g1);
     rewrite //=; [right | left | left | right].
case: H => [[E0 E1]|[E0 E1]].
- (* [g0] carries [rho]'s colour, [g1] carries [pi]'s. *)
  have Cw : cc w = cc rho by rewrite (local_pair Hl w_G Mw) // E0.
  have Cwt' : cc wt' = cc pi by rewrite (local_pair Hl wt'_G Mwt') // E1.
  have Cw' : cc w' = cc rho.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc w' = cc z'.
      by rewrite Cz' E1; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc w' z' g1 Hl w'_G z'_G D_w'_z' Ew'z' Ewc).
    apply/subsetP=> x; rewrite Mw' Mz' !inE Ewc Cz' E1.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite (eq_sym (cc rho) (cc pi)) Dpr orbT.
  have Cwt : cc wt = cc pi.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc wt = cc z by rewrite Cz E0; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc wt z g0 Hl wt_G z_G D_wt_z Ewtz Ewc).
    apply/subsetP=> x; rewrite Mwt Mz !inE Ewc Cz E0.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite Dpr orbT.
  by split; split.
- (* [g0] carries [pi]'s colour, [g1] carries [rho]'s. *)
  have Cw' : cc w' = cc rho by rewrite (local_pair Hl w'_G Mw') // E1.
  have Cwt : cc wt = cc pi by rewrite (local_pair Hl wt_G Mwt) // E0.
  have Cw : cc w = cc rho.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc w = cc z by rewrite Cz E0; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc w z g0 Hl w_G z_G D_w_z Ewz Ewc).
    apply/subsetP=> x; rewrite Mw Mz !inE Ewc Cz E0.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite (eq_sym (cc rho) (cc pi)) Dpr orbT.
  have Cwt' : cc wt' = cc pi.
    apply: contraTeq isT => nw; exfalso.
    have Ewc : cc wt' = cc z' by rewrite Cz' E1; apply: (bool3 nw); first [done | by rewrite eq_sym].
    apply: (@no_mono_edge Gpair cc wt' z' g1 Hl wt'_G z'_G D_wt'_z' Ewt'z' Ewc).
    apply/subsetP=> x; rewrite Mwt' Mz' !inE Ewc Cz' E1.
    move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?eqxx ?orbT //=.
    by rewrite Dpr orbT.
  by split; split.
Qed.

(** *** §4.4 The gadget lemma *)

Theorem pair_gadget (c : V -> bool) :
  c pi != c rho ->
  ((exists c' : V -> bool,
      (forall x, x \notin Gpair -> c' x = c x) /\ local_ok Gpair c')
   <-> c g0 != c g1).
Proof.
move=> Dpr.
have anchor_off : forall t, t \in A -> t \notin Gpair.
  move=> t tA; apply/negP => tG.
  by have := subsetP Gpair_notA t tG; rewrite in_setC tA.
have piG := anchor_off _ piA; have rhoG := anchor_off _ rhoA.
have g0G := anchor_off _ g0A; have g1G := anchor_off _ g1A.
split=> [[c' [Hoff Hl]]|Dg].
- have Dpr' : c' pi != c' rho by rewrite (Hoff _ piG) (Hoff _ rhoG).
  by have := pair_gadget_sound Dpr' Hl; rewrite (Hoff _ g0G) (Hoff _ g1G).
- pose cf := fun x => if x == z then c g0 else
                      if x == z' then c g1 else
                      if (x == w) || (x == w') then c rho else
                      if (x == wt) || (x == wt') then c pi else c x.
  have Vz : cf z = c g0 by rewrite /cf eqxx.
  have Vz' : cf z' = c g1 by rewrite /cf [z' == z]eq_sym (negbTE D_z_z') eqxx.
  have Vw : cf w = c rho.
    by rewrite /cf (negbTE D_w_z) (negbTE D_w_z') eqxx.
  have Vw' : cf w' = c rho.
    by rewrite /cf (negbTE D_w'_z) (negbTE D_w'_z') eqxx orbT.
  have Vwt : cf wt = c pi.
    rewrite /cf (negbTE D_wt_z) (negbTE D_wt_z') (negbTE D_wt_w) (negbTE D_wt_w').
    by rewrite eqxx.
  have Vwt' : cf wt' = c pi.
    rewrite /cf (negbTE D_wt'_z) (negbTE D_wt'_z') (negbTE D_wt'_w) (negbTE D_wt'_w').
    by rewrite eqxx orbT.
  have Voff : forall x, x \notin Gpair -> cf x = c x.
    move=> x xG; rewrite /cf.
    have -> : (x == z) = false by apply: contraNF xG => /eqP->; exact: z_G.
    have -> : (x == z') = false by apply: contraNF xG => /eqP->; exact: z'_G.
    have -> : (x == w) = false by apply: contraNF xG => /eqP->; exact: w_G.
    have -> : (x == w') = false by apply: contraNF xG => /eqP->; exact: w'_G.
    have -> : (x == wt) = false by apply: contraNF xG => /eqP->; exact: wt_G.
    have -> : (x == wt') = false by apply: contraNF xG => /eqP->; exact: wt'_G.
    by [].
  exists cf; split=> //.
  apply: pair_gadget_complete;
    by rewrite ?Vz ?Vz' ?Vw ?Vw' ?Vwt ?Vwt'
               ?(Voff _ piG) ?(Voff _ rhoG) ?(Voff _ g0G) ?(Voff _ g1G).
Qed.

End PairSplitting.

End Gadgets.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check eq_gadget.
Print Assumptions eq_gadget.
Check pair_gadget.
Print Assumptions pair_gadget.
Print Assumptions pair_gadget_unique.
