(** * The graph has a valid colouring iff the formula is true

    PAPER: Lemma 21 (literal cliques: (a) [literal_rule], (b) [helper_rule]) and
    Proposition 1 ([colouring_iff]).

    §3 assumes of a colouring [c] and a colour [s]

      [Hpi]     Π has colour [s]
      [Hrho]    Ρ has colour [~~ s]
      [Hgam]    every variable pair is split
      [Hhelp]   each helper has the colour of its variable anchor
      [Hlit]    every literal vertex has colour [s]
      [Hgadget] each gadget instance satisfies the counting rule

    and decides which cliques violate the rule. A valid colouring has these
    properties by [forced.v] (§4). The canonical colouring built from a witness
    of the formula has them by construction (§6, §7), before it is known to be
    valid. §5 and §8 prove the two directions, and §9 combines them.

    The central identity is [count_identity]: for a non-empty literal clique [S],

      [#|A_s :&: missU missv S| = (M-1) + DD S],

    where [A_s] is the set of anchors of colour [s]. The [M-1] counts [Π₀], which
    every literal vertex misses, and [DD S] the variable anchors of colour [s]
    that the literals of [S] miss. [DD_counts_variables] proves that [DD S] is
    the number of existential variables on which [S] carries a false literal.

    §10 proves, by computation over all [2^14] colourings and independently of
    the theorem, that the graph of the false formula [φ = y ∨ y] has no valid
    colouring. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.strong_pscp Require Import budget0_rule gadgets source
  graph pool inventory forced.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 What a literal vertex misses

      [missv L = Pi0 :|: gamOf L]

    with [Pi0] the [M-1] anchors [π_0 … π_{M-2}] and [gamOf L] the variable anchor
    [γ_{var}^{~~pin}] if [L]'s variable is existential, and empty otherwise. *)

Section LitMiss.

Variables (nx ny : nat) (phi : dnf).
Implicit Types (L u : 'I_(NV nx ny phi)) (S T : {set 'I_(NV nx ny phi)}).

(** [Π₀ = {π_0 … π_{M-2}}]. *)
Definition Pi0 : {set 'I_(NV nx ny phi)} :=
  [set pi_v nx ny phi (val n) | n : 'I_((MM nx ny phi).-1)].

Lemma MM_pred_ltx n : n < (MM nx ny phi).-1 -> n < xx nx ny phi.
Proof. by move=> h; apply: leq_trans h _; exact: MM_pred_le. Qed.

Lemma Pi0_in n : n < (MM nx ny phi).-1 -> pi_v nx ny phi n \in Pi0.
Proof. by move=> h; apply/imsetP; exists (Ordinal h). Qed.

Lemma Pi0_out u :
  u \in Pi0 -> exists2 n, n < (MM nx ny phi).-1 & u = pi_v nx ny phi n.
Proof. by case/imsetP => n _ ->; exists (val n) => //; exact: ltn_ord. Qed.

Lemma Pi0_kind u : u \in Pi0 -> exists n, vk nx ny phi u = KPi n.
Proof.
by case/Pi0_out => n hn ->; exists n; apply/vk_pi/MM_pred_ltx.
Qed.

Lemma Pi0_Anch u : u \in Pi0 -> u \in Anch nx ny phi.
Proof. by case/Pi0_kind => n e; apply: inAnch; rewrite e. Qed.

Lemma card_Pi0 : #|Pi0| = (MM nx ny phi).-1.
Proof.
rewrite card_imset ?cardsT ?card_ord // => a b e; apply: val_inj.
have ha := MM_pred_ltx (ltn_ord a); have hb := MM_pred_ltx (ltn_ord b).
by move: (congr1 (vk nx ny phi) e); rewrite (vk_pi ha) (vk_pi hb) => [[]].
Qed.

(** The variable anchor a literal vertex misses, if any. *)
Definition gamOf L : {set 'I_(NV nx ny phi)} :=
  if lvar nx ny phi L < nx
  then [set gam_v nx ny phi (lvar nx ny phi L) (~~ lpin nx ny phi L)]
  else set0.

Lemma gamOf_kind L u : u \in gamOf L -> exists j b, vk nx ny phi u = KGam j b.
Proof.
rewrite /gamOf; case: ifP => [hv|_]; last by rewrite inE.
rewrite inE => /eqP ->.
by exists (lvar nx ny phi L), (~~ lpin nx ny phi L); apply: vk_gam.
Qed.

Lemma gamOf_Anch L u : u \in gamOf L -> u \in Anch nx ny phi.
Proof. by case/gamOf_kind => j [b e]; apply: inAnch; rewrite e. Qed.

(** [Π₀] contains no variable anchor. *)
Lemma Pi0_gamOf_disj L : Pi0 :&: gamOf L = set0.
Proof.
apply/setP => u; rewrite !inE; apply/negP => /andP[hp hg].
have [n en] := Pi0_kind hp; have [j [b eb]] := gamOf_kind hg.
by move: en; rewrite eb.
Qed.

(** The miss set of a literal vertex. *)
Lemma missv_lit L :
  lit_k (vk nx ny phi L) -> missv nx ny phi L = Pi0 :|: gamOf L.
Proof.
case E : (vk nx ny phi L) => [?|?|??|???|??|??|??|??|??|t sl] // _.
have Ev : lvar nx ny phi L = (litp nx ny phi t sl).1
  by rewrite /lvar /klit E.
have Ep : lpin nx ny phi L = (litp nx ny phi t sl).2
  by rewrite /lpin /klit E.
apply/setP => u; rewrite in_setU; apply/idP/idP.
- move=> hu; case: (missv_lit_cases E hu) => [[n hn ->]|[hlt ->]].
    by rewrite (Pi0_in hn).
  by rewrite /gamOf Ev Ep hlt inE eqxx orbT.
- case/orP => [hu|hu].
    have [n hn ->] := Pi0_out hu.
    by rewrite missvE E (vk_pi (MM_pred_ltx hn)) /= hn.
  move: hu; rewrite /gamOf; case: ifP => [hv|_]; last by rewrite inE.
  rewrite inE => /eqP ->.
  rewrite missvE E (@vk_gam _ _ _ _ (~~ lpin nx ny phi L) hv) /=.
  by rewrite -Ev -Ep hv !eqxx.
Qed.

(** *** §1.1 The ranges of clause index and slot *)

Lemma lcls_lt L :
  lit_k (vk nx ny phi L) -> lcls nx ny phi L < MM nx ny phi.
Proof.
have := vk_wf L; rewrite /lcls.
by case: (vk nx ny phi L) => [?|?|??|???|??|??|??|??|??|t sl] //= /andP[].
Qed.

Lemma lslot_lt L :
  lit_k (vk nx ny phi L) ->
  kslot (vk nx ny phi L) < size (nth [::] (clauses nx ny phi) (lcls nx ny phi L)).
Proof.
have := vk_wf L; rewrite /lcls.
by case: (vk nx ny phi L) => [?|?|??|???|??|??|??|??|??|t sl] //= /andP[].
Qed.

(** The clause index of a literal vertex, as an ordinal. *)
Definition ocls (L : 'I_(NV nx ny phi)) : 'I_(MM nx ny phi) :=
  Ordinal (ltn_pmod (lcls nx ny phi L) (MM_gt0 nx ny phi)).

Lemma oclsE L : lit_k (vk nx ny phi L) -> (ocls L : nat) = lcls nx ny phi L.
Proof. by move=> h; rewrite /= modn_small //; exact: lcls_lt. Qed.

Lemma ocls_inj_on S :
  lit_clique nx ny phi S -> {in S &, injective ocls}.
Proof.
move=> HS L L' LS L'S e.
have kl : lit_k (vk nx ny phi L)
  by rewrite -mem_lit_verts; apply: (subsetP (lit_clique_sub HS)).
have kl' : lit_k (vk nx ny phi L')
  by rewrite -mem_lit_verts; apply: (subsetP (lit_clique_sub HS)).
apply: (lit_clique_inj_cls HS) => //.
by rewrite -(oclsE kl) -(oclsE kl') e.
Qed.

(** A literal clique has at most [M] vertices, ... *)
Lemma card_lit_clique S : lit_clique nx ny phi S -> #|S| <= MM nx ny phi.
Proof.
move=> HS; rewrite -(card_in_imset (ocls_inj_on HS)).
by have := subset_leq_card (subsetT [set ocls L | L in S]);
   rewrite cardsT card_ord.
Qed.

(** ... and at most [M-1] if it avoids clause [t₀]. *)
Lemma card_lit_clique_t0 S :
  lit_clique nx ny phi S -> S \subset ~: clause_t0 nx ny phi ->
  #|S| <= (MM nx ny phi).-1.
Proof.
move=> HS Ht0; rewrite -(card_in_imset (ocls_inj_on HS)).
have sub : [set ocls L | L in S] \subset [set~ Ordinal (t0idx_lt nx ny phi)].
  apply/subsetP => u /imsetP[L LS ->]; rewrite !inE.
  have kl : lit_k (vk nx ny phi L)
    by rewrite -mem_lit_verts; apply: (subsetP (lit_clique_sub HS)).
  have := subsetP Ht0 _ LS; rewrite in_setC mem_clause_t0 kl /=.
  by apply: contra => /eqP e; rewrite -[kcls _]/(lcls nx ny phi L) -(oclsE kl) e.
by have := subset_leq_card sub; rewrite cardsC1 card_ord.
Qed.

(** *** §1.2 Two literals of a literal clique on the same variable miss the same
    variable anchor *)

Lemma gamOf_same_var S (L L' : 'I_(NV nx ny phi)) :
  lit_clique nx ny phi S -> L \in S -> L' \in S ->
  lvar nx ny phi L = lvar nx ny phi L' -> gamOf L = gamOf L'.
Proof.
move=> [_ _ Hp] LS L'S ev.
by rewrite /gamOf ev (Hp _ _ LS L'S ev).
Qed.

End LitMiss.

Arguments Pi0 : clear implicits.
Arguments gamOf : clear implicits.
Arguments ocls : clear implicits.

(** ** §2 Full consistent choices

    [chooses_one_per_clause S]: [S] has a literal of every clause.

    [all_x_lits_true ax S]: every literal of [S] on an existential variable is true
    under [ax]. *)

Definition chooses_one_per_clause (nx ny : nat) (phi : dnf)
    (S : {set 'I_(NV nx ny phi)}) : Prop :=
  forall t, t < MM nx ny phi -> exists2 L, L \in S & lcls nx ny phi L = t.

Definition all_x_lits_true (nx ny : nat) (phi : dnf) (ax : nat -> bool)
    (S : {set 'I_(NV nx ny phi)}) : Prop :=
  forall L, L \in S -> lvar nx ny phi L < nx ->
    ax (lvar nx ny phi L) = lpin nx ny phi L.

Arguments chooses_one_per_clause : clear implicits.
Arguments all_x_lits_true : clear implicits.

Section CardFacts.

Variables (nx ny : nat) (phi : dnf).

Lemma lit_of_clique (S : {set 'I_(NV nx ny phi)}) (L : 'I_(NV nx ny phi)) :
  lit_clique nx ny phi S -> L \in S -> lit_k (vk nx ny phi L).
Proof.
by move=> HS LS; rewrite -mem_lit_verts; apply: (subsetP (lit_clique_sub HS)).
Qed.

(** A literal clique with [M] vertices has a literal of every clause. *)
Lemma chooses_one_of_card (S : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi S -> #|S| = MM nx ny phi ->
  chooses_one_per_clause nx ny phi S.
Proof.
move=> HS e t ht.
have himg : [set ocls nx ny phi L | L in S] = setT.
  apply/eqP; rewrite eqEcard subsetT /=.
  by rewrite cardsT card_ord (card_in_imset (ocls_inj_on HS)) e.
have : Ordinal ht \in [set ocls nx ny phi L | L in S] by rewrite himg inE.
case/imsetP => L LS eL; exists L => //.
by rewrite -(oclsE (lit_of_clique HS LS)) -eL.
Qed.

(** The data of a helper vertex. *)
Lemma helper_data (h : 'I_(NV nx ny phi)) :
  is_helper nx ny phi h ->
  exists j, exists b : bool,
    [/\ j < nx, vk nx ny phi h = KHelp j b,
        h \notin Anch nx ny phi
      & missv nx ny phi h = [set gam_v nx ny phi j b]].
Proof.
rewrite /is_helper.
case E : (vk nx ny phi h) => [?|?|??|???|??|??|??|??|j b|??] // _.
have hj : j < nx by have := vk_wf h; rewrite E.
have eh : h = help_v nx ny phi j b
  by apply: vk_inj; rewrite E (@vk_help _ _ _ j b hj).
by exists j, b; split => //; [apply: notAnch; rewrite E |
   rewrite eh (@missv_help _ _ _ j b hj)].
Qed.

End CardFacts.

(** ** §3 Which cliques violate the counting rule *)

Section Rule.

Variables (nx ny : nat) (phi : dnf).
Variable c : 'I_(NV nx ny phi) -> bool.
Variable s : bool.

Hypothesis Hpi : forall i, i < xx nx ny phi -> c (pi_v nx ny phi i) = s.
Hypothesis Hrho : forall i, i < xx nx ny phi -> c (rho_v nx ny phi i) = ~~ s.
Hypothesis Hgam : forall j, j < nx ->
  c (gam_v nx ny phi j false) != c (gam_v nx ny phi j true).
Hypothesis Hhelp : forall j (b : bool), j < nx ->
  c (help_v nx ny phi j b) = c (gam_v nx ny phi j b).
Hypothesis Hlit : forall L, lit_k (vk nx ny phi L) -> c L = s.
Hypothesis Hgadget : forall g : ginstid,
  local_ok (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi)
           (gadget_verts nx ny phi g) c.

Local Notation Ab b := (Acol (Anch nx ny phi) c b).
Local Notation rx := (@read_x nx ny phi c).

(** [Hgadget] with [local_ok] unfolded. *)
Lemma gadget_ok (g : ginstid) (b : bool) (T : {set 'I_(NV nx ny phi)}) :
  T \subset gadget_verts nx ny phi g -> clique (intended nx ny phi) T ->
  mono c b T -> #|T| <= #|Ab b :&: missU (missv nx ny phi) T|.
Proof. exact: Hgadget. Qed.

(** *** §3.1 The assignment read off the variable anchors *)

Lemma read_xE j : rx j = (c (gam_v nx ny phi j true) == s).
Proof. by rewrite /read_x (Hpi (xx_gt0 nx ny phi)). Qed.

(** [γ_j^b] has the colour of Π exactly when [b] is the value of [x_j]. *)
Lemma gam_col (j : nat) (b : bool) :
  j < nx -> (c (gam_v nx ny phi j b) == s) = (b == rx j).
Proof.
move=> hj; rewrite read_xE; move: (Hgam hj).
case: b; case: (c (gam_v nx ny phi j false));
  case: (c (gam_v nx ny phi j true)); by case: s.
Qed.

Lemma gam_Acol (j : nat) (b : bool) :
  j < nx -> (gam_v nx ny phi j b \in Ab s) = (b == rx j).
Proof.
move=> hj.
have hA : gam_v nx ny phi j b \in Anch nx ny phi
  by apply: inAnch; rewrite (@vk_gam _ _ _ j b hj).
by rewrite AcolE hA (@gam_col j b hj).
Qed.

(** [Π₀] has the colour of Π. *)
Lemma Pi0_Acol : Pi0 nx ny phi \subset Ab s.
Proof.
apply/subsetP => u hu; have [n hn ->] := Pi0_out hu.
by apply: Acol_in; [apply/Pi0_Anch/Pi0_in | apply/Hpi/MM_pred_ltx].
Qed.

(** *** §3.2 The variable anchors a literal clique misses *)

Definition GS (S : {set 'I_(NV nx ny phi)}) : {set 'I_(NV nx ny phi)} :=
  \bigcup_(L in S) gamOf nx ny phi L.

(** The number of variable anchors of colour [s] that [S] misses. *)
Definition DD (S : {set 'I_(NV nx ny phi)}) : nat := #|Ab s :&: GS S|.

Lemma GS_kind (S : {set 'I_(NV nx ny phi)}) u :
  u \in GS S -> exists j, exists b : bool, vk nx ny phi u = KGam j b.
Proof. by case/bigcupP => L _ /gamOf_kind. Qed.

Lemma Pi0_GS_disj (S : {set 'I_(NV nx ny phi)}) :
  Pi0 nx ny phi :&: (Ab s :&: GS S) = set0.
Proof.
apply/setP => u; rewrite !inE; apply/negP => /andP[hp /andP[_ hg]].
have [n en] := Pi0_kind hp; have [j [b eb]] := GS_kind hg.
by move: en; rewrite eb.
Qed.

(** A non-empty literal clique misses [Π₀] and its variable anchors. *)
Lemma missU_lit (S : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi S -> S != set0 ->
  missU (missv nx ny phi) S = Pi0 nx ny phi :|: GS S.
Proof.
move=> HS /set0Pn[L0 L0S]; apply/setP => u; rewrite in_setU; apply/idP/idP.
- case/bigcupP => L LS hu.
  move: hu; rewrite (missv_lit (lit_of_clique HS LS)) in_setU => /orP[->//|hg].
  by apply/orP; right; apply/bigcupP; exists L.
- case/orP => [hu|].
    apply/bigcupP; exists L0 => //.
    by rewrite (missv_lit (lit_of_clique HS L0S)) in_setU hu.
  case/bigcupP => L LS hu; apply/bigcupP; exists L => //.
  by rewrite (missv_lit (lit_of_clique HS LS)) in_setU hu orbT.
Qed.

(** *** §3.3 The counting identity: [|A_s ∩ miss(S)| = (M-1) + D(S)] *)
Theorem count_identity (S : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi S -> S != set0 ->
  #|Ab s :&: missU (missv nx ny phi) S| = (MM nx ny phi).-1 + DD S.
Proof.
move=> HS Hne; rewrite (missU_lit HS Hne) setIUr.
have -> : Ab s :&: Pi0 nx ny phi = Pi0 nx ny phi
  by apply/setIidPr; exact: Pi0_Acol.
by rewrite cardsU Pi0_GS_disj cards0 subn0 card_Pi0.
Qed.

(** The variable anchor missed by a literal has the colour of Π exactly when the
    literal is false. *)
Lemma gamOf_Acol_in (L : 'I_(NV nx ny phi)) :
  lvar nx ny phi L < nx ->
  (gam_v nx ny phi (lvar nx ny phi L) (~~ lpin nx ny phi L) \in Ab s)
  = (rx (lvar nx ny phi L) != lpin nx ny phi L).
Proof.
move=> hv; rewrite (@gam_Acol _ (~~ lpin nx ny phi L) hv).
by case: (rx (lvar nx ny phi L)); case: (lpin nx ny phi L).
Qed.

Lemma gamOf_GS (S : {set 'I_(NV nx ny phi)}) (L : 'I_(NV nx ny phi)) :
  L \in S -> lvar nx ny phi L < nx ->
  gam_v nx ny phi (lvar nx ny phi L) (~~ lpin nx ny phi L) \in GS S.
Proof.
by move=> LS hv; apply/bigcupP; exists L => //; rewrite /gamOf hv inE eqxx.
Qed.

(** [D(S) = 0] iff every existential literal of [S] is true. *)
Lemma DD0_iff (S : {set 'I_(NV nx ny phi)}) :
  DD S = 0 <-> all_x_lits_true nx ny phi rx S.
Proof.
split.
- move=> /eqP; rewrite cards_eq0 => /eqP e L LS hv.
  have hA : (gam_v nx ny phi (lvar nx ny phi L) (~~ lpin nx ny phi L) \in Ab s)
            = false.
    apply/negbTE/negP => hA.
    have h2 : gam_v nx ny phi (lvar nx ny phi L) (~~ lpin nx ny phi L)
              \in Ab s :&: GS S by rewrite in_setI hA (gamOf_GS LS hv).
    by move: h2; rewrite e inE.
  move: hA; rewrite (gamOf_Acol_in hv).
  by case: (rx (lvar nx ny phi L)); case: (lpin nx ny phi L).
- move=> H; apply/eqP; rewrite cards_eq0; apply/eqP; apply/setP => u.
  rewrite in_set0; apply/negbTE/negP; rewrite in_setI.
  move=> /andP[hA /bigcupP[L LS hu]].
  move: hu; rewrite /gamOf; case: ifP => [hv|_]; last by rewrite inE.
  rewrite inE => /eqP eu; move: hA; rewrite eu (gamOf_Acol_in hv).
  by rewrite (H L LS hv) eqxx.
Qed.

(** *** §3.4 [D(S)] counts variables

    [gvar] reads the variable off a variable anchor. It is injective on the
    variable anchors of one colour that [S] misses. *)

Definition gvar (u : 'I_(NV nx ny phi)) : nat :=
  if vk nx ny phi u is KGam j _ then j else 0.

Lemma gvar_gam (j : nat) (b : bool) :
  j < nx -> gvar (gam_v nx ny phi j b) = j.
Proof. by move=> hj; rewrite /gvar (@vk_gam _ _ _ j b hj). Qed.

Lemma GS_shape (S : {set 'I_(NV nx ny phi)}) u :
  u \in GS S -> exists2 L, L \in S &
    (lvar nx ny phi L < nx) &&
    (u == gam_v nx ny phi (lvar nx ny phi L) (~~ lpin nx ny phi L)).
Proof.
case/bigcupP => L LS; rewrite /gamOf; case: ifP => [hv|_]; last by rewrite inE.
by rewrite inE => hu; exists L => //; rewrite hv hu.
Qed.

Lemma gvar_inj_on (S : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi S -> {in Ab s :&: GS S &, injective gvar}.
Proof.
move=> HS u u'; rewrite !in_setI.
move=> /andP[_ /GS_shape[L LS /andP[hv /eqP eu]]].
move=> /andP[_ /GS_shape[L' L'S /andP[hv' /eqP eu']]] e.
have [_ _ Hp] := HS.
have ev : lvar nx ny phi L = lvar nx ny phi L'.
  move: e; rewrite eu eu'.
  by rewrite (@gvar_gam _ (~~ lpin nx ny phi L) hv)
             (@gvar_gam _ (~~ lpin nx ny phi L') hv').
by rewrite eu eu' ev (Hp _ _ LS L'S ev).
Qed.

(** [gvar] as an ordinal, so that the set of variables can be formed. *)
Definition ovar (u : 'I_(NV nx ny phi)) : 'I_(nx.+1) :=
  Ordinal (ltn_pmod (gvar u) (ltn0Sn nx)).

Lemma gvar_lt_on (S : {set 'I_(NV nx ny phi)}) u : u \in GS S -> gvar u < nx.
Proof.
case/GS_shape => L LS /andP[hv /eqP ->].
by rewrite (@gvar_gam _ (~~ lpin nx ny phi L) hv).
Qed.

Lemma ovar_inj_on (S : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi S -> {in Ab s :&: GS S &, injective ovar}.
Proof.
move=> HS u u' hu hu' e; apply: (gvar_inj_on HS hu hu').
have h1 : gvar u < nx by apply: (@gvar_lt_on S); move: hu; rewrite in_setI => /andP[].
have h2 : gvar u' < nx by apply: (@gvar_lt_on S); move: hu'; rewrite in_setI => /andP[].
have := congr1 val e => /=.
by rewrite !modn_small ?(leq_trans h1 (leqnSn nx)) ?(leq_trans h2 (leqnSn nx)).
Qed.

(** The literals of [S] that are false. *)
Definition Sfalse (S : {set 'I_(NV nx ny phi)}) : {set 'I_(NV nx ny phi)} :=
  [set L in S | (lvar nx ny phi L < nx)
                && (rx (lvar nx ny phi L) != lpin nx ny phi L)].

(** The variable anchors of colour [s] that [S] misses are those of its false
    literals. *)
Lemma Acol_GS_eq (S : {set 'I_(NV nx ny phi)}) :
  Ab s :&: GS S
  = [set gam_v nx ny phi (lvar nx ny phi L) (~~ lpin nx ny phi L)
    | L in Sfalse S].
Proof.
apply/setP => u; apply/idP/idP.
- rewrite in_setI => /andP[hA hG].
  have [L LS /andP[hv /eqP eu]] := GS_shape hG.
  apply/imsetP; exists L => //; rewrite inE LS hv /=.
  by move: hA; rewrite eu (gamOf_Acol_in hv).
- case/imsetP => L; rewrite inE => /andP[LS /andP[hv hne]] ->.
  by rewrite in_setI (gamOf_Acol_in hv) hne (gamOf_GS LS hv).
Qed.

(** [D(S)] is the number of existential variables on which [S] carries a false
    literal. *)
Theorem DD_counts_variables (S : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi S -> DD S = #|[set ovar u | u in Ab s :&: GS S]|.
Proof. by move=> HS; rewrite (card_in_imset (ovar_inj_on HS)). Qed.

(** *** §3.5 Lemma 21(a): literal cliques *)

Theorem literal_rule (S : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi S ->
  (#|Ab s :&: missU (missv nx ny phi) S| < #|S|)
  <-> (#|S| = MM nx ny phi /\ chooses_one_per_clause nx ny phi S
       /\ all_x_lits_true nx ny phi rx S).
Proof.
move=> HS.
case Hz : (S == set0).
  move/eqP: Hz => Hz; rewrite Hz cards0.
  split => [|[e _]]; first by rewrite ltn0.
  by have := MM_ge2 nx ny phi; rewrite -e.
have Hne : S != set0 by rewrite Hz.
have Hle := card_lit_clique HS.
have Hid := count_identity HS Hne.
have HM := MM_ge2 nx ny phi.
split.
- rewrite Hid => hlt.
  have eD : DD S = 0 by lia.
  have eS : #|S| = MM nx ny phi by lia.
  by split => //; split; [exact: chooses_one_of_card | apply/DD0_iff].
- move=> [eS [_ /DD0_iff eD]].
  by rewrite Hid eD eS; lia.
Qed.

(** *** §3.6 Single helpers *)

Lemma single_helper_ok (h : 'I_(NV nx ny phi)) (b : bool)
      (T : {set 'I_(NV nx ny phi)}) :
  is_helper nx ny phi h -> T \subset [set h] -> mono c b T ->
  #|T| <= #|Ab b :&: missU (missv nx ny phi) T|.
Proof.
move=> hh Th mT.
have [j [b0 [hj Kh _ Mh]]] := helper_data hh.
move: Th; rewrite subset1 => /orP[/eqP eT|/eqP eT]; last by rewrite eT cards0.
have hT : h \in T by rewrite eT set11.
rewrite eT cards1 missU1 Mh card_gt0; apply/set0Pn.
exists (gam_v nx ny phi j b0); rewrite in_setI set11 andbT.
apply: Acol_in; first by apply: inAnch; rewrite (@vk_gam _ _ _ j b0 hj).
have eh : h = help_v nx ny phi j b0
  by apply: vk_inj; rewrite Kh (@vk_help _ _ _ j b0 hj).
by rewrite -(@Hhelp j b0 hj) -eh; exact: (mT h hT).
Qed.

(** There is no literal vertex in the colour of Ρ. *)
Lemma lit_clique_rho (T : {set 'I_(NV nx ny phi)}) :
  lit_clique nx ny phi T -> mono c (~~ s) T -> T = set0.
Proof.
move=> HT mT; apply/eqP; rewrite -subset0; apply/subsetP => L LT.
have : (~~ s) = s by rewrite -(mT L LT) (Hlit (lit_of_clique HT LT)).
by case: s.
Qed.

(** *** §3.7 No clique in the colour of Ρ violates the rule *)

Theorem rho_side_ok (T : {set 'I_(NV nx ny phi)}) :
  T \subset ~: Anch nx ny phi -> clique (intended nx ny phi) T ->
  mono c (~~ s) T ->
  #|T| <= #|Ab (~~ s) :&: missU (missv nx ny phi) T|.
Proof.
move=> TA cT mT.
case: (inventory TA cT) => [[g Tg]|[h [Th hh]]|HT|[h [hh hT HT Ht0]]].
- exact: (gadget_ok Tg cT mT).
- exact: (single_helper_ok hh Th mT).
- by rewrite (lit_clique_rho HT mT) cards0.
- have e0 : T :\ h = set0 := lit_clique_rho HT (monoS (subD1set T h) mT).
  apply: (single_helper_ok hh _ mT).
  apply/subsetP => u uT; rewrite in_set1.
  case Hu : (u == h) => //.
  have hd : u \in T :\ h by rewrite in_setD1 Hu uT.
  by move: hd; rewrite e0 in_set0.
Qed.

(** *** §3.8 Lemma 21(b): a helper with literals never violates the rule

    The literals avoid clause [t₀], so there are at most [M-1] of them and the
    clique has at most [M] vertices. It misses [Π₀ ∪ {γ}], which has [M]
    elements. *)

Theorem helper_rule (h : 'I_(NV nx ny phi)) (T : {set 'I_(NV nx ny phi)})
        (b : bool) :
  is_helper nx ny phi h -> h \in T -> lit_clique nx ny phi (T :\ h) ->
  T :\ h \subset ~: clause_t0 nx ny phi -> mono c b T ->
  #|T| <= #|Ab b :&: missU (missv nx ny phi) T|.
Proof.
move=> hh hT HS Ht0 mT.
have [j [b0 [hj Kh _ Mh]]] := helper_data hh.
have hgA : gam_v nx ny phi j b0 \in Ab b.
  apply: Acol_in; first by apply: inAnch; rewrite (@vk_gam _ _ _ j b0 hj).
  have eh : h = help_v nx ny phi j b0
    by apply: vk_inj; rewrite Kh (@vk_help _ _ _ j b0 hj).
  by rewrite -(@Hhelp j b0 hj) -eh; exact: (mT h hT).
case Hz : (T :\ h == set0).
  move/eqP: Hz => Hz; apply: (single_helper_ok hh _ mT).
  apply/subsetP => u uT; rewrite in_set1.
  case Hu : (u == h) => //.
  have hd : u \in T :\ h by rewrite in_setD1 Hu uT.
  by move: hd; rewrite Hz in_set0.
have Hne : T :\ h != set0 by rewrite Hz.
have /set0Pn[L0 L0S] := Hne.
have kL0 : lit_k (vk nx ny phi L0) := lit_of_clique HS L0S.
have L0T : L0 \in T by move: L0S; rewrite in_setD1 => /andP[].
have eb : b = s by rewrite -(mT L0 L0T) (Hlit kL0).
have sub : Pi0 nx ny phi :|: [set gam_v nx ny phi j b0]
           \subset Ab b :&: missU (missv nx ny phi) T.
  apply/subsetP => u; rewrite in_setU in_setI => /orP[hu|].
    apply/andP; split; first by rewrite eb; exact: (subsetP Pi0_Acol).
    by apply/bigcupP; exists L0 => //; rewrite (missv_lit kL0) in_setU hu.
  rewrite in_set1 => /eqP ->; apply/andP; split => //.
  by apply/bigcupP; exists h => //; rewrite Mh in_set1.
have hdisj : Pi0 nx ny phi :&: [set gam_v nx ny phi j b0] = set0.
  apply/setP => u; rewrite in_setI in_set1 in_set0.
  apply/negbTE/negP => /andP[hp /eqP eu].
  have [n en] := Pi0_kind hp.
  by move: en; rewrite eu (@vk_gam _ _ _ j b0 hj).
have hcard : (MM nx ny phi).-1 + 1 <= #|Ab b :&: missU (missv nx ny phi) T|.
  apply: leq_trans (subset_leq_card sub).
  by rewrite cardsU hdisj cards0 subn0 card_Pi0 cards1.
have hTe : #|T| = #|T :\ h| + 1.
  by have := cardsD1 h T; rewrite hT => ->; exact: addnC.
have hSle := card_lit_clique_t0 HS Ht0.
by apply: leq_trans hcard; rewrite hTe; lia.
Qed.

(** *** §3.9 The counting rule, by the cases of the inventory *)

Definition no_full_choice : Prop :=
  forall S : {set 'I_(NV nx ny phi)}, lit_clique nx ny phi S ->
    ~ (#|S| = MM nx ny phi /\ chooses_one_per_clause nx ny phi S
       /\ all_x_lits_true nx ny phi rx S).

Theorem rule_of_hyps :
  no_full_choice ->
  rule_ineq (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi) c.
Proof.
move=> Hnf b T TA cT mT.
case: (inventory TA cT) => [[g Tg]|[h [Th hh]]|HT|[h [hh hT HT Ht0]]].
- exact: (gadget_ok Tg cT mT).
- exact: (single_helper_ok hh Th mT).
- case Hz : (T == set0).
    by move/eqP: Hz => Hz; rewrite Hz cards0.
  have Hne : T != set0 by rewrite Hz.
  have /set0Pn[L0 L0T] := Hne.
  have eb : b = s by rewrite -(mT L0 L0T) (Hlit (lit_of_clique HT L0T)).
  rewrite eb leqNgt; apply/negP => hlt.
  by apply: (Hnf T HT); apply/(literal_rule HT).
- exact: (helper_rule hh hT HT Ht0 mT).
Qed.

(** Validity follows when the anchors split evenly. *)
Theorem valid_of_hyps :
  #|Acol (Anch nx ny phi) c true| = kk nx ny phi - 1 ->
  #|Acol (Anch nx ny phi) c false| = kk nx ny phi - 1 ->
  no_full_choice -> valid (intended nx ny phi) (kk nx ny phi) c.
Proof.
by move=> Ht Hf Hnf; apply/budget0_intended; split=> //; exact: rule_of_hyps.
Qed.

End Rule.

Arguments no_full_choice : clear implicits.

(** ** §4 A valid colouring satisfies the six hypotheses *)

Section FromValid.

Variables (nx ny : nat) (phi : dnf).
Variable c : 'I_(NV nx ny phi) -> bool.
Hypothesis Hv : valid (intended nx ny phi) (kk nx ny phi) c.

Lemma valid_Hgadget (g : ginstid) :
  local_ok (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi)
           (gadget_verts nx ny phi g) c.
Proof.
apply: (local_of_rule (rule_of_valid Hv)).
exact: (@gadget_verts_nonanch nx ny phi g).
Qed.

Lemma valid_Hlit (s : bool) :
  (forall i, i < xx nx ny phi -> c (pi_v nx ny phi i) = s) ->
  forall L, lit_k (vk nx ny phi L) -> c L = s.
Proof.
by move=> Hpi L hL; rewrite (literal_colour_k Hv hL) (Hpi 0 (xx_gt0 nx ny phi)).
Qed.

End FromValid.

(** ** §5 A valid colouring gives a witness

    If some [ay] satisfied the clause set together with [x = read_x c], the
    literals chosen by [ay], one true literal per clause, would form a clique that
    violates the rule. *)

Section Forward.

Variables (nx ny : nat) (phi : dnf).

(** The literal chosen in clause [t]: the first one that [asg] satisfies. *)
Definition wsl (asg : nat -> bool) (t : nat) : nat :=
  find (sat_lit asg) (nth [::] (clauses nx ny phi) t).

Definition wit (asg : nat -> bool) (t : nat) : 'I_(NV nx ny phi) :=
  lit_v nx ny phi t (wsl asg t).

Definition witS (asg : nat -> bool) : {set 'I_(NV nx ny phi)} :=
  [set wit asg (val t) | t : 'I_(MM nx ny phi)].

Variable asg : nat -> bool.
Hypothesis He : cnf_eval (clauses nx ny phi) asg.

Lemma wsl_lt t : t < MM nx ny phi ->
  wsl asg t < size (nth [::] (clauses nx ny phi) t).
Proof.
move=> ht; rewrite /wsl -has_find.
by have := (all_nthP [::] He) t ht.
Qed.

Lemma wsl_sat t : t < MM nx ny phi ->
  sat_lit asg (litp nx ny phi t (wsl asg t)).
Proof.
move=> ht; rewrite /litp /wsl; apply: nth_find.
by have := (all_nthP [::] He) t ht.
Qed.

Lemma vk_wit t : t < MM nx ny phi ->
  vk nx ny phi (wit asg t) = KLit t (wsl asg t).
Proof. by move=> ht; apply: vk_lit => //; exact: wsl_lt. Qed.

Lemma lit_wit t : t < MM nx ny phi -> lit_k (vk nx ny phi (wit asg t)).
Proof. by move=> ht; rewrite (vk_wit ht). Qed.

Lemma lcls_wit t : t < MM nx ny phi -> lcls nx ny phi (wit asg t) = t.
Proof. by move=> ht; rewrite /lcls (vk_wit ht). Qed.

(** The chosen literal is true under [asg]. *)
Lemma wit_sat t : t < MM nx ny phi ->
  asg (lvar nx ny phi (wit asg t)) = lpin nx ny phi (wit asg t).
Proof.
move=> ht; have := wsl_sat ht.
by rewrite /lvar /lpin /klit (vk_wit ht) /sat_lit => /eqP.
Qed.

Lemma witS_out (L : 'I_(NV nx ny phi)) :
  L \in witS asg -> exists2 t, t < MM nx ny phi & L = wit asg t.
Proof. by case/imsetP => t _ ->; exists (val t) => //; exact: ltn_ord. Qed.

Lemma wit_inj : injective (fun t : 'I_(MM nx ny phi) => wit asg (val t)).
Proof.
move=> t t' e; apply: val_inj.
have h : lcls nx ny phi (wit asg (val t)) = lcls nx ny phi (wit asg (val t'))
  by rewrite e.
by move: h; rewrite (lcls_wit (ltn_ord t)) (lcls_wit (ltn_ord t')).
Qed.

Lemma card_witS : #|witS asg| = MM nx ny phi.
Proof. by rewrite card_imset ?cardsT ?card_ord //; exact: wit_inj. Qed.

Lemma witS_lit_clique : lit_clique nx ny phi (witS asg).
Proof.
split.
- apply/subsetP => L /witS_out[t ht ->].
  by rewrite mem_lit_verts (lit_wit ht).
- move=> L L' /witS_out[t ht ->] /witS_out[t' ht' ->] ne.
  rewrite (lcls_wit ht) (lcls_wit ht'); apply: contra ne => /eqP e.
  by rewrite e.
- move=> L L' /witS_out[t ht ->] /witS_out[t' ht' ->] ev.
  by rewrite -(wit_sat ht) -(wit_sat ht') ev.
Qed.

Lemma witS_chooses : chooses_one_per_clause nx ny phi (witS asg).
Proof.
move=> t ht; exists (wit asg t); last exact: lcls_wit.
by apply/imsetP; exists (Ordinal ht).
Qed.

Lemma witS_all_true (ax : nat -> bool) (ay : nat -> bool) :
  asg = split_asg nx ax ay -> all_x_lits_true nx ny phi ax (witS asg).
Proof.
move=> easg.
have hax : forall v, v < nx -> asg v = ax v.
  by move=> v hv; rewrite easg /split_asg hv.
move=> L /witS_out[t ht ->] hv.
by rewrite -(wit_sat ht) (hax _ hv).
Qed.

End Forward.

(** ** §6 The canonical colouring

    Colour [true]: Π, its chain, the anchors [γ_j^{x_j}], the [z] or [z'] and the
    helper of each of these, all [w̃], [w̃'], and all literals. Colour [false]: the
    rest. *)

(** [local_ok] for a subset of a gadget, and for the empty set. *)
Lemma local_okS (V : finType) (compat : rel V) (A : {set V})
      (miss : V -> {set V}) (G G' : {set V}) (cc : V -> bool) :
  G \subset G' -> local_ok compat A miss G' cc -> local_ok compat A miss G cc.
Proof.
by move=> sub H b T TG cT mT; apply: H => //; apply: subset_trans TG sub.
Qed.

Lemma local_ok0 (V : finType) (compat : rel V) (A : {set V})
      (miss : V -> {set V}) (cc : V -> bool) :
  local_ok compat A miss set0 cc.
Proof. by move=> b T; rewrite subset0 => /eqP ->; rewrite cards0. Qed.

Definition kcol (ax : nat -> bool) (v : vkind) : bool :=
  match v with
  | KPi _        => true
  | KRho _       => false
  | KGam j b     => b == ax j
  | KEqZ sd _ _  => ~~ sd            (* π-chain true, ρ-chain false *)
  | KEqY sd _    => ~~ sd
  | KPz j b      => b == ax j        (* the colour of their γ *)
  | KPw _ _      => false            (* the colour of ρ₀ *)
  | KPwt _ _     => true             (* the colour of π₀ *)
  | KHelp j b    => b == ax j        (* the colour of their γ *)
  | KLit _ _     => true
  end.

Definition ccan (nx ny : nat) (phi : dnf) (ax : nat -> bool)
    (i : 'I_(NV nx ny phi)) : bool := kcol ax (vk nx ny phi i).
Arguments ccan : clear implicits.

Section Canonical.

Variables (nx ny : nat) (phi : dnf).
Variable ax : nat -> bool.

Local Notation cc := (ccan nx ny phi ax).

(** *** §6.1 The five hypotheses on colours *)

Lemma ccan_pi i : i < xx nx ny phi -> cc (pi_v nx ny phi i) = true.
Proof. by move=> h; rewrite /ccan (vk_pi h). Qed.

Lemma ccan_rho i : i < xx nx ny phi -> cc (rho_v nx ny phi i) = ~~ true.
Proof. by move=> h; rewrite /ccan (vk_rho h). Qed.

Lemma ccan_gamE j (b : bool) :
  j < nx -> cc (gam_v nx ny phi j b) = (b == ax j).
Proof. by move=> h; rewrite /ccan (@vk_gam _ _ _ j b h). Qed.

Lemma ccan_gam j :
  j < nx -> cc (gam_v nx ny phi j false) != cc (gam_v nx ny phi j true).
Proof. by move=> h; rewrite !ccan_gamE //; case: (ax j). Qed.

Lemma ccan_help j (b : bool) :
  j < nx -> cc (help_v nx ny phi j b) = cc (gam_v nx ny phi j b).
Proof.
by move=> h; rewrite /ccan (@vk_help _ _ _ j b h) (@vk_gam _ _ _ j b h).
Qed.

Lemma ccan_lit L : lit_k (vk nx ny phi L) -> cc L = true.
Proof. by rewrite /ccan; case: (vk nx ny phi L). Qed.

(** The assignment read off the canonical colouring is the one it was built
    from. *)
Lemma ccan_read_x j : j < nx -> @read_x nx ny phi cc j = ax j.
Proof.
move=> h; rewrite /read_x (@ccan_gamE j true h) (ccan_pi (xx_gt0 nx ny phi)).
by case: (ax j).
Qed.

(** *** §6.2 The anchors split evenly *)

Lemma card_Acol_can (b : bool) :
  #|Acol (Anch nx ny phi) cc b|
  = count (fun v => anch_k v && (kcol ax v == b)) (vlist nx ny phi).
Proof.
rewrite -(card_vk_count nx ny phi (fun v => anch_k v && (kcol ax v == b))).
by apply: eq_card => i; rewrite !inE.
Qed.

Lemma count_can_pis (b : bool) (n : nat) :
  count (fun v => anch_k v && (kcol ax v == b)) (pis n) = if b then n else 0.
Proof.
rewrite /pis count_map -{2}(size_iota 0 n).
elim: (iota 0 n) => [|i l IH] /=; first by case: b.
by rewrite {}IH; case: b.
Qed.

Lemma count_can_rhos (b : bool) (n : nat) :
  count (fun v => anch_k v && (kcol ax v == b)) (rhos n) = if b then 0 else n.
Proof.
rewrite /rhos count_map -{2}(size_iota 0 n).
elim: (iota 0 n) => [|i l IH] /=; first by case: b.
by rewrite {}IH; case: b.
Qed.

Lemma count_can_gams (b : bool) (p : nat) :
  count (fun v => anch_k v && (kcol ax v == b)) (gams p) = p.
Proof.
rewrite /gams -{2}(size_iota 0 p).
elim: (iota 0 p) => [|j l IH] //=.
by rewrite {}IH; case: (ax j); case: b.
Qed.

Lemma count_can_nonanch (b : bool) (l : seq vkind) :
  count anch_k l = 0 ->
  count (fun v => anch_k v && (kcol ax v == b)) l = 0.
Proof.
elim: l => [|v l IH] //=.
by case: (anch_k v) => //= h; rewrite IH.
Qed.

Theorem card_Acol_can_val (b : bool) :
  #|Acol (Anch nx ny phi) cc b| = kk nx ny phi - 1.
Proof.
rewrite card_Acol_can /vlist !count_cat.
rewrite count_can_pis count_can_rhos count_can_gams.
rewrite !(count_can_nonanch b (count_anch_eqchain _ _)).
rewrite (count_can_nonanch b (count_anch_pgs _)).
rewrite (count_can_nonanch b (count_anch_helps _)).
rewrite (count_can_nonanch b (count_anch_litvs nx ny phi)).
by rewrite kk_pred; case: b => /=; lia.
Qed.

End Canonical.

(** ** §7 The canonical colouring satisfies the rule in each gadget

    §7.1 identifies the vertices of each gadget instance, §7.2 the pairs that are
    not adjacent, and §7.3 applies [eq_gadget_complete] and
    [pair_gadget_complete]. *)

Section GadgetShape.

Variables (nx ny : nat) (phi : dnf).

(** *** §7.1 The vertices of a gadget instance *)

Lemma gadget_verts_eq_lt (sd : bool) (i : nat) (u : 'I_(NV nx ny phi)) :
  u \in gadget_verts nx ny phi (Some sd, i) -> i < (xx nx ny phi).-1.
Proof.
rewrite mem_gadget_verts; have hw := vk_wf u.
by case E : (vk nx ny phi u) => [?|?|??|sd' i' e'|sd' i'|??|??|??|??|??] //=;
   rewrite E in hw => /eqP [] _ ei; rewrite -ei.
Qed.

Lemma gadget_verts_pair_lt (j : nat) (u : 'I_(NV nx ny phi)) :
  u \in gadget_verts nx ny phi (None, j) -> j < nx.
Proof.
rewrite mem_gadget_verts; have hw := vk_wf u.
by case E : (vk nx ny phi u) => [?|?|??|???|??|j' b'|j' b'|j' b'|??|??] //=;
   rewrite E in hw => /eqP [] ej; rewrite -ej.
Qed.

Lemma gadget_verts_sub_eq (sd : bool) (i : nat) :
  gadget_verts nx ny phi (Some sd, i)
  \subset Geq (eqz_v nx ny phi sd i false) (eqy_v nx ny phi sd i)
               (eqz_v nx ny phi sd i true).
Proof.
apply/subsetP => u hu; have hi := gadget_verts_eq_lt hu.
move: hu; rewrite mem_gadget_verts.
case E : (vk nx ny phi u) => [?|?|??|sd' i' e'|sd' i'|??|??|??|??|??] //=;
  move=> /eqP [] esd ei; subst sd' i'.
- have eu : u = eqz_v nx ny phi sd i e'
    by apply: vk_inj; rewrite E (@vk_eqz _ _ _ sd i e' hi).
  by rewrite eu; case: e' {E eu}; [exact: zv_Geq | exact: zu_Geq].
- have -> : u = eqy_v nx ny phi sd i
    by apply: vk_inj; rewrite E (@vk_eqy _ _ _ sd i hi).
  exact: y_Geq.
Qed.

Lemma gadget_verts_sub_pair (j : nat) :
  gadget_verts nx ny phi (None, j)
  \subset Gpair (pz_v nx ny phi j false) (pz_v nx ny phi j true)
                (pw_v nx ny phi j false) (pw_v nx ny phi j true)
                (pwt_v nx ny phi j false) (pwt_v nx ny phi j true).
Proof.
apply/subsetP => u hu; have hj := gadget_verts_pair_lt hu.
move: hu; rewrite mem_gadget_verts.
case E : (vk nx ny phi u) => [?|?|??|???|??|j' b'|j' b'|j' b'|??|??] //=;
  move=> /eqP [] ej; subst j'.
- have eu : u = pz_v nx ny phi j b'
    by apply: vk_inj; rewrite E (@vk_pz _ _ _ j b' hj).
  by rewrite eu; case: b' {E eu}; [exact: z'_G | exact: z_G].
- have eu : u = pw_v nx ny phi j b'
    by apply: vk_inj; rewrite E (@vk_pw _ _ _ j b' hj).
  by rewrite eu; case: b' {E eu}; [exact: w'_G | exact: w_G].
- have eu : u = pwt_v nx ny phi j b'
    by apply: vk_inj; rewrite E (@vk_pwt _ _ _ j b' hj).
  by rewrite eu; case: b' {E eu}; [exact: wt'_G | exact: wt_G].
Qed.

Lemma gadget_verts_eq0 (sd : bool) (i : nat) :
  ~~ (i < (xx nx ny phi).-1) -> gadget_verts nx ny phi (Some sd, i) = set0.
Proof.
move=> hi; apply/setP => u; rewrite in_set0.
by apply/negbTE/negP => /gadget_verts_eq_lt h; rewrite h in hi.
Qed.

Lemma gadget_verts_pair0 (j : nat) :
  ~~ (j < nx) -> gadget_verts nx ny phi (None, j) = set0.
Proof.
move=> hj; apply/setP => u; rewrite in_set0.
by apply/negbTE/negP => /gadget_verts_pair_lt h; rewrite h in hj.
Qed.

(** *** §7.2 Pairs that are not adjacent *)

Lemma no_edge (u w : 'I_(NV nx ny phi)) :
  vk nx ny phi u != vk nx ny phi w ->
  ~~ ikind nx ny phi (vk nx ny phi u) (vk nx ny phi w) ->
  ~~ intended nx ny phi u w.
Proof. by move=> ne hk; rewrite intendedE negb_or val_eqE (vk_neq ne) hk. Qed.

Lemma nedge_eqz (sd : bool) (i : nat) :
  i < (xx nx ny phi).-1 ->
  ~~ intended nx ny phi (eqz_v nx ny phi sd i false)
                        (eqz_v nx ny phi sd i true).
Proof.
move=> hi; apply: no_edge;
  rewrite (@vk_eqz _ _ _ sd i false hi) (@vk_eqz _ _ _ sd i true hi).
- by vkeq.
- by rewrite /ikind /gedge /=.
Qed.

Lemma nedge_pw_pwt (j : nat) (b : bool) :
  j < nx ->
  ~~ intended nx ny phi (pw_v nx ny phi j b) (pwt_v nx ny phi j b).
Proof.
move=> hj; apply: no_edge;
  rewrite (@vk_pw _ _ _ j b hj) (@vk_pwt _ _ _ j b hj).
- by vkeq.
- by rewrite /ikind /gedge /=.
Qed.

Lemma nedge_pw_pz (j : nat) (b : bool) :
  j < nx ->
  ~~ intended nx ny phi (pw_v nx ny phi j b) (pz_v nx ny phi j (~~ b)).
Proof.
move=> hj; apply: no_edge;
  rewrite (@vk_pw _ _ _ j b hj) (@vk_pz _ _ _ j (~~ b) hj).
- by vkeq.
- by rewrite /ikind /gedge /= eqxx; case: b.
Qed.

Lemma nedge_pwt_pz (j : nat) (b : bool) :
  j < nx ->
  ~~ intended nx ny phi (pwt_v nx ny phi j b) (pz_v nx ny phi j (~~ b)).
Proof.
move=> hj; apply: no_edge;
  rewrite (@vk_pwt _ _ _ j b hj) (@vk_pz _ _ _ j (~~ b) hj).
- by vkeq.
- by rewrite /ikind /gedge /= eqxx; case: b.
Qed.

End GadgetShape.

(** *** §7.3 The two gadget lemmas at the canonical colouring *)

Section CanonicalGadget.

Variables (nx ny : nat) (phi : dnf).
Variable ax : nat -> bool.

Local Notation cc := (ccan nx ny phi ax).

Lemma ccan_anc (sd : bool) (i : nat) :
  i < xx nx ny phi -> cc (anc_v nx ny phi sd i) = ~~ sd.
Proof. by move=> h; rewrite /ccan (vk_anc sd h) /anc_k; case: sd. Qed.

Lemma ccan_eqz (sd : bool) (i : nat) (e : bool) :
  i < (xx nx ny phi).-1 -> cc (eqz_v nx ny phi sd i e) = ~~ sd.
Proof. by move=> h; rewrite /ccan (@vk_eqz _ _ _ sd i e h). Qed.

Lemma ccan_eqy (sd : bool) (i : nat) :
  i < (xx nx ny phi).-1 -> cc (eqy_v nx ny phi sd i) = ~~ sd.
Proof. by move=> h; rewrite /ccan (@vk_eqy _ _ _ sd i h). Qed.

Lemma ccan_pz (j : nat) (b : bool) :
  j < nx -> cc (pz_v nx ny phi j b) = cc (gam_v nx ny phi j b).
Proof.
by move=> h; rewrite /ccan (@vk_pz _ _ _ j b h) (@vk_gam _ _ _ j b h).
Qed.

Lemma ccan_pw (j : nat) (b : bool) :
  j < nx -> cc (pw_v nx ny phi j b) = cc (rho_v nx ny phi 0).
Proof.
by move=> h; rewrite /ccan (@vk_pw _ _ _ j b h) (vk_rho (xx_gt0 nx ny phi)).
Qed.

Lemma ccan_pwt (j : nat) (b : bool) :
  j < nx -> cc (pwt_v nx ny phi j b) = cc (pi_v nx ny phi 0).
Proof.
by move=> h; rewrite /ccan (@vk_pwt _ _ _ j b h) (vk_pi (xx_gt0 nx ny phi)).
Qed.

Lemma ccan_local_eq (sd : bool) (i : nat) :
  local_ok (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi)
           (gadget_verts nx ny phi (Some sd, i)) cc.
Proof.
have [hi|hi] := boolP (i < (xx nx ny phi).-1); last first.
  by rewrite (gadget_verts_eq0 sd hi); exact: local_ok0.
apply: (local_okS (@gadget_verts_sub_eq nx ny phi sd i)).
have hi0 : i < xx nx ny phi := eqi_lt hi.
have hi1 : i.+1 < xx nx ny phi := eqi_ltS hi.
have ne : (i == i.+1) = false by apply: ltn_eqF.
apply: (@eq_gadget_complete _ (intended nx ny phi) (@intended_sym nx ny phi)
          (Anch nx ny phi) (missv nx ny phi)
          (anc_v nx ny phi sd i) (anc_v nx ny phi sd i.+1)
          (eqz_v nx ny phi sd i false) (eqy_v nx ny phi sd i)
          (eqz_v nx ny phi sd i true)).
- exact: (anc_in_Anch sd hi0).
- exact: (anc_in_Anch sd hi1).
- by apply: vk_neq; rewrite !vk_anc // /anc_k; case: sd; vkeq; rewrite ne.
- exact: missv_eqz.
- exact: missv_eqy.
- exact: missv_eqz.
- exact: nedge_eqz.
- by rewrite !ccan_anc.
- by rewrite (ccan_eqz sd false hi) (ccan_anc sd hi0).
- by rewrite (ccan_eqy sd hi) (ccan_anc sd hi0).
- by rewrite (ccan_eqz sd true hi) (ccan_anc sd hi0).
Qed.

Lemma ccan_local_pair (j : nat) :
  local_ok (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi)
           (gadget_verts nx ny phi (None, j)) cc.
Proof.
have [hj|hj] := boolP (j < nx); last first.
  by rewrite (@gadget_verts_pair0 nx ny phi j hj); exact: local_ok0.
apply: (local_okS (@gadget_verts_sub_pair nx ny phi j)).
have hx : 0 < xx nx ny phi := xx_gt0 nx ny phi.
have Kpi : vk nx ny phi (pi_v nx ny phi 0) = KPi 0 := vk_pi hx.
have Krho : vk nx ny phi (rho_v nx ny phi 0) = KRho 0 := vk_rho hx.
have Kg0 : vk nx ny phi (gam_v nx ny phi j false) = KGam j false
  := @vk_gam _ _ _ j false hj.
have Kg1 : vk nx ny phi (gam_v nx ny phi j true) = KGam j true
  := @vk_gam _ _ _ j true hj.
apply: (@pair_gadget_complete _ (intended nx ny phi) (@intended_sym nx ny phi)
          (Anch nx ny phi) (missv nx ny phi)
          (pi_v nx ny phi 0) (rho_v nx ny phi 0)
          (gam_v nx ny phi j false) (gam_v nx ny phi j true)
          (pz_v nx ny phi j false) (pz_v nx ny phi j true)
          (pw_v nx ny phi j false) (pw_v nx ny phi j true)
          (pwt_v nx ny phi j false) (pwt_v nx ny phi j true)).
- by apply: inAnch; rewrite Kpi.
- by apply: inAnch; rewrite Krho.
- by apply: inAnch; rewrite Kg0.
- by apply: inAnch; rewrite Kg1.
- by apply: vk_neq; rewrite Kpi Krho; vkeq.
- by apply: vk_neq; rewrite Kpi Kg0; vkeq.
- by apply: vk_neq; rewrite Kpi Kg1; vkeq.
- by apply: vk_neq; rewrite Krho Kg0; vkeq.
- by apply: vk_neq; rewrite Krho Kg1; vkeq.
- by apply: vk_neq; rewrite Kg0 Kg1; vkeq.
- exact: missv_pz.
- exact: missv_pz.
- exact: missv_pw.
- exact: missv_pw.
- exact: missv_pwt.
- exact: missv_pwt.
- exact: (@nedge_pw_pwt nx ny phi j false hj).
- exact: (@nedge_pw_pz nx ny phi j false hj).
- exact: (@nedge_pwt_pz nx ny phi j false hj).
- exact: (@nedge_pw_pwt nx ny phi j true hj).
- exact: (@nedge_pw_pz nx ny phi j true hj).
- exact: (@nedge_pwt_pz nx ny phi j true hj).
- by rewrite /ccan Kpi Krho.
- exact: (@ccan_gam nx ny phi ax j hj).
- exact: (ccan_pz false hj).
- exact: (ccan_pz true hj).
- exact: (ccan_pw false hj).
- exact: (ccan_pw true hj).
- exact: (ccan_pwt false hj).
- exact: (ccan_pwt true hj).
Qed.

Theorem ccan_Hgadget (g : ginstid) :
  local_ok (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi)
           (gadget_verts nx ny phi g) cc.
Proof.
by case: g => [[sd|] i]; [exact: ccan_local_eq | exact: ccan_local_pair].
Qed.

End CanonicalGadget.

(** ** §8 A witness gives a valid colouring

    A clique with one literal from every clause and all its existential literals
    true defines an assignment to the universal variables that satisfies every
    clause. *)

Section Backward.

Variables (nx ny : nat) (phi : dnf).

(** The universal assignment read off [S]: a variable is [true] iff some literal
    of [S] on it has pin [true]. *)
Definition ayS (S : {set 'I_(NV nx ny phi)}) : nat -> bool :=
  fun v => [exists L, (L \in S) && ((lvar nx ny phi L == v)
                                    && lpin nx ny phi L)].

Lemma ayS_correct (S : {set 'I_(NV nx ny phi)}) (L : 'I_(NV nx ny phi)) :
  lit_clique nx ny phi S -> L \in S ->
  ayS S (lvar nx ny phi L) = lpin nx ny phi L.
Proof.
move=> HS LS; have [_ _ Hp] := HS.
case E : (lpin nx ny phi L).
  by apply/existsP; exists L; rewrite LS eqxx E.
apply/negbTE/negP => /existsP[L' /andP[L'S /andP[/eqP ev hp]]].
by move: hp; rewrite (Hp _ _ L'S LS ev) E.
Qed.

Theorem cnf_of_choice (S : {set 'I_(NV nx ny phi)}) (ax : nat -> bool) :
  lit_clique nx ny phi S -> chooses_one_per_clause nx ny phi S ->
  all_x_lits_true nx ny phi ax S ->
  cnf_eval (clauses nx ny phi) (split_asg nx ax (ayS S)).
Proof.
move=> HS Hch Hall; apply/(all_nthP [::]) => t ht.
have [L LS eL] := Hch t ht.
have kL : lit_k (vk nx ny phi L) := lit_of_clique HS LS.
apply/hasP; exists (litp nx ny phi t (kslot (vk nx ny phi L))).
  by apply: mem_nth; rewrite -eL; exact: (lslot_lt kL).
rewrite /sat_lit -eL.
have -> : (litp nx ny phi (lcls nx ny phi L) (kslot (vk nx ny phi L))).1
        = lvar nx ny phi L by [].
have -> : (litp nx ny phi (lcls nx ny phi L) (kslot (vk nx ny phi L))).2
        = lpin nx ny phi L by [].
rewrite /split_asg; case: ifP => hv.
- by rewrite (Hall L LS hv) eqxx.
- by rewrite (ayS_correct HS LS) eqxx.
Qed.

End Backward.

(** ** §9 The equivalence

    The general form does not need [dnf_wf]. *)

Theorem colouring_iff_gen (nx ny : nat) (phi : dnf) :
  (exists c, valid (intended nx ny phi) (kk nx ny phi) c)
  <-> sigma2_yes nx ny phi.
Proof.
split.
- (* a valid colouring [c] gives the witness [read_x c] *)
  move=> [c Hv]; apply/sigma2_yes_unsat.
  exists (read_x c) => ay; apply/negP => He.
  have [s Hpi Hrho] := anchors_split Hv.
  have Hgam := pairs_split Hv.
  have Hlit := valid_Hlit Hv Hpi.
  have HS : lit_clique nx ny phi (witS nx ny phi (split_asg nx (read_x c) ay))
    := witS_lit_clique He.
  have hviol :
    #|Acol (Anch nx ny phi) c s
      :&: missU (missv nx ny phi) (witS nx ny phi (split_asg nx (read_x c) ay))|
    < #|witS nx ny phi (split_asg nx (read_x c) ay)|.
    apply/(literal_rule Hpi Hgam HS); split; first exact: (card_witS He).
    split; first exact: (witS_chooses He).
    exact: (@witS_all_true _ _ _ _ He _ _ erefl).
  have hle :
    #|witS nx ny phi (split_asg nx (read_x c) ay)|
    <= #|Acol (Anch nx ny phi) c s
         :&: missU (missv nx ny phi)
                   (witS nx ny phi (split_asg nx (read_x c) ay))|.
    apply: (rule_of_valid Hv).
    + apply: subset_notAnch => L LS.
      by have := lit_of_clique HS LS; case: (vk nx ny phi L).
    + exact: (lit_clique_clique HS).
    + by move=> L LS; apply: Hlit; exact: (lit_of_clique HS LS).
  by move: hviol; rewrite ltnNge hle.
- (* a witness gives the canonical colouring *)
  move=> /sigma2_yes_unsat[ax Hax].
  exists (ccan nx ny phi ax).
  apply: (@valid_of_hyps nx ny phi (ccan nx ny phi ax) true).
  + by move=> i hi; exact: (@ccan_pi nx ny phi ax i hi).
  + by move=> i hi; exact: (@ccan_rho nx ny phi ax i hi).
  + by move=> j hj; exact: (@ccan_gam nx ny phi ax j hj).
  + by move=> j b hj; exact: (@ccan_help nx ny phi ax j b hj).
  + by move=> L hL; exact: (@ccan_lit nx ny phi ax L hL).
  + by move=> g; exact: (@ccan_Hgadget nx ny phi ax g).
  + exact: (@card_Acol_can_val nx ny phi ax true).
  + exact: (@card_Acol_can_val nx ny phi ax false).
  + move=> S HS [eS [Hch Hall]].
    have Hall' : all_x_lits_true nx ny phi ax S.
      move=> L LS hv; rewrite -(@ccan_read_x nx ny phi ax _ hv).
      exact: (Hall L LS hv).
    have := Hax (ayS S).
    by rewrite (cnf_of_choice HS Hch Hall').
Qed.

(** Proposition 1. *)
Theorem colouring_iff (nx ny : nat) (phi : dnf) :
  dnf_wf nx ny phi ->
  ((exists c, valid (intended nx ny phi) (kk nx ny phi) c)
   <-> sigma2_yes nx ny phi).
Proof. by move=> _; exact: colouring_iff_gen. Qed.

(** ** §10 A false instance without a valid colouring

    The instance has no existential variable, one universal variable, and
    [φ = y ∨ y], so it is the instance of [forced.v] §5 with one pin changed. It
    has the same 14 vertices and [k = 3]. That no colouring is valid is proved by
    computation over all [2^14] colourings, not from the theorem of §9. *)

(** *** §10.1 A monochromatic [k]-clique in the matrix refutes [valid] *)

(** The subsequences of [r] of length exactly [k]. *)
Fixpoint ksubs (k : nat) (s : seq nat) : seq (seq nat) :=
  if k is k'.+1 then
    if s is x :: r then [seq x :: u | u <- ksubs k' r] ++ ksubs k r
    else [::]
  else [:: [::]].

Lemma ksubs_size (r : seq nat) (k : nat) (s : seq nat) :
  s \in ksubs k r -> size s = k.
Proof.
elim: r k s => [|x r IH] k s.
  by case: k => [|k] //=; rewrite inE => /eqP ->.
case: k => [|k]; first by rewrite /= inE => /eqP ->.
rewrite /= mem_cat => /orP[/mapP[u hu ->]|hs]; last exact: IH hs.
by rewrite /= (IH _ _ hu).
Qed.

Lemma ksubs_sub (r : seq nat) (k : nat) (s : seq nat) :
  s \in ksubs k r -> subseq s r.
Proof.
elim: r k s => [|x r IH] k s.
  by case: k => [|k] //=; rewrite inE => /eqP ->.
case: k => [|k]; first by rewrite /= inE => /eqP ->.
rewrite /= mem_cat => /orP[/mapP[u hu ->]|hs].
  by rewrite /= eqxx; exact: IH hu.
by apply: subseq_trans (IH _ _ hs) (subseq_cons r x).
Qed.

Definition set_of_seq (n : nat) (s : seq nat) : {set 'I_n} :=
  [set i : 'I_n | val i \in s].

Lemma card_set_of_seq (n : nat) (s : seq nat) :
  uniq s -> {subset s <= iota 0 n} -> size s <= #|set_of_seq n s|.
Proof.
move=> us hsub.
have hc : #|set_of_seq n s| = size [seq x <- iota 0 n | x \in s].
  rewrite size_filter -val_enum_ord count_map -card_count.
  by apply: eq_card => i; rewrite inE.
rewrite hc; apply: (uniq_leq_size us) => x hx.
by rewrite mem_filter hx /=; apply: hsub.
Qed.

(** Some [k]-subset of a colour class is a clique of the adjacency matrix. *)
Definition kviol (M : seq (seq bool)) (col : seq bool) (n k : nat) : bool :=
  has (clique_seq M) (ksubs k [seq i <- iota 0 n | nth false col i == true])
  || has (clique_seq M) (ksubs k [seq i <- iota 0 n | nth false col i == false]).

Theorem kviol_invalid (n : nat) (E : rel 'I_n) (M : seq (seq bool))
        (col : seq bool) (k : nat) :
  (forall i j : 'I_n, nth false (nth [::] M (val i)) (val j) = E i j) ->
  kviol M col n k -> ~ valid E k (col_fun n col).
Proof.
move=> HM Hk Hv.
have key : forall (b : bool) (s : seq nat),
    s \in ksubs k [seq i <- iota 0 n | nth false col i == b] ->
    clique_seq M s -> False.
  move=> b s hs hcl.
  have hsub0 := ksubs_sub hs.
  have hsz := ksubs_size hs.
  have hsub : subseq s (iota 0 n)
    := subseq_trans hsub0 (filter_subseq _ _).
  have hu : uniq s := subseq_uniq hsub (iota_uniq 0 n).
  have hmem : {subset s <= iota 0 n} := mem_subseq hsub.
  have hb : forall x, x \in s -> nth false col x = b.
    move=> x hx; have := mem_subseq hsub0 hx.
    by rewrite mem_filter => /andP[/eqP].
  have cS : clique E (set_of_seq n s).
    move=> u v; rewrite !inE => hu' hv' _.
    by rewrite -HM; have := allP (allP hcl _ hu') _ hv'.
  have eS : {in set_of_seq n s &, forall u v,
               col_fun n col u = col_fun n col v}.
    move=> u v; rewrite !inE => hu' hv'.
    by rewrite /col_fun (hb _ hu') (hb _ hv').
  have h1 := Hv (set_of_seq n s) cS eS.
  have h2 := card_set_of_seq hu hmem.
  rewrite hsz in h2.
  by move: h1; rewrite ltnNge h2.
by move: Hk => /orP[] /hasP[s hs hcl];
   [exact: (key true s hs hcl) | exact: (key false s hs hcl)].
Qed.

(** Every colouring of [ 'I_n ] is a [col_fun]. *)
Definition colof (n : nat) (c : 'I_n -> bool) : seq bool :=
  [seq c i | i <- enum 'I_n].

Lemma size_colof (n : nat) (c : 'I_n -> bool) : size (colof c) = n.
Proof. by rewrite /colof size_map size_enum_ord. Qed.

Lemma col_fun_colof (n : nat) (c : 'I_n -> bool) (i : 'I_n) :
  col_fun n (colof c) i = c i.
Proof.
have h : (i : nat) < size (enum 'I_n) by rewrite size_enum_ord; exact: ltn_ord.
by rewrite /col_fun /colof (nth_map i false c h) nth_ord_enum.
Qed.

Fixpoint all_cols (n : nat) : seq (seq bool) :=
  if n is m.+1 then
    [seq false :: u | u <- all_cols m] ++ [seq true :: u | u <- all_cols m]
  else [:: [::]].

Lemma mem_all_cols (n : nat) (col : seq bool) :
  size col = n -> col \in all_cols n.
Proof.
elim: n col => [|m IH] col; first by move/size0nil ->; rewrite inE.
case: col => [//|b col] [hsz] /=; rewrite mem_cat; case: b.
  by apply/orP; right; apply: map_f; exact: IH.
by apply/orP; left; apply: map_f; exact: IH.
Qed.

(** *** §10.2 The false instance, and all its colourings *)

(** [φ = y ∨ y] on one universal variable and no existential variable. *)
Definition phi1 : dnf := [:: [:: (0, true)]; [:: (0, true)]].

Example dnf_wf_no : dnf_wf 0 1 phi1. Proof. by vm_compute. Qed.

(** The formula is false: take [y = false]. *)
Example sigma2_no_example : ~ sigma2_yes 0 1 phi1.
Proof.
move=> [ax H]; have := H (fun _ => false).
by rewrite /dnf_eval /sat_term /sat_lit /split_asg /=.
Qed.

(** Its parameters and vertices are those of the instance of [forced.v] §5. *)
Example MM_no : MM 0 1 phi1 = 3. Proof. by vm_compute. Qed.
Example xx_no : xx 0 1 phi1 = 2. Proof. by vm_compute. Qed.
Example kk_no : kk 0 1 phi1 = 3. Proof. by vm_compute. Qed.
Example NV_no : NV 0 1 phi1 = 14. Proof. by vm_compute. Qed.

Example vlist_no :
  vlist 0 1 phi1
  = [:: KPi 0; KPi 1; KRho 0; KRho 1;
        KEqZ false 0 false; KEqY false 0; KEqZ false 0 true;
        KEqZ true 0 false; KEqY true 0; KEqZ true 0 true;
        KLit 0 0; KLit 1 0; KLit 2 0; KLit 2 1].
Proof. by vm_compute. Qed.

(** Each of the [2^14] colourings has a monochromatic 3-clique. The [let]s make
    [vm_compute] build the adjacency matrix once. *)
Example no_valid_seq_example :
  (let M := adj_matrix 0 1 phi1 in
   let n := NV 0 1 phi1 in
   let k := kk 0 1 phi1 in
   all (fun col => kviol M col n k) (all_cols n)).
Proof. by vm_compute. Qed.

Lemma no_valid_seq_example' :
  all (fun col => kviol (adj_matrix 0 1 phi1) col (NV 0 1 phi1) (kk 0 1 phi1))
      (all_cols (NV 0 1 phi1)).
Proof. exact: no_valid_seq_example. Qed.

(** Hence no colouring of the graph is valid. *)
Theorem no_valid_colouring_example :
  ~ (exists c, valid (intended 0 1 phi1) (kk 0 1 phi1) c).
Proof.
move=> [c Hv].
have Hv' : valid (intended 0 1 phi1) (kk 0 1 phi1)
                 (col_fun (NV 0 1 phi1) (colof c)).
  move=> S cS eS; apply: (Hv S cS) => u v uS vS.
  by rewrite -(col_fun_colof c u) -(col_fun_colof c v); exact: eS.
apply: (kviol_invalid (@adj_matrixE 0 1 phi1) _ Hv').
by apply: (allP no_valid_seq_example'); apply/mem_all_cols/size_colof.
Qed.

(** The same check fails on the true instance of [forced.v] §5, as it must: its
    colouring [col0] has no monochromatic 3-clique. *)
Example kviol_neg_yes :
  kviol (adj_matrix 0 1 phi0) col0 (NV 0 1 phi0) (kk 0 1 phi0) = false.
Proof. by vm_compute. Qed.

Example no_valid_seq_neg_yes :
  (let M := adj_matrix 0 1 phi0 in
   let n := NV 0 1 phi0 in
   let k := kk 0 1 phi0 in
   all (fun col => kviol M col n k) (all_cols n)) = false.
Proof. by vm_compute. Qed.

(** The true instance has a valid colouring and the false one has none. *)
Corollary valid_both_answers :
  (exists c, valid (intended 0 1 phi0) (kk 0 1 phi0) c)
  /\ ~ (exists c, valid (intended 0 1 phi1) (kk 0 1 phi1) c).
Proof. by split; [exists c0; exact: valid_example | exact: no_valid_colouring_example]. Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check missv_lit.
Print Assumptions missv_lit.
Check card_lit_clique.
Print Assumptions card_lit_clique.
Check card_lit_clique_t0.
Print Assumptions card_lit_clique_t0.
Check gamOf_same_var.
Print Assumptions gamOf_same_var.
Check count_identity.
Print Assumptions count_identity.
Check DD_counts_variables.
Print Assumptions DD_counts_variables.
Check literal_rule.
Print Assumptions literal_rule.
Check rho_side_ok.
Print Assumptions rho_side_ok.
Check helper_rule.
Print Assumptions helper_rule.
Check rule_of_hyps.
Print Assumptions rule_of_hyps.
Check valid_of_hyps.
Print Assumptions valid_of_hyps.
Check ccan_Hgadget.
Print Assumptions ccan_Hgadget.
Check card_Acol_can_val.
Print Assumptions card_Acol_can_val.
Check cnf_of_choice.
Print Assumptions cnf_of_choice.
Check colouring_iff_gen.
Print Assumptions colouring_iff_gen.
Check colouring_iff.
Print Assumptions colouring_iff.
Check kviol_invalid.
Print Assumptions kviol_invalid.
Check sigma2_no_example.
Print Assumptions sigma2_no_example.
Check no_valid_colouring_example.
Print Assumptions no_valid_colouring_example.
Check valid_both_answers.
Print Assumptions valid_both_answers.
