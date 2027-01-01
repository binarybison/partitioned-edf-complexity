(** * The cliques of non-anchors

    PAPER: Lemma 19 (inventory of free cliques, [inventory]).

    Every clique of the graph that avoids the anchors is

      (1) a subset of one gadget instance,
      (2) a single helper,
      (3) a set of literal vertices with at most one literal per clause and no
          two opposite literals of one variable, or
      (4) such a set, avoiding clause [t0], together with exactly one helper.

    The notions used in the statement:

    - [gadget_verts nx ny phi g] is the set of vertices of the gadget instance
      [g], where [ginst_of] reads the instance off the constructor:
      [Some (Some s, i)] for the must-equal gadget [i] of chain [s],
      [Some (None, j)] for the pair-splitting gadget [j], [None] otherwise.
    - [is_helper nx ny phi h] says that [h] is a helper.
    - [lit_clique nx ny phi S] says that [S] consists of literal vertices, that
      they have pairwise distinct clause indices, and that any two of them on the
      same variable have the same pin. [lit_cliqueP] proves that this is
      equivalent to being a clique of literal vertices.
    - [clause_t0 nx ny phi] is the set of literal vertices of clause [t₀].

    Case (2) is the case of (4) with no literals. It is listed because the paper
    lists it. *)

From mathcomp Require Import boot order.
From PartitionedEDF.strong_pscp Require Import budget0_rule source graph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 Helpers and literals

    With [anch_k] and [gadget_k] of [graph.v], these partition the kinds. *)

Definition helper_k (v : vkind) : bool :=
  if v is KHelp _ _ then true else false.

Definition lit_k (v : vkind) : bool :=
  if v is KLit _ _ then true else false.

Lemma kind_split (v : vkind) : [|| anch_k v, gadget_k v, helper_k v | lit_k v].
Proof. by case: v. Qed.

Lemma nonanch_kind (v : vkind) :
  ~~ anch_k v -> ~~ gadget_k v -> helper_k v || lit_k v.
Proof. by case: v. Qed.

Lemma gadget_not_anch (v : vkind) : gadget_k v -> ~~ anch_k v.
Proof. by case: v. Qed.

Lemma helper_not_anch (v : vkind) : helper_k v -> ~~ anch_k v.
Proof. by case: v. Qed.

Lemma helper_not_gadget (v : vkind) : helper_k v -> ~~ gadget_k v.
Proof. by case: v. Qed.

Lemma lit_not_anch (v : vkind) : lit_k v -> ~~ anch_k v.
Proof. by case: v. Qed.

Lemma lit_not_gadget (v : vkind) : lit_k v -> ~~ gadget_k v.
Proof. by case: v. Qed.

Lemma helper_not_lit (v : vkind) : helper_k v -> ~~ lit_k v.
Proof. by case: v. Qed.

Lemma lit_not_helper (v : vkind) : lit_k v -> ~~ helper_k v.
Proof. by case: v. Qed.

(** ** §2 Gadget instances

    The gadget instance of a vertex, read off the constructor: [(Some s, i)] for
    the must-equal gadget [i] of chain [s] (the π-chain when [s = false], the
    ρ-chain when [s = true]) and [(None, j)] for the pair-splitting gadget of
    variable [j]. *)

Definition ginstid := (option bool * nat)%type.

Definition ginst_of (v : vkind) : option ginstid :=
  match v with
  | KEqZ s i _ => Some (Some s, i)
  | KEqY s i   => Some (Some s, i)
  | KPz j _    => Some (None, j)
  | KPw j _    => Some (None, j)
  | KPwt j _   => Some (None, j)
  | _          => None
  end.

Lemma gadget_kE (v : vkind) : gadget_k v = (ginst_of v != None).
Proof. by case: v. Qed.

Lemma ginst_ofN (v : vkind) : ~~ gadget_k v -> ginst_of v = None.
Proof. by case: v. Qed.

(** An edge inside a gadget joins two gadget vertices of the same instance. *)

Lemma gedge_gadgetl (u w : vkind) : gedge u w -> gadget_k u.
Proof. by rewrite /gedge /gedge_dir; case: u; case: w. Qed.

Lemma gedge_gadgetr (u w : vkind) : gedge u w -> gadget_k w.
Proof. by rewrite /gedge /gedge_dir; case: u; case: w. Qed.

Lemma gedge_inst (u w : vkind) : gedge u w -> ginst_of u = ginst_of w.
Proof.
case: u => [?|?|??|s i e|s i|j b|j b|j b|??|??];
case: w => [?|?|??|s' i' e'|s' i'|j' b'|j' b'|j' b'|??|??] //=;
  rewrite /gedge /= ?orbF ?orFb;
  by first [ move=> /andP[/eqP-> /eqP->]
           | move=> /andP[/eqP-> _]
           | case/orP => /andP[/andP[/eqP-> _] _] ].
Qed.

(** ** §3 The rows of the table that are used *)

(** A gadget vertex is compatible with a non-anchor only along an edge of its
    gadget, so never with a helper or a literal. *)
Lemma ikind_gadget nx ny phi (u w : vkind) :
  gadget_k u -> ~~ anch_k w -> ikind nx ny phi u w = gedge u w.
Proof.
move=> gu aw; rewrite /ikind (negbTE (gadget_not_anch gu)) (negbTE aw) gu.
by [].
Qed.

(** *** Reading a literal vertex

    [kcls] and [kslot] are the clause index and slot of a literal vertex (0
    otherwise), and [klit] is the literal in that slot. *)

Definition kcls (v : vkind) : nat := if v is KLit t _ then t else 0.
Definition kslot (v : vkind) : nat := if v is KLit _ sl then sl else 0.

Definition klit (nx ny : nat) (phi : dnf) (v : vkind) : lit :=
  litp nx ny phi (kcls v) (kslot v).

(** Helpers are pairwise incompatible, and a helper is compatible with a
    non-anchor only if that is a literal outside clause [t0]. *)
Lemma ikind_helper nx ny phi (u w : vkind) :
  helper_k u -> ~~ anch_k w -> ikind nx ny phi u w ->
  lit_k w && (kcls w != t0idx phi).
Proof.
case: u => [?|?|??|???|??|??|??|??|j b|??] // _.
by case: w => [?|?|??|???|??|??|??|??|??|t sl].
Qed.

(** Two literal vertices are compatible exactly when they sit in different
    clauses and do not carry opposite pins of one variable. *)
Lemma ikind_lit2 nx ny phi (u w : vkind) :
  lit_k u -> lit_k w ->
  ikind nx ny phi u w
  = (kcls u != kcls w) &&
    ~~ (((klit nx ny phi u).1 == (klit nx ny phi w).1) &&
        ((klit nx ny phi u).2 != (klit nx ny phi w).2)).
Proof. by case: u => [?|?|??|???|??|??|??|??|??|t sl] //; case: w. Qed.

(** ** §4 The notions used in the statement *)

Section Notions.

Variables (nx ny : nat) (phi : dnf).
Implicit Types (i j : 'I_(NV nx ny phi)) (T S : {set 'I_(NV nx ny phi)}).

(** All the vertices of one gadget instance. *)
Definition gadget_verts (g : ginstid) : {set 'I_(NV nx ny phi)} :=
  [set i | ginst_of (vk nx ny phi i) == Some g].

(** [h] is a helper vertex. *)
Definition is_helper i : bool := helper_k (vk nx ny phi i).

(** The literal vertices. *)
Definition lit_verts : {set 'I_(NV nx ny phi)} :=
  [set i | lit_k (vk nx ny phi i)].

(** The clause index, variable and pin of a literal vertex. *)
Definition lcls i : nat := kcls (vk nx ny phi i).
Definition lvar i : nat := (klit nx ny phi (vk nx ny phi i)).1.
Definition lpin i : bool := (klit nx ny phi (vk nx ny phi i)).2.

(** The literal vertices of the tautological clause [t0]. *)
Definition clause_t0 : {set 'I_(NV nx ny phi)} :=
  [set i | lit_k (vk nx ny phi i) && (lcls i == t0idx phi)].

(** At most one literal per clause, and no opposite pair. *)
Definition lit_clique S : Prop :=
  [/\ S \subset lit_verts,
      {in S &, forall i j, i != j -> lcls i != lcls j}
    & {in S &, forall i j, lvar i = lvar j -> lpin i = lpin j} ].

Lemma mem_gadget_verts g i :
  (i \in gadget_verts g) = (ginst_of (vk nx ny phi i) == Some g).
Proof. by rewrite inE. Qed.

Lemma mem_lit_verts i : (i \in lit_verts) = lit_k (vk nx ny phi i).
Proof. by rewrite inE. Qed.

Lemma mem_clause_t0 i :
  (i \in clause_t0)
  = lit_k (vk nx ny phi i) && (kcls (vk nx ny phi i) == t0idx phi).
Proof. by rewrite inE. Qed.

Lemma mem_nonanch T i :
  T \subset ~: Anch nx ny phi -> i \in T -> ~~ anch_k (vk nx ny phi i).
Proof. by move=> TA iT; have := subsetP TA _ iT; rewrite in_setC inE. Qed.

(** Gadget vertices are not anchors. *)
Lemma gadget_verts_nonanch g : gadget_verts g \subset ~: Anch nx ny phi.
Proof.
apply/subsetP => i; rewrite mem_gadget_verts in_setC inE => /eqP e.
by apply: gadget_not_anch; rewrite gadget_kE e.
Qed.

Lemma gadget_verts_disjoint g g' i :
  g != g' -> i \in gadget_verts g -> i \notin gadget_verts g'.
Proof.
move=> ne; rewrite !mem_gadget_verts => /eqP ->.
by apply: contra ne => /eqP [] ->.
Qed.

(** *** §4.1 [lit_clique] means a clique of literal vertices *)

(** Compatibility of two literal vertices, in terms of [lcls], [lvar], [lpin]. *)
Lemma intended_litE (i j : 'I_(NV nx ny phi)) :
  i != j -> i \in lit_verts -> j \in lit_verts ->
  intended nx ny phi i j
  = (lcls i != lcls j) && ~~ ((lvar i == lvar j) && (lpin i != lpin j)).
Proof.
move=> ne; rewrite !mem_lit_verts => li lj.
by rewrite /lcls /lvar /lpin intendedE val_eqE (negbTE ne) /=
   (ikind_lit2 nx ny phi li lj).
Qed.

Lemma lit_cliqueP S :
  lit_clique S <-> (S \subset lit_verts /\ clique (intended nx ny phi) S).
Proof.
split=> [[Ssub Hc Hp]|[Ssub cS]].
- split=> // i j iS jS ne.
  rewrite (intended_litE ne (subsetP Ssub _ iS) (subsetP Ssub _ jS)).
  rewrite (Hc _ _ iS jS ne) /=.
  apply/negP => /andP[/eqP ev /negP nn]; apply: nn; apply/eqP.
  exact: (Hp _ _ iS jS ev).
- split=> // i j iS jS.
    move=> ne; have := cS i j iS jS ne.
    by rewrite (intended_litE ne (subsetP Ssub _ iS) (subsetP Ssub _ jS))
       => /andP[].
  move=> ev; have [eij|ne] := altP (i =P j); first by rewrite eij.
  have := cS i j iS jS ne.
  rewrite (intended_litE ne (subsetP Ssub _ iS) (subsetP Ssub _ jS)).
  by move=> /andP[_]; rewrite ev eqxx /= negbK => /eqP ->.
Qed.

(** The two directions. *)
Lemma lit_cliqueI S :
  S \subset lit_verts -> clique (intended nx ny phi) S -> lit_clique S.
Proof. by move=> Ssub cS; apply/lit_cliqueP. Qed.

Lemma lit_clique_clique S : lit_clique S -> clique (intended nx ny phi) S.
Proof. by move=> /lit_cliqueP[]. Qed.

Lemma lit_clique_sub S : lit_clique S -> S \subset lit_verts.
Proof. by move=> /lit_cliqueP[]. Qed.

(** Subsets of literal cliques are literal cliques. *)
Lemma lit_cliqueS S T : T \subset S -> lit_clique S -> lit_clique T.
Proof.
move=> sub /lit_cliqueP[Ssub cS]; apply/lit_cliqueP.
by split; [exact: subset_trans sub Ssub | exact: cliqueS cS].
Qed.

(** The empty set is a literal clique. *)
Lemma lit_clique0 : lit_clique set0.
Proof. by split=> [|i j|i j]; rewrite ?sub0set // inE. Qed.

(** The clause index is injective on a literal clique. *)
Lemma lit_clique_inj_cls S : lit_clique S -> {in S &, injective lcls}.
Proof.
move=> [_ Hc _] i j iS jS e; apply/eqP/negPn/negP => ne.
by have := Hc _ _ iS jS ne; rewrite e eqxx.
Qed.

End Notions.

Arguments gadget_verts : clear implicits.
Arguments is_helper : clear implicits.
Arguments lit_verts : clear implicits.
Arguments lcls : clear implicits.
Arguments lvar : clear implicits.
Arguments lpin : clear implicits.
Arguments clause_t0 : clear implicits.
Arguments lit_clique : clear implicits.

(** ** §5 The inventory *)

Section Inventory.

Variables (nx ny : nat) (phi : dnf).
Implicit Types (T : {set 'I_(NV nx ny phi)}).

(** Distinct vertices of a clique are related by the table on kinds. *)
Lemma clique_ikind T (i j : 'I_(NV nx ny phi)) :
  clique (intended nx ny phi) T -> i \in T -> j \in T -> i != j ->
  ikind nx ny phi (vk nx ny phi i) (vk nx ny phi j).
Proof.
by move=> cT iT jT ne; have := cT i j iT jT ne;
   rewrite intendedE val_eqE (negbTE ne).
Qed.

(** A clique of non-anchors containing a gadget vertex lies inside that vertex's
    gadget instance. *)
Lemma clique_gadget T (g : 'I_(NV nx ny phi)) (gi : ginstid) :
  T \subset ~: Anch nx ny phi -> clique (intended nx ny phi) T ->
  g \in T -> ginst_of (vk nx ny phi g) = Some gi ->
  T \subset gadget_verts nx ny phi gi.
Proof.
move=> TA cT gT egi; apply/subsetP => u uT; rewrite mem_gadget_verts.
have [->|ne] := altP (u =P g); first by rewrite egi.
have gne : g != u by rewrite eq_sym.
have gk : gadget_k (vk nx ny phi g) by rewrite gadget_kE egi.
have := clique_ikind cT gT uT gne.
rewrite (ikind_gadget nx ny phi gk (mem_nonanch TA uT)) => ge.
by rewrite -(gedge_inst ge) egi.
Qed.

(** A clique of non-anchors holds at most one helper. *)
Lemma clique_helper_uniq T (h h' : 'I_(NV nx ny phi)) :
  T \subset ~: Anch nx ny phi -> clique (intended nx ny phi) T ->
  h \in T -> h' \in T -> is_helper nx ny phi h -> is_helper nx ny phi h' ->
  h = h'.
Proof.
move=> TA cT hT h'T hh hh'; apply/eqP/negPn/negP => ne.
have := clique_ikind cT hT h'T ne.
move/(ikind_helper hh (mem_nonanch TA h'T)) => /andP[lh' _].
by move: lh'; rewrite (negbTE (helper_not_lit hh')).
Qed.

(** A vertex sharing a clique with a helper is a literal outside clause [t0]. *)
Lemma clique_helper_nb T (h u : 'I_(NV nx ny phi)) :
  T \subset ~: Anch nx ny phi -> clique (intended nx ny phi) T ->
  h \in T -> u \in T -> h != u -> is_helper nx ny phi h ->
  (u \in lit_verts nx ny phi) && (u \notin clause_t0 nx ny phi).
Proof.
move=> TA cT hT uT ne hh.
have := clique_ikind cT hT uT ne.
move/(ikind_helper hh (mem_nonanch TA uT)) => /andP[lu cu].
by rewrite mem_lit_verts lu /= mem_clause_t0 negb_and cu orbT.
Qed.

(** *** The inventory

    The cases overlap: case (2) is contained in case (4), and the empty clique
    satisfies (1) and (3). *)
Theorem inventory T :
  T \subset ~: Anch nx ny phi -> clique (intended nx ny phi) T ->
  [\/ (exists g : ginstid, T \subset gadget_verts nx ny phi g),
      (exists h, T \subset [set h] /\ is_helper nx ny phi h),
      lit_clique nx ny phi T
    | (exists h, [/\ is_helper nx ny phi h, h \in T,
                     lit_clique nx ny phi (T :\ h)
                   & T :\ h \subset ~: clause_t0 nx ny phi]) ].
Proof.
move=> TA cT.
(* (1) some vertex of [T] is a gadget vertex: [T] is inside its instance *)
have [/existsP[g /andP[gT gk]]|noG] :=
  boolP [exists i, (i \in T) && gadget_k (vk nx ny phi i)].
  case egi : (ginst_of (vk nx ny phi g)) => [gi|]; last first.
    by move: gk; rewrite gadget_kE egi eqxx.
  by apply: Or41; exists gi; apply: clique_gadget TA cT gT egi.
(* otherwise every vertex of [T] is a helper or a literal *)
rewrite negb_exists in noG; move/forallP in noG.
have noGk : forall i, i \in T -> ~~ gadget_k (vk nx ny phi i).
  by move=> i iT; move: (noG i); rewrite negb_and iT.
have hl : forall i, i \in T -> helper_k (vk nx ny phi i) || lit_k (vk nx ny phi i).
  by move=> i iT; apply: nonanch_kind (mem_nonanch TA iT) (noGk _ iT).
have [/existsP[h /andP[hT hh]]|noH] :=
  boolP [exists i, (i \in T) && is_helper nx ny phi i].
  (* (4) exactly one helper, and a literal clique that avoids [t0] *)
  apply: Or44; exists h.
  have Hnb : forall u, u \in T :\ h ->
      (u \in lit_verts nx ny phi) && (u \notin clause_t0 nx ny phi).
    move=> u; rewrite in_setD1 => /andP[nu uT].
    by apply: clique_helper_nb TA cT hT uT _ hh; rewrite eq_sym.
  split=> //.
  - apply: lit_cliqueI; last by apply: cliqueS cT; exact: subD1set.
    by apply/subsetP => u uD; have /andP[] := Hnb u uD.
  - by apply/subsetP => u uD; rewrite in_setC; have /andP[] := Hnb u uD.
(* (3) no helper: [T] is a literal clique *)
rewrite negb_exists in noH; move/forallP in noH.
apply: Or43; apply: lit_cliqueI => //.
apply/subsetP => i iT; rewrite mem_lit_verts.
move: (hl i iT); rewrite orbC => /orP[//|hi].
by move: (noH i); rewrite negb_and iT /= /is_helper hi.
Qed.

End Inventory.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check gedge_inst.
Print Assumptions gedge_inst.
Check ikind_gadget.
Print Assumptions ikind_gadget.
Check ikind_helper.
Print Assumptions ikind_helper.
Check ikind_lit2.
Print Assumptions ikind_lit2.
Check lit_cliqueP.
Print Assumptions lit_cliqueP.
Check lit_clique_inj_cls.
Print Assumptions lit_clique_inj_cls.
Check clique_gadget.
Print Assumptions clique_gadget.
Check clique_helper_uniq.
Print Assumptions clique_helper_uniq.
Check clique_helper_nb.
Print Assumptions clique_helper_nb.
Check inventory.
Print Assumptions inventory.
