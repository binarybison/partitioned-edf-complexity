(** * The graph of the construction

    PAPER: the graph [G_Φ] of Section B.5.2: its parameters, its vertices with
    their miss sets, and Table 1 ([intended]).

    The graph is defined as a decidable relation that computes. The congruences
    of [pool.v] realize it ([pool.realization]), and [colouring.v] relates its
    valid colourings to the formula.

    Names. The paper writes [π_i] and [π'_i] for the anchors of its two chains
    and calls their sets Π and Π'. Here the second chain is written [ρ_i] and Ρ.

    ------------------------------------------------------------------------
    ** The vertices

    [vlist nx ny phi] lists the vertices in a fixed order; a vertex is an index
    into it. All indices are 0-based, where the paper counts from 1. With
    [x := xx nx ny phi], [p := nx], [M := MM nx ny phi], and [|C_t|] the length
    of clause [t], the blocks are, in order:

    | block | kind                      | vertex                    | count     |
    |-------|---------------------------|---------------------------|-----------|
    | 1     | [KPi i], i < x            | anchor π_i                | x         |
    | 2     | [KRho i], i < x           | anchor ρ_i                | x         |
    | 3     | [KGam j b], j < p         | variable anchor γ_j^b     | 2p        |
    | 4     | [KEqZ false i e],         | must-equal gadget on      | 3(x-1)    |
    |       | [KEqY false i], i < x-1   | (π_i, π_{i+1})            |           |
    | 5     | [KEqZ true i e],          | must-equal gadget on      | 3(x-1)    |
    |       | [KEqY true i], i < x-1    | (ρ_i, ρ_{i+1})            |           |
    | 6     | [KPz j b], [KPw j b],     | pair-splitting gadget of  | 6p        |
    |       | [KPwt j b], j < p         | variable j                |           |
    | 7     | [KHelp j b], j < p        | helper of γ_j^b           | 2p        |
    | 8     | [KLit t s], t < M         | literal s of clause t     | Σ_t |C_t| |

    Within a block the order is by [j], [i] or [t] first. Then [b = false] comes
    before [b = true]; a must-equal gadget is listed as [z_u, y, z_v]; a
    pair-splitting gadget as [z, z', w, w', w̃, w̃']; and the literals of a clause
    in the order of the clause.

    ------------------------------------------------------------------------
    ** The adjacencies

    - anchor and anchor: always compatible.
    - anchor [u] and non-anchor [w]: compatible iff [u ∉ miss w].
    - gadget and gadget: compatible iff they belong to the same instance and the
      pair is a listed edge of it (must-equal: [z_u~y], [y~z_v]; pair-splitting:
      [w~w'], [w̃~w̃'], [w~z], [w̃~z], [w'~z'], [w̃'~z']).
    - gadget and helper, gadget and literal: never.
    - helper and helper: never.
    - helper and literal: iff the literal's clause is not [t0].
    - literal and literal: never in the same clause, and never on the same
      variable with opposite pins; otherwise always.

    The [miss] sets:

    - must-equal gadget on [(u,v)]: [z_u ↦ {u}], [y ↦ {u,v}], [z_v ↦ {v}].
    - pair-splitting gadget of [j]: [z ↦ {γ_j^0}], [z' ↦ {γ_j^1}],
      [w ↦ {ρ_0, γ_j^0}], [w' ↦ {ρ_0, γ_j^1}], [w̃ ↦ {π_0, γ_j^0}],
      [w̃' ↦ {π_0, γ_j^1}].
    - helper of [γ]: [{γ}].
    - literal [(var, pin)]: [Π₀ = {π_0 … π_{M-2}}], and also [γ_var^{1-pin}] when
      [var < p].

    [intended] is reflexive, as the compatibility of congruences is.
    [adj_matrix] computes the whole adjacency matrix. The directory
    [validation/] compares it with an independent Python implementation. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.strong_pscp Require Import budget0_rule source.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §0 Counting lemmas about sequences *)

Lemma count_map_T (T U : Type) (P : pred U) (f : T -> U) (s : seq T) :
  (forall x, P (f x)) -> count P (map f s) = size s.
Proof. by move=> H; elim: s => //= x s ->; rewrite H. Qed.

Lemma count_map_F (T U : Type) (P : pred U) (f : T -> U) (s : seq T) :
  (forall x, P (f x) = false) -> count P (map f s) = 0.
Proof. by move=> H; elim: s => //= x s ->; rewrite H. Qed.

(** [#|p|] as a [count] over the enumeration of the finite type. *)
Lemma card_count (T : finType) (p : pred T) : #|p| = count p (enum T).
Proof. by rewrite cardE size_filter enumT. Qed.

(** Counting a predicate at every position of [s] is counting it over [s]. *)
Lemma count_nth_iota (T : Type) (d : T) (s : seq T) (P : pred T) :
  count (fun k => P (nth d s k)) (iota 0 (size s)) = count P s.
Proof. by rewrite -{3}(mkseq_nth d s) /mkseq count_map; apply: eq_count. Qed.

(** The same over the ordinals of [size s]. *)
Lemma card_nth_count (T : Type) (d : T) (s : seq T) (P : pred T) :
  #|[set i : 'I_(size s) | P (nth d s i)]| = count P s.
Proof.
transitivity (count (fun i : 'I_(size s) => P (nth d s i)) (enum 'I_(size s))).
  by rewrite -card_count; apply: eq_card => i; rewrite inE.
by rewrite -(count_nth_iota d s P) -val_enum_ord count_map; apply: eq_count.
Qed.

(** ** §1 Vertex kinds

    One constructor per kind of vertex; see the table in the file header. *)

Inductive vkind :=
| KPi   of nat                 (** anchor π_i, [i < x] *)
| KRho  of nat                 (** anchor ρ_i, [i < x] *)
| KGam  of nat & bool          (** variable anchor γ_j^b, [j < p] *)
| KEqZ  of bool & nat & bool   (** end of a must-equal gadget: chain (false = π,
                                   true = ρ), instance [i] on the pair
                                   [(i, i+1)], end (false = [z_u], true = [z_v]) *)
| KEqY  of bool & nat          (** middle [y] of a must-equal gadget: chain, instance *)
| KPz   of nat & bool          (** [z] (false) or [z'] (true) of pair-splitting gadget [j] *)
| KPw   of nat & bool          (** [w] (false) or [w'] (true) *)
| KPwt  of nat & bool          (** [w̃] (false) or [w̃'] (true) *)
| KHelp of nat & bool          (** helper of γ_j^b *)
| KLit  of nat & nat.          (** literal vertex: clause index [t], slot *)

(** Anchors and gadget vertices. Helpers and literals are the remaining two
    classes and are matched directly. *)

Definition anch_k (v : vkind) : bool :=
  match v with KPi _ | KRho _ | KGam _ _ => true | _ => false end.

Definition gadget_k (v : vkind) : bool :=
  match v with
  | KEqZ _ _ _ | KEqY _ _ | KPz _ _ | KPw _ _ | KPwt _ _ => true
  | _ => false
  end.

(** ** §2 The enumeration [vlist]

    Block by block, in the order given in the file header. *)

Definition pis (n : nat) : seq vkind := [seq KPi i | i <- iota 0 n].

Definition rhos (n : nat) : seq vkind := [seq KRho i | i <- iota 0 n].

Definition gams (p : nat) : seq vkind :=
  flatten [seq [:: KGam j false; KGam j true] | j <- iota 0 p].

(** [n] is the number of anchors on the chain; there are [n-1] gadgets. *)
Definition eqchain (s : bool) (n : nat) : seq vkind :=
  flatten [seq [:: KEqZ s i false; KEqY s i; KEqZ s i true] | i <- iota 0 n.-1].

Definition pgs (p : nat) : seq vkind :=
  flatten [seq [:: KPz j false; KPz j true; KPw j false; KPw j true;
                   KPwt j false; KPwt j true]
          | j <- iota 0 p].

Definition helps (p : nat) : seq vkind :=
  flatten [seq [:: KHelp j false; KHelp j true] | j <- iota 0 p].

Definition litvs (nx ny : nat) (phi : dnf) : seq vkind :=
  flatten [seq [seq KLit t s | s <- iota 0 (size (nth [::] (clauses nx ny phi) t))]
          | t <- iota 0 (MM nx ny phi)].

Definition vlist (nx ny : nat) (phi : dnf) : seq vkind :=
  pis (xx nx ny phi) ++ rhos (xx nx ny phi) ++ gams nx
  ++ eqchain false (xx nx ny phi) ++ eqchain true (xx nx ny phi)
  ++ pgs nx ++ helps nx ++ litvs nx ny phi.

Definition NV (nx ny : nat) (phi : dnf) : nat := size (vlist nx ny phi).

(** The kind of a vertex, on [nat] indices (so it computes) and on ordinals. *)
Definition vkn (nx ny : nat) (phi : dnf) (i : nat) : vkind :=
  nth (KPi 0) (vlist nx ny phi) i.

Definition vk (nx ny : nat) (phi : dnf) (i : 'I_(NV nx ny phi)) : vkind :=
  vkn nx ny phi i.

(** Keep [nx], [ny], [phi] explicit. *)
Arguments vk : clear implicits.

(** ** §3 The [miss] sets, on kinds

    [missk nx ny phi w a] says that the anchor kind [a] belongs to [miss w]. It is
    [false] if [w] is an anchor or [a] is not. *)

(** The literal in slot [sl] of clause [t] of [clauses nx ny phi]. Out of range it
    is [(0, false)]; [missk] consults it only in range. *)
Definition litp (nx ny : nat) (phi : dnf) (t sl : nat) : lit :=
  nth (0, false) (nth [::] (clauses nx ny phi) t) sl.

Definition missk (nx ny : nat) (phi : dnf) (w a : vkind) : bool :=
  match w with
  (* end [z_u] or [z_v]: misses the single anchor [i] or [i+1] *)
  | KEqZ s i e =>
      match a with
      | KPi n  => ~~ s && (n == if e then i.+1 else i)
      | KRho n => s && (n == if e then i.+1 else i)
      | _ => false
      end
  (* middle [y]: misses both anchors of its pair *)
  | KEqY s i =>
      match a with
      | KPi n  => ~~ s && ((n == i) || (n == i.+1))
      | KRho n => s && ((n == i) || (n == i.+1))
      | _ => false
      end
  (* [z], [z']: misses [γ_j^0], [γ_j^1] *)
  | KPz j b => if a is KGam j' b' then (j' == j) && (b' == b) else false
  (* [w], [w']: misses [ρ_0] and [γ_j^b] *)
  | KPw j b =>
      match a with
      | KRho n => n == 0
      | KGam j' b' => (j' == j) && (b' == b)
      | _ => false
      end
  (* [w̃], [w̃']: misses [π_0] and [γ_j^b] *)
  | KPwt j b =>
      match a with
      | KPi n => n == 0
      | KGam j' b' => (j' == j) && (b' == b)
      | _ => false
      end
  (* helper: misses [γ_j^b] *)
  | KHelp j b => if a is KGam j' b' then (j' == j) && (b' == b) else false
  (* literal: misses [Π₀ = {π_0 … π_{M-2}}], and [γ_var^{~~pin}] when the
     variable is existential *)
  | KLit t sl =>
      match a with
      | KPi n => n < (MM nx ny phi).-1
      | KGam j' b' =>
          [&& (litp nx ny phi t sl).1 < nx,
              j' == (litp nx ny phi t sl).1
            & b' == ~~ (litp nx ny phi t sl).2]
      | _ => false
      end
  | _ => false
  end.

(** ** §4 The relation, on kinds *)

(** The edges inside a gadget, each given in one orientation and then symmetrised.

    Must-equal gadget: [z_u ~ y] and [y ~ z_v].
    Pair-splitting gadget: [w ~ w'], [w̃ ~ w̃'], [w ~ z], [w̃ ~ z], [w' ~ z'],
    [w̃' ~ z']. *)
Definition gedge_dir (u w : vkind) : bool :=
  match u, w with
  | KEqZ s i _, KEqY s' i'  => (s == s') && (i == i')
  | KPw j b, KPz j' b'      => (j == j') && (b == b')
  | KPwt j b, KPz j' b'     => (j == j') && (b == b')
  | KPw j b, KPw j' b'      => (j == j') && b && ~~ b'
  | KPwt j b, KPwt j' b'    => (j == j') && b && ~~ b'
  | _, _ => false
  end.

Definition gedge (u w : vkind) : bool := gedge_dir u w || gedge_dir w u.

Lemma gedge_sym : symmetric gedge.
Proof. by move=> u w; rewrite /gedge orbC. Qed.

(** Two literals are incompatible inside one clause, and on opposite pins of one
    variable. They are compatible otherwise, including two equal literals in
    different clauses. *)
Definition lit_compat (nx ny : nat) (phi : dnf) (t sl t' sl' : nat) : bool :=
  (t != t') &&
  ~~ (((litp nx ny phi t sl).1 == (litp nx ny phi t' sl').1) &&
      ((litp nx ny phi t sl).2 != (litp nx ny phi t' sl').2)).

Lemma lit_compat_sym nx ny phi t sl t' sl' :
  lit_compat nx ny phi t sl t' sl' = lit_compat nx ny phi t' sl' t sl.
Proof.
rewrite /lit_compat.
set a := litp nx ny phi t sl; set a' := litp nx ny phi t' sl'.
by rewrite (eq_sym t) (eq_sym a.1) (eq_sym a.2).
Qed.

(** Helpers are pairwise incompatible, and a helper is compatible with a literal
    exactly when the literal's clause is not [t0]. *)
Definition hl_compat (nx ny : nat) (phi : dnf) (u w : vkind) : bool :=
  match u, w with
  | KHelp _ _, KLit t _ => t != t0idx phi
  | KLit t _, KHelp _ _ => t != t0idx phi
  | KLit t sl, KLit t' sl' => lit_compat nx ny phi t sl t' sl'
  | _, _ => false
  end.

Lemma hl_compat_sym nx ny phi u w :
  hl_compat nx ny phi u w = hl_compat nx ny phi w u.
Proof.
case: u => [?|?|??|???|??|??|??|??|??|??];
  case: w => [?|?|??|???|??|??|??|??|??|??] //=.
exact: lit_compat_sym.
Qed.

(** The whole table. *)
Definition ikind (nx ny : nat) (phi : dnf) (u w : vkind) : bool :=
  if anch_k u then
    (if anch_k w then true else ~~ missk nx ny phi w u)
  else if anch_k w then ~~ missk nx ny phi u w
  else if gadget_k u || gadget_k w then gedge u w
  else hl_compat nx ny phi u w.

Lemma ikind_sym nx ny phi : symmetric (ikind nx ny phi).
Proof.
move=> u w; rewrite /ikind.
case: (anch_k u); case: (anch_k w) => //=.
case: (gadget_k u); case: (gadget_k w) => //=; try exact: gedge_sym.
exact: hl_compat_sym.
Qed.

(** ** §5 The relation on vertices

    [intended_n] is the version on [nat] indices, which computes; [intended] is
    its restriction to ordinals. The disjunct [i == j] makes the relation
    reflexive. *)

Definition intended_n (nx ny : nat) (phi : dnf) (i j : nat) : bool :=
  (i == j) || ikind nx ny phi (vkn nx ny phi i) (vkn nx ny phi j).

Definition intended (nx ny : nat) (phi : dnf) : rel 'I_(NV nx ny phi) :=
  fun i j => intended_n nx ny phi i j.
Arguments intended : clear implicits.

Lemma intended_n_sym nx ny phi i j :
  intended_n nx ny phi i j = intended_n nx ny phi j i.
Proof. by rewrite /intended_n eq_sym ikind_sym. Qed.

Lemma intended_sym nx ny phi : symmetric (intended nx ny phi).
Proof. by move=> i j; rewrite /intended intended_n_sym. Qed.

Lemma intended_refl nx ny phi : reflexive (intended nx ny phi).
Proof. by move=> i; rewrite /intended /intended_n eqxx. Qed.

(** ** §6 The anchors and the miss sets *)

Definition Anch (nx ny : nat) (phi : dnf) : {set 'I_(NV nx ny phi)} :=
  [set i | anch_k (vk nx ny phi i)].
Arguments Anch : clear implicits.

(** [missv nx ny phi w] is [miss w] as a set of vertices. It is a set of anchors
    by construction. *)
Definition missv (nx ny : nat) (phi : dnf) (w : 'I_(NV nx ny phi)) :
    {set 'I_(NV nx ny phi)} :=
  [set u | anch_k (vk nx ny phi u)
           && missk nx ny phi (vk nx ny phi w) (vk nx ny phi u)].
Arguments missv : clear implicits.

Lemma missv_sub nx ny phi (w : 'I_(NV nx ny phi)) :
  w \notin Anch nx ny phi -> missv nx ny phi w \subset Anch nx ny phi.
Proof. by move=> _; apply/subsetP => u; rewrite !inE => /andP[]. Qed.

(** *** §6.1 Counting the anchors *)

Lemma card_vk_count nx ny phi (P : pred vkind) :
  #|[set i : 'I_(NV nx ny phi) | P (vk nx ny phi i)]| = count P (vlist nx ny phi).
Proof. exact: card_nth_count. Qed.

Lemma count_anch_pis n : count anch_k (pis n) = n.
Proof. by rewrite /pis count_map_T ?size_iota. Qed.

Lemma count_anch_rhos n : count anch_k (rhos n) = n.
Proof. by rewrite /rhos count_map_T ?size_iota. Qed.

Lemma count_anch_gams p : count anch_k (gams p) = 2 * p.
Proof.
rewrite /gams -{2}(size_iota 0 p).
by elim: (iota 0 p) => [|x l IH] /=; [rewrite muln0 | rewrite IH mulnS].
Qed.

Lemma count_anch_eqchain s n : count anch_k (eqchain s n) = 0.
Proof. by rewrite /eqchain; elim: (iota 0 n.-1) => [|x l IH] //=; rewrite IH. Qed.

Lemma count_anch_pgs p : count anch_k (pgs p) = 0.
Proof. by rewrite /pgs; elim: (iota 0 p) => [|x l IH] //=; rewrite IH. Qed.

Lemma count_anch_helps p : count anch_k (helps p) = 0.
Proof. by rewrite /helps; elim: (iota 0 p) => [|x l IH] //=; rewrite IH. Qed.

Lemma count_anch_litvs nx ny phi : count anch_k (litvs nx ny phi) = 0.
Proof.
rewrite /litvs; elim: (iota 0 (MM nx ny phi)) => [|t l IH] //=.
by rewrite count_cat IH addn0 count_map_F.
Qed.

Lemma count_anch_vlist nx ny phi :
  count anch_k (vlist nx ny phi) = 2 * xx nx ny phi + 2 * nx.
Proof.
rewrite /vlist !count_cat count_anch_pis count_anch_rhos count_anch_gams.
rewrite !count_anch_eqchain count_anch_pgs count_anch_helps count_anch_litvs.
by lia.
Qed.

(** The number of anchors: [|A| = 2k-2]. *)
Theorem Anch_card nx ny phi : #|Anch nx ny phi| = 2 * kk nx ny phi - 2.
Proof. by rewrite anchors_card /Anch card_vk_count count_anch_vlist. Qed.

(** The vertex set is not empty. *)
Lemma NV_gt0 nx ny phi : 0 < NV nx ny phi.
Proof.
rewrite /NV /vlist !size_cat /pis size_map size_iota.
by have := xx_gt0 nx ny phi; lia.
Qed.

(** ** §7 The adjacency matrix

    [adj_matrix nx ny phi] is the matrix of [intended], row by row in the order of
    [vlist]. [adj_matrix_off] has [false] on the diagonal. *)

Definition adj_row (nx ny : nat) (phi : dnf) (i : nat) : seq bool :=
  [seq intended_n nx ny phi i j | j <- iota 0 (NV nx ny phi)].

Definition adj_matrix (nx ny : nat) (phi : dnf) : seq (seq bool) :=
  [seq adj_row nx ny phi i | i <- iota 0 (NV nx ny phi)].

Definition adj_matrix_off (nx ny : nat) (phi : dnf) : seq (seq bool) :=
  [seq [seq (i != j) && intended_n nx ny phi i j | j <- iota 0 (NV nx ny phi)]
  | i <- iota 0 (NV nx ny phi)].

(** The matrix is the matrix of [intended]. *)
Lemma adj_matrixE nx ny phi (i j : 'I_(NV nx ny phi)) :
  nth false (nth [::] (adj_matrix nx ny phi) i) j = intended nx ny phi i j.
Proof.
rewrite /adj_matrix (nth_map 0) ?size_iota // /adj_row (nth_map 0) ?size_iota //.
by rewrite !nth_iota // !add0n.
Qed.

(** ** §8 The two properties of the anchors *)

(** [intended], stated with [vk]. *)
Lemma intendedE nx ny phi (i j : 'I_(NV nx ny phi)) :
  intended nx ny phi i j
  = ((i : nat) == (j : nat)) || ikind nx ny phi (vk nx ny phi i) (vk nx ny phi j).
Proof. by []. Qed.

(** Two vertices with the same index are the same vertex. *)
Lemma vk_eqn nx ny phi (i j : 'I_(NV nx ny phi)) :
  ((i : nat) == (j : nat)) -> vk nx ny phi i = vk nx ny phi j.
Proof. by move=> /eqP e; rewrite /vk /vkn e. Qed.

(** Two anchors are compatible, and an anchor is compatible with a non-anchor
    exactly when the non-anchor does not miss it. *)
Lemma ikind_anch2 nx ny phi (U W : vkind) :
  anch_k U -> anch_k W -> ikind nx ny phi U W.
Proof. by rewrite /ikind => -> ->. Qed.

Lemma ikind_anchor nx ny phi (U W : vkind) :
  ~~ anch_k U -> anch_k W -> ikind nx ny phi U W = ~~ missk nx ny phi U W.
Proof. by rewrite /ikind => /negbTE -> ->. Qed.

(** The anchors form a clique of [intended]. *)
Lemma Anch_clique nx ny phi : clique (intended nx ny phi) (Anch nx ny phi).
Proof.
move=> u v; rewrite /Anch !inE => au av _.
by rewrite intendedE orbC (ikind_anch2 nx ny phi au av).
Qed.

(** A non-anchor is compatible with exactly the anchors outside its [miss] set. *)
Lemma intended_anchor nx ny phi (w u : 'I_(NV nx ny phi)) :
  w \notin Anch nx ny phi -> u \in Anch nx ny phi ->
  intended nx ny phi w u = (u \notin missv nx ny phi w).
Proof.
rewrite /Anch /missv !inE => aw au.
have ne : ((w : nat) == (u : nat)) = false.
  by apply/negbTE/negP => /vk_eqn e; move: aw; rewrite e au.
by rewrite intendedE ne (ikind_anchor nx ny phi aw au) au.
Qed.

Arguments intended_anchor : clear implicits.

(** ** §8.1 The counting rule at this graph *)

Corollary budget0_intended nx ny phi (c : 'I_(NV nx ny phi) -> bool) :
  valid (intended nx ny phi) (kk nx ny phi) c
  <-> [/\ #|Acol (Anch nx ny phi) c true| = kk nx ny phi - 1,
          #|Acol (Anch nx ny phi) c false| = kk nx ny phi - 1
        & rule_ineq (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi) c].
Proof.
apply: budget0_rule.
- exact: intended_sym.
- exact: kk_gt0.
- exact: Anch_clique.
- exact: Anch_card.
- exact: intended_anchor.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check intended_sym.
Print Assumptions intended_sym.
Check intended_refl.
Print Assumptions intended_refl.
Check Anch_card.
Print Assumptions Anch_card.
Check missv_sub.
Print Assumptions missv_sub.
Check adj_matrixE.
Print Assumptions adj_matrixE.
Check NV_gt0.
Print Assumptions NV_gt0.
Check Anch_clique.
Print Assumptions Anch_clique.
Check intended_anchor.
Print Assumptions intended_anchor.
Check budget0_intended.
Print Assumptions budget0_intended.
