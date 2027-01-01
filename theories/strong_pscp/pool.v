(** * The prime pool and the realization lemma

    PAPER: Table 2 ([pool_names]), Lemma 18 (realization, [realization]) and
    Lemma 22 (size: [NV_size], [pool_size_le], [bv_poly]).

    Each vertex of the graph gets a list of (residue, prime) pairs and the
    congruence [(av i, bv i)] they combine to. The compatibility graph of these
    congruences is exactly [graph.intended].

    Primes have names ([pname]), and the supply of primes is an injective map
    [pr : pname -> nat] into the primes. So the combinatorics ([agree], §6) uses
    no arithmetic, and the number theory is confined to
    [residue_compat.compat_iff_shared_eq].

    The supply is a premise of the theorems, in two layers.

    - [prime_supply_core] (clauses 1 to 4): the primes are prime, pairwise
      distinct, at least 3, and three of them exceed explicit bounds.
      [supply.prime_supply_core_exists] proves that such a supply exists for
      every instance. The correctness of the reduction needs only this.
    - [prime_supply_spec] adds clause 5: the primes used are at most [2 * N^2],
      where [N = pool_size] is their number. Only the modulus bound [bv_poly]
      needs it. [density.supply_ok_of_density] derives it from
      [density_hyp], pi(2n^2) >= 2n for n >= 2, which is cited (Rosser and
      Schoenfeld) and not proved. *)

From HB Require Import structures.
From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.strong_pscp Require Import source graph residue_compat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §0 Lemmas about sequences *)

Lemma all_flatten_map (T : Type) (p : pred T) (f : nat -> seq T) (s : seq nat) :
  (forall j, j \in s -> all p (f j)) -> all p (flatten [seq f j | j <- s]).
Proof.
elim: s => [|j s IH] //= H; rewrite all_cat H ?mem_head //=.
by apply: IH => k ks; apply: H; rewrite inE ks orbT.
Qed.

Lemma size_flatten_map (T : Type) (f : nat -> seq T) (s : seq nat) (c : nat) :
  (forall j, size (f j) = c) -> size (flatten [seq f j | j <- s]) = c * size s.
Proof.
by move=> H; elim: s => [|j s IH] /=; [rewrite muln0 | rewrite size_cat H IH mulnS].
Qed.

Lemma size_flatten_le (T : Type) (f : nat -> seq T) (s : seq nat) (c : nat) :
  (forall j, j \in s -> size (f j) <= c) ->
  size (flatten [seq f j | j <- s]) <= c * size s.
Proof.
elim: s => [|j s IH] //= H; rewrite size_cat mulnS.
apply: leq_add; first by apply: H; rewrite mem_head.
by apply: IH => k ks; apply: H; rewrite inE ks orbT.
Qed.

(** Blocks indexed by a recoverable index [g] are pairwise disjoint. *)
Lemma uniq_flatten_idx (T : eqType) (g : T -> nat) (f : nat -> seq T) (s : seq nat) :
  uniq s -> (forall j, uniq (f j)) -> (forall j x, x \in f j -> g x = j) ->
  uniq (flatten [seq f j | j <- s]).
Proof.
elim: s => [|j s IH] //= /andP[jNs us] uf gf.
rewrite cat_uniq uf /= (IH us uf gf) andbT.
apply/hasPn => x /flatten_mapP[k ks xk]; apply/negP => xj.
by move: jNs; rewrite -(gf j x xj) (gf k x xk) ks.
Qed.

(** Two lists whose elements are separated by a [nat]-valued tag are disjoint,
    so their concatenation is [uniq]. *)
Lemma uniq_cat_tag (T : eqType) (g : T -> nat) (c : nat) (s1 s2 : seq T) :
  all (fun x => g x == c) s1 -> all (fun x => g x != c) s2 ->
  uniq s1 -> uniq s2 -> uniq (s1 ++ s2).
Proof.
move=> a1 a2 u1 u2; rewrite cat_uniq u1 u2 andbT /=.
apply/hasPn => x xs2; apply/negP => xs1.
by move: (allP a2 x xs2); rewrite (eqP (allP a1 x xs1)) eqxx.
Qed.

Lemma all_tag_neq (T : Type) (g : T -> nat) (c c' : nat) (s : seq T) :
  c != c' -> all (fun x => g x == c) s -> all (fun x => g x != c') s.
Proof.
move=> cc'; apply: sub_all => x /eqP ->; exact: cc'.
Qed.

(** [nat_of_bool] is injective, so a bool stored in a [pname] compares as a
    bool. *)
Lemma eq_natb (b c : bool) : ((b : nat) == (c : nat)) = (b == c).
Proof. by case: b; case: c. Qed.

(** ** §1 [vkind] has decidable equality *)

(** An injective coding into a product of decidable types. Equality defined
    through it reduces on open terms, which the case analyses of §6 need. *)
Definition vcode (v : vkind) : nat * nat * nat * bool * bool :=
  match v with
  | KPi n      => (0, n, 0, false, false)
  | KRho n     => (1, n, 0, false, false)
  | KGam j b   => (2, j, 0, b, false)
  | KEqZ s i e => (3, i, 0, s, e)
  | KEqY s i   => (4, i, 0, s, false)
  | KPz j b    => (5, j, 0, b, false)
  | KPw j b    => (6, j, 0, b, false)
  | KPwt j b   => (7, j, 0, b, false)
  | KHelp j b  => (8, j, 0, b, false)
  | KLit t sl  => (9, t, sl, false, false)
  end.

Lemma vcode_inj : injective vcode.
Proof. by move=> u w; case: u; case: w; move=> *; simpl in *; congruence. Qed.

Definition vkind_eqb (u w : vkind) : bool := vcode u == vcode w.

Lemma vkind_eqP : Equality.axiom vkind_eqb.
Proof. exact: inj_eqAxiom vcode_inj. Qed.

HB.instance Definition _ := hasDecEq.Build vkind vkind_eqP.

(** Equality of kinds is equality of codes. *)
Lemma vkindE (u w : vkind) : (u == w) = (vcode u == vcode w).
Proof. by []. Qed.

(** ** §2 The index ranges of the enumeration

    [wfk] records the ranges of the indices that occur in [vlist]. *)

Definition wfk (nx ny : nat) (phi : dnf) (v : vkind) : bool :=
  match v with
  | KPi n | KRho n => n < xx nx ny phi
  | KGam j _ | KPz j _ | KPw j _ | KPwt j _ | KHelp j _ => j < nx
  | KEqZ _ i _ | KEqY _ i => i < (xx nx ny phi).-1
  | KLit t sl => (t < MM nx ny phi) && (sl < size (nth [::] (clauses nx ny phi) t))
  end.

Lemma wf_pis nx ny phi n : n <= xx nx ny phi -> all (wfk nx ny phi) (pis n).
Proof.
by move=> hn; rewrite /pis all_map; apply/allP => i; rewrite mem_iota add0n => /andP[_ h];
   apply: leq_trans hn.
Qed.

Lemma wf_rhos nx ny phi n : n <= xx nx ny phi -> all (wfk nx ny phi) (rhos n).
Proof.
by move=> hn; rewrite /rhos all_map; apply/allP => i; rewrite mem_iota add0n => /andP[_ h];
   apply: leq_trans hn.
Qed.

Lemma wf_gams nx ny phi : all (wfk nx ny phi) (gams nx).
Proof.
rewrite /gams; apply: all_flatten_map => j; rewrite mem_iota add0n => /andP[_ h].
by rewrite /= h.
Qed.

Lemma wf_eqchain nx ny phi s : all (wfk nx ny phi) (eqchain s (xx nx ny phi)).
Proof.
rewrite /eqchain; apply: all_flatten_map => i; rewrite mem_iota add0n => /andP[_ h].
by rewrite /= h.
Qed.

Lemma wf_pgs nx ny phi : all (wfk nx ny phi) (pgs nx).
Proof.
rewrite /pgs; apply: all_flatten_map => j; rewrite mem_iota add0n => /andP[_ h].
by rewrite /= h.
Qed.

Lemma wf_helps nx ny phi : all (wfk nx ny phi) (helps nx).
Proof.
rewrite /helps; apply: all_flatten_map => j; rewrite mem_iota add0n => /andP[_ h].
by rewrite /= h.
Qed.

Lemma wf_litvs nx ny phi : all (wfk nx ny phi) (litvs nx ny phi).
Proof.
rewrite /litvs; apply: all_flatten_map => t; rewrite mem_iota add0n => /andP[_ ht].
rewrite all_map; apply/allP => sl; rewrite mem_iota add0n => /andP[_ hsl].
by rewrite /= ht hsl.
Qed.

Lemma vlist_wf nx ny phi : all (wfk nx ny phi) (vlist nx ny phi).
Proof.
rewrite /vlist !all_cat wf_pis // wf_rhos // wf_gams !wf_eqchain wf_pgs.
by rewrite wf_helps wf_litvs.
Qed.

(** The kind of a vertex is within these ranges. *)
Lemma vk_wf nx ny phi (i : 'I_(NV nx ny phi)) : wfk nx ny phi (vk nx ny phi i).
Proof.
apply: (allP (vlist_wf nx ny phi)).
by rewrite /vk /vkn; apply: mem_nth.
Qed.

(** ** §3 [vlist] has no duplicates

    [realization] needs this. Two different vertices of the same literal kind would
    carry equal congruences, which are compatible, while [intended] makes two
    literals of one clause incompatible. *)

Definition vtag (v : vkind) : nat :=
  match v with
  | KPi _ => 0 | KRho _ => 1 | KGam _ _ => 2
  | KEqZ s _ _ | KEqY s _ => if s then 4 else 3
  | KPz _ _ | KPw _ _ | KPwt _ _ => 5
  | KHelp _ _ => 6
  | KLit _ _ => 7
  end.

Lemma tag_pis n : all (fun v => vtag v == 0) (pis n).
Proof. by rewrite /pis all_map; apply/allP. Qed.

Lemma tag_rhos n : all (fun v => vtag v == 1) (rhos n).
Proof. by rewrite /rhos all_map; apply/allP. Qed.

Lemma tag_gams p : all (fun v => vtag v == 2) (gams p).
Proof. by rewrite /gams; apply: all_flatten_map. Qed.

Lemma tag_eqchain s n : all (fun v => vtag v == (if s then 4 else 3)) (eqchain s n).
Proof. by rewrite /eqchain; apply: all_flatten_map => i _ /=; case: s. Qed.

Lemma tag_pgs p : all (fun v => vtag v == 5) (pgs p).
Proof. by rewrite /pgs; apply: all_flatten_map. Qed.

Lemma tag_helps p : all (fun v => vtag v == 6) (helps p).
Proof. by rewrite /helps; apply: all_flatten_map. Qed.

Lemma tag_litvs nx ny phi : all (fun v => vtag v == 7) (litvs nx ny phi).
Proof. by rewrite /litvs; apply: all_flatten_map => t _; rewrite all_map; apply/allP. Qed.

Lemma uniq_pis n : uniq (pis n).
Proof. by rewrite /pis map_inj_uniq ?iota_uniq // => a b []. Qed.

Lemma uniq_rhos n : uniq (rhos n).
Proof. by rewrite /rhos map_inj_uniq ?iota_uniq // => a b []. Qed.

(** The index within the block. *)
Definition vidx (v : vkind) : nat :=
  match v with
  | KPi n | KRho n => n
  | KGam j _ | KPz j _ | KPw j _ | KPwt j _ | KHelp j _ => j
  | KEqZ _ i _ | KEqY _ i => i
  | KLit t _ => t
  end.

Lemma uniq_gams p : uniq (gams p).
Proof.
rewrite /gams; apply: (@uniq_flatten_idx _ vidx); first exact: iota_uniq.
- by move=> j; rewrite /= inE andbT vkindE /= !xpair_eqE /= !andbF.
- by move=> j x; rewrite !inE => /orP[]/eqP->.
Qed.

Lemma uniq_helps p : uniq (helps p).
Proof.
rewrite /helps; apply: (@uniq_flatten_idx _ vidx); first exact: iota_uniq.
- by move=> j; rewrite /= inE andbT vkindE /= !xpair_eqE /= !andbF.
- by move=> j x; rewrite !inE => /orP[]/eqP->.
Qed.

Lemma uniq_eqchain s n : uniq (eqchain s n).
Proof.
rewrite /eqchain; apply: (@uniq_flatten_idx _ vidx); first exact: iota_uniq.
- by move=> i; rewrite /= !inE !andbT !vkindE /= !xpair_eqE /= !andbF.
- by move=> i x; rewrite !inE => /or3P[]/eqP->.
Qed.

Lemma uniq_pgs p : uniq (pgs p).
Proof.
rewrite /pgs; apply: (@uniq_flatten_idx _ vidx); first exact: iota_uniq.
- by move=> j; rewrite /= !inE !andbT !vkindE /= !xpair_eqE /= !andbF.
- by move=> j x; rewrite !inE => /orP[/eqP->|/orP[/eqP->|/orP[/eqP->|
       /orP[/eqP->|/orP[/eqP->|/eqP->]]]]].
Qed.

Lemma uniq_litvs nx ny phi : uniq (litvs nx ny phi).
Proof.
rewrite /litvs; apply: (@uniq_flatten_idx _ vidx); first exact: iota_uniq.
- by move=> t; rewrite map_inj_uniq ?iota_uniq // => a b [].
- by move=> t x /mapP[a _ ->].
Qed.

Lemma vlist_uniq nx ny phi : uniq (vlist nx ny phi).
Proof.
rewrite /vlist.
apply: (@uniq_cat_tag _ vtag 0); [exact: tag_pis| |exact: uniq_pis|].
  rewrite !all_cat.
  rewrite (all_tag_neq _ (tag_rhos _)) // (all_tag_neq _ (tag_gams _)) //.
  rewrite (all_tag_neq _ (tag_eqchain false _)) //.
  rewrite (all_tag_neq _ (tag_eqchain true _)) //.
  by rewrite (all_tag_neq _ (tag_pgs _)) // (all_tag_neq _ (tag_helps _)) //
             (all_tag_neq _ (tag_litvs _ _ _)).
apply: (@uniq_cat_tag _ vtag 1); [exact: tag_rhos| |exact: uniq_rhos|].
  rewrite !all_cat.
  rewrite (all_tag_neq _ (tag_gams _)) //.
  rewrite (all_tag_neq _ (tag_eqchain false _)) //.
  rewrite (all_tag_neq _ (tag_eqchain true _)) //.
  by rewrite (all_tag_neq _ (tag_pgs _)) // (all_tag_neq _ (tag_helps _)) //
             (all_tag_neq _ (tag_litvs _ _ _)).
apply: (@uniq_cat_tag _ vtag 2); [exact: tag_gams| |exact: uniq_gams|].
  rewrite !all_cat.
  rewrite (all_tag_neq _ (tag_eqchain false _)) //.
  rewrite (all_tag_neq _ (tag_eqchain true _)) //.
  by rewrite (all_tag_neq _ (tag_pgs _)) // (all_tag_neq _ (tag_helps _)) //
             (all_tag_neq _ (tag_litvs _ _ _)).
apply: (@uniq_cat_tag _ vtag 3); [exact: (tag_eqchain false)| |exact: uniq_eqchain|].
  rewrite !all_cat.
  rewrite (all_tag_neq _ (tag_eqchain true _)) //.
  by rewrite (all_tag_neq _ (tag_pgs _)) // (all_tag_neq _ (tag_helps _)) //
             (all_tag_neq _ (tag_litvs _ _ _)).
apply: (@uniq_cat_tag _ vtag 4); [exact: (tag_eqchain true)| |exact: uniq_eqchain|].
  rewrite !all_cat.
  by rewrite (all_tag_neq _ (tag_pgs _)) // (all_tag_neq _ (tag_helps _)) //
             (all_tag_neq _ (tag_litvs _ _ _)).
apply: (@uniq_cat_tag _ vtag 5); [exact: tag_pgs| |exact: uniq_pgs|].
  rewrite !all_cat.
  by rewrite (all_tag_neq _ (tag_helps _)) // (all_tag_neq _ (tag_litvs _ _ _)).
apply: (@uniq_cat_tag _ vtag 6); [exact: tag_helps| |exact: uniq_helps|].
  by rewrite (all_tag_neq _ (tag_litvs _ _ _)).
exact: uniq_litvs.
Qed.

(** Distinct vertices carry distinct kinds. *)
Lemma vk_inj nx ny phi (i j : 'I_(NV nx ny phi)) :
  vk nx ny phi i = vk nx ny phi j -> i = j.
Proof.
rewrite /vk /vkn => e; apply/val_inj/eqP.
by rewrite -(nth_uniq (KPi 0) (ltn_ord i) (ltn_ord j) (vlist_uniq nx ny phi)) e eqxx.
Qed.

(** ** §4 Prime names

    Names are triples [(tag, index, extra)]; the tag separates the families of
    Table 2. Tags 0, 1, 2 are the primes [P_u] of the anchors, tags 3 to 9 all
    others. *)

Definition pname := (nat * nat * nat)%type.

Definition nPi  (n : nat)            : pname := (0, n, 0).           (* P_{pi_n}   *)
Definition nRho (n : nat)            : pname := (1, n, 0).           (* P_{rho_n}  *)
Definition nGam (j : nat) (b : bool) : pname := (2, j, b : nat).     (* P_{gam_j^b}*)
Definition nPi0                      : pname := (3, 0, 0).           (* P_{Pi0}    *)
Definition nR                        : pname := (4, 0, 0).           (* R          *)
Definition nQ   (t : nat)            : pname := (5, t, 0).           (* Q_t        *)
Definition nVar (v : nat)            : pname := (6, v, 0).           (* V_v        *)
Definition nH                        : pname := (7, 0, 0).           (* H_p        *)
Definition nT                        : pname := (8, 0, 0).           (* T_g        *)
Definition nS (i c c' : nat)         : pname := (9, i, c * 8 + c').  (* S_{gg'}    *)

Definition ptag (nm : pname) : nat := nm.1.1.

(** The prime of an anchor kind. *)
Definition nanch (a : vkind) : pname :=
  match a with
  | KPi n => nPi n | KRho n => nRho n | KGam j b => nGam j b
  | _ => (10, 0, 0)
  end.

(** ** §5 The residue lists, by name

    [apart] is the part with anchor primes (tags < 3), [rpart] the rest (tags >=
    3); [pool_names] is their concatenation. No name of one part occurs in the
    other. *)

(** The anchors missed by a non-anchor that are realised by their own prime. The
    set [Π₀] of a literal is not here: it is realised by the single prime
    [P_{Pi0}] in [rpart]. *)
Definition amiss (nx ny : nat) (phi : dnf) (v : vkind) : seq vkind :=
  match v with
  | KEqZ s i e => [:: (if s then KRho else KPi) (if e then i.+1 else i)]
  | KEqY s i => [:: (if s then KRho else KPi) i; (if s then KRho else KPi) i.+1]
  | KPz j b => [:: KGam j b]
  | KPw j b => [:: KRho 0; KGam j b]
  | KPwt j b => [:: KPi 0; KGam j b]
  | KHelp j b => [:: KGam j b]
  | KLit t sl =>
      if (litp nx ny phi t sl).1 < nx
      then [:: KGam (litp nx ny phi t sl).1 (~~ (litp nx ny phi t sl).2)]
      else [::]
  | _ => [::]
  end.

Definition apart (nx ny : nat) (phi : dnf) (v : vkind) : seq (nat * pname) :=
  if anch_k v then [:: (0, nanch v)]
  else [seq (1, nanch a) | a <- amiss nx ny phi v].

(** Numbers of the gadget instances: first the π-chain ([0 .. x-2]), then the
    ρ-chain ([x-1 .. 2x-3]), then the pair-splitting gadgets
    ([2x-2 .. 2x-3+p]). *)
Definition eqid (nx ny : nat) (phi : dnf) (s : bool) (i : nat) : nat :=
  (if s then (xx nx ny phi).-1 else 0) + i.
Definition pgid (nx ny : nat) (phi : dnf) (j : nat) : nat := 2 * (xx nx ny phi).-1 + j.
Definition ninst (nx ny : nat) (phi : dnf) : nat := 2 * (xx nx ny phi).-1 + nx.

(** Roles inside a gadget: [z_u, y, z_v] = 0,1,2 and [z, z', w, w', w̃, w̃'] = 0..5.
    A non-adjacent pair [{c,c'}] of one instance carries the prime
    [nS inst (min c c') (max c c')], with residue 0 on the smaller role and 1 on
    the larger. *)
Definition rpart (nx ny : nat) (phi : dnf) (v : vkind) : seq (nat * pname) :=
  match v with
  | KPi n => if n < (MM nx ny phi).-1 then [:: (0, nPi0)] else [::]
  | KRho _ | KGam _ _ => [::]
  | KEqZ s i e =>
      [:: (1, nR); (eqid nx ny phi s i, nT);
          (if e then 1 else 0, nS (eqid nx ny phi s i) 0 2)]
  | KEqY s i => [:: (1, nR); (eqid nx ny phi s i, nT)]
  | KPz j b =>
      (1, nR) :: (pgid nx ny phi j, nT) ::
      (if b then [:: (1, nS (pgid nx ny phi j) 0 1); (0, nS (pgid nx ny phi j) 1 2);
                     (0, nS (pgid nx ny phi j) 1 4)]
            else [:: (0, nS (pgid nx ny phi j) 0 1); (0, nS (pgid nx ny phi j) 0 3);
                     (0, nS (pgid nx ny phi j) 0 5)])
  | KPw j b =>
      (1, nR) :: (pgid nx ny phi j, nT) ::
      (if b then [:: (1, nS (pgid nx ny phi j) 0 3); (0, nS (pgid nx ny phi j) 3 4);
                     (0, nS (pgid nx ny phi j) 3 5)]
            else [:: (1, nS (pgid nx ny phi j) 1 2); (0, nS (pgid nx ny phi j) 2 4);
                     (0, nS (pgid nx ny phi j) 2 5)])
  | KPwt j b =>
      (1, nR) :: (pgid nx ny phi j, nT) ::
      (if b then [:: (1, nS (pgid nx ny phi j) 0 5); (1, nS (pgid nx ny phi j) 2 5);
                     (1, nS (pgid nx ny phi j) 3 5)]
            else [:: (1, nS (pgid nx ny phi j) 1 4); (1, nS (pgid nx ny phi j) 2 4);
                     (1, nS (pgid nx ny phi j) 3 4)])
  | KHelp j b => [:: (0, nR); (2 * j + b : nat, nH); (3, nQ (t0idx phi))]
  | KLit t sl =>
      [:: (1, nPi0); (sl, nQ t); (0, nR);
          ((litp nx ny phi t sl).2 : nat, nVar (litp nx ny phi t sl).1)]
  end.

Definition pool_names (nx ny : nat) (phi : dnf) (v : vkind) : seq (nat * pname) :=
  apart nx ny phi v ++ rpart nx ny phi v.

(** ** §6 Agreement on shared names

    [agl l m]: every name carried by both [l] and [m] gets the same residue. *)

Definition agl (l m : seq (nat * pname)) : bool :=
  all (fun x => all (fun y => (x.2 == y.2) ==> (x.1 == y.1)) m) l.

Definition agree (nx ny : nat) (phi : dnf) (u w : vkind) : bool :=
  agl (pool_names nx ny phi u) (pool_names nx ny phi w).

Lemma aglP (l m : seq (nat * pname)) :
  reflect (forall x y, x \in l -> y \in m -> x.2 = y.2 -> x.1 = y.1) (agl l m).
Proof.
apply: (iffP allP) => [H x y xl ym e|H x xl].
  by apply/eqP; move: (allP (H x xl) y ym); rewrite e eqxx implyTb.
by apply/allP => y ym; apply/implyP => /eqP e; apply/eqP; apply: H.
Qed.

Lemma agl_sym (l m : seq (nat * pname)) : agl l m = agl m l.
Proof.
by apply/aglP/aglP => H x y xl ym e; apply/esym; apply: H.
Qed.

Lemma agl_catl (l1 l2 m : seq (nat * pname)) : agl (l1 ++ l2) m = agl l1 m && agl l2 m.
Proof. exact: all_cat. Qed.

Lemma agl_catr (l m1 m2 : seq (nat * pname)) : agl l (m1 ++ m2) = agl l m1 && agl l m2.
Proof. by rewrite /agl -all_predI; apply: eq_all => x /=; rewrite all_cat. Qed.

(** Two lists with disjoint tag ranges share no name. *)
Lemma agl_tag (l m : seq (nat * pname)) (c : nat) :
  all (fun x => ptag x.2 < c) l -> all (fun y => c <= ptag y.2) m -> agl l m.
Proof.
move=> hl hm; apply/aglP => x y xl ym e.
have := leq_trans (allP hl x xl) (allP hm y ym).
by rewrite /ptag e ltnn.
Qed.

(** Only anchor kinds occur in a [miss] list. *)
Lemma amiss_anch nx ny phi v : all anch_k (amiss nx ny phi v).
Proof.
by case: v => [?|?|??|s i e|s i|??|??|??|??|??] //=; [case: s | case: s | case: ifP].
Qed.

Lemma tag_apart nx ny phi v : all (fun x => ptag x.2 < 3) (apart nx ny phi v).
Proof.
rewrite /apart; case: ifP => av; first by case: v av.
rewrite all_map; apply/allP => a ha /=.
move: (allP (amiss_anch nx ny phi v) a ha) => {ha}.
by case: a.
Qed.

Lemma tag_rpart nx ny phi v : all (fun x => 3 <= ptag x.2) (rpart nx ny phi v).
Proof. by case: v => [n|?|??|s i e|s i|? b|? b|? b|??|??] //=; case: ifP. Qed.

(** Agreement splits into the two parts. *)
Lemma agree_split nx ny phi u w :
  agree nx ny phi u w
  = agl (apart nx ny phi u) (apart nx ny phi w)
    && agl (rpart nx ny phi u) (rpart nx ny phi w).
Proof.
rewrite /agree /pool_names agl_catl !agl_catr.
rewrite (agl_tag (tag_apart nx ny phi u) (tag_rpart nx ny phi w)) andbT.
rewrite [agl (rpart nx ny phi u) (apart nx ny phi w)]agl_sym.
by rewrite (agl_tag (tag_apart nx ny phi w) (tag_rpart nx ny phi u)) andTb.
Qed.

Lemma agree_sym nx ny phi u w : agree nx ny phi u w = agree nx ny phi w u.
Proof. by rewrite /agree agl_sym. Qed.

(** *** §6.1 Two tools

    Two vertices agree when all their residues are the same constant, and they
    disagree as soon as one shared name carries two different residues. *)

Lemma agl_const (c : nat) (l m : seq (nat * pname)) :
  all (fun x => x.1 == c) l -> all (fun y => y.1 == c) m -> agl l m.
Proof.
move=> hl hm; apply/aglP => x y xl ym _.
by rewrite (eqP (allP hl x xl)) (eqP (allP hm y ym)).
Qed.

Lemma agl_sep (l m : seq (nat * pname)) (r r' : nat) (nm : pname) :
  (r, nm) \in l -> (r', nm) \in m -> r != r' -> agl l m = false.
Proof.
move=> hl hm rr; apply/negP => /aglP H.
have /= e := H (r, nm) (r', nm) hl hm (erefl _).
by move: rr; rewrite e eqxx.
Qed.

(** *** §6.2 The anchor primes *)

Lemma notin_all (T : eqType) (x : T) (s : seq T) : (x \notin s) = all (fun a => x != a) s.
Proof. by elim: s => [|a s IH] //=; rewrite inE negb_or IH. Qed.

Lemma nanch_eq (a a' : vkind) :
  anch_k a -> anch_k a' -> (nanch a == nanch a') = (a == a').
Proof.
case: a => [n|n|j b|???|??|??|??|??|??|??] // _;
case: a' => [n'|n'|j' b'|???|??|??|??|??|??|??] // _;
by rewrite /nanch /nPi /nRho /nGam vkindE /= !xpair_eqE /= ?eq_natb ?andbT ?andbF.
Qed.

Lemma agl_apart_AA nx ny phi u w :
  anch_k u -> anch_k w -> agl (apart nx ny phi u) (apart nx ny phi w).
Proof. by move=> au aw; apply: (@agl_const 0); rewrite /apart ?au ?aw. Qed.

Lemma agl_apart_NN nx ny phi u w :
  ~~ anch_k u -> ~~ anch_k w -> agl (apart nx ny phi u) (apart nx ny phi w).
Proof.
have h : forall v, ~~ anch_k v -> all (fun x => x.1 == 1) (apart nx ny phi v).
  by move=> v av; rewrite /apart (negbTE av) all_map; apply/allP.
by move=> au aw; apply: (@agl_const 1); apply: h.
Qed.

Lemma agl_apart_AN nx ny phi u w :
  anch_k u -> ~~ anch_k w ->
  agl (apart nx ny phi u) (apart nx ny phi w) = (u \notin amiss nx ny phi w).
Proof.
move=> au aw; rewrite /apart au (negbTE aw) /agl /= andbT all_map notin_all.
apply: eq_in_all => a ha /=.
by rewrite (nanch_eq au (allP (amiss_anch nx ny phi w) a ha)) implybF.
Qed.

(** *** §6.3 [amiss] is the [miss] set, for every non-anchor except a literal *)

Definition is_lit (v : vkind) : bool := if v is KLit _ _ then true else false.

Lemma amiss_missk nx ny phi w a :
  anch_k a -> ~~ anch_k w -> ~~ is_lit w ->
  (a \in amiss nx ny phi w) = missk nx ny phi w a.
Proof.
case: w => [?|?|??|s i e|s i|j b|j b|j b|j b|??] // aa _ _;
case: a aa => [n|n|j' b'|???|??|??|??|??|??|??] // _;
  rewrite /amiss /missk !inE ?orbF;
  by (try case: s); rewrite ?vkindE /= ?xpair_eqE /= ?eq_natb ?andbT ?orbF.
Qed.

(** *** §6.4 Gadget instances

    [ginst v] is the number of the gadget instance of [v]. Different instances have
    different numbers, so the prime [T] separates them. *)

Definition ginst (nx ny : nat) (phi : dnf) (v : vkind) : nat :=
  match v with
  | KEqZ s i _ | KEqY s i => eqid nx ny phi s i
  | KPz j _ | KPw j _ | KPwt j _ => pgid nx ny phi j
  | _ => 0
  end.

Lemma eqid_inj nx ny phi s i s' i' :
  i < (xx nx ny phi).-1 -> i' < (xx nx ny phi).-1 ->
  eqid nx ny phi s i = eqid nx ny phi s' i' -> s = s' /\ i = i'.
Proof.
rewrite /eqid; set m := (xx nx ny phi).-1 => hi hi' e.
have es : s = s'.
  by move: e hi hi'; case: s; case: s' => //= h1 h2 h3; exfalso; lia.
by split=> //; move: e; rewrite es => {es}; case: s'; lia.
Qed.

Lemma eqid_neq_pgid nx ny phi s i j :
  i < (xx nx ny phi).-1 -> j < nx ->
  eqid nx ny phi s i <> pgid nx ny phi j.
Proof.
rewrite /eqid /pgid; set m := (xx nx ny phi).-1 => hi hj.
by case: s => /=; lia.
Qed.

Lemma pgid_inj nx ny phi j j' : pgid nx ny phi j = pgid nx ny phi j' -> j = j'.
Proof. by rewrite /pgid; set m := (xx nx ny phi).-1; lia. Qed.

Lemma ginst_lt nx ny phi v :
  wfk nx ny phi v -> gadget_k v -> ginst nx ny phi v < ninst nx ny phi.
Proof.
case: v => [?|?|??|s i e|s i|j ?|j ?|j ?|??|??] //= h _;
  rewrite /ginst /eqid /pgid /ninst; move: h; set m := (xx nx ny phi).-1;
  by (try case: s) => /=; lia.
Qed.

Lemma nT_in_rpart nx ny phi v :
  gadget_k v -> (ginst nx ny phi v, nT) \in rpart nx ny phi v.
Proof.
by case: v => [?|?|??|s i e|s i|j b|j b|j b|??|??] //= _;
   rewrite ?inE ?eqxx ?orbT //; case: b; rewrite !inE eqxx !orbT.
Qed.

Lemma gedge_ginst nx ny phi u w :
  gedge u w -> ginst nx ny phi u = ginst nx ny phi w.
Proof.
case: u => [?|?|??|s i e|s i|j b|j b|j b|??|??];
case: w => [?|?|??|s' i' e'|s' i'|j' b'|j' b'|j' b'|??|??] //=;
  rewrite /gedge /= ?orbF ?orFb;
  by first [ move=> /andP[/eqP-> /eqP->]
           | move=> /andP[/eqP-> _]
           | case/orP => /andP[/andP[/eqP-> _] _] ].
Qed.

Arguments eqid : simpl never.
Arguments pgid : simpl never.

(** *** §6.5 Two tactics

    [punf] unfolds the name constructors and two graph definitions so that [simpl]
    can reduce them; [pclose] alternates that with [xpair_eqE] and [eqxx]. *)

Ltac punf :=
  try rewrite /gedge; try rewrite /gedge_dir; try rewrite /hl_compat;
  try rewrite /lit_compat; try rewrite /agl;
  try rewrite /rpart; try rewrite /apart;
  try rewrite /nPi; try rewrite /nRho; try rewrite /nGam;
  try rewrite /nPi0; try rewrite /nR; try rewrite /nQ; try rewrite /nVar;
  try rewrite /nH; try rewrite /nT; try rewrite /nS.

Ltac pclose :=
  punf;
  do 4! (try rewrite ?xpair_eqE; try rewrite ?eq_natb; try rewrite ?eqxx;
         try rewrite ?andbT; try rewrite /=).

(** *** §6.6 Gadget and gadget

    [T] separates instances. Inside one instance the primes [S_{gg'}] realise
    exactly the non-edges. *)

Lemma agl_rpart_GG nx ny phi u w :
  wfk nx ny phi u -> wfk nx ny phi w -> gadget_k u -> gadget_k w -> u != w ->
  agl (rpart nx ny phi u) (rpart nx ny phi w) = gedge u w.
Proof.
move=> wu ww gu gw uw.
case: (altP (ginst nx ny phi u =P ginst nx ny phi w)) => [eid|ne]; last first.
  rewrite (agl_sep (nT_in_rpart nx ny phi gu) (nT_in_rpart nx ny phi gw) ne).
  apply/esym/negbTE; apply: contra ne => /(gedge_ginst nx ny phi) h.
  by rewrite h eqxx.
move: uw eid; case: u gu wu => [?|?|??|s i e|s i|j b|j b|j b|??|??] //= _ wu;
  case: w gw ww => [?|?|??|s' i' e'|s' i'|j' b'|j' b'|j' b'|??|??] //= _ ww.
all: try
  first
  [ move=> uw eid; case: (eqid_inj wu ww eid) => es ei; subst
  | move=> _ eid; by case: (eqid_neq_pgid wu ww eid)
  | move=> _ eid; by case: (eqid_neq_pgid ww wu (esym eid))
  | move=> uw eid; move: (pgid_inj eid) => ej; subst ].
all: move: uw; try case: e; try case: e'; try case: b; try case: b'.
all: by pclose.
Qed.

(** *** §6.7 Gadget and helper or literal: [R] separates them *)

Lemma gedge_gadget u w : gedge u w -> gadget_k u && gadget_k w.
Proof. by rewrite /gedge /gedge_dir; case: u; case: w. Qed.

Lemma nR_gadget nx ny phi v : gadget_k v -> (1, nR) \in rpart nx ny phi v.
Proof.
by case: v => [?|?|??|s i e|s i|j b|j b|j b|??|??] //= _;
   rewrite ?inE ?eqxx //; case: b; rewrite !inE eqxx.
Qed.

Lemma nR_hl nx ny phi v :
  ~~ anch_k v -> ~~ gadget_k v -> (0, nR) \in rpart nx ny phi v.
Proof.
by case: v => [?|?|??|???|??|??|??|??|??|??] //= _ _; rewrite !inE eqxx ?orbT.
Qed.

Lemma agl_rpart_GX nx ny phi u w :
  gadget_k u -> ~~ anch_k w -> ~~ gadget_k w ->
  agl (rpart nx ny phi u) (rpart nx ny phi w) = false.
Proof.
move=> gu aw gw.
by apply: (agl_sep (nR_gadget nx ny phi gu) (nR_hl nx ny phi aw gw)).
Qed.

(** *** §6.8 Helpers and literals

    The shared names are [R] (0 on both), [Q_{t0}] (3 on a helper, the slot on a
    literal; slots are less than 3) and [V_v] (the pins). *)

Lemma clause_size3 nx ny phi t :
  dnf_wf nx ny phi -> size (nth [::] (clauses nx ny phi) t) <= 3.
Proof.
move=> wf; have H := cnf_wf_clauses wf.
case: (ltnP t (size (clauses nx ny phi))) => ht; last by rewrite nth_default.
by have /and3P[_ h _] := allP H _ (mem_nth [::] ht).
Qed.

Lemma agl_rpart_HL nx ny phi u w :
  dnf_wf nx ny phi -> wfk nx ny phi u -> wfk nx ny phi w ->
  ~~ anch_k u -> ~~ gadget_k u -> ~~ anch_k w -> ~~ gadget_k w -> u != w ->
  agl (rpart nx ny phi u) (rpart nx ny phi w) = hl_compat nx ny phi u w.
Proof.
move=> wf wu ww au gu aw gw uw.
move: uw wu ww; case: u au gu => [?|?|??|???|??|??|??|??|j b|t sl] // _ _;
  case: w aw gw => [?|?|??|???|??|??|??|??|j' b'|t' sl'] // _ _;
  pclose; rewrite ?andbT.
- (* helper and helper: the residues at [H] differ *)
  move=> uw _ _; apply/negbTE; move: uw.
  rewrite vkindE /= !xpair_eqE /= !eqxx /=.
  by case: b; case: b' => /=; lia.
- (* helper and literal: [Q_{t0}] carries 3 and a slot less than 3 *)
  move=> _ _ /andP[_ hsl]; have h3 := @clause_size3 nx ny phi t' wf.
  have -> : (3 == sl') = false.
    by apply/negbTE; rewrite neq_ltn; apply/orP; right; lia.
  by rewrite implybF eq_sym.
- (* literal and helper *)
  move=> _ /andP[_ hsl] _; have h3 := @clause_size3 nx ny phi t wf.
  have -> : (sl == 3) = false.
    by apply/negbTE; rewrite neq_ltn; apply/orP; left; lia.
  by rewrite implybF eq_sym.
- (* literal and literal: [Q_t] on the slots, [V_v] on the pins *)
  move=> uw _ _; congr (_ && _); last by rewrite implybE negb_and negbK.
  case: (altP (t =P t')) => [e|_]; last by rewrite implyFb.
  rewrite implyTb /=; apply/negbTE.
  by move: uw; rewrite e vkindE /= ?xpair_eqE ?eqxx ?andbT /=.
Qed.

(** *** §6.9 All pairs of kinds *)

Lemma tag_rpart_A nx ny phi v :
  anch_k v -> all (fun x => ptag x.2 < 4) (rpart nx ny phi v).
Proof. by case: v => [n|?|??|???|??|??|??|??|??|??] //= _; case: ifP. Qed.

Lemma tag_rpart_NG nx ny phi v :
  ~~ anch_k v -> ~~ is_lit v -> all (fun x => 4 <= ptag x.2) (rpart nx ny phi v).
Proof. by case: v => [?|?|??|s i e|s i|j b|j b|j b|??|??] //= _ _; case: ifP. Qed.

Lemma res0_rpart_A nx ny phi v :
  anch_k v -> all (fun x => x.1 == 0) (rpart nx ny phi v).
Proof. by case: v => [n|?|??|???|??|??|??|??|??|??] //= _; case: ifP. Qed.

(** An anchor and a non-anchor: the anchor primes, and [P_{Pi0}] for [Π₀]. *)
Lemma agree_AN nx ny phi u w :
  anch_k u -> ~~ anch_k w -> agree nx ny phi u w = ~~ missk nx ny phi w u.
Proof.
move=> au aw; rewrite agree_split (agl_apart_AN nx ny phi au aw).
case: (boolP (is_lit w)) => lw; last first.
  rewrite (agl_tag (tag_rpart_A nx ny phi au) (tag_rpart_NG nx ny phi aw lw)) andbT.
  by rewrite (amiss_missk nx ny phi au aw lw).
move: aw lw; case: w => [?|?|??|???|??|??|??|??|??|t sl] // _ _.
case: u au => [n|n|j b|???|??|??|??|??|??|??] // _.
- (* [π_n]: residue 1 of the literal at [P_{Pi0}], residue 0 of the anchor *)
  rewrite /amiss /rpart /missk.
  by case: ifP => _; move: (n < (MM nx ny phi).-1) => C; case: C; pclose.
- (* [ρ_n]: no shared prime *)
  by rewrite /amiss /rpart /missk; case: ifP => _; pclose.
- (* [γ_j^b]: shared iff the literal misses it *)
  rewrite /amiss /rpart /missk.
  by case: ifP => h;
     rewrite ?inE ?orbF ?vkindE /= ?xpair_eqE ?eq_natb ?eqxx ?andbT /=.
Qed.

(** Two non-anchors. *)
Lemma agree_NN nx ny phi u w :
  dnf_wf nx ny phi -> wfk nx ny phi u -> wfk nx ny phi w ->
  ~~ anch_k u -> ~~ anch_k w -> u != w ->
  agree nx ny phi u w = ikind nx ny phi u w.
Proof.
move=> wf wu ww au aw uw.
rewrite agree_split (agl_apart_NN nx ny phi au aw) andTb.
rewrite /ikind (negbTE au) (negbTE aw).
case: (boolP (gadget_k u)) => gu; case: (boolP (gadget_k w)) => gw.
- exact: (agl_rpart_GG wu ww gu gw uw).
- rewrite /= (agl_rpart_GX nx ny phi gu aw gw).
  by apply/esym/negbTE/negP => /gedge_gadget/andP[_]; rewrite (negbTE gw).
- rewrite /= agl_sym (agl_rpart_GX nx ny phi gw au gu).
  by apply/esym/negbTE/negP => /gedge_gadget/andP[]; rewrite (negbTE gu).
- rewrite /=; exact: (agl_rpart_HL wf wu ww au gu aw gw uw).
Qed.

(** Agreement on shared primes is exactly the table of the graph, off the
    diagonal. *)
Theorem agree_ikind nx ny phi u w :
  dnf_wf nx ny phi -> wfk nx ny phi u -> wfk nx ny phi w -> u != w ->
  agree nx ny phi u w = ikind nx ny phi u w.
Proof.
move=> wf wu ww uw.
case: (boolP (anch_k u)) => au; case: (boolP (anch_k w)) => aw.
- rewrite /ikind au aw agree_split (agl_apart_AA nx ny phi au aw) andTb.
  by rewrite (agl_const (res0_rpart_A nx ny phi au) (res0_rpart_A nx ny phi aw)).
- by rewrite (agree_AN nx ny phi au aw) /ikind au (negbTE aw).
- by rewrite agree_sym (agree_AN nx ny phi aw au) /ikind (negbTE au) aw.
- exact: (agree_NN wf wu ww au aw uw).
Qed.

(** *** §6.10 The names of one vertex are distinct *)

Lemma uniq_snd_inj (T : eqType) (l : seq (nat * T)) (x y : nat * T) :
  uniq (map snd l) -> x \in l -> y \in l -> x.2 = y.2 -> x = y.
Proof.
elim: l => [|t l IH] //= /andP[tNl ul]; rewrite !inE.
move=> /orP[/eqP->|xl] /orP[/eqP->|yl] // e.
- by case/negP: tNl; rewrite e; apply: map_f.
- by case/negP: tNl; rewrite -e; apply: map_f.
- exact: (IH ul xl yl e).
Qed.

Lemma uniq_amiss_names nx ny phi v : uniq (map nanch (amiss nx ny phi v)).
Proof.
case: v => [?|?|??|s i e|s i|j b|j b|j b|j b|t sl] //=;
  first [ by case: s; pclose; rewrite ?inE; pclose; rewrite neq_ltn ltnSn
        | by pclose; rewrite ?inE; pclose
        | by case: ifP ].
Qed.

Lemma uniq_rpart_names nx ny phi v : uniq (map snd (rpart nx ny phi v)).
Proof.
case: v => [n|?|??|s i e|s i|j b|j b|j b|j b|t sl] //=;
  first [ by case: ifP | by case: b; pclose; rewrite ?inE; pclose ].
Qed.

Lemma pool_names_uniq nx ny phi v : uniq (map snd (pool_names nx ny phi v)).
Proof.
rewrite /pool_names map_cat cat_uniq.
have hA : uniq (map snd (apart nx ny phi v)).
  rewrite /apart; case: ifP => _ //=.
  by rewrite -map_comp; apply: uniq_amiss_names.
rewrite hA (uniq_rpart_names nx ny phi v) andbT /=.
apply/hasPn => nm /mapP[y hy ->]; apply/negP => /mapP[x hx ex].
have h1 := allP (tag_apart nx ny phi v) x hx.
have h2 := allP (tag_rpart nx ny phi v) y hy.
by move: h1 h2; rewrite ex; lia.
Qed.

(** A congruence agrees with itself. *)
Lemma agree_refl nx ny phi v : agree nx ny phi v v.
Proof.
apply/aglP => x y xl yl e; apply/eqP.
by rewrite (uniq_snd_inj (pool_names_uniq nx ny phi v) xl yl e).
Qed.

(** ** §7 The prime supply *)

Lemma size_flatten_leT (T U : Type) (f : T -> seq U) (s : seq T) (c : nat) :
  (forall v, size (f v) <= c) -> size (flatten [seq f v | v <- s]) <= c * size s.
Proof.
by move=> H; elim: s => [|v s IH] //=; rewrite size_cat mulnS; apply: leq_add.
Qed.

(** Every name the construction uses, with multiplicity, and the number of
    distinct ones. *)
Definition pool_all (nx ny : nat) (phi : dnf) : seq pname :=
  flatten [seq [seq x.2 | x <- pool_names nx ny phi v] | v <- vlist nx ny phi].

Definition pool_size (nx ny : nat) (phi : dnf) : nat := size (undup (pool_all nx ny phi)).

(** The full prime supply, in five clauses.

    Clauses 1 to 4 say that [pr] gives primes, is injective, gives primes at least
    3, and meets three lower bounds: the prime [Q_{t0}] is at least 5, the prime
    [H] at least the number of helpers, and the prime [T] at least the number of
    gadget instances. They hold for a suitable [pr] on every instance
    ([supply.prime_supply_core_exists]).

    Clause 5 says that the primes used are at most [N * 2N], where [N] is the
    number of distinct names. It holds for a suitable [pr] if there are at least
    [2N] primes up to [2N^2]: at most [N] of them lie below the lower bounds
    ([density.cntp_plo_le]), which leaves [N]. By Rosser and Schoenfeld,
    [p_(2N) < 2N (ln 2N + ln ln 2N) <= 2N^2] for [N >= 3]. Only [bv_poly] uses
    clause 5. *)
Definition prime_supply_spec (nx ny : nat) (phi : dnf) (pr : pname -> nat) : Prop :=
  [/\ forall nm, prime (pr nm),
      injective pr,
      forall nm, 3 <= pr nm,
      [/\ 5 <= pr (nQ (t0idx phi)),
          2 * nx <= pr nH
        & ninst nx ny phi <= pr nT]
    & forall nm, nm \in pool_all nx ny phi ->
        pr nm <= pool_size nx ny phi * (pool_size nx ny phi).*2].

(** Clauses 1 to 4. [prime_supply_coreW] and [supply.prime_supply_specI] show that
    this is the full supply without clause 5. *)
Definition prime_supply_core (nx ny : nat) (phi : dnf) (pr : pname -> nat) : Prop :=
  [/\ forall nm, prime (pr nm),
      injective pr,
      forall nm, 3 <= pr nm
    & [/\ 5 <= pr (nQ (t0idx phi)),
          2 * nx <= pr nH
        & ninst nx ny phi <= pr nT] ].

(** The full supply implies the core. *)
Lemma prime_supply_coreW nx ny phi pr :
  prime_supply_spec nx ny phi pr -> prime_supply_core nx ny phi pr.
Proof. by case=> h1 h2 h3 h4 _; split. Qed.

(** ** §8 The congruences [(av i, bv i)]

    [bv i] is the product of the primes of vertex [i], and [av i] the least number
    with the prescribed residues, found by bounded search. *)

Definition pool_of (nx ny : nat) (phi : dnf) (pr : pname -> nat)
    (i : 'I_(NV nx ny phi)) : seq (nat * nat) :=
  [seq (x.1, pr x.2) | x <- pool_names nx ny phi (vk nx ny phi i)].
Arguments pool_of : clear implicits.

Definition realizesb (l : seq (nat * nat)) (a : nat) : bool :=
  all (fun x => a %% x.2 == x.1 %% x.2) l.

Definition av_of (l : seq (nat * nat)) : nat :=
  head 0 [seq a <- iota 0 (pmod l) | realizesb l a].

Definition av (nx ny : nat) (phi : dnf) (pr : pname -> nat)
    (i : 'I_(NV nx ny phi)) : nat := av_of (pool_of nx ny phi pr i).
Arguments av : clear implicits.

Definition bv (nx ny : nat) (phi : dnf) (pr : pname -> nat)
    (i : 'I_(NV nx ny phi)) : nat := pmod (pool_of nx ny phi pr i).
Arguments bv : clear implicits.

Lemma realizesbP l a : reflect (realizes l a) (realizesb l a).
Proof.
by apply: (iffP allP) => H x hx; [apply/eqP | apply/eqP]; exact: H.
Qed.

Lemma dvdn_prod_seq (s : seq nat) (x : nat) : x \in s -> x %| \prod_(i <- s) i.
Proof.
elim: s => [|y s IH] //; rewrite inE big_cons => /orP[/eqP->|hx].
- exact: dvdn_mulr (dvdnn _).
- by rewrite dvdn_mull ?IH.
Qed.

Lemma pmod_gt0 l : pool_wf l -> 0 < pmod l.
Proof.
move=> /andP[pl _]; rewrite /pmod big_seq_cond.
by apply: prodn_cond_gt0 => i /andP[hi _]; apply: prime_gt0 (allP pl i hi).
Qed.

Lemma dvdn_pmod l x : x \in l -> x.2 %| pmod l.
Proof. by move=> hx; apply: dvdn_prod_seq; apply: map_f. Qed.

(** The bounded search succeeds, and its result is reduced. *)
Lemma av_of_spec l : pool_wf l -> realizes l (av_of l) /\ av_of l < pmod l.
Proof.
move=> wf; have p0 := pmod_gt0 wf.
have [a Ha] := realizes_exists wf.
have Hin : a %% pmod l \in [seq b <- iota 0 (pmod l) | realizesb l b].
  rewrite mem_filter; apply/andP; split.
    apply/realizesbP => x hx.
    by rewrite (modn_dvdm _ (dvdn_pmod hx)); apply: Ha.
  by rewrite mem_iota add0n ltn_mod p0.
have Hav : av_of l \in [seq b <- iota 0 (pmod l) | realizesb l b].
  rewrite /av_of; move: Hin.
  by case: [seq b <- _ | _] => [|c s] //= _; rewrite inE eqxx.
move: Hav; rewrite mem_filter => /andP[/realizesbP Hr hi]; split => //.
by move: hi; rewrite mem_iota add0n => /andP[_].
Qed.

(** *** §8.1 The residue lists are well formed and reduced *)

Lemma pool_of_wf nx ny phi pr i :
  prime_supply_core nx ny phi pr -> pool_wf (pool_of nx ny phi pr i).
Proof.
case=> pp pinj _ _; rewrite /pool_wf /prs /pool_of -map_comp.
apply/andP; split.
  by apply/allP => x /mapP[y _ ->] /=.
rewrite (@eq_map _ _ (snd \o (fun x : nat * pname => (x.1, pr x.2)))
                     (pr \o snd)) // map_comp map_inj_uniq //.
exact: pool_names_uniq.
Qed.

(** Every residue is less than its prime. This uses the lower bounds of
    [prime_supply_core], and [dnf_wf]: a clause has at most 3 literals, so every
    slot is less than 3. *)
Lemma pool_of_red nx ny phi pr i :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  all (fun x => x.1 < x.2) (pool_of nx ny phi pr i).
Proof.
move=> ps wf; have wv := vk_wf i.
have p3 : forall nm, 3 <= pr nm by case: ps.
have pQ : 5 <= pr (nQ (t0idx phi)) by case: ps => _ _ _ [].
have pH : 2 * nx <= pr nH by case: ps => _ _ _ [].
have pT : ninst nx ny phi <= pr nT by case: ps => _ _ _ [].
have hle : forall (r : nat) nm, r <= 1 -> r < pr nm.
  by move=> r nm hr; apply: leq_ltn_trans hr _; apply: leq_trans (p3 nm).
have hb : forall (c : bool) nm, (c : nat) < pr nm.
  by move=> c nm; apply: hle; case: c.
have hE : forall s0 i0, i0 < (xx nx ny phi).-1 -> eqid nx ny phi s0 i0 < pr nT.
  move=> s0 i0 h; apply: leq_trans pT; rewrite /eqid /ninst.
  by move: h; set m := (xx nx ny phi).-1; case: s0 => /=; lia.
have hP : forall j0, j0 < nx -> pgid nx ny phi j0 < pr nT.
  move=> j0 h; apply: leq_trans pT; rewrite /pgid /ninst.
  by move: h; set m := (xx nx ny phi).-1; lia.
have hHid : forall j0 (c : bool), j0 < nx -> 2 * j0 + c < pr nH.
  by move=> j0 c h; apply: leq_trans pH; case: c => /=; lia.
have hQ0 : 3 < pr (nQ (t0idx phi)) by apply: leq_trans pQ.
have hslot : forall t0 sl0,
    sl0 < size (nth [::] (clauses nx ny phi) t0) -> sl0 < pr (nQ t0).
  move=> t0 sl0 h; apply: leq_trans (p3 (nQ t0)).
  by have := @clause_size3 nx ny phi t0 wf; lia.
rewrite /pool_of all_map.
move: wv; case: (vk nx ny phi i) => [n|n|j b|s0 i0 e|s0 i0|j b|j b|j b|j b|t sl] hw;
  rewrite /pool_names /apart /rpart /amiss;
  do ? case: ifP => ?; do ? case: e; do ? case: b;
  rewrite /= ?andbT; do ? (apply/andP; split).
all: first
  [ by apply: hle
  | by apply: hb
  | by apply: hE hw
  | by apply: hP hw
  | by apply: hHid _ hw
  | by apply: hQ0
  | by move/andP: hw => [_ h]; apply: hslot h ].
Qed.

Lemma av_realizes nx ny phi pr i :
  prime_supply_core nx ny phi pr ->
  realizes (pool_of nx ny phi pr i) (av nx ny phi pr i).
Proof. by move=> ps; case: (av_of_spec (pool_of_wf i ps)). Qed.

Lemma av_lt nx ny phi pr i :
  prime_supply_core nx ny phi pr -> av nx ny phi pr i < bv nx ny phi pr i.
Proof. by move=> ps; case: (av_of_spec (pool_of_wf i ps)). Qed.

Lemma bv_gt0 nx ny phi pr i :
  prime_supply_core nx ny phi pr -> 0 < bv nx ny phi pr i.
Proof. by move=> ps; apply: pmod_gt0 (pool_of_wf i ps). Qed.

(** Since [pr] is injective, two entries share a prime exactly when they share a
    name. *)
Lemma agreeE nx ny phi pr (u w : vkind) :
  injective pr ->
  reflect (forall x y : nat * nat,
              x \in [seq (z.1, pr z.2) | z <- pool_names nx ny phi u] ->
              y \in [seq (z.1, pr z.2) | z <- pool_names nx ny phi w] ->
              x.2 = y.2 -> x.1 = y.1)
          (agree nx ny phi u w).
Proof.
move=> pinj; rewrite /agree.
apply: (iffP (aglP (pool_names nx ny phi u) (pool_names nx ny phi w))) => H.
- move=> x y /mapP[z hz ->] /mapP[t ht ->] /= /pinj e.
  exact: (H z t hz ht e).
- move=> z t hz ht e.
  by apply: (H (z.1, pr z.2) (t.1, pr t.2) (map_f _ hz) (map_f _ ht)); rewrite /= e.
Qed.

(** ** §9 The realization lemma

    The compatibility graph of the congruences [(av i, bv i)] is exactly the graph
    of [graph.v], for every [phi] with [dnf_wf] and every [pr] with
    [prime_supply_core]. *)
Theorem realization nx ny phi pr :
  prime_supply_core nx ny phi pr -> dnf_wf nx ny phi ->
  forall i j,
    (av nx ny phi pr i == av nx ny phi pr j
       %[mod gcdn (bv nx ny phi pr i) (bv nx ny phi pr j)])
    = intended nx ny phi i j.
Proof.
move=> ps wf i j.
have pinj : injective pr by case: ps.
case: (altP (i =P j)) => [->|ne]; first by rewrite eqxx intended_refl.
have kne : vk nx ny phi i != vk nx ny phi j.
  by apply/eqP => e; move: ne; rewrite (vk_inj e) eqxx.
have Hd : ((i : nat) == (j : nat)) = false by apply/negbTE; rewrite val_eqE.
have Hiff := compat_iff_shared_eq
               (@pool_of_wf nx ny phi pr i ps) (@pool_of_wf nx ny phi pr j ps)
               (@av_realizes nx ny phi pr i ps) (@av_realizes nx ny phi pr j ps)
               (@pool_of_red nx ny phi pr i ps wf) (@pool_of_red nx ny phi pr j ps wf).
rewrite /intended /intended_n Hd /=.
rewrite -(agree_ikind wf (vk_wf i) (vk_wf j) kne).
apply/idP/idP => [/eqP H|H].
- by apply/(@agreeE nx ny phi pr _ _ pinj); apply/Hiff.
- by apply/eqP; apply/Hiff; move/(@agreeE nx ny phi pr _ _ pinj): H.
Qed.

(** ** §10 Sizes

    The number of vertices is linear in the parameters, and every modulus is a
    product of at most 7 primes. *)

Lemma pool_names_card nx ny phi v : size (pool_names nx ny phi v) <= 7.
Proof.
rewrite /pool_names /apart /amiss size_cat.
by case: v => [n|n|j b|s i e|s i|j b|j b|j b|j b|t sl] //=;
   do ? case: ifP => _; rewrite /=.
Qed.

Lemma pool_names_gt0 nx ny phi v : 0 < size (pool_names nx ny phi v).
Proof.
rewrite /pool_names size_cat addn_gt0; apply/orP.
case: (boolP (anch_k v)) => av; [left | right].
  by rewrite /apart av.
by case: v av => [?|?|??|???|??|??|??|??|??|??] //= _.
Qed.

Lemma prod_le_seq (s : seq nat) (c : nat) :
  all (fun x => x <= c) s -> \prod_(i <- s) i <= c ^ size s.
Proof.
elim: s => [|x s IH] /=; first by rewrite big_nil expn0.
by move=> /andP[hx hs]; rewrite big_cons expnS; apply: leq_mul (IH hs).
Qed.

Lemma pool_all_mem nx ny phi (i : 'I_(NV nx ny phi)) (x : nat * pname) :
  x \in pool_names nx ny phi (vk nx ny phi i) -> x.2 \in pool_all nx ny phi.
Proof.
move=> hx; apply/flattenP.
exists [seq y.2 | y <- pool_names nx ny phi (vk nx ny phi i)].
  by apply/mapP; exists (vk nx ny phi i) => //; rewrite /vk /vkn; apply: mem_nth.
by apply/mapP; exists x.
Qed.

Lemma undup_gt0 (T : eqType) (l : seq T) : l != [::] -> 0 < size (undup l).
Proof.
case: l => // x s _; rewrite lt0n size_eq0; apply/eqP => e.
by have := mem_undup (x :: s) x; rewrite e in_nil inE eqxx.
Qed.

Lemma pool_all_neq0 nx ny phi : pool_all nx ny phi != [::].
Proof.
rewrite /pool_all; have := NV_gt0 nx ny phi; rewrite /NV.
case E: (vlist nx ny phi) => [|v s] // _ /=.
rewrite -size_eq0 size_cat size_map addn_eq0 negb_and -lt0n.
by apply/orP; left; apply: pool_names_gt0.
Qed.

Lemma pool_size_gt0 nx ny phi : 0 < pool_size nx ny phi.
Proof. by rewrite /pool_size; apply: undup_gt0; apply: pool_all_neq0. Qed.

(** The modulus bound. This is the only use of clause 5 of
    [prime_supply_spec]. *)
Theorem bv_poly nx ny phi pr i :
  prime_supply_spec nx ny phi pr ->
  bv nx ny phi pr i <= (pool_size nx ny phi * (pool_size nx ny phi).*2) ^ 7.
Proof.
move=> ps.
have pB : forall nm, nm \in pool_all nx ny phi ->
    pr nm <= pool_size nx ny phi * (pool_size nx ny phi).*2 by case: ps.
set B := pool_size nx ny phi * (pool_size nx ny phi).*2.
have B0 : 0 < B by rewrite /B muln_gt0 double_gt0 pool_size_gt0.
have hall : all (fun x => x <= B) (prs (pool_of nx ny phi pr i)).
  rewrite /prs /pool_of -map_comp; apply/allP => y /mapP[z hz ->] /=.
  by apply: pB; apply: (pool_all_mem hz).
apply: leq_trans (prod_le_seq hall) _.
apply: leq_pexp2l => //.
by rewrite /prs /pool_of !size_map; apply: pool_names_card.
Qed.

Lemma size_pis n : size (pis n) = n.
Proof. by rewrite /pis size_map size_iota. Qed.

Lemma size_rhos n : size (rhos n) = n.
Proof. by rewrite /rhos size_map size_iota. Qed.

Lemma size_gams p : size (gams p) = 2 * p.
Proof. by rewrite /gams -{2}(size_iota 0 p); apply: size_flatten_map => j. Qed.

Lemma size_eqchain s n : size (eqchain s n) = 3 * n.-1.
Proof. by rewrite /eqchain -{2}(size_iota 0 n.-1); apply: size_flatten_map => i. Qed.

Lemma size_pgs p : size (pgs p) = 6 * p.
Proof. by rewrite /pgs -{2}(size_iota 0 p); apply: size_flatten_map => j. Qed.

Lemma size_helps p : size (helps p) = 2 * p.
Proof. by rewrite /helps -{2}(size_iota 0 p); apply: size_flatten_map => j. Qed.

Lemma size_litvs nx ny phi :
  dnf_wf nx ny phi -> size (litvs nx ny phi) <= 3 * MM nx ny phi.
Proof.
move=> wf; rewrite /litvs -{2}(size_iota 0 (MM nx ny phi)).
apply: size_flatten_le => t _.
by rewrite size_map size_iota; apply: clause_size3.
Qed.

(** There are at most [7 * NV] names, so by [NV_size] and [bv_poly] every modulus
    is polynomial in the source instance. *)
Lemma pool_size_le nx ny phi : pool_size nx ny phi <= 7 * NV nx ny phi.
Proof.
rewrite /pool_size; apply: leq_trans (size_undup _) _.
rewrite /pool_all /NV; apply: size_flatten_leT => v.
by rewrite size_map; apply: pool_names_card.
Qed.

(** The bound on the number of vertices. *)
Theorem NV_size nx ny phi :
  dnf_wf nx ny phi ->
  NV nx ny phi <= 8 * xx nx ny phi + 10 * nx + 3 * MM nx ny phi + 2.
Proof.
move=> wf; rewrite /NV /vlist !size_cat.
rewrite size_pis size_rhos size_gams !size_eqchain size_pgs size_helps.
have hl := size_litvs wf.
by move: hl; set X := xx nx ny phi; set M := MM nx ny phi; lia.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check vlist_uniq.
Print Assumptions vlist_uniq.
Check vk_inj.
Print Assumptions vk_inj.
Check agree_ikind.
Print Assumptions agree_ikind.
Check agree_refl.
Print Assumptions agree_refl.
Check prime_supply_coreW.
Print Assumptions prime_supply_coreW.
Check pool_of_wf.
Print Assumptions pool_of_wf.
Check pool_of_red.
Print Assumptions pool_of_red.
Check av_realizes.
Print Assumptions av_realizes.
Check av_lt.
Print Assumptions av_lt.
Check bv_gt0.
Print Assumptions bv_gt0.
Check realization.
Print Assumptions realization.
Check bv_poly.
Print Assumptions bv_poly.
Check NV_size.
Print Assumptions NV_size.
Check pool_size_le.
Print Assumptions pool_size_le.
