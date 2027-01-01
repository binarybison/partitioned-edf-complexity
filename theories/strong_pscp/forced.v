(** * What a valid colouring looks like

    PAPER: Lemma 20 (forced placements): (a) [anchors_split], (b) [pairs_split],
    (c) [helper_colour], (d) [literal_colour].

      (a) the must-equal chains make Π and Ρ monochromatic, and the number of
          anchors forces them apart;
      (b) the pair-splitting gadgets split every variable pair [γ_j⁰, γ_j¹], so
          the assignment [read_x] can be read off;
      (c) each helper takes the colour of the variable anchor it misses;
      (d) every literal vertex has the colour of Π.

    ------------------------------------------------------------------------
    ** Named vertices

    [vof nx ny phi a] is the vertex of kind [a], and [pi_v], [rho_v], [gam_v],
    [eqz_v], [eqy_v], [pz_v], [pw_v], [pwt_v], [help_v], [lit_v] are [vof] at the
    respective kinds. [vof] is total. For a kind that does not occur in the
    instance it returns vertex 0, which is the anchor [π₀]. So the lemmas carry
    the range conditions

    | vertex                              | condition                            |
    |-------------------------------------|--------------------------------------|
    | [pi_v i], [rho_v i]                 | [i < xx nx ny phi]                   |
    | [gam_v j b], [help_v j b]           | [j < nx]                             |
    | [eqz_v s i e], [eqy_v s i]          | [i < (xx nx ny phi).-1]              |
    | [pz_v j b], [pw_v j b], [pwt_v j b] | [j < nx]                             |
    | [lit_v t sl]                        | [t < MM nx ny phi] and               |
    |                                     | [sl < size (nth [::] (clauses nx ny phi) t)] |

    which are those of [pool.wfk].

    ------------------------------------------------------------------------
    ** A valid colouring exists on a true instance (§4, §5)

    The lemmas have the form "if [c] is valid, then ...". §5 proves that a valid
    colouring exists on the instance [nx = 0], [ny = 1], [φ = y ∨ ¬y], which has
    14 vertices and [k = 3]. [valid] quantifies over sets of vertices, which do
    not reduce under [vm_compute]. So §4 states the same condition on sequences
    ([valid_seq]), checks it over all subsets by computation, and proves that it
    implies [valid] ([valid_seqP]). *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.strong_pscp Require Import budget0_rule gadgets source
  graph pool inventory.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 Named vertices *)

Lemma mem_flatten_map (T : eqType) (f : nat -> seq T) (s : seq nat) (j : nat)
      (x : T) :
  j \in s -> x \in f j -> x \in flatten [seq f i | i <- s].
Proof. by move=> js xf; apply/flattenP; exists (f j) => //; apply: map_f. Qed.

Lemma mem_iota0 (i n : nat) : i < n -> i \in iota 0 n.
Proof. by move=> h; rewrite mem_iota add0n. Qed.

(** *** §1.1 Membership in the blocks of [vlist] *)

Lemma mem_pis n i : i < n -> KPi i \in pis n.
Proof. by move=> h; rewrite /pis; apply: map_f; apply: mem_iota0. Qed.

Lemma mem_rhos n i : i < n -> KRho i \in rhos n.
Proof. by move=> h; rewrite /rhos; apply: map_f; apply: mem_iota0. Qed.

Lemma mem_gams p j b : j < p -> KGam j b \in gams p.
Proof.
move=> h; rewrite /gams; apply: (mem_flatten_map (j := j)); first exact: mem_iota0.
by case: b; rewrite !inE eqxx ?orbT.
Qed.

Lemma mem_eqchain_z n s i e : i < n.-1 -> KEqZ s i e \in eqchain s n.
Proof.
move=> h; rewrite /eqchain; apply: (mem_flatten_map (j := i)); first exact: mem_iota0.
by case: e; rewrite !inE eqxx ?orbT.
Qed.

Lemma mem_eqchain_y n s i : i < n.-1 -> KEqY s i \in eqchain s n.
Proof.
move=> h; rewrite /eqchain; apply: (mem_flatten_map (j := i)); first exact: mem_iota0.
by rewrite !inE eqxx orbT.
Qed.

Lemma mem_pgs_z p j b : j < p -> KPz j b \in pgs p.
Proof.
move=> h; rewrite /pgs; apply: (mem_flatten_map (j := j)); first exact: mem_iota0.
by case: b; rewrite !inE eqxx ?orbT.
Qed.

Lemma mem_pgs_w p j b : j < p -> KPw j b \in pgs p.
Proof.
move=> h; rewrite /pgs; apply: (mem_flatten_map (j := j)); first exact: mem_iota0.
by case: b; rewrite !inE eqxx ?orbT.
Qed.

Lemma mem_pgs_wt p j b : j < p -> KPwt j b \in pgs p.
Proof.
move=> h; rewrite /pgs; apply: (mem_flatten_map (j := j)); first exact: mem_iota0.
by case: b; rewrite !inE eqxx ?orbT.
Qed.

Lemma mem_helps p j b : j < p -> KHelp j b \in helps p.
Proof.
move=> h; rewrite /helps; apply: (mem_flatten_map (j := j)); first exact: mem_iota0.
by case: b; rewrite !inE eqxx ?orbT.
Qed.

Lemma mem_litvs nx ny phi t sl :
  t < MM nx ny phi -> sl < size (nth [::] (clauses nx ny phi) t) ->
  KLit t sl \in litvs nx ny phi.
Proof.
move=> ht hsl; rewrite /litvs; apply: (mem_flatten_map (j := t)).
  exact: mem_iota0.
by apply: map_f; apply: mem_iota0.
Qed.

(** Each block sits inside [vlist]. *)
Lemma mem_vlist_pis nx ny phi (a : vkind) :
  a \in pis (xx nx ny phi) -> a \in vlist nx ny phi.
Proof. by move=> h; rewrite /vlist !mem_cat h. Qed.

Lemma mem_vlist_rhos nx ny phi (a : vkind) :
  a \in rhos (xx nx ny phi) -> a \in vlist nx ny phi.
Proof. by move=> h; rewrite /vlist !mem_cat h !orbT. Qed.

Lemma mem_vlist_gams nx ny phi (a : vkind) :
  a \in gams nx -> a \in vlist nx ny phi.
Proof. by move=> h; rewrite /vlist !mem_cat h !orbT. Qed.

Lemma mem_vlist_eqchain nx ny phi (a : vkind) (s : bool) :
  a \in eqchain s (xx nx ny phi) -> a \in vlist nx ny phi.
Proof. by case: s => h; rewrite /vlist !mem_cat h !orbT. Qed.

Lemma mem_vlist_pgs nx ny phi (a : vkind) :
  a \in pgs nx -> a \in vlist nx ny phi.
Proof. by move=> h; rewrite /vlist !mem_cat h !orbT. Qed.

Lemma mem_vlist_helps nx ny phi (a : vkind) :
  a \in helps nx -> a \in vlist nx ny phi.
Proof. by move=> h; rewrite /vlist !mem_cat h !orbT. Qed.

Lemma mem_vlist_litvs nx ny phi (a : vkind) :
  a \in litvs nx ny phi -> a \in vlist nx ny phi.
Proof. by move=> h; rewrite /vlist !mem_cat h !orbT. Qed.

(** *** §1.2 [vof]: the vertex of a given kind *)

Definition vof (nx ny : nat) (phi : dnf) (a : vkind) : 'I_(NV nx ny phi) :=
  Ordinal (ltn_pmod (index a (vlist nx ny phi)) (NV_gt0 nx ny phi)).
Arguments vof : clear implicits.

Lemma vk_vof nx ny phi (a : vkind) :
  a \in vlist nx ny phi -> vk nx ny phi (vof nx ny phi a) = a.
Proof.
move=> ha; rewrite /vk /vkn /vof /=.
by rewrite modn_small ?nth_index // /NV index_mem.
Qed.

(** Comparing a vertex with [vof a]. *)
Lemma vof_eqE nx ny phi (a : vkind) (u : 'I_(NV nx ny phi)) :
  a \in vlist nx ny phi -> (u == vof nx ny phi a) = (vk nx ny phi u == a).
Proof.
move=> ha; apply/eqP/eqP => [->|e]; first exact: vk_vof.
by apply: vk_inj; rewrite e vk_vof.
Qed.

(** *** §1.3 The names *)

Definition pi_v   nx ny phi (i : nat)             := vof nx ny phi (KPi i).
Definition rho_v  nx ny phi (i : nat)             := vof nx ny phi (KRho i).
Definition gam_v  nx ny phi (j : nat) (b : bool)  := vof nx ny phi (KGam j b).
Definition eqz_v  nx ny phi (s : bool) (i : nat) (e : bool) :=
  vof nx ny phi (KEqZ s i e).
Definition eqy_v  nx ny phi (s : bool) (i : nat)  := vof nx ny phi (KEqY s i).
Definition pz_v   nx ny phi (j : nat) (b : bool)  := vof nx ny phi (KPz j b).
Definition pw_v   nx ny phi (j : nat) (b : bool)  := vof nx ny phi (KPw j b).
Definition pwt_v  nx ny phi (j : nat) (b : bool)  := vof nx ny phi (KPwt j b).
Definition help_v nx ny phi (j : nat) (b : bool)  := vof nx ny phi (KHelp j b).
Definition lit_v  nx ny phi (t sl : nat)          := vof nx ny phi (KLit t sl).

Arguments pi_v : clear implicits.
Arguments rho_v : clear implicits.
Arguments gam_v : clear implicits.
Arguments eqz_v : clear implicits.
Arguments eqy_v : clear implicits.
Arguments pz_v : clear implicits.
Arguments pw_v : clear implicits.
Arguments pwt_v : clear implicits.
Arguments help_v : clear implicits.
Arguments lit_v : clear implicits.

(** The anchor of index [i] on the chain of side [s]. *)
Definition anc_k (s : bool) (i : nat) : vkind := if s then KRho i else KPi i.

Definition anc_v nx ny phi (s : bool) (i : nat) : 'I_(NV nx ny phi) :=
  vof nx ny phi (anc_k s i).
Arguments anc_v : clear implicits.

Lemma anc_v_pi nx ny phi i : anc_v nx ny phi false i = pi_v nx ny phi i.
Proof. by []. Qed.

Lemma anc_v_rho nx ny phi i : anc_v nx ny phi true i = rho_v nx ny phi i.
Proof. by []. Qed.

(** *** §1.4 The kind of each named vertex, under its range condition *)

Lemma vk_pi nx ny phi i :
  i < xx nx ny phi -> vk nx ny phi (pi_v nx ny phi i) = KPi i.
Proof. by move=> h; apply/vk_vof/mem_vlist_pis/mem_pis. Qed.

Lemma vk_rho nx ny phi i :
  i < xx nx ny phi -> vk nx ny phi (rho_v nx ny phi i) = KRho i.
Proof. by move=> h; apply/vk_vof/mem_vlist_rhos/mem_rhos. Qed.

Lemma mem_vlist_anc nx ny phi s i :
  i < xx nx ny phi -> anc_k s i \in vlist nx ny phi.
Proof.
by case: s => h;
  [apply/mem_vlist_rhos/mem_rhos | apply/mem_vlist_pis/mem_pis].
Qed.

Lemma vk_anc nx ny phi s i :
  i < xx nx ny phi -> vk nx ny phi (anc_v nx ny phi s i) = anc_k s i.
Proof. by move=> h; apply/vk_vof/mem_vlist_anc. Qed.

Lemma anch_anc_k s i : anch_k (anc_k s i).
Proof. by case: s. Qed.

(** Both anchors of a must-equal gadget are in range. *)
Lemma eqi_ltS nx ny phi i : i < (xx nx ny phi).-1 -> i.+1 < xx nx ny phi.
Proof. by case: (xx nx ny phi). Qed.

Lemma eqi_lt nx ny phi i : i < (xx nx ny phi).-1 -> i < xx nx ny phi.
Proof. by move=> h; apply/ltnW/eqi_ltS. Qed.

Lemma vk_gam nx ny phi j b :
  j < nx -> vk nx ny phi (gam_v nx ny phi j b) = KGam j b.
Proof. by move=> h; apply/vk_vof/mem_vlist_gams/mem_gams. Qed.

Lemma vk_eqz nx ny phi s i e :
  i < (xx nx ny phi).-1 -> vk nx ny phi (eqz_v nx ny phi s i e) = KEqZ s i e.
Proof. by move=> h; apply/vk_vof/(mem_vlist_eqchain (s:=s))/mem_eqchain_z. Qed.

Lemma vk_eqy nx ny phi s i :
  i < (xx nx ny phi).-1 -> vk nx ny phi (eqy_v nx ny phi s i) = KEqY s i.
Proof. by move=> h; apply/vk_vof/(mem_vlist_eqchain (s:=s))/mem_eqchain_y. Qed.

Lemma vk_pz nx ny phi j b :
  j < nx -> vk nx ny phi (pz_v nx ny phi j b) = KPz j b.
Proof. by move=> h; apply/vk_vof/mem_vlist_pgs/mem_pgs_z. Qed.

Lemma vk_pw nx ny phi j b :
  j < nx -> vk nx ny phi (pw_v nx ny phi j b) = KPw j b.
Proof. by move=> h; apply/vk_vof/mem_vlist_pgs/mem_pgs_w. Qed.

Lemma vk_pwt nx ny phi j b :
  j < nx -> vk nx ny phi (pwt_v nx ny phi j b) = KPwt j b.
Proof. by move=> h; apply/vk_vof/mem_vlist_pgs/mem_pgs_wt. Qed.

Lemma vk_help nx ny phi j b :
  j < nx -> vk nx ny phi (help_v nx ny phi j b) = KHelp j b.
Proof. by move=> h; apply/vk_vof/mem_vlist_helps/mem_helps. Qed.

Lemma vk_lit nx ny phi t sl :
  t < MM nx ny phi -> sl < size (nth [::] (clauses nx ny phi) t) ->
  vk nx ny phi (lit_v nx ny phi t sl) = KLit t sl.
Proof. by move=> ht hsl; apply/vk_vof/mem_vlist_litvs/mem_litvs. Qed.

(** *** §1.5 Out of range, [vof] returns vertex 0, which is [π₀] *)

Lemma vof_outE nx ny phi (a : vkind) :
  a \notin vlist nx ny phi -> (vof nx ny phi a : nat) = 0.
Proof. by move=> ha; rewrite /vof /= (memNindex ha) /NV modnn. Qed.

Lemma vof_out_eq nx ny phi (a a' : vkind) :
  a \notin vlist nx ny phi -> a' \notin vlist nx ny phi ->
  vof nx ny phi a = vof nx ny phi a'.
Proof. by move=> h h2; apply: ord_inj; rewrite !vof_outE. Qed.

(** [π₀] is vertex 0. *)
Lemma pi_v0_val nx ny phi : (pi_v nx ny phi 0 : nat) = 0.
Proof.
rewrite /pi_v /vof /=.
suff -> : index (KPi 0) (vlist nx ny phi) = 0 by rewrite mod0n.
rewrite /vlist /pis.
by have := xx_gt0 nx ny phi; case: (xx nx ny phi) => // n _ /=; rewrite eqxx.
Qed.

Lemma mem_vlist_help_lt nx ny phi j b :
  KHelp j b \in vlist nx ny phi -> j < nx.
Proof. by move=> h; have := allP (vlist_wf nx ny phi) _ h. Qed.

Lemma mem_vlist_gam_lt nx ny phi j b :
  KGam j b \in vlist nx ny phi -> j < nx.
Proof. by move=> h; have := allP (vlist_wf nx ny phi) _ h. Qed.

Lemma mem_vlist_lit_wf nx ny phi t sl :
  KLit t sl \in vlist nx ny phi ->
  (t < MM nx ny phi) && (sl < size (nth [::] (clauses nx ny phi) t)).
Proof. by move=> h; have := allP (vlist_wf nx ny phi) _ h. Qed.

(** ** §2 Anchors, distinctness, and the [missv] sets

    [gadgets.v] is stated with [miss] sets of one or two elements. This section
    computes [missv] for the vertices of the graph. *)

(** *** §2.1 Membership in [Anch], and distinctness from the kinds *)

Lemma in_AnchE nx ny phi (u : 'I_(NV nx ny phi)) :
  (u \in Anch nx ny phi) = anch_k (vk nx ny phi u).
Proof. by rewrite inE. Qed.

Lemma inAnch nx ny phi (u : 'I_(NV nx ny phi)) :
  anch_k (vk nx ny phi u) -> u \in Anch nx ny phi.
Proof. by rewrite in_AnchE. Qed.

Lemma notAnch nx ny phi (u : 'I_(NV nx ny phi)) :
  ~~ anch_k (vk nx ny phi u) -> u \notin Anch nx ny phi.
Proof. by rewrite in_AnchE => /negbTE ->. Qed.

Lemma vk_neq nx ny phi (u w : 'I_(NV nx ny phi)) :
  vk nx ny phi u != vk nx ny phi w -> u != w.
Proof. by apply: contra => /eqP ->. Qed.

(** Compatible kinds give compatible vertices. *)
Lemma intended_of_ikind nx ny phi (u w : 'I_(NV nx ny phi)) :
  ikind nx ny phi (vk nx ny phi u) (vk nx ny phi w) -> intended nx ny phi u w.
Proof. by move=> h; rewrite intendedE h orbT. Qed.

(** *** §2.2 The [miss] rows of the table, on kinds *)

Ltac vkeq := rewrite ?vkindE /= ?xpair_eqE /= ?andbT ?andbF ?orbF.

Lemma missk_eqz nx ny phi s i e (x : vkind) :
  anch_k x && missk nx ny phi (KEqZ s i e) x
  = (x == anc_k s (if e then i.+1 else i)).
Proof. by case: x => *; case: s; rewrite /anc_k; vkeq. Qed.

Lemma missk_eqy nx ny phi s i (x : vkind) :
  anch_k x && missk nx ny phi (KEqY s i) x
  = (x == anc_k s i) || (x == anc_k s i.+1).
Proof. by case: x => *; case: s; rewrite /anc_k; vkeq. Qed.

Lemma missk_pz nx ny phi j b (x : vkind) :
  anch_k x && missk nx ny phi (KPz j b) x = (x == KGam j b).
Proof. by case: x => *; vkeq. Qed.

Lemma missk_help nx ny phi j b (x : vkind) :
  anch_k x && missk nx ny phi (KHelp j b) x = (x == KGam j b).
Proof. by case: x => *; vkeq. Qed.

Lemma missk_pw nx ny phi j b (x : vkind) :
  anch_k x && missk nx ny phi (KPw j b) x = (x == KRho 0) || (x == KGam j b).
Proof. by case: x => *; vkeq. Qed.

Lemma missk_pwt nx ny phi j b (x : vkind) :
  anch_k x && missk nx ny phi (KPwt j b) x = (x == KPi 0) || (x == KGam j b).
Proof. by case: x => *; vkeq. Qed.

(** *** §2.3 The [missv] sets of the gadget vertices *)

Lemma missvE nx ny phi (w u : 'I_(NV nx ny phi)) :
  (u \in missv nx ny phi w)
  = anch_k (vk nx ny phi u) && missk nx ny phi (vk nx ny phi w) (vk nx ny phi u).
Proof. by rewrite inE. Qed.

Lemma missv_single nx ny phi (w : 'I_(NV nx ny phi)) (a : vkind) :
  a \in vlist nx ny phi ->
  (forall x : vkind,
     anch_k x && missk nx ny phi (vk nx ny phi w) x = (x == a)) ->
  missv nx ny phi w = [set vof nx ny phi a].
Proof. by move=> ha H; apply/setP => u; rewrite missvE inE H vof_eqE. Qed.

Lemma missv_pair nx ny phi (w : 'I_(NV nx ny phi)) (a1 a2 : vkind) :
  a1 \in vlist nx ny phi -> a2 \in vlist nx ny phi ->
  (forall x : vkind,
     anch_k x && missk nx ny phi (vk nx ny phi w) x = (x == a1) || (x == a2)) ->
  missv nx ny phi w = [set vof nx ny phi a1; vof nx ny phi a2].
Proof.
by move=> h1 h2 H; apply/setP => u; rewrite missvE !inE H !vof_eqE.
Qed.

(** *** §2.4 The [missv] sets and edges of the two gadgets

    These are the hypotheses of [eq_gadget_sound] and [pair_gadget_sound]. *)

Lemma missv_eqz nx ny phi s i e :
  i < (xx nx ny phi).-1 ->
  missv nx ny phi (eqz_v nx ny phi s i e)
  = [set anc_v nx ny phi s (if e then i.+1 else i)].
Proof.
move=> hi; apply: missv_single.
  by apply: mem_vlist_anc; case: e; [apply: eqi_ltS | apply: eqi_lt].
by move=> x; rewrite vk_eqz // missk_eqz.
Qed.

Lemma missv_eqy nx ny phi s i :
  i < (xx nx ny phi).-1 ->
  missv nx ny phi (eqy_v nx ny phi s i)
  = [set anc_v nx ny phi s i; anc_v nx ny phi s i.+1].
Proof.
move=> hi; apply: missv_pair.
- by apply: mem_vlist_anc; apply: eqi_lt.
- by apply: mem_vlist_anc; apply: eqi_ltS.
- by move=> x; rewrite vk_eqy // missk_eqy.
Qed.

Lemma missv_pz nx ny phi j b :
  j < nx -> missv nx ny phi (pz_v nx ny phi j b) = [set gam_v nx ny phi j b].
Proof.
move=> hj; apply: missv_single; first exact/mem_vlist_gams/mem_gams.
by move=> x; rewrite vk_pz // missk_pz.
Qed.

Lemma missv_pw nx ny phi j b :
  j < nx ->
  missv nx ny phi (pw_v nx ny phi j b)
  = [set rho_v nx ny phi 0; gam_v nx ny phi j b].
Proof.
move=> hj; apply: missv_pair.
- by apply/mem_vlist_rhos/mem_rhos/xx_gt0.
- exact/mem_vlist_gams/mem_gams.
- by move=> x; rewrite vk_pw // missk_pw.
Qed.

Lemma missv_pwt nx ny phi j b :
  j < nx ->
  missv nx ny phi (pwt_v nx ny phi j b)
  = [set pi_v nx ny phi 0; gam_v nx ny phi j b].
Proof.
move=> hj; apply: missv_pair.
- by apply/mem_vlist_pis/mem_pis/xx_gt0.
- exact/mem_vlist_gams/mem_gams.
- by move=> x; rewrite vk_pwt // missk_pwt.
Qed.

Lemma missv_help nx ny phi j b :
  j < nx -> missv nx ny phi (help_v nx ny phi j b) = [set gam_v nx ny phi j b].
Proof.
move=> hj; apply: missv_single; first exact/mem_vlist_gams/mem_gams.
by move=> x; rewrite vk_help // missk_help.
Qed.

(** The two edges of a must-equal gadget. *)
Lemma intended_eqz_eqy nx ny phi s i :
  i < (xx nx ny phi).-1 ->
  intended nx ny phi (eqz_v nx ny phi s i false) (eqy_v nx ny phi s i).
Proof.
move=> hi; apply: intended_of_ikind; rewrite vk_eqz // vk_eqy //.
by rewrite /ikind /gedge /= !eqxx.
Qed.

Lemma intended_eqy_eqz nx ny phi s i :
  i < (xx nx ny phi).-1 ->
  intended nx ny phi (eqy_v nx ny phi s i) (eqz_v nx ny phi s i true).
Proof.
move=> hi; apply: intended_of_ikind; rewrite vk_eqz // vk_eqy //.
by rewrite /ikind /gedge /= !eqxx.
Qed.

(** The six edges of a pair-splitting gadget. *)
Lemma intended_pw_pw nx ny phi j :
  j < nx ->
  intended nx ny phi (pw_v nx ny phi j false) (pw_v nx ny phi j true).
Proof.
move=> hj; apply: intended_of_ikind; rewrite !vk_pw //.
by rewrite /ikind /gedge /= !eqxx.
Qed.

Lemma intended_pwt_pwt nx ny phi j :
  j < nx ->
  intended nx ny phi (pwt_v nx ny phi j false) (pwt_v nx ny phi j true).
Proof.
move=> hj; apply: intended_of_ikind; rewrite !vk_pwt //.
by rewrite /ikind /gedge /= !eqxx.
Qed.

Lemma intended_pw_pz nx ny phi j b :
  j < nx -> intended nx ny phi (pw_v nx ny phi j b) (pz_v nx ny phi j b).
Proof.
move=> hj; apply: intended_of_ikind; rewrite vk_pw // vk_pz //.
by rewrite /ikind /gedge /= !eqxx.
Qed.

Lemma intended_pwt_pz nx ny phi j b :
  j < nx -> intended nx ny phi (pwt_v nx ny phi j b) (pz_v nx ny phi j b).
Proof.
move=> hj; apply: intended_of_ikind; rewrite vk_pwt // vk_pz //.
by rewrite /ikind /gedge /= !eqxx.
Qed.

(** *** §2.5 [local_ok] is the counting rule restricted to a gadget *)

Lemma subset_notAnch nx ny phi (G : {set 'I_(NV nx ny phi)}) :
  (forall u, u \in G -> ~~ anch_k (vk nx ny phi u)) ->
  G \subset ~: Anch nx ny phi.
Proof.
by move=> H; apply/subsetP => u uG; rewrite in_setC in_AnchE (negbTE (H u uG)).
Qed.

Lemma local_of_rule nx ny phi (c : 'I_(NV nx ny phi) -> bool)
      (G : {set 'I_(NV nx ny phi)}) :
  rule_ineq (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi) c ->
  G \subset ~: Anch nx ny phi ->
  local_ok (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi) G c.
Proof.
by move=> Hr HG b T TG cT mT; apply: Hr => //; apply: subset_trans TG HG.
Qed.

(** *** §2.6 The two corollaries of the counting rule, at this graph *)

Lemma forced_single nx ny phi (c : 'I_(NV nx ny phi) -> bool)
      (w u : 'I_(NV nx ny phi)) :
  valid (intended nx ny phi) (kk nx ny phi) c ->
  w \notin Anch nx ny phi -> u \in Anch nx ny phi ->
  missv nx ny phi w = [set u] -> c w = c u.
Proof.
move=> Hv wA uA mw.
exact: (@miss1_forces _ (intended nx ny phi) (@intended_sym nx ny phi)
          (Anch nx ny phi) (missv nx ny phi) (kk nx ny phi) (@kk_gt0 nx ny phi)
          (@Anch_clique nx ny phi) (@Anch_card nx ny phi)
          (@intended_anchor nx ny phi) c w u Hv wA uA mw).
Qed.

Lemma forced_empty nx ny phi (c : 'I_(NV nx ny phi) -> bool)
      (w : 'I_(NV nx ny phi)) (b : bool) :
  valid (intended nx ny phi) (kk nx ny phi) c ->
  w \notin Anch nx ny phi ->
  Acol (Anch nx ny phi) c b :&: missv nx ny phi w = set0 -> c w != b.
Proof.
move=> Hv wA e0.
exact: (@missEmpty_excludes _ (intended nx ny phi) (@intended_sym nx ny phi)
          (Anch nx ny phi) (missv nx ny phi) (kk nx ny phi) (@kk_gt0 nx ny phi)
          (@Anch_clique nx ny phi) (@Anch_card nx ny phi)
          (@intended_anchor nx ny phi) c w b Hv wA e0).
Qed.

(** ** §3 The forced structure of a valid colouring *)

Section Forced.

Variables (nx ny : nat) (phi : dnf).
Variable c : 'I_(NV nx ny phi) -> bool.
Hypothesis Hv : valid (intended nx ny phi) (kk nx ny phi) c.

(** *** §3.1 The counting rule at this graph *)

Lemma rule_of_valid :
  rule_ineq (intended nx ny phi) (Anch nx ny phi) (missv nx ny phi) c.
Proof. by have [_ _ H] := proj1 (budget0_intended c) Hv. Qed.

Lemma anchors_card_b (b : bool) :
  #|Acol (Anch nx ny phi) c b| = kk nx ny phi - 1.
Proof. by have [Ht Hf _] := proj1 (budget0_intended c) Hv; case: b. Qed.

(** *** §3.2 Each chain is monochromatic *)

Lemma chain_step (s : bool) (i : nat) :
  i < (xx nx ny phi).-1 ->
  c (anc_v nx ny phi s i) = c (anc_v nx ny phi s i.+1).
Proof.
move=> hi.
have hi0 : i < xx nx ny phi := eqi_lt hi.
have hi1 : i.+1 < xx nx ny phi := eqi_ltS hi.
have ne : (i == i.+1) = false by apply: ltn_eqF.
apply: (@eq_gadget_sound _ (intended nx ny phi) (@intended_sym nx ny phi)
          (Anch nx ny phi) (missv nx ny phi)
          (anc_v nx ny phi s i) (anc_v nx ny phi s i.+1)
          (eqz_v nx ny phi s i false) (eqy_v nx ny phi s i)
          (eqz_v nx ny phi s i true)).
- by apply: vk_neq; rewrite !vk_anc // /anc_k; case: s; vkeq; rewrite ne.
- exact: missv_eqz.
- exact: missv_eqy.
- exact: missv_eqz.
- exact: intended_eqz_eqy.
- exact: intended_eqy_eqz.
- apply: local_of_rule; first exact: rule_of_valid.
  apply: subset_notAnch => u; rewrite /Geq !inE.
  by move=> /orP[/orP[/eqP->|/eqP->]|/eqP->]; rewrite ?vk_eqz ?vk_eqy.
Qed.

Lemma ltS_pred i : i.+1 < xx nx ny phi -> i < (xx nx ny phi).-1.
Proof. by case: (xx nx ny phi). Qed.

Lemma chain_mono (s : bool) (i : nat) :
  i < xx nx ny phi -> c (anc_v nx ny phi s i) = c (anc_v nx ny phi s 0).
Proof.
elim: i => [|i IH] hi //.
by rewrite -(chain_step s (ltS_pred hi)) (IH (ltnW hi)).
Qed.

Lemma pi_mono i :
  i < xx nx ny phi -> c (pi_v nx ny phi i) = c (pi_v nx ny phi 0).
Proof. exact: (chain_mono false). Qed.

Lemma rho_mono i :
  i < xx nx ny phi -> c (rho_v nx ny phi i) = c (rho_v nx ny phi 0).
Proof. exact: (chain_mono true). Qed.

(** *** §3.3 Π and Ρ have different colours

    [|Π| + |Ρ| = 2x > x + p = k-1], and a colour holds only [k-1] anchors. *)

Lemma anc_in_Anch s i :
  i < xx nx ny phi -> anc_v nx ny phi s i \in Anch nx ny phi.
Proof. by move=> h; apply: inAnch; rewrite vk_anc // anch_anc_k. Qed.

Lemma anc_v_inj s (a b : nat) :
  a < xx nx ny phi -> b < xx nx ny phi ->
  anc_v nx ny phi s a = anc_v nx ny phi s b -> a = b.
Proof.
move=> ha hb /(congr1 (vk nx ny phi)).
rewrite (@vk_anc _ _ _ s _ ha) (@vk_anc _ _ _ s _ hb) /anc_k.
by case: s => -[].
Qed.

Definition chainS (s : bool) : {set 'I_(NV nx ny phi)} :=
  [set anc_v nx ny phi s (val i) | i : 'I_(xx nx ny phi)].

Lemma card_chainS s : #|chainS s| = xx nx ny phi.
Proof.
rewrite /chainS card_imset ?card_ord //.
move=> a b e; apply: val_inj.
exact: (@anc_v_inj s _ _ (ltn_ord a) (ltn_ord b) e).
Qed.

Lemma chainS_disjoint : chainS false :&: chainS true = set0.
Proof.
apply/setP => u; rewrite !inE.
apply/negP => /andP[/imsetP[a _ ea] /imsetP[b _ eb]].
have H1 : vk nx ny phi u = KPi (val a).
  by rewrite ea (@vk_anc _ _ _ false _ (ltn_ord a)) /anc_k.
have H2 : vk nx ny phi u = KRho (val b).
  by rewrite eb (@vk_anc _ _ _ true _ (ltn_ord b)) /anc_k.
by move: H1; rewrite H2.
Qed.

Lemma chainS_col (s : bool) (u : 'I_(NV nx ny phi)) :
  u \in chainS s -> c u = c (anc_v nx ny phi s 0).
Proof. by move=> /imsetP[i _ ->]; apply: (chain_mono s (ltn_ord i)). Qed.

Lemma chainS_Anch (s : bool) (u : 'I_(NV nx ny phi)) :
  u \in chainS s -> u \in Anch nx ny phi.
Proof. by move=> /imsetP[i _ ->]; apply: (anc_in_Anch s (ltn_ord i)). Qed.

Lemma anc0_diff :
  c (anc_v nx ny phi false 0) != c (anc_v nx ny phi true 0).
Proof.
apply/negP => /eqP e.
have sub : chainS false :|: chainS true
           \subset Acol (Anch nx ny phi) c (c (anc_v nx ny phi false 0)).
  apply/subsetP => u; rewrite in_setU => /orP[] hu.
  - by apply: Acol_in; [exact: chainS_Anch hu | exact: chainS_col hu].
  - by apply: Acol_in;
      [exact: chainS_Anch hu | rewrite (chainS_col hu) -e].
have := subset_leq_card sub.
rewrite cardsU chainS_disjoint cards0 subn0 !card_chainS anchors_card_b.
by have := Pi_Rho_diff nx ny phi; lia.
Qed.

Lemma PiRho_diff_col :
  c (pi_v nx ny phi 0) != c (rho_v nx ny phi 0).
Proof. by rewrite -anc_v_pi -anc_v_rho; exact: anc0_diff. Qed.

(** *** §3.4 Lemma 20(a): the anchors *)

Theorem anchors_split :
  exists2 s : bool,
    (forall i, i < xx nx ny phi -> c (pi_v nx ny phi i) = s)
  & (forall i, i < xx nx ny phi -> c (rho_v nx ny phi i) = ~~ s).
Proof.
exists (c (pi_v nx ny phi 0)); first by move=> i hi; apply: pi_mono.
move=> i hi; rewrite (rho_mono hi).
by move: PiRho_diff_col;
   case: (c (pi_v nx ny phi 0)); case: (c (rho_v nx ny phi 0)).
Qed.

(** *** §3.5 Lemma 20(b): every variable pair is split

    The reference anchors are [π₀] and [ρ₀], which have different colours. *)

Theorem pairs_split (j : nat) :
  j < nx -> c (gam_v nx ny phi j false) != c (gam_v nx ny phi j true).
Proof.
move=> hj.
have hx : 0 < xx nx ny phi := xx_gt0 nx ny phi.
have Kpi : vk nx ny phi (pi_v nx ny phi 0) = KPi 0 := vk_pi hx.
have Krho : vk nx ny phi (rho_v nx ny phi 0) = KRho 0 := vk_rho hx.
have Kg0 : vk nx ny phi (gam_v nx ny phi j false) = KGam j false
  := @vk_gam _ _ _ j false hj.
have Kg1 : vk nx ny phi (gam_v nx ny phi j true) = KGam j true
  := @vk_gam _ _ _ j true hj.
apply: (@pair_gadget_sound _ (intended nx ny phi) (@intended_sym nx ny phi)
          (Anch nx ny phi) (missv nx ny phi)
          (pi_v nx ny phi 0) (rho_v nx ny phi 0)
          (gam_v nx ny phi j false) (gam_v nx ny phi j true)
          (pz_v nx ny phi j false) (pz_v nx ny phi j true)
          (pw_v nx ny phi j false) (pw_v nx ny phi j true)
          (pwt_v nx ny phi j false) (pwt_v nx ny phi j true)).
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
- exact: intended_pw_pw.
- exact: intended_pwt_pwt.
- exact: intended_pw_pz.
- exact: intended_pwt_pz.
- exact: intended_pw_pz.
- exact: intended_pwt_pz.
- exact: PiRho_diff_col.
- apply: local_of_rule; first exact: rule_of_valid.
  apply: subset_notAnch => u; rewrite /Gpair /Ppair /Qpair !inE.
  move=> /orP[/orP[/orP[/eqP->|/eqP->]|/eqP->]
             |/orP[/orP[/eqP->|/eqP->]|/eqP->]];
    by rewrite ?vk_pz ?vk_pw ?vk_pwt.
Qed.

(** The assignment to the existential variables read off a colouring. *)
Definition read_x : nat -> bool :=
  fun j => c (gam_v nx ny phi j true) == c (pi_v nx ny phi 0).

(** *** §3.6 Lemma 20(c): the helpers *)

Theorem helper_colour (j : nat) (b : bool) :
  j < nx -> c (help_v nx ny phi j b) = c (gam_v nx ny phi j b).
Proof.
move=> hj; apply: (forced_single Hv).
- by apply: notAnch; rewrite (@vk_help _ _ _ j b hj).
- by apply: inAnch; rewrite (@vk_gam _ _ _ j b hj).
- exact: missv_help.
Qed.

(** *** §3.7 Lemma 20(d): every literal vertex has the colour of Π

    A literal vertex misses [Π₀ = {π₀ … π_{M-2}}] and, when its variable is
    existential, the variable anchor [γ_var^{~~pin}]. *)

Lemma MM_pred_le : (MM nx ny phi).-1 <= xx nx ny phi.
Proof. by rewrite -subn1; exact: MM_pred_le_xx. Qed.

Lemma missv_lit_cases (L u : 'I_(NV nx ny phi)) (t sl : nat) :
  vk nx ny phi L = KLit t sl -> u \in missv nx ny phi L ->
  (exists2 n, n < (MM nx ny phi).-1 & u = pi_v nx ny phi n)
  \/ ((litp nx ny phi t sl).1 < nx
      /\ u = gam_v nx ny phi (litp nx ny phi t sl).1
                             (~~ (litp nx ny phi t sl).2)).
Proof.
move=> KL; rewrite missvE KL.
case E : (vk nx ny phi u) => [n|n|jj bb|???|??|??|??|??|??|??] //=.
- move=> hn; left; exists n => //.
  by apply: vk_inj; rewrite E (vk_pi (leq_trans hn MM_pred_le)).
- move=> /and3P[hlt /eqP ejj /eqP ebb]; right; split => //.
  apply: vk_inj; rewrite E (@vk_gam _ _ _ _ (~~ (litp nx ny phi t sl).2) hlt).
  by rewrite ejj ebb.
Qed.

(** If no anchor of the other colour is missed, the literal has the colour of Π. *)
Lemma lit_colour_of_missPi (L : 'I_(NV nx ny phi)) :
  ~~ anch_k (vk nx ny phi L) ->
  (forall u, u \in missv nx ny phi L -> c u = c (pi_v nx ny phi 0)) ->
  c L = c (pi_v nx ny phi 0).
Proof.
move=> LnA Hall.
have e0 : Acol (Anch nx ny phi) c (~~ c (pi_v nx ny phi 0))
          :&: missv nx ny phi L = set0.
  apply/setP => u; rewrite in_setI in_set0 AcolE.
  apply/negbTE/negP => /andP[/andP[_ /eqP cu] hu].
  by move: cu; rewrite (Hall u hu); case: (c (pi_v nx ny phi 0)).
have := forced_empty Hv (notAnch LnA) e0.
by case: (c L); case: (c (pi_v nx ny phi 0)).
Qed.

Theorem literal_colour_v (L : 'I_(NV nx ny phi)) (t sl : nat) :
  vk nx ny phi L = KLit t sl -> c L = c (pi_v nx ny phi 0).
Proof.
move=> KL.
have LnA : ~~ anch_k (vk nx ny phi L) by rewrite KL.
have Hwf := vk_wf L; rewrite KL in Hwf.
have /andP[ht hsl] := Hwf.
set v := (litp nx ny phi t sl).1; set pin := (litp nx ny phi t sl).2.
(* [Π₀] has the colour of Π *)
have Hpi : forall n, n < (MM nx ny phi).-1 ->
             c (pi_v nx ny phi n) = c (pi_v nx ny phi 0).
  by move=> n hn; apply: pi_mono; apply: leq_trans MM_pred_le.
have [hv|hv] := boolP (v < nx); last first.
  (* no variable anchor is missed *)
  apply: (lit_colour_of_missPi LnA) => u hu.
  by case: (missv_lit_cases KL hu) => [[n hn ->]|[hlt _]];
     [apply: Hpi | move: hlt; rewrite (negbTE hv)].
have [hgam|hgam] :=
  boolP (c (gam_v nx ny phi v (~~ pin)) == c (pi_v nx ny phi 0)).
  (* the missed variable anchor has the colour of Π *)
  apply: (lit_colour_of_missPi LnA) => u hu.
  by case: (missv_lit_cases KL hu) => [[n hn ->]|[_ ->]];
     [apply: Hpi | apply/eqP].
(* the missed [γ] has the other colour, and so does its helper [h_γ]; the
   clique {L, h_γ} would violate the rule *)
have hg : c (gam_v nx ny phi v (~~ pin)) = ~~ c (pi_v nx ny phi 0).
  by move: hgam; case: (c (gam_v nx ny phi v (~~ pin)));
     case: (c (pi_v nx ny phi 0)).
have htne : t != t0idx phi.
  apply/negP => /eqP et.
  have hm : litp nx ny phi t sl \in nth [::] (clauses nx ny phi) t.
    by rewrite /litp; apply: mem_nth.
  have hall := allP (t0_no_x nx ny phi) (litp nx ny phi t sl).
  rewrite -et in hall.
  by move: (hall hm); rewrite -/v leqNgt hv.
set h := help_v nx ny phi v (~~ pin).
have Kh : vk nx ny phi h = KHelp v (~~ pin) := @vk_help _ _ _ v (~~ pin) hv.
have hLh : L != h by apply: vk_neq; rewrite KL Kh; vkeq.
have hch : c h = ~~ c (pi_v nx ny phi 0).
  by rewrite /h (helper_colour (~~ pin) hv) hg.
have hedge : intended nx ny phi L h.
  by apply: intended_of_ikind; rewrite KL Kh /ikind /hl_compat /=.
have TA : [set L; h] \subset ~: Anch nx ny phi.
  by apply: subset_notAnch => u; rewrite !inE => /orP[/eqP->|/eqP->];
     rewrite ?KL ?Kh.
have hsub : Acol (Anch nx ny phi) c (~~ c (pi_v nx ny phi 0))
            :&: (missv nx ny phi L :|: missv nx ny phi h)
            \subset [set gam_v nx ny phi v (~~ pin)].
  apply/subsetP => u; rewrite in_setI in_setU AcolE.
  move=> /andP[/andP[_ /eqP cu] /orP[hu|hu]]; last first.
    by move: hu; rewrite /h (@missv_help _ _ _ v (~~ pin) hv).
  case: (missv_lit_cases KL hu) => [[n hn eu]|[_ eu]]; last by rewrite eu inE.
  by move: cu; rewrite eu (Hpi n hn); case: (c (pi_v nx ny phi 0)).
apply/eqP; apply: contraT => cne.
have cLb : c L = ~~ c (pi_v nx ny phi 0).
  by move: cne; case: (c L); case: (c (pi_v nx ny phi 0)).
have mT : mono c (~~ c (pi_v nx ny phi 0)) [set L; h].
  by move=> u; rewrite !inE => /orP[/eqP->|/eqP->].
have Hcard : #|[set L; h]| = 2 by rewrite cards2 hLh.
have Hle := @rule_of_valid (~~ c (pi_v nx ny phi 0)) [set L; h] TA
              (clique2 (@intended_sym nx ny phi) hedge) mT.
rewrite Hcard missU2 in Hle.
have Hle2 := subset_leq_card hsub; rewrite cards1 in Hle2.
exact: (leq_trans Hle Hle2).
Qed.

Lemma literal_colour_k (L : 'I_(NV nx ny phi)) :
  lit_k (vk nx ny phi L) -> c L = c (pi_v nx ny phi 0).
Proof.
by case E : (vk nx ny phi L) => [?|?|??|???|??|??|??|??|??|t sl] // _;
   apply: (literal_colour_v E).
Qed.

Theorem literal_colour (t sl : nat) :
  t < MM nx ny phi -> sl < size (nth [::] (clauses nx ny phi) t) ->
  c (lit_v nx ny phi t sl) = c (pi_v nx ny phi 0).
Proof. by move=> ht hsl; apply: (literal_colour_v (vk_lit ht hsl)). Qed.

(** *** §3.8 The same without range conditions

    (c) and (d) also hold out of range, because [vof] then returns vertex 0 on
    both sides (§1.5). *)

Corollary helper_colour_all (j : nat) (b : bool) :
  c (help_v nx ny phi j b) = c (gam_v nx ny phi j b).
Proof.
have [hj|hj] := boolP (j < nx); first exact: (helper_colour b hj).
congr (c _); apply: vof_out_eq.
- by apply/negP => /mem_vlist_help_lt; rewrite (negbTE hj).
- by apply/negP => /mem_vlist_gam_lt; rewrite (negbTE hj).
Qed.

Corollary literal_colour_all (t sl : nat) :
  c (lit_v nx ny phi t sl) = c (pi_v nx ny phi 0).
Proof.
have Hout : KLit t sl \notin vlist nx ny phi ->
            c (lit_v nx ny phi t sl) = c (pi_v nx ny phi 0).
  by move=> hout; congr (c _); apply: ord_inj; rewrite pi_v0_val vof_outE.
have [ht|ht] := boolP (t < MM nx ny phi); last first.
  by apply: Hout; apply/negP => /mem_vlist_lit_wf/andP[]; rewrite (negbTE ht).
have [hsl|hsl] := boolP (sl < size (nth [::] (clauses nx ny phi) t)).
  exact: (literal_colour ht hsl).
by apply: Hout; apply/negP => /mem_vlist_lit_wf/andP[_]; rewrite (negbTE hsl).
Qed.

End Forced.

(** ** §4 Deciding [valid] by computation

    [valid_seq M col n k] checks, over every subset of [iota 0 n], that a
    monochromatic clique of the adjacency matrix [M] has fewer than [k]
    elements. [valid_seqP] proves that it implies [valid]. *)

Fixpoint subsets (s : seq nat) : seq (seq nat) :=
  if s is x :: r then let t := subsets r in [seq x :: u | u <- t] ++ t
  else [:: [::]].

Lemma subsets_subseq (r s : seq nat) : subseq s r -> s \in subsets r.
Proof.
elim: r s => [|x r IH] s.
  by rewrite subseq0 => /eqP ->; rewrite inE.
case: s => [_|y s]; first by rewrite mem_cat (IH [::]) ?orbT // sub0seq.
rewrite [subseq _ _]/=; case: (eqVneq y x) => [-> hs|ne hs].
  by rewrite mem_cat map_f ?(IH s).
by rewrite mem_cat (IH (y :: s)) ?orbT.
Qed.

Definition clique_seq (M : seq (seq bool)) (s : seq nat) : bool :=
  all (fun i => all (fun j => nth false (nth [::] M i) j) s) s.

Definition mono_seq (col : seq bool) (b : bool) (s : seq nat) : bool :=
  all (fun i => nth false col i == b) s.

Definition valid_seq (M : seq (seq bool)) (col : seq bool) (n k : nat) : bool :=
  all (fun s => (clique_seq M s && (mono_seq col true s || mono_seq col false s))
                ==> (size s < k))
      (subsets (iota 0 n)).

(** The colouring named by a [seq bool], indexed by vertex number. *)
Definition col_fun (n : nat) (col : seq bool) : 'I_n -> bool :=
  fun i => nth false col (val i).
Arguments col_fun : clear implicits.

Theorem valid_seqP (n : nat) (E : rel 'I_n) (M : seq (seq bool))
        (col : seq bool) (k : nat) :
  reflexive E ->
  (forall i j : 'I_n, nth false (nth [::] M (val i)) (val j) = E i j) ->
  valid_seq M col n k -> valid E k (col_fun n col).
Proof.
move=> Erefl HM Hchk S cS eS.
pose s := [seq (val i) | i <- enum S].
have hs : subseq s (iota 0 n).
  rewrite /s -val_enum_ord; apply: map_subseq.
  by rewrite enumT /enum_mem; apply: filter_subseq.
have hcl : clique_seq M s.
  apply/allP => a; rewrite /s => /mapP[i iE ->].
  apply/allP => b => /mapP[j jE ->].
  have iS : i \in S by rewrite -mem_enum.
  have jS : j \in S by rewrite -mem_enum.
  rewrite HM; have [->|ne] := eqVneq i j; first exact: Erefl.
  exact: cS.
have hmono : mono_seq col true s || mono_seq col false s.
  rewrite /s; case ES : (enum S) => [|x r] //.
  have xS : x \in S by rewrite -mem_enum ES mem_head.
  have hb : mono_seq col (col_fun n col x) [seq val i | i <- x :: r].
    apply/allP => a => /mapP[i ir ->]; apply/eqP.
    have iS : i \in S by rewrite -mem_enum ES.
    exact: (eS i x iS xS).
  by move: hb; case: (col_fun n col x) => -> //; rewrite orbT.
have := allP Hchk s (subsets_subseq hs).
rewrite hcl hmono /= => hsz.
by rewrite cardE -(size_map (@nat_of_ord n) (enum S)).
Qed.

(** ** §5 A valid colouring on a true instance

    The instance has no existential variable, one universal variable, and
    [φ = y ∨ ¬y]. It has 14 vertices and [k = 3]. The vertices
    ([vlist_example]) are

      0,1     [KPi 0], [KPi 1]                      (Π)
      2,3     [KRho 0], [KRho 1]                    (Ρ)
      4,5,6   [KEqZ false 0 false], [KEqY false 0], [KEqZ false 0 true]
      7,8,9   [KEqZ true 0 false],  [KEqY true 0],  [KEqZ true 0 true]
      10      [KLit 0 0]   clause 0 = [(0,false)]
      11      [KLit 1 0]   clause 1 = [(0,true)]
      12,13   [KLit 2 0], [KLit 2 1]   clause 2 = t₀ = [(1,false);(1,true)]

    and the colouring gives [true] to Π, its chain and every literal, and [false]
    to Ρ and its chain. *)

Definition phi0 : dnf := [:: [:: (0, true)]; [:: (0, false)]].

Definition col0 : seq bool :=
  [:: true;  true;                  (* π₀ π₁            *)
      false; false;                 (* ρ₀ ρ₁            *)
      true;  true;  true;           (* π-chain z_u y z_v *)
      false; false; false;          (* ρ-chain z_u y z_v *)
      true;  true;  true;  true ].  (* the four literals *)

Definition c0 : 'I_(NV 0 1 phi0) -> bool := col_fun (NV 0 1 phi0) col0.

(** The instance is well formed and the formula is true. *)
Example dnf_wf_example : dnf_wf 0 1 phi0.
Proof. by vm_compute. Qed.

Example sigma2_yes_example : sigma2_yes 0 1 phi0.
Proof.
exists (fun _ => true) => ay.
by rewrite /dnf_eval /sat_term /sat_lit /split_asg /=; case: (ay 0).
Qed.

(** Its parameters and its vertices. *)
Example MM_example : MM 0 1 phi0 = 3. Proof. by vm_compute. Qed.
Example xx_example : xx 0 1 phi0 = 2. Proof. by vm_compute. Qed.
Example kk_example : kk 0 1 phi0 = 3. Proof. by vm_compute. Qed.
Example NV_example : NV 0 1 phi0 = 14. Proof. by vm_compute. Qed.

Example vlist_example :
  vlist 0 1 phi0
  = [:: KPi 0; KPi 1; KRho 0; KRho 1;
        KEqZ false 0 false; KEqY false 0; KEqZ false 0 true;
        KEqZ true 0 false; KEqY true 0; KEqZ true 0 true;
        KLit 0 0; KLit 1 0; KLit 2 0; KLit 2 1].
Proof. by vm_compute. Qed.

(** *** §5.1 The named vertices, checked by computation *)

Example acc_pi0  : vk 0 1 phi0 (pi_v 0 1 phi0 0) = KPi 0.   Proof. by vm_compute. Qed.
Example acc_pi1  : vk 0 1 phi0 (pi_v 0 1 phi0 1) = KPi 1.   Proof. by vm_compute. Qed.
Example acc_rho0 : vk 0 1 phi0 (rho_v 0 1 phi0 0) = KRho 0. Proof. by vm_compute. Qed.
Example acc_eqz  :
  vk 0 1 phi0 (eqz_v 0 1 phi0 false 0 true) = KEqZ false 0 true.
Proof. by vm_compute. Qed.
Example acc_eqy  : vk 0 1 phi0 (eqy_v 0 1 phi0 true 0) = KEqY true 0.
Proof. by vm_compute. Qed.
Example acc_lit  : vk 0 1 phi0 (lit_v 0 1 phi0 2 1) = KLit 2 1.
Proof. by vm_compute. Qed.
(** Out of range: there is no [γ₀], and [vof] returns vertex 0. *)
Example acc_gam_junk : vk 0 1 phi0 (gam_v 0 1 phi0 0 true) = KPi 0.
Proof. by vm_compute. Qed.

(** *** §5.2 The colouring is valid *)

Theorem valid_example : valid (intended 0 1 phi0) (kk 0 1 phi0) c0.
Proof.
apply: (@valid_seqP (NV 0 1 phi0) (intended 0 1 phi0)
          (adj_matrix 0 1 phi0) col0 (kk 0 1 phi0)).
- exact: intended_refl.
- exact: adj_matrixE.
- by vm_compute.
Qed.

(** Two colourings that are not valid: all vertices [true], and the valid colouring
    with the middle vertex [y] of the π-chain flipped. *)

Example valid_seq_neg_alltrue :
  valid_seq (adj_matrix 0 1 phi0) (nseq (NV 0 1 phi0) true)
            (NV 0 1 phi0) (kk 0 1 phi0) = false.
Proof. by vm_compute. Qed.

Example valid_seq_neg_chain :
  valid_seq (adj_matrix 0 1 phi0)
            [:: true; true; false; false; true; false; true;
                false; false; false; true; true; true; true]
            (NV 0 1 phi0) (kk 0 1 phi0) = false.
Proof. by vm_compute. Qed.

(** Lemma 20 at this colouring. *)

Example example_anchors_split :
  exists2 s : bool, (forall i, i < 2 -> c0 (pi_v 0 1 phi0 i) = s)
                  & (forall i, i < 2 -> c0 (rho_v 0 1 phi0 i) = ~~ s).
Proof.
have := anchors_split valid_example; rewrite xx_example.
by move=> [s h1 h2]; exists s.
Qed.

Example example_literal_colour :
  c0 (lit_v 0 1 phi0 2 1) = c0 (pi_v 0 1 phi0 0).
Proof. by apply: (literal_colour valid_example); vm_compute. Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check vk_vof.
Print Assumptions vk_vof.
Check missv_single.
Print Assumptions missv_single.
Check missv_pw.
Print Assumptions missv_pw.
Check anchors_split.
Print Assumptions anchors_split.
Check read_x.
Check pairs_split.
Print Assumptions pairs_split.
Check helper_colour.
Print Assumptions helper_colour.
Check literal_colour.
Print Assumptions literal_colour.
Check helper_colour_all.
Print Assumptions helper_colour_all.
Check literal_colour_all.
Print Assumptions literal_colour_all.
Check literal_colour_v.
Print Assumptions literal_colour_v.
Check literal_colour_k.
Print Assumptions literal_colour_k.
Check rule_of_valid.
Print Assumptions rule_of_valid.
Check anchors_card_b.
Print Assumptions anchors_card_b.
Check chain_mono.
Print Assumptions chain_mono.
Check PiRho_diff_col.
Print Assumptions PiRho_diff_col.
Check missv_lit_cases.
Print Assumptions missv_lit_cases.
Check valid_seqP.
Print Assumptions valid_seqP.
Check sigma2_yes_example.
Print Assumptions sigma2_yes_example.
Check valid_example.
Print Assumptions valid_example.
Check example_literal_colour.
Print Assumptions example_literal_colour.
