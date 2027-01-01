(** * The uniprocessor reduction from SIMULTANEOUS CONGRUENCES

    PAPER: the task model, the demand bound function, and Lemmas 5 and 6.

    This file formalizes the arithmetic of the reduction of P. Ekberg and W. Yi,
    "Uniprocessor feasibility of sporadic tasks with constrained deadlines is
    strongly coNP-complete", ECRTS 2015, from the SIMULTANEOUS CONGRUENCES
    PROBLEM (SCP). Its building block, [block], is the full gadget that the
    partitioned reduction reuses. "Lemma III.n" and "Definition III.1" below
    refer to that paper. The main statement is

        scp_yes A k  <->  exists l, l < dbf (encode A k) l.

    Everything here is stated over the demand bound function [dbf] defined
    below. [prosa_bridge.v] proves that it is Prosa's
    [total_demand_bound_function], and [feasibility.v] and [realization.v]
    connect it to schedules. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set SsrOldRewriteGoalsOrder.

(** ** Tasks and the demand bound function *)

(** A constrained-deadline sporadic task as a triple [(cost, deadline, period)].
    We use a tuple type (already an [eqType], so [\in] works on [seq task]). *)
Definition task := (nat * nat * nat)%type.
Definition Task (cost dl per : nat) : task := (cost, dl, per).
Definition tcost (t : task) : nat := t.1.1.
Definition tdl   (t : task) : nat := t.1.2.
Definition tper  (t : task) : nat := t.2.

(** Per-task demand over a horizon [l]: [(⌊(l - d)/p⌋ + 1)·e] once [l ≥ d], else 0. *)
Definition task_dem (t : task) (l : nat) : nat :=
  if tdl t <= l then ((l - tdl t) %/ tper t + 1) * tcost t else 0.

(** [dbf T l = Σ_{t ∈ T} task_dem t l]. *)
Definition dbf (ts : seq task) (l : nat) : nat := \sum_(t <- ts) task_dem t l.

(** Foundational facts about [dbf]: the empty system demands nothing, and
    demand is additive over concatenation of task multisets. *)

Lemma dbf_nil (l : nat) : dbf [::] l = 0.
Proof. by rewrite /dbf big_nil. Qed.

Lemma dbf_cat (ts1 ts2 : seq task) (l : nat) :
  dbf (ts1 ++ ts2) l = dbf ts1 l + dbf ts2 l.
Proof. by rewrite /dbf big_cat. Qed.

(** ** The Simultaneous Congruences Problem (Definition II.1) *)

(** An SCP instance is a list of pairs [(aᵢ, bᵢ)] (WLOG [aᵢ < bᵢ], [bᵢ > 0]) and a
    threshold [k]. [scp_hits A x] counts how many congruences [x ≡ aᵢ (mod bᵢ)]
    the value [x] satisfies. *)
Definition scp_hits (A : seq (nat * nat)) (x : nat) : nat :=
  count (fun ab => x %% ab.2 == ab.1) A.

(** [A] is a yes-instance for threshold [k] iff some [x] hits at least [k]. *)
Definition scp_yes (A : seq (nat * nat)) (k : nat) : Prop :=
  exists x, k <= scp_hits A x.

(** ** The encoding (Definition III.1) *)

(** The block for a pair [(a, b)] given [n = |A|] and threshold [k]: [b] unit-cost
    tasks of period [b·n], with deadlines [y·n] for [y ∈ {1,…,b}], except the
    "hard-point" task [y = a+1] whose deadline is shortened to [a·n + k − 1]. *)
Definition block (n k a b : nat) : seq task :=
  [seq Task 1 (if y == a.+1 then a * n + k - 1 else y * n) (b * n)
  | y <- index_iota 1 b.+1].

(** The whole constructed system: the union of the blocks over all pairs. *)
Definition encode (A : seq (nat * nat)) (k : nat) : seq task :=
  let n := size A in
  flatten [seq block n k ab.1 ab.2 | ab <- A].

(** A block for [(a,b)] has exactly [b] tasks, all of period [b·n] and unit
    cost. *)
Lemma size_block (n k a b : nat) : size (block n k a b) = b.
Proof. by rewrite /block size_map /index_iota size_iota subn1. Qed.

(** [encode A k] has exactly [Σ b_i] tasks. This is polynomial in the size of
    the instance only when the moduli are polynomially bounded. *)
Lemma size_flatten_blocks (n k : nat) (A : seq (nat * nat)) :
  size (flatten [seq block n k ab.1 ab.2 | ab <- A]) = \sum_(ab <- A) ab.2.
Proof.
elim: A => [|ab A IH]; first by rewrite big_nil.
by rewrite /= big_cons size_cat size_block IH.
Qed.

Lemma size_encode (A : seq (nat * nat)) (k : nat) :
  size (encode A k) = \sum_(ab <- A) ab.2.
Proof. by rewrite /encode size_flatten_blocks. Qed.

(** Every task in a block is unit-cost with period [b·n]. *)
Lemma block_taskP (n k a b : nat) (t : task) :
  t \in block n k a b -> tcost t = 1 /\ tper t = b * n.
Proof.
  rewrite /block => /mapP[y _ ->] /=; by split.
Qed.

(** ** Diagonal evaluation of a single task (for Lemma III.2)

    A period-[b·n] unit-cost task with deadline [y·n], evaluated at the diagonal
    horizon [x·n], demands [⌊(x-y)/b⌋ + 1] once [y ≤ x] (else 0) — the [n] cancels. *)
Lemma task_dem_ordinary_diag (b n x y : nat) :
  0 < n ->
  task_dem (Task 1 (y * n) (b * n)) (x * n)
  = (if y <= x then (x - y) %/ b + 1 else 0).
Proof.
  move=> Hn.
  rewrite /task_dem /tcost /tdl /tper /= muln1.
  rewrite leq_mul2r (negbTE (lt0n_neq0 Hn)) /=.
  case: ifP => _; last by [].
  by rewrite -mulnBl divnMr.
Qed.

(** The hard-point task (deadline [a·n + k − 1]) becomes due at the diagonal
    horizon [x·n] under exactly the same condition as an ordinary [y = a+1] task
    (deadline [(a+1)·n]): namely [a+1 ≤ x]. (Uses [1 < k ≤ n]: the shortened
    deadline still lands strictly inside the [a]-th period window.) *)
Lemma hardpoint_cond (n k a x : nat) :
  0 < n -> 1 < k -> k <= n ->
  (a * n + k - 1 <= x * n) = (a.+1 <= x).
Proof. move=> Hn Hk Hkn; apply/idP/idP => H; nia. Qed.

(** Putting the condition and the floor value together: at the diagonal [x·n] the
    hard-point task demands exactly what an ordinary [y = a+1] task would. *)
Lemma task_dem_hardpoint_diag (b n k a x : nat) :
  0 < n -> 1 < k -> k <= n -> a < b ->
  task_dem (Task 1 (a * n + k - 1) (b * n)) (x * n)
  = (if a.+1 <= x then (x - a.+1) %/ b + 1 else 0).
Proof.
  move=> Hn Hk Hkn Hab.
  rewrite /task_dem /tcost /tdl /tper /= muln1 hardpoint_cond //.
  case: ifP => // LE.
  congr (_ + 1).
  nia.
Qed.

(** ** Evaluation at the offset point [ℓ* = x·n + k − 1] (for Lemma III.3)

    At [ℓ*], an ordinary task [y] demands exactly what it does at the diagonal
    [x·n] (the extra [k−1 < n] never reaches the next multiple of [n]). *)
Lemma task_dem_ordinary_offset (b n k x y : nat) :
  0 < n -> 0 < k -> k <= n ->
  task_dem (Task 1 (y * n) (b * n)) (x * n + k - 1)
  = (if y <= x then (x - y) %/ b + 1 else 0).
Proof.
  move=> Hn Hk Hkn.
  rewrite /task_dem /tcost /tdl /tper /= muln1.
  have COND : (y * n <= x * n + k - 1) = (y <= x) by apply/idP/idP => H; nia.
  rewrite COND; case: ifP => // LE; congr (_ + 1); nia.
Qed.

(** The hard-point task, however, becomes due one [n]-window earlier: at [ℓ*] it
    demands as an ordinary [y = a] task would — [⌊(x-a)/b⌋+1] once [a ≤ x]. *)
Lemma task_dem_hardpoint_offset (b n k a x : nat) :
  0 < n -> 1 < k -> k <= n -> a < b ->
  task_dem (Task 1 (a * n + k - 1) (b * n)) (x * n + k - 1)
  = (if a <= x then (x - a) %/ b + 1 else 0).
Proof.
  move=> Hn Hk Hkn Hab.
  rewrite /task_dem /tcost /tdl /tper /= muln1.
  have COND : (a * n + k - 1 <= x * n + k - 1) = (a <= x) by apply/idP/idP => H; nia.
  rewrite COND; case: ifP => // LE; congr (_ + 1); nia.
Qed.

(** ** The block-sum identity (core of Lemma III.2)

    [Σ_{y=1}^{b} [y≤x]·(⌊(x-y)/b⌋+1) = x]: the demand of one block at the diagonal
    horizon [x·n] equals [x]. The proof is by induction on [x]: exactly one
    summand grows when [x] does, the one with the residue of [x]. *)

(** On [1,b], the value [y] is determined by its residue [y %% b]. *)
Lemma mod_inj_range (b c y : nat) : 0 < b ->
  0 < c -> c <= b -> 0 < y -> y <= b ->
  (c %% b == y %% b) = (c == y).
Proof.
move=> b0 c0 cb y0 yb.
have cm : c %% b = if c == b then 0 else c.
  case: eqP => [->|/eqP H]; first by rewrite modnn.
  by rewrite modn_small // ltn_neqAle H cb.
have ym : y %% b = if y == b then 0 else y.
  case: eqP => [->|/eqP H]; first by rewrite modnn.
  by rewrite modn_small // ltn_neqAle H yb.
rewrite cm ym.
case: (eqP (x:=c)) => [->|/eqP Hc]; case: (eqP (x:=y)) => [->|/eqP Hy] /=.
- by rewrite !eqxx.
- apply/idP/idP => [/eqP|/eqP] H; nia.
- apply/idP/idP => [/eqP|/eqP] H; nia.
- by [].
Qed.

(** Pointwise: the floor-increment indicator equals the residue-representative test. *)
Lemma delta_pt (b x y : nat) : 0 < b -> 1 <= y -> y <= b ->
  (if y <= x.+1 then (b %| (x.+1 - y) : nat) else 0) = (y == (x %% b).+1 : nat).
Proof.
move=> b0 y1 yb.
case: ifP => [yle|ygt].
- rewrite -eqn_mod_dvd //.
  have Hxm := ltn_pmod x b0.
  have HxS : x.+1 %% b = (x %% b).+1 %% b by rewrite -addn1 -modnDml addn1.
  rewrite HxS.
  congr (nat_of_bool _).
  rewrite [in RHS]eq_sym.
  by apply: mod_inj_range.
- have xy : x.+1 < y by rewrite ltnNge ygt.
  have Hxb : x < b by apply: leq_trans yb; apply: ltnW.
  have -> : (x %% b).+1 = x.+1 by rewrite modn_small.
  have -> : (y == x.+1) = false by apply/negbTE; rewrite neq_ltn xy orbT.
  by [].
Qed.

(** The total floor-increment over one period block is exactly 1. *)
Lemma delta_sum (b : nat) : 0 < b -> forall x : nat,
  \sum_(1 <= y < b.+1) (if y <= x.+1 then (b %| (x.+1 - y) : nat) else 0) = 1.
Proof.
move=> b0 x.
rewrite (eq_big_nat _ _ (F2 := fun y => (y == (x %% b).+1 : nat))); last first.
  move=> y /andP[y1 yb]. by apply: delta_pt => //; rewrite -ltnS.
have Hxm := ltn_pmod x b0.
transitivity (\sum_(1 <= y < b.+1 | y == (x %% b).+1) 1).
  rewrite big_mkcond [RHS]big_mkcond /=. apply: eq_big_nat => y _. by case: eqP.
rewrite -/(count_mem (x %% b).+1 _) sum1_count.
rewrite count_uniq_mem; last by rewrite /index_iota iota_uniq.
by rewrite mem_index_iota ltn0Sn /= ltnS Hxm.
Qed.

(** The block-sum identity. *)
Lemma sum_diag (b : nat) : 0 < b -> forall x : nat,
  \sum_(1 <= y < b.+1) (if y <= x then (x - y) %/ b + 1 else 0) = x.
Proof.
move=> b0; elim => [|x IH].
- rewrite big_nat_cond. apply: big1 => y /andP[/andP[y1 _] _].
  by rewrite leqNgt y1.
- rewrite (eq_big_nat _ _ (F2 := fun y =>
     (if y <= x then (x - y) %/ b + 1 else 0)
     + (if y <= x.+1 then (b %| (x.+1 - y) : nat) else 0))); last first.
    move=> y /andP[y1 yb]. rewrite ltnS in yb.
    case: (boolP (y <= x.+1)) => [yle|ygt].
    + case: (boolP (y <= x)) => [ylex|ynx] /=.
      * have Hsub : x.+1 - y = (x - y).+1 by rewrite subSn.
        rewrite Hsub.
        have Hx := divn_eq (x - y) b.
        have Hr := ltn_pmod (x - y) b0.
        apply/eqP. nia.
      * have Hyx : y = x.+1 by nia.
        rewrite Hyx subnn div0n dvdn0 /= add0n.
        by [].
    + have xy : x.+1 < y by rewrite ltnNge ygt.
      have ynx : ~~ (y <= x) by rewrite -ltnNge; apply: ltnW.
      by rewrite ifN // ifN.
  rewrite big_split /=.
  rewrite IH (delta_sum b0 x) addn1.
  by [].
Qed.

(** ** [dbf] decomposes over the blocks of [encode]

    [dbf] is additive over concatenation, hence over [flatten], so the system's
    demand is the sum of its per-block demands. *)
Lemma dbf_flatten (xss : seq (seq task)) (l : nat) :
  dbf (flatten xss) l = \sum_(xs <- xss) dbf xs l.
Proof.
  elim: xss => [|xs xss IH]; first by rewrite /= dbf_nil big_nil.
  by rewrite /= dbf_cat IH big_cons.
Qed.

Lemma dbf_encode (A : seq (nat * nat)) (k l : nat) :
  dbf (encode A k) l = \sum_(ab <- A) dbf (block (size A) k ab.1 ab.2) l.
Proof. by rewrite /encode dbf_flatten big_map. Qed.

(** ** Lemma III.2: the demand at multiples of [n]

    At every multiple of [n], the demand of one block equals [x] (the hard-point
    task contributes exactly as an ordinary [y = a+1] task there), and the whole
    system has demand exactly [dbf (encode A k) (x·n) = x·n]. *)
Lemma block_dbf_diag (n k a b x : nat) :
  0 < n -> 0 < b -> a < b -> 1 < k -> k <= n ->
  dbf (block n k a b) (x * n) = x.
Proof.
  move=> Hn Hb Hab Hk Hkn.
  have Hterm : forall y,
      task_dem (Task 1 (if y == a.+1 then a * n + k - 1 else y * n) (b * n)) (x * n)
      = (if y <= x then (x - y) %/ b + 1 else 0).
  { move=> y; case: (eqVneq y a.+1) => [->|Ny].
    - by rewrite task_dem_hardpoint_diag.
    - by rewrite task_dem_ordinary_diag. }
  rewrite /dbf /block big_map.
  under eq_bigr => y do rewrite Hterm.
  exact: (sum_diag Hb x).
Qed.

Lemma encode_dbf_diag (A : seq (nat * nat)) (k x : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A ->
  dbf (encode A k) (x * size A) = x * size A.
Proof.
  move=> Hpairs Hk Hkn.
  have Hn : 0 < size A by apply: (leq_trans (ltnW Hk) Hkn).
  rewrite dbf_encode.
  transitivity (\sum_(ab <- A) x).
  { apply: eq_big_seq => ab Hab.
    move: (Hpairs ab Hab) => [Hb Hab2].
    by rewrite block_dbf_diag. }
  by rewrite big_const_seq iter_addn_0.
Qed.

(** ** Lemma III.3: the demand at the offset [ℓ* = x·n + k − 1]

    Each block gains exactly one unit of demand at [ℓ*] when [x] satisfies its
    congruence [x ≡ a (mod b)], and none otherwise. Summing over blocks, the
    system's demand at [ℓ*] is [x·|A|] plus the number of congruences [x]
    satisfies. *)
Lemma block_dbf_offset (n k a b x : nat) :
  0 < n -> 0 < b -> a < b -> 1 < k -> k <= n ->
  dbf (block n k a b) (x * n + k - 1) = x + (x %% b == a).
Proof.
  move=> Hn Hb Hab Hk Hkn.
  have Hk0 : 0 < k by apply: ltnW.
  have Hterm : forall y,
      task_dem (Task 1 (if y == a.+1 then a * n + k - 1 else y * n) (b * n)) (x * n + k - 1)
      = (if y <= x then (x - y) %/ b + 1 else 0)
        + (if y == a.+1 then (x %% b == a : nat) else 0).
  { move=> y; case: (eqVneq y a.+1) => [->|Ny].
    - rewrite task_dem_hardpoint_offset //.
      have Hamod : a %% b = a by rewrite modn_small // (leq_ltn_trans Hab).
      have Hmod : forall z, a <= z -> ((z - a) %% b == 0) = (z %% b == a).
      { move=> z Haz.
        by rewrite -[in RHS]Hamod (eqn_mod_dvd b Haz) /dvdn. }
      case: (boolP (a <= x)) => [Hax|Hax].
      + case: (boolP (a.+1 <= x)) => [Hax1|Hax1] /=.
        * have Hsub : x - a = (x - a.+1).+1 by rewrite -subSn // subSS.
          have Hxma : (x %% b == a) = ((x - a) %% b == 0).
          { by rewrite (Hmod x Hax). }
          have Hd := divn_eq (x - a.+1) b.
          have Hr := ltn_pmod (x - a.+1) Hb.
          have Hd2 := divn_eq (x - a) b.
          have Hr2 := ltn_pmod (x - a) Hb.
          rewrite Hxma.
          case: (boolP ((x - a) %% b == 0)) => H0 /=; move: H0; rewrite Hsub; nia.
        * have Hxa : x = a by nia.
          rewrite Hxa subnn div0n add0n.
          have -> : a %% b = a by rewrite modn_small //; apply: leq_ltn_trans Hab.
          by rewrite eqxx /= add0n.
      + have Hxa : x < a by rewrite ltnNge.
        rewrite ifN; last by rewrite -ltnNge; apply: (leq_trans Hxa).
        have -> : (x %% b == a) = false.
        { apply/negbTE; apply/eqP => Heq.
          have : x %% b <= x by rewrite leq_mod.
          nia. }
        by rewrite add0n.
    - rewrite addn0 task_dem_ordinary_offset //. }
  rewrite /dbf /block big_map.
  under eq_bigr => y do rewrite Hterm.
  rewrite big_split /= (sum_diag Hb x).
  congr (_ + _).
  rewrite -big_mkcond /= big_const_seq iter_addn_0.
  rewrite count_uniq_mem; last by rewrite /index_iota iota_uniq.
  rewrite mem_index_iota.
  have -> : (1 <= a.+1) && (a.+1 < b.+1) by rewrite ltn0Sn /= ltnS Hab.
  by rewrite muln1.
Qed.

Lemma encode_dbf_offset (A : seq (nat * nat)) (k x : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A ->
  dbf (encode A k) (x * size A + k - 1) = x * size A + scp_hits A x.
Proof.
  move=> Hpairs Hk Hkn.
  have Hn : 0 < size A by apply: (leq_trans (ltnW Hk) Hkn).
  rewrite dbf_encode.
  transitivity (\sum_(ab <- A) (x + (x %% ab.2 == ab.1))).
  { apply: eq_big_seq => ab Hab.
    move: (Hpairs ab Hab) => [Hb Hab2].
    by rewrite block_dbf_offset. }
  rewrite big_split /=.
  congr (_ + _).
  - by rewrite big_const_seq iter_addn_0.
  - rewrite /scp_hits -sum1_count [RHS]big_mkcond /=.
    by apply: eq_bigr => ab _; case: (x %% ab.2 == ab.1).
Qed.

(** ** Closed form of [dbf] at an arbitrary horizon (for Lemma III.4)

    At [ℓ = q·n + r] with [r < n], the demand depends only on [q] and on whether
    [r] has reached the hard-point offset [k−1]: it is [q·|A|], plus the number
    of congruences [q] satisfies if [k−1 ≤ r]. *)
Lemma task_dem_ordinary_window (b n q r y : nat) :
  0 < n -> r < n ->
  task_dem (Task 1 (y * n) (b * n)) (q * n + r)
  = (if y <= q then (q - y) %/ b + 1 else 0).
Proof.
  move=> Hn Hr.
  rewrite /task_dem /tcost /tdl /tper /= muln1.
  have COND : (y * n <= q * n + r) = (y <= q) by apply/idP/idP => H; nia.
  rewrite COND; case: ifP => // LE; congr (_ + 1); nia.
Qed.

Lemma task_dem_hardpoint_window (b n k a q r : nat) :
  0 < n -> 1 < k -> k <= n -> a < b -> r < n ->
  task_dem (Task 1 (a * n + k - 1) (b * n)) (q * n + r)
  = (if k.-1 <= r then (if a <= q then (q - a) %/ b + 1 else 0)
     else (if a.+1 <= q then (q - a.+1) %/ b + 1 else 0)).
Proof.
  move=> Hn Hk Hkn Hab Hr.
  rewrite /task_dem /tcost /tdl /tper /= muln1.
  case: (boolP (k.-1 <= r)) => Hkr.
  - have COND : (a * n + k - 1 <= q * n + r) = (a <= q).
      apply/idP/idP => H; nia.
    rewrite COND; case: ifP => // LE; congr (_ + 1); nia.
  - have COND : (a * n + k - 1 <= q * n + r) = (a.+1 <= q).
      apply/idP/idP => H; nia.
    rewrite COND; case: ifP => // LE; congr (_ + 1); nia.
Qed.

Lemma block_dbf_closed (n k a b q r : nat) :
  0 < n -> 0 < b -> a < b -> 1 < k -> k <= n -> r < n ->
  dbf (block n k a b) (q * n + r) = q + (k.-1 <= r) * (q %% b == a).
Proof.
  move=> Hn Hb Hab Hk Hkn Hr.
  have Hterm : forall y,
      task_dem (Task 1 (if y == a.+1 then a * n + k - 1 else y * n) (b * n)) (q * n + r)
      = (if y <= q then (q - y) %/ b + 1 else 0)
        + (if y == a.+1 then (k.-1 <= r) * (q %% b == a) else 0).
  { move=> y; case: (eqVneq y a.+1) => [->|Ny].
    - rewrite task_dem_hardpoint_window //.
      have Hamod : a %% b = a by rewrite modn_small // (leq_ltn_trans Hab).
      have Hmod : forall z, a <= z -> ((z - a) %% b == 0) = (z %% b == a).
      { move=> z Haz.
        by rewrite -[in RHS]Hamod (eqn_mod_dvd b Haz) /dvdn. }
      case: (boolP (k.-1 <= r)) => Hkr.
      + rewrite mul1n.
        case: (boolP (a <= q)) => [Haq|Haq].
        * case: (boolP (a.+1 <= q)) => [Haq1|Haq1] /=.
          ** have Hsub : q - a = (q - a.+1).+1 by rewrite -subSn // subSS.
             have Hxma : (q %% b == a) = ((q - a) %% b == 0).
             { by rewrite (Hmod q Haq). }
             have Hd := divn_eq (q - a.+1) b.
             have Hr2 := ltn_pmod (q - a.+1) Hb.
             have Hd2 := divn_eq (q - a) b.
             have Hr3 := ltn_pmod (q - a) Hb.
             rewrite Hxma.
             case: (boolP ((q - a) %% b == 0)) => H0 /=; move: H0; rewrite Hsub; nia.
          ** have Hqa : q = a by nia.
             rewrite Hqa subnn div0n add0n.
             rewrite Hamod eqxx /= add0n.
             by [].
        * have Hqa : q < a by rewrite ltnNge.
          rewrite ifN; last by rewrite -ltnNge; apply: (leq_trans Hqa).
          have -> : (q %% b == a) = false.
          { apply/negbTE; apply/eqP => Heq.
            have : q %% b <= q by rewrite leq_mod.
            nia. }
          by rewrite add0n.
      + rewrite mul0n addn0.
        by [].
    - rewrite addn0 task_dem_ordinary_window //. }
  rewrite /dbf /block big_map.
  under eq_bigr => y do rewrite Hterm.
  rewrite big_split /= (sum_diag Hb q).
  congr (_ + _).
  rewrite -big_mkcond /= big_const_seq iter_addn_0.
  rewrite count_uniq_mem; last by rewrite /index_iota iota_uniq.
  rewrite mem_index_iota.
  have -> : (1 <= a.+1) && (a.+1 < b.+1) by rewrite ltn0Sn /= ltnS Hab.
  by rewrite muln1.
Qed.

Lemma encode_dbf_closed (A : seq (nat * nat)) (k q r : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A -> r < size A ->
  dbf (encode A k) (q * size A + r) = q * size A + (k.-1 <= r) * scp_hits A q.
Proof.
  move=> Hpairs Hk Hkn Hr.
  have Hn : 0 < size A by apply: (leq_trans (ltnW Hk) Hkn).
  rewrite dbf_encode.
  transitivity (\sum_(ab <- A) (q + (k.-1 <= r) * (q %% ab.2 == ab.1))).
  { apply: eq_big_seq => ab Hab.
    move: (Hpairs ab Hab) => [Hb Hab2].
    by rewrite block_dbf_closed. }
  rewrite big_split /=.
  congr (_ + _).
  - by rewrite big_const_seq iter_addn_0.
  - rewrite -big_distrr /=.
    congr (_ * _).
    rewrite /scp_hits -sum1_count [RHS]big_mkcond /=.
    by apply: eq_bigr => ab _; case: (q %% ab.2 == ab.1).
Qed.

(** ** The main theorem of this file *)
Theorem scp_iff_dbf_overload (A : seq (nat * nat)) (k : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A ->
  scp_yes A k <-> exists l, l < dbf (encode A k) l.
Proof.
  move=> Hpairs Hk Hkn.
  have Hn : 0 < size A by lia.
  have Hk1 : k.-1 < size A by lia.
  split.
  - move=> [x Hx]; exists (x * size A + k.-1).
    rewrite encode_dbf_closed // leqnn mul1n ltn_add2l.
    by lia.
  - move=> [l Hl]; exists (l %/ size A).
    have Hr : l %% size A < size A by rewrite ltn_mod.
    have Hdbf : dbf (encode A k) l
              = (l %/ size A) * size A + (k.-1 <= l %% size A) * scp_hits A (l %/ size A)
      by rewrite {1}(divn_eq l (size A)) encode_dbf_closed.
    move: Hl; rewrite Hdbf {1}(divn_eq l (size A)) ltn_add2l.
    case: (boolP (k.-1 <= l %% size A)) => Hkr.
    + by rewrite mul1n => Hrs; lia.
    + by rewrite mul0n ltn0.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions encode_dbf_diag.
Print Assumptions encode_dbf_offset.
Print Assumptions encode_dbf_closed.
Print Assumptions scp_iff_dbf_overload.
