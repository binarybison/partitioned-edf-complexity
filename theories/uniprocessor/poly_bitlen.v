(** * The horizon has polynomial bit length

    PAPER: the bit-length estimate for a single processor in the proof of
    membership (Proposition 2).

    [witness_horizon.v] shows that an overload, if there is one, occurs below
    the horizon [La ts = maxᵢ dᵢ + lcm{pᵢ}]. The value of the horizon can be
    exponential in the size of the task set. This file shows that its bit length
    is linear:

        La_bitlen_le_enc_size : bitlen (La ts) <= enc_size ts + 1,

    for positive periods, where [enc_size ts] is the number of bits needed to
    write all costs, deadlines and periods in binary. [witness_poly_bitlen]
    combines the two: an overload has a witness of polynomial size. *)

From mathcomp Require Import boot order zify.
From mathcomp Require Import prime.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction witness_horizon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** Binary length [bitlen]

    [bitlen n = ⌊log₂ n⌋ + 1], the number of binary digits of [n].  We use
    MathComp's [trunc_log 2] (= [⌊log₂ n⌋] for [n ≥ 1], and [0] for [n = 0]), so
    [bitlen 0 = 1], [bitlen 1 = 1], [bitlen 2 = 2], [bitlen 3 = 2],
    [bitlen 4 = 3], … *)
Definition bitlen (n : nat) : nat := trunc_log 2 n + 1.

(** Sanity checks of the intended values. *)
Lemma bitlen0 : bitlen 0 = 1.  Proof. by []. Qed.
Lemma bitlen1 : bitlen 1 = 1.  Proof. by []. Qed.
Lemma bitlen2 : bitlen 2 = 2.  Proof. by []. Qed.
Lemma bitlen4 : bitlen 4 = 3.  Proof. by []. Qed.

(** ** The binary encoding size of a task set

    [enc_size ts] is the total number of bits needed to write the cost, deadline
    and period of every task in binary. *)
Definition enc_size (ts : seq task) : nat :=
  \sum_(t <- ts) (bitlen (tcost t) + bitlen (tdl t) + bitlen (tper t)).

(** ** Arithmetic of [bitlen] *)

(** [bitlen] is monotone (from [leq_trunc_log]). *)
Lemma bitlen_mono (a b : nat) : a <= b -> bitlen a <= bitlen b.
Proof. by move=> Hab; rewrite /bitlen leq_add2r; apply: leq_trunc_log. Qed.

(** [bitlen] is sub-additive over products: [bitlen (a*b) <= bitlen a + bitlen b].

    For positive [a],[b], [a < 2^(la+1)] and [b < 2^(lb+1)] give
    [a*b < 2^(la+lb+2)], with [la], [lb] the logarithms of [a], [b]. *)
Lemma bitlen_mul (a b : nat) : bitlen (a * b) <= bitlen a + bitlen b.
Proof.
  (* Each [bitlen] is at least 1. *)
  have Hb1 : forall n, 1 <= bitlen n by move=> n; rewrite /bitlen addn1.
  case: (posnP a) => [-> | Ha]; first by rewrite mul0n leq_addr.
  case: (posnP b) => [-> | Hb]; first by rewrite muln0 leq_addl.
  have Hab : 0 < a * b by rewrite muln_gt0 Ha Hb.
  (* Upper-bound [trunc_log 2 (a*b)] by [la + lb + 1] via [trunc_log_max] on its
     strict upper companion: [a*b < 2^(la+lb+2)]. *)
  set la := trunc_log 2 a.
  set lb := trunc_log 2 b.
  have HaU : a < 2 ^ la.+1 by apply: trunc_log_ltn.
  have HbU : b < 2 ^ lb.+1 by apply: trunc_log_ltn.
  have Hprod : a * b < 2 ^ (la + lb).+2.
  { have Hlt : a * b < 2 ^ la.+1 * 2 ^ lb.+1 by apply: ltn_mul.
    by rewrite -expnD addnS addSn in Hlt. }
  (* Hence [trunc_log 2 (a*b) <= la + lb + 1]: otherwise [2^(la+lb+2) <= a*b]. *)
  have Hbound : trunc_log 2 (a * b) <= la + lb + 1.
  { rewrite leqNgt; apply/negP => Hgt.
    have Hge : (la + lb).+2 <= trunc_log 2 (a * b) by move: Hgt; rewrite addn1.
    have : 2 ^ (la + lb).+2 <= a * b.
    { apply: leq_trans (trunc_logP (isT : 1 < 2) Hab).
      by rewrite leq_exp2l. }
    by rewrite leqNgt Hprod. }
  rewrite /bitlen -/la -/lb.
  by lia.
Qed.

(** [bitlen] of a product over a nonempty list is at most the sum of the
    [bitlen]s. (For the empty list this would read [bitlen 1 = 1 ≤ 0].) *)
Lemma bitlen_prod (t0 : task) (ts : seq task) :
  bitlen (\prod_(t <- t0 :: ts) tper t) <= \sum_(t <- t0 :: ts) bitlen (tper t).
Proof.
  elim: ts t0 => [|t1 ts IH] t0.
  - by rewrite !big_cons !big_nil muln1 addn0.
  - rewrite big_cons [\sum_(_ <- _ :: _) _]big_cons.
    apply: leq_trans (bitlen_mul _ _) _.
    by rewrite leq_add2l; apply: IH.
Qed.

(** The lcm of a list of POSITIVE periods is at most their product.  Induction;
    the step is [lcmn p (Π) <= p * Π], which holds because
    [lcmn x y * gcdn x y = x * y] and [gcdn x y >= 1] for positive [x],[y]. *)
Lemma lcm_le_prod (ts : seq task) :
  (forall t, t \in ts -> 0 < tper t) ->
  lcm_per ts <= \prod_(t <- ts) tper t.
Proof.
  rewrite /lcm_per.
  elim: ts => [|t0 ts IH] Hpos.
  - by rewrite !big_nil.
  - rewrite big_cons [\prod_(_ <- _ :: _) _]big_cons.
    have Ht0 : 0 < tper t0 by apply: Hpos; rewrite in_cons eqxx.
    have Hpos' : forall t, t \in ts -> 0 < tper t.
    { by move=> t Hin; apply: Hpos; rewrite in_cons Hin orbT. }
    (* lcmn (tper t0) L <= (tper t0) * L  for L = lcm_per ts, then mono on the
       inductive bound. *)
    set L := \big[lcmn/1]_(t <- ts) tper t.
    set Pr := \prod_(t <- ts) tper t.
    have HLpos : 0 < L.
    { rewrite /L; have := lcm_per_pos Hpos'; by rewrite /lcm_per. }
    have Hstep : lcmn (tper t0) L <= tper t0 * L.
    { have Hgcd : 0 < gcdn (tper t0) L by rewrite gcdn_gt0 Ht0.
      have Heq : lcmn (tper t0) L * gcdn (tper t0) L = tper t0 * L
        by rewrite muln_lcm_gcd.
      have : lcmn (tper t0) L * 1 <= lcmn (tper t0) L * gcdn (tper t0) L
        by rewrite leq_mul2l Hgcd orbT.
      by rewrite muln1 Heq. }
    apply: leq_trans Hstep _.
    by rewrite leq_mul2l (IH Hpos') orbT.
Qed.

(** The bit length of the lcm of a nonempty task set's periods is at most the sum
    of the periods' bit lengths. *)
Lemma bitlen_lcm_le (t0 : task) (ts : seq task) :
  (forall t, t \in t0 :: ts -> 0 < tper t) ->
  bitlen (lcm_per (t0 :: ts)) <= \sum_(t <- t0 :: ts) bitlen (tper t).
Proof.
  move=> Hpos.
  apply: leq_trans (bitlen_prod t0 ts).
  apply: bitlen_mono.
  exact: lcm_le_prod.
Qed.

(** [bitlen (maxn a b) <= maxn (bitlen a) (bitlen b)]. *)
Lemma bitlen_maxn (a b : nat) :
  bitlen (maxn a b) <= maxn (bitlen a) (bitlen b).
Proof.
  case: (leqP a b) => H.
  - apply: leq_trans (leq_maxr _ _).
    by apply: bitlen_mono; lia.
  - apply: leq_trans (leq_maxl _ _).
    by apply: bitlen_mono; lia.
Qed.

(** [max_dl] of a nonempty task set is some [tdl t], so its bit length is at most
    the sum of the deadlines' bit lengths. *)
Lemma bitlen_max_dl_le (t0 : task) (ts : seq task) :
  bitlen (max_dl (t0 :: ts)) <= \sum_(t <- t0 :: ts) bitlen (tdl t).
Proof.
  rewrite /max_dl.
  elim: ts t0 => [|t1 ts IH] t0.
  - by rewrite !big_cons !big_nil maxn0 addn0.
  - rewrite big_cons [\sum_(_ <- _ :: _) _]big_cons.
    apply: leq_trans (bitlen_maxn _ _) _.
    rewrite geq_max; apply/andP; split.
    + exact: leq_addr.
    + apply: leq_trans (IH t1) _; exact: leq_addl.
Qed.

(** [bitlen (a+b) <= maxn (bitlen a) (bitlen b) + 1]; weakened to
    [<= bitlen a + bitlen b + 1] where it is used. *)
Lemma bitlen_add (a b : nat) :
  bitlen (a + b) <= maxn (bitlen a) (bitlen b) + 1.
Proof.
  set L := maxn (trunc_log 2 a) (trunc_log 2 b).
  (* a < 2^(la+1) <= 2^(L+1), similarly b, so a+b < 2^(L+2). *)
  have HaU : a < 2 ^ (trunc_log 2 a).+1 by apply: trunc_log_ltn.
  have HbU : b < 2 ^ (trunc_log 2 b).+1 by apply: trunc_log_ltn.
  have HaL : a < 2 ^ L.+1.
  { apply: leq_trans HaU _; rewrite leq_exp2l // ltnS /L leq_max leqnn //. }
  have HbL : b < 2 ^ L.+1.
  { apply: leq_trans HbU _; rewrite leq_exp2l // ltnS /L leq_max leqnn orbT //. }
  have Hsum : a + b < 2 ^ L.+2.
  { rewrite expnS mul2n -addnn.
    apply: leq_ltn_trans (_ : a + 2 ^ L.+1 < _).
    - by rewrite leq_add2l ltnW.
    - by rewrite ltn_add2r. }
  have Hbound : trunc_log 2 (a + b) <= L + 1.
  { rewrite leqNgt; apply/negP => Hgt.
    (* a+b > 0 since otherwise trunc_log = 0, contradicting Hgt. *)
    have Hab0 : 0 < a + b.
    { case: (posnP (a + b)) => // E; by move: Hgt; rewrite E trunc_log0. }
    have Hge : L.+2 <= trunc_log 2 (a + b) by move: Hgt; rewrite addn1.
    have : 2 ^ L.+2 <= a + b.
    { apply: leq_trans (trunc_logP (isT : 1 < 2) Hab0).
      by rewrite leq_exp2l. }
    by rewrite leqNgt Hsum. }
  (* bitlen (a+b) = trunc_log (a+b) + 1 <= (L+1) + 1 = maxn (bitlen a)(bitlen b) + 1. *)
  rewrite /bitlen /L.
  move: Hbound; rewrite /L; lia.
Qed.

(** ** The bound on the horizon: [bitlen (La ts) <= enc_size ts + 1]

    For the empty task set [La [::] = 1] and [enc_size [::] = 0], so the bound
    holds with equality and the constant [1] cannot be dropped. *)
Theorem La_bitlen_le_enc_size (ts : seq task) :
  (forall t, t \in ts -> 0 < tper t) ->
  bitlen (La ts) <= enc_size ts + 1.
Proof.
  move=> Hpos.
  (* The empty case holds with equality. *)
  case: ts Hpos => [|t0 ts] Hpos.
  - by rewrite /La /max_dl /lcm_per !big_nil /enc_size big_nil.
  - rewrite /La.
    (* bitlen (max_dl + lcm_per) <= maxn(..)+1 <= bitlen max_dl + bitlen lcm_per + 1. *)
    apply: leq_trans (bitlen_add _ _) _.
    have Hmax := bitlen_max_dl_le t0 ts.
    have Hlcm := bitlen_lcm_le Hpos.
    apply: leq_trans (_ : (bitlen (max_dl (t0 :: ts))
                            + bitlen (lcm_per (t0 :: ts))) + 1 <= _).
    { by rewrite leq_add2r geq_max leq_addr leq_addl. }
    (* Substitute the component bounds. *)
    apply: leq_trans (_ : ((\sum_(t <- t0 :: ts) bitlen (tdl t))
                            + \sum_(t <- t0 :: ts) bitlen (tper t)) + 1 <= _).
    { by rewrite leq_add2r leq_add. }
    (* Compare against enc_size + 1 = Σ(cost+dl+per) + 1: the Σcost terms only
       help (each ≥ 0), so Σdl + Σper + 1 <= Σ(cost+dl+per) + 1. *)
    rewrite /enc_size leq_add2r.
    (* Σ bitlen dl + Σ bitlen per = Σ (bitlen dl + bitlen per) <= Σ (cost+dl+per),
       pointwise (the cost term only adds). *)
    rewrite -big_split /=.
    apply: leq_sum => t _; lia.
Qed.

(** ** An overload has a witness of polynomial size

    If [dbf ts] overloads somewhere, then it overloads at some [ℓ < La ts] whose
    bit length is at most [enc_size ts + 1], provided the utilization is at most
    one. *)
Theorem witness_poly_bitlen (ts : seq task) :
  (forall t, t \in ts -> 0 < tper t) ->
  hyp_demand ts (lcm_per ts) <= lcm_per ts ->
  (exists t, t < dbf ts t) ->
  exists t, [/\ t < La ts, t < dbf ts t & bitlen t <= enc_size ts + 1].
Proof.
  move=> Hpos HU Hex.
  have [t [Hlt Hov]] := bounded_witness Hpos HU Hex.
  exists t; split => //.
  (* bitlen t <= bitlen (La ts) <= enc_size ts + 1, since t < La ts. *)
  apply: leq_trans (La_bitlen_le_enc_size Hpos).
  by apply: bitlen_mono; apply: ltnW.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions bitlen_mul.
Print Assumptions bitlen_prod.
Print Assumptions lcm_le_prod.
Print Assumptions bitlen_lcm_le.
Print Assumptions bitlen_max_dl_le.
Print Assumptions bitlen_add.
Print Assumptions La_bitlen_le_enc_size.
Print Assumptions witness_poly_bitlen.
