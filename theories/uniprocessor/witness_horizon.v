(** * A horizon for the demand criterion

    PAPER: the horizon bound for a single processor in the proof of membership
    (Proposition 2).

    Theorem 1 of Baruah, Mok and Rosier (RTSS 1990): if a sporadic task system
    with utilization at most one violates the demand criterion, it does so at
    some

        t < La ts = maxᵢ dᵢ + lcm{p₁,…,pₙ}.

    The proof here is over the [dbf] of [scp_reduction.v].

    1. [task_dem_period], [dbf_period]: past all deadlines, advancing the
       horizon by the hyperperiod [P] adds exactly [hyp_demand ts P], the demand
       [Σ (P / pᵢ) · eᵢ] of one hyperperiod.
    2. [dbf_descent]: if [hyp_demand ts P ≤ P], i.e. the utilization is at most
       one, an overload at [l + P] implies one at [l].
    3. [bounded_witness]: hence some overload lies below [La ts].

    The constructed system [encode A k] has utilization exactly one
    ([encode_hyp_demand_eq]), so the bound applies to it. The criterion is
    therefore decidable ([overloads_below_correct]), and [poly_bitlen.v] shows
    that the horizon has polynomial bit length. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** The hyperperiod and the deadline horizon of a task set *)

(** The hyperperiod [P = lcm{p₁,…,pₙ}] of a task set (lcm of all periods). *)
Definition lcm_per (ts : seq task) : nat := \big[lcmn/1]_(t <- ts) tper t.

(** Every task's period divides the hyperperiod. *)
Lemma tper_dvd_lcm (ts : seq task) (t : task) :
  t \in ts -> tper t %| lcm_per ts.
Proof.
  rewrite /lcm_per => Hin.
  elim: ts Hin => [|t0 ts IH]; first by rewrite in_nil.
  rewrite big_cons in_cons => /orP[/eqP ->|Hin].
  - exact: dvdn_lcml.
  - by apply: dvdn_trans (IH Hin) (dvdn_lcmr _ _).
Qed.

(** The maximum relative deadline of a task set (the [maxᵢ dᵢ] horizon). *)
Definition max_dl (ts : seq task) : nat := \big[maxn/0]_(t <- ts) tdl t.

(** Every task's deadline is at most [max_dl]. *)
Lemma tdl_le_max (ts : seq task) (t : task) :
  t \in ts -> tdl t <= max_dl ts.
Proof.
  rewrite /max_dl => Hin.
  elim: ts Hin => [|t0 ts IH]; first by rewrite in_nil.
  rewrite big_cons in_cons => /orP[/eqP ->|Hin].
  - exact: leq_maxl.
  - by apply: leq_trans (IH Hin) (leq_maxr _ _).
Qed.

(** [max_dl] is the least common upper bound: if every task's deadline is [≤ B],
    then [max_dl ts ≤ B]. *)
Lemma max_dl_le (ts : seq task) (B : nat) :
  (forall t, t \in ts -> tdl t <= B) -> max_dl ts <= B.
Proof.
  rewrite /max_dl => Hbnd.
  elim: ts Hbnd => [|t0 ts IH] Hbnd; first by rewrite big_nil.
  rewrite big_cons geq_max.
  apply/andP; split.
  - by apply: Hbnd; rewrite in_cons eqxx.
  - by apply: IH => t Hin; apply: Hbnd; rewrite in_cons Hin orbT.
Qed.

(** ** Per-task periodicity over the hyperperiod *)

(** The one-hyperperiod demand of a single task: [(P %/ pᵢ) · eᵢ]. *)
Definition task_hyp (t : task) (P : nat) : nat := (P %/ tper t) * tcost t.

(** Per-task periodicity: if [l] is past the task's deadline and the task's
    period [p] divides [P], then advancing the horizon by [P] adds exactly the
    task's demand in one hyperperiod:
    [task_dem τ (l + P) = task_dem τ l + (P %/ p) · e]. *)
Lemma task_dem_period (t : task) (l P : nat) :
  0 < tper t -> tdl t <= l -> tper t %| P ->
  task_dem t (l + P) = task_dem t l + task_hyp t P.
Proof.
  move=> Hp Hdl Hdvd.
  have HdlP : tdl t <= l + P by apply: leq_trans Hdl (leq_addr _ _).
  rewrite /task_dem Hdl HdlP /task_hyp.
  (* [(l + P − d) %/ p = (l − d) %/ p + P %/ p], since [(l+P)−d = (l−d)+P]
     and [p %| P]. *)
  have Hsub : l + P - tdl t = (l - tdl t) + P by lia.
  rewrite Hsub divnDr // -mulnDl.
  by rewrite -[in LHS]addnA [P %/ tper t + 1]addnC addnA mulnDl.
Qed.

(** ** Summed periodicity over the whole task set *)

(** The one-hyperperiod demand of the whole task set: [Σ (P %/ pᵢ) · eᵢ]. *)
Definition hyp_demand (ts : seq task) (P : nat) : nat :=
  \sum_(t <- ts) task_hyp t P.

(** If all periods are positive and divide [P], and [l] is past every task's
    deadline, then [dbf ts (l + P) = dbf ts l + hyp_demand ts P]. *)
Lemma dbf_period (ts : seq task) (l P : nat) :
  (forall t, t \in ts -> 0 < tper t) ->
  (forall t, t \in ts -> tper t %| P) ->
  max_dl ts <= l ->
  dbf ts (l + P) = dbf ts l + hyp_demand ts P.
Proof.
  move=> Hpos Hdvd Hmax.
  rewrite /dbf /hyp_demand -big_split /=.
  apply: eq_big_seq => t Hin.
  apply: task_dem_period.
  - exact: Hpos.
  - exact: leq_trans (tdl_le_max Hin) Hmax.
  - exact: Hdvd.
Qed.

(** The case [P = lcm_per ts], where divisibility is automatic. *)
Lemma dbf_period_lcm (ts : seq task) (l : nat) :
  (forall t, t \in ts -> 0 < tper t) ->
  max_dl ts <= l ->
  dbf ts (l + lcm_per ts) = dbf ts l + hyp_demand ts (lcm_per ts).
Proof.
  move=> Hpos Hmax.
  apply: dbf_period => // t Hin; exact: tper_dvd_lcm.
Qed.

(** ** The descent step *)

(** If the one-hyperperiod demand does not exceed the hyperperiod
    ([hyp_demand ts P ≤ P], i.e. utilization at most one), and [l] is past all
    deadlines, an overload at [l + P] implies an overload at [l]:
    [dbf(l) + P ≥ dbf(l) + hyp_demand = dbf(l+P) > l + P]. *)
Lemma dbf_descent (ts : seq task) (l P : nat) :
  (forall t, t \in ts -> 0 < tper t) ->
  (forall t, t \in ts -> tper t %| P) ->
  hyp_demand ts P <= P ->
  max_dl ts <= l ->
  l + P < dbf ts (l + P) ->
  l < dbf ts l.
Proof.
  move=> Hpos Hdvd HU Hmax.
  rewrite (dbf_period Hpos Hdvd Hmax) => Hov.
  (* [l + P < dbf l + hyp_demand ≤ dbf l + P], hence [l < dbf l]. *)
  by lia.
Qed.

(** ** The witness horizon and the bounded-witness lemma *)

(** The horizon [La = maxᵢ dᵢ + lcm{pᵢ}]. *)
Definition La (ts : seq task) : nat := max_dl ts + lcm_per ts.

(** The hyperperiod is positive when all periods are positive (lcm of positive
    naturals is positive). *)
Lemma lcm_per_pos (ts : seq task) :
  (forall t, t \in ts -> 0 < tper t) -> 0 < lcm_per ts.
Proof.
  rewrite /lcm_per => Hpos.
  elim: ts Hpos => [|t0 ts IH] Hpos; first by rewrite big_nil.
  rewrite big_cons lcmn_gt0.
  apply/andP; split.
  - by apply: Hpos; rewrite in_cons eqxx.
  - by apply: IH => t Hin; apply: Hpos; rewrite in_cons Hin orbT.
Qed.

(** *** The bounded witness

    If [dbf ts] overloads at some horizon and the utilization is at most one,
    then it overloads at a horizon below [La ts]. The proof iterates
    [dbf_descent]: each step shrinks the witness by the (positive) hyperperiod
    while it stays past all deadlines. *)
Lemma bounded_witness (ts : seq task) :
  (forall t, t \in ts -> 0 < tper t) ->
  hyp_demand ts (lcm_per ts) <= lcm_per ts ->
  (exists t, t < dbf ts t) ->
  exists t, t < La ts /\ t < dbf ts t.
Proof.
  move=> Hpos HU [t0 Ht0].
  set P := lcm_per ts.
  have HP : 0 < P := lcm_per_pos Hpos.
  have Hdvd : forall t, t \in ts -> tper t %| P by move=> t Hin; exact: tper_dvd_lcm.
  (* Strong induction on the witness [t]. *)
  elim/ltn_ind: t0 Ht0 => t IH Ht.
  case: (ltnP t (La ts)) => [Hlt|Hge].
  - by exists t.
  - (* [t ≥ La = max_dl + P]: descend by one hyperperiod. *)
    have Hmax : max_dl ts <= t - P by rewrite /La in Hge; lia.
    have Hsum : (t - P) + P = t by rewrite /La in Hge; lia.
    apply: (IH (t - P)).
    + rewrite /La in Hge; lia.
    + apply: (dbf_descent Hpos Hdvd HU Hmax).
      by rewrite Hsum.
Qed.

(** ** The constructed system has utilization one

    [bounded_witness] needs [hyp_demand ts (lcm_per ts) ≤ lcm_per ts]. For
    [encode A k] this holds with equality. It follows from [encode_dbf_diag]
    (the demand equals the horizon at multiples of [n]) and the periodicity
    above. *)

Section EncodeUtilizationOne.

  Variable A : seq (nat * nat).
  Variable k : nat.
  Hypothesis Hpairs : forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2.
  Hypothesis Hk : 1 < k.
  Hypothesis Hkn : k <= size A.

  Let n := size A.

  Lemma encode_n_pos : 0 < n.
  Proof. by rewrite /n; apply: (leq_trans (ltnW Hk) Hkn). Qed.

  (** Every task in [encode A k] is unit-cost with a positive period [b·n]. *)
  Lemma encode_task_period (t : task) :
    t \in encode A k -> 0 < tper t.
  Proof.
    rewrite /encode => /flatten_mapP[ab Hab Hin].
    move: (block_taskP Hin) => [_ ->].
    move: (Hpairs Hab) => [Hb _].
    by rewrite muln_gt0 Hb /n encode_n_pos.
  Qed.

  (** All [encode A k] periods are positive — the period hypothesis of
      [bounded_witness], specialised. *)
  Lemma encode_periods_pos : forall t, t \in encode A k -> 0 < tper t.
  Proof. exact: encode_task_period. Qed.

  (** [n = |A|] divides the hyperperiod of [encode A k]: every task has period
      [b·n], a multiple of [n], and each such period divides the lcm. *)
  Lemma n_dvd_lcm_encode : n %| lcm_per (encode A k).
  Proof.
    have Hn := encode_n_pos.
    (* [encode] is nonempty (it contains at least the first block's tasks). *)
    have [t Hin] : exists t, t \in encode A k.
    { have [ab Hab] : exists ab, ab \in A.
      { have : 0 < size A by rewrite -/n.
        case: A => [|a0 l] //= _; by exists a0; rewrite in_cons eqxx. }
      move: (Hpairs Hab) => [Hb _].
      exists (nth (Task 0 0 0) (block n k ab.1 ab.2) 0).
      rewrite /encode; apply/flatten_mapP; exists ab => //.
      by rewrite mem_nth // size_block. }
    (* every period [b·n] is divisible by [n]; pick any task's period dividing lcm. *)
    apply: (dvdn_trans (n := tper t)).
    - move: Hin; rewrite /encode => /flatten_mapP[ab Hab Hbin].
      move: (block_taskP Hbin) => [_ ->]; exact: dvdn_mull.
    - exact: tper_dvd_lcm.
  Qed.

  (** The hyperperiod of [encode A k] equals [(P %/ n)·n] (it is a multiple of
      [n]).  We name [P] and the quotient [m := P %/ n], so [P = m·n]. *)
  Let P := lcm_per (encode A k).
  Let m := P %/ n.

  Lemma P_eq_mn : P = m * n.
  Proof.
    rewrite /m /P -/n.
    by rewrite divnK //; apply: n_dvd_lcm_encode.
  Qed.

  Lemma P_pos : 0 < P.
  Proof. by rewrite /P; apply: lcm_per_pos; exact: encode_periods_pos. Qed.

  (** [dbf (encode A k)] equals the horizon at the hyperperiod and at twice the
      hyperperiod, because both are multiples of [n]. *)
  Lemma dbf_encode_at_P : dbf (encode A k) P = P.
  Proof.
    rewrite {1}P_eq_mn -/n (encode_dbf_diag m Hpairs Hk Hkn) -/n -P_eq_mn.
    by [].
  Qed.

  Lemma dbf_encode_at_2P : dbf (encode A k) (P + P) = P + P.
  Proof.
    have HPP : P + P = (m + m) * n by rewrite mulnDl -!P_eq_mn.
    rewrite HPP -/n (encode_dbf_diag (m + m) Hpairs Hk Hkn) -/n.
    by rewrite -HPP.
  Qed.

  (** [max_dl (encode A k) ≤ P]: the hyperperiod is past every deadline, so the
      periodicity lemma applies at [l = P].  (Every deadline in a block is at
      most [b·n ≤ P].) *)
  Lemma max_dl_le_P : max_dl (encode A k) <= P.
  Proof.
    apply: max_dl_le => t Hin.
    (* deadline of a block task is [y·n] or [a·n + k − 1], both [≤ b·n ≤ P]. *)
    move: (Hin); rewrite /encode => /flatten_mapP[ab Hab Hbin].
    move: (Hpairs Hab) => [Hb Hab2].
    have Hn := encode_n_pos.
    (* the task's own period [b·n] divides [P], hence [b·n ≤ P]. *)
    have HbnP : ab.2 * n <= P.
    { have Hper : (ab.2 * n) %| P.
      { move: (block_taskP Hbin) => [_ Htp].
        rewrite -Htp; exact: (tper_dvd_lcm Hin). }
      apply: dvdn_leq => //; exact: P_pos. }
    move: Hbin; rewrite /block => /mapP[y]; rewrite mem_index_iota => /andP[Hy1 Hyb] ->.
    rewrite ltnS in Hyb.  (* y ≤ b *)
    have Hkn' : k <= n by [].
    have Hk1 : 1 <= k by apply: ltnW.
    rewrite /tdl /=.
    case: (y == ab.1.+1).
    + (* hard point: [a·n + k − 1 ≤ (a+1)·n ≤ b·n ≤ P], using [k ≤ n], [a < b]. *)
      have Hstep : ab.1 * n + k - 1 <= ab.2 * n.
      { have H1 : ab.1 * n + k - 1 <= ab.1.+1 * n.
        { rewrite mulSn. lia. }
        have H2 : ab.1.+1 * n <= ab.2 * n by rewrite leq_mul2r Hab2 orbT.
        exact: leq_trans H1 H2. }
      exact: leq_trans Hstep HbnP.
    + (* ordinary: [y·n ≤ b·n ≤ P], using [y ≤ b]. *)
      have Hstep : y * n <= ab.2 * n by rewrite leq_mul2r Hyb orbT.
      exact: leq_trans Hstep HbnP.
  Qed.

  (** The one-hyperperiod demand of [encode A k] equals its hyperperiod, from
      [dbf (P+P) = dbf P + hyp_demand] and the two values [dbf P = P],
      [dbf (P+P) = 2P]. *)
  Theorem encode_hyp_demand_eq : hyp_demand (encode A k) P = P.
  Proof.
    have Hper := dbf_period_lcm (ts := encode A k) (l := P)
                   encode_periods_pos max_dl_le_P.
    rewrite -/P in Hper.
    move: Hper; rewrite dbf_encode_at_2P dbf_encode_at_P => Heq.
    by lia.
  Qed.

  Theorem encode_U_le_one : hyp_demand (encode A k) (lcm_per (encode A k)) <= lcm_per (encode A k).
  Proof. by rewrite -/P encode_hyp_demand_eq. Qed.

  (** *** A bounded witness for [encode A k]: if it has an overload, it has one
      below [La (encode A k)]. *)
  Theorem encode_bounded_witness :
    (exists t, t < dbf (encode A k) t) ->
    exists t, t < La (encode A k) /\ t < dbf (encode A k) t.
  Proof.
    apply: bounded_witness.
    - exact: encode_periods_pos.
    - exact: encode_U_le_one.
  Qed.

End EncodeUtilizationOne.

(** ** The demand criterion is decidable

    For utilization at most one, the search for an overload is finite. *)

(** Whether there is an overload below the horizon. *)
Definition overloads_below (ts : seq task) : bool :=
  has (fun t => t < dbf ts t) (iota 0 (La ts)).

(** For utilization at most one, [overloads_below ts] holds iff [dbf] overloads
    at some horizon. *)
Lemma overloads_below_correct (ts : seq task) :
  (forall t, t \in ts -> 0 < tper t) ->
  hyp_demand ts (lcm_per ts) <= lcm_per ts ->
  reflect (exists t, t < dbf ts t) (overloads_below ts).
Proof.
  move=> Hpos HU.
  apply: (iffP idP).
  - rewrite /overloads_below => /hasP[t _ Ht]; by exists t.
  - move=> Hex.
    have [t [Hlt Hov]] := bounded_witness Hpos HU Hex.
    apply/hasP; exists t => //.
    by rewrite mem_iota /= add0n.
Qed.

(** Hence the demand criterion is equivalent to a Boolean. *)
Corollary dbf_criterion_decidable (ts : seq task) :
  (forall t, t \in ts -> 0 < tper t) ->
  hyp_demand ts (lcm_per ts) <= lcm_per ts ->
  (forall t, dbf ts t <= t) <-> ~~ overloads_below ts.
Proof.
  move=> Hpos HU.
  split.
  - move=> Hall; apply/negP => /(overloads_below_correct Hpos HU)[t Ht].
    by move: (Hall t); rewrite leqNgt Ht.
  - move=> Hno t; rewrite leqNgt; apply/negP => Ht.
    move/negP: Hno; apply; apply/(overloads_below_correct Hpos HU); by exists t.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions task_dem_period.
Print Assumptions dbf_period.
Print Assumptions dbf_descent.
Print Assumptions bounded_witness.
Print Assumptions encode_hyp_demand_eq.
Print Assumptions encode_bounded_witness.
Print Assumptions overloads_below_correct.
Print Assumptions dbf_criterion_decidable.
