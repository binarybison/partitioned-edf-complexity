(** * From PARTITIONED-SCP to partitioned EDF

    PAPER: Section B.4.  Definition 18 ([rider_encode]), Lemmas 7 and 8
    ([task_dem_rider_window], [rider_encode_dbf_diag]), Lemma 10
    ([bin_dbf_offset_eq]), Lemmas 11 and 12 ([good_bin_dbf_closed],
    [good_bin_feasible]), Theorems 8 and 9 ([rider_sound], [rider_complete])
    and Theorem 10 ([pedf_rider_correct], Lemma 1 in the main text).

    Let [s := size A]. The encoding takes the Ekberg–Yi blocks [encode A k]
    and adds [(m−1)·s] "rider" tasks [(C=1, D=s, T=s)]. A rider has no hard
    point (its deadline is ≡ 0, not ≡ k−1, mod [s]) and demands exactly [q] at
    every horizon [q·s + r] with [r < s]. So the padded system demands [m·q·s]
    at [q·s]:

    - Soundness: feasibility forces every bin of an m-partition to demand
      exactly [q·s] at [q·s], and then the hard points in one bin cannot form a
      yes-instance of SCP.
    - Completeness: given a good partition of [A], put the whole blocks of each
      part in one bin and fill up with riders.

    §1 defines the partitioned predicates; §2 the encoding; §3 reads the
    congruences back off a set of tasks; §4 and §5 compute the demand at [q·s]
    and at [q·s + (k−1)]; §6 proves soundness; §7 to §9 prove completeness; §10
    combines them. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
(* Rocq >= 9.2 lists the side conditions of [rewrite] first; keep the old order. *)
Set SsrOldRewriteGoalsOrder.

(** ** §1 Partitioned predicates and sum-forcing *)

(** Per-processor feasibility: the processor-demand criterion of Baruah, Mok
    and Rosier, at the level of [dbf]. [strong_pscp/schedulability.v] and
    [strong_pscp/edf_strict.v] relate it to schedules. *)
Definition feasible (ts : seq task) : Prop := forall l, dbf ts l <= l.

(** Partitioned feasibility on m processors: m bins whose concatenation is the
    task set up to permutation, each bin feasible. *)
Definition pedf_feasible (ts : seq task) (m : nat) : Prop :=
  exists bins : seq (seq task),
    [/\ perm_eq (flatten bins) ts, size bins = m & forall b, b \in bins -> feasible b].

(** PARTITIONED-SCP: m parts whose concatenation is A up to permutation, none of
    them in SCP. Parts may be empty and of any size. *)
Definition partitioned_scp_yes (A : seq (nat * nat)) (k m : nat) : Prop :=
  exists parts : seq (seq (nat * nat)),
    [/\ perm_eq (flatten parts) A, size parts = m
      & forall p, p \in parts -> ~ scp_yes p k].

(** [dbf] is invariant under permutation of the task multiset. *)
Lemma dbf_perm (s1 s2 : seq task) (l : nat) : perm_eq s1 s2 -> dbf s1 l = dbf s2 l.
Proof. by move=> P; rewrite /dbf; apply: perm_big. Qed.

(** Terms each ≤ B whose sum is (number of terms)·B are all exactly B. Applied to
    the per-bin demands at [q·s]: the total is [m·q·s] and feasibility bounds
    each by [q·s], so each equals [q·s]. *)
Lemma all_eq_of_sum (T : eqType) (s : seq T) (f : T -> nat) (B : nat) :
  (forall x, x \in s -> f x <= B) ->
  \sum_(x <- s) f x = size s * B ->
  forall x, x \in s -> f x = B.
Proof.
move=> Hle Hsum x xs.
have key : \sum_(y <- s) (B - f y) == 0.
  rewrite -(eqn_add2r (\sum_(y <- s) f y)) add0n -big_split /= Hsum.
  apply/eqP; transitivity (\sum_(y <- s) B).
    by apply: eq_big_seq => y yS; rewrite subnK //; apply: Hle.
  by rewrite big_const_seq iter_addn_0 mulnC.
move: key; rewrite (big_rem x xs) /= addn_eq0 => /andP[Hbx _].
move: Hbx; rewrite subn_eq0 => Hbx.
by apply/eqP; rewrite eqn_leq Hbx andbT; exact: (Hle x xs).
Qed.

(** The sum of per-bin demands equals the whole-system demand. *)
Lemma dbf_bins_sum (bins : seq (seq task)) (ts : seq task) (l : nat) :
  perm_eq (flatten bins) ts ->
  \sum_(b <- bins) dbf b l = dbf ts l.
Proof.
move=> P; rewrite -(dbf_perm l P) {2}/dbf big_flatten /=.
by apply: eq_bigr => b _; rewrite /dbf.
Qed.

(** ** §2 The rider encode and rider arithmetic *)

(** The encoding. The calibration [s := size A] is fixed inside the definition.
    The block part is [encode A k]; the pad is [(m−1)·s] copies of the rider
    [(C=1, D=s, T=s)]. *)
Definition rider_encode (A : seq (nat * nat)) (k m : nat) : seq task :=
  encode A k ++ nseq ((m - 1) * size A) (Task 1 (size A) (size A)).

(** At any horizon [q·s + r] with [r < s], a rider demands exactly [q]. In
    particular it demands the same at [q·s] and at [q·s + (k−1)], for [k ≤ s]. *)
Lemma task_dem_rider_window (s q r : nat) :
  0 < s -> r < s ->
  task_dem (Task 1 s s) (q * s + r) = q.
Proof.
move=> Hs Hr.
rewrite /task_dem /tcost /tdl /tper /= muln1.
have COND : (s <= q * s + r) = (0 < q) by apply/idP/idP => H; nia.
rewrite COND; case: (boolP (0 < q)) => [Hq|Hq] /=; last by lia.
have -> : q * s + r - s = (q - 1) * s + r by nia.
rewrite divnMDl // (divn_small Hr) addn0; lia.
Qed.

(** [dbf] of a constant multiset is the multiplicity times the demand of one
    task. *)
Lemma dbf_nseq (c : nat) (t : task) (l : nat) :
  dbf (nseq c t) l = c * task_dem t l.
Proof. by rewrite /dbf big_nseq iter_addn_0 mulnC. Qed.

(** The size of the output: [Σ bᵢ] block tasks plus [(m−1)·|A|] riders. This is
    polynomial when the moduli are polynomially bounded. *)
Lemma rider_encode_size (A : seq (nat * nat)) (k m : nat) :
  size (rider_encode A k m) = \sum_(ab <- A) ab.2 + (m - 1) * size A.
Proof. by rewrite /rider_encode size_cat size_encode size_nseq. Qed.

(** ** §3 Reading the congruences back

    A hard-point task is identified by its deadline, which is ≡ k−1 (mod s). The
    deadline of every ordinary block task and of every rider is a multiple of
    [s]. So [cong_of] filters the hard points out of any task multiset and
    [recover] reads each congruence [(a, b)] off the deadline and period. A
    block reads back to its one congruence, riders to nothing, and the whole
    encoding to [A]. *)

(** The test for hard points, the congruence of one task, and the congruences of a
    task multiset. *)
Definition is_hp (s k : nat) (t : task) : bool := tdl t %% s == k - 1.
Definition recover (s k : nat) (t : task) : nat * nat :=
  ((tdl t - (k - 1)) %/ s, tper t %/ s).
Definition cong_of (s k : nat) (ts : seq task) : seq (nat * nat) :=
  [seq recover s k t | t <- ts & is_hp s k t].

(** [cong_of] commutes with concatenation, flatten, and permutation. *)
Lemma cong_of_cat (s k : nat) (s1 s2 : seq task) :
  cong_of s k (s1 ++ s2) = cong_of s k s1 ++ cong_of s k s2.
Proof. by rewrite /cong_of filter_cat map_cat. Qed.

Lemma cong_of_flatten (s k : nat) (ls : seq (seq task)) :
  cong_of s k (flatten ls) = flatten [seq cong_of s k l | l <- ls].
Proof. by elim: ls => [//|l ls IH] /=; rewrite cong_of_cat IH. Qed.

Lemma cong_of_perm (s k : nat) (s1 s2 : seq task) :
  perm_eq s1 s2 -> perm_eq (cong_of s k s1) (cong_of s k s2).
Proof. by move=> P; rewrite /cong_of; apply: perm_map; apply: perm_filter. Qed.

(** [cong_of] of one block is the single congruence [(a,b)]. *)
Lemma cong_of_block (s k a b : nat) :
  0 < s -> 1 < k -> k <= s -> a < b ->
  cong_of s k (block s k a b) = [:: (a, b)].
Proof.
move=> Hs Hk Hks Hab.
rewrite /cong_of /block filter_map -map_comp.
rewrite (eq_filter (a2 := pred1 a.+1)); last first.
  move=> y; rewrite /preim /is_hp /tdl /=.
  case: ifP => _.
  - have -> : (a * s + k - 1) %% s = k - 1.
      rewrite -addnBA; last by lia.
      by rewrite modnMDl modn_small //; lia.
    by rewrite eqxx.
  - rewrite modnMl.
    apply/negbTE; apply/negP => /eqP E; lia.
have Huniq : uniq (index_iota 1 b.+1) by rewrite /index_iota iota_uniq.
have Hmem : a.+1 \in index_iota 1 b.+1 by rewrite mem_index_iota; lia.
rewrite (filter_pred1_uniq Huniq Hmem) /= /comp eqxx /recover /tdl /tper /=.
congr (_ :: _); congr (_, _).
- have -> : a * s + k - 1 - (k - 1) = a * s by lia.
  by rewrite mulnK.
- by rewrite mulnK.
Qed.

(** [cong_of] of a flatten of blocks is the congruence list [A]. At [s := size A]
    this is the block part [encode A k] of the encoding. *)
Lemma cong_of_encode (A : seq (nat * nat)) (k s : nat) :
  0 < s -> 1 < k -> k <= s -> (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  cong_of s k (flatten [seq block s k ab.1 ab.2 | ab <- A]) = A.
Proof.
move=> Hs Hk Hks.
elim: A => [_|ab A' IH Hpairs] /=; first by rewrite /cong_of.
rewrite cong_of_cat.
have [_ Hab2] := Hpairs ab (mem_head ab A').
rewrite (cong_of_block Hs Hk Hks Hab2) -surjective_pairing /=.
congr (_ :: _).
by apply: IH => c Hc; apply: Hpairs; rewrite inE Hc orbT.
Qed.

(** A rider is not a hard point: its deadline [s] is ≡ 0 (mod s), and [k − 1] is
    positive since [1 < k]. *)
Lemma is_hp_rider (s k : nat) :
  0 < s -> 1 < k -> k <= s -> is_hp s k (Task 1 s s) = false.
Proof.
move=> _ Hk _; rewrite /is_hp /tdl /= modnn.
by apply/negbTE/negP => /eqP; lia.
Qed.

(** [cong_of] ignores a constant pad of tasks that are not hard points. *)
Lemma cong_of_nseq (s k c : nat) (t : task) :
  is_hp s k t = false -> cong_of s k (nseq c t) = [::].
Proof.
by move=> H; rewrite /cong_of; elim: c => [//|c IH] /=; rewrite H IH.
Qed.

(** [cong_of] of the whole encoding is [A]. Hence any partition of the encoding
    into bins gives a candidate partition [map (cong_of s k) bins] of [A]. *)
Lemma cong_of_rider_encode (A : seq (nat * nat)) (k m : nat) :
  1 < k -> k <= size A ->
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  cong_of (size A) k (rider_encode A k m) = A.
Proof.
move=> Hk Hks Hpairs.
have Hs : 0 < size A by lia.
rewrite /rider_encode cong_of_cat (cong_of_nseq _ (is_hp_rider Hs Hk Hks)) cats0.
exact: cong_of_encode Hs Hk Hks Hpairs.
Qed.

(** ** §4 The total demand at multiples of [s]

    At [q·s] the blocks demand [q·s] ([encode_dbf_diag]) and each of the
    [(m−1)·s] riders demands [q], for a total of [m·(q·s)]. *)
Lemma rider_encode_dbf_diag (A : seq (nat * nat)) (k m q : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A -> 0 < m ->
  dbf (rider_encode A k m) (q * size A) = m * (q * size A).
Proof.
move=> Hpairs Hk Hkn Hm.
have Hs : 0 < size A by lia.
rewrite /rider_encode dbf_cat encode_dbf_diag // dbf_nseq.
have -> : task_dem (Task 1 (size A) (size A)) (q * size A) = q.
  by rewrite -[q * size A]addn0 task_dem_rider_window.
nia.
Qed.

(** ** §5 The demand of a bin at the offset [k−1]

    Every task of the encoding is an ordinary block task, a hard-point task, or a
    rider. Going from [x·s] to [x·s + (k−1)], an ordinary task and a rider gain
    no demand, and the hard-point task of [(a,b)] gains one unit if
    [x ≡ a (mod b)] and none otherwise. So the demand of any sub-multiset of the
    encoding grows by the number of its hard points whose congruence [x]
    satisfies, which is [scp_hits (cong_of s k bin) x]. *)

(** Every task of the encoding is (i) an ordinary block task
    [Task 1 (y·s) (b·s)] of some congruence [(a,b) ∈ A], [0 < y ≤ b],
    [y ≠ a+1]; (ii) the hard-point task [Task 1 (a·s + k − 1) (b·s)] of some
    [(a,b) ∈ A], with [a < b] because [y = a+1 ≤ b]; or (iii) a rider
    [Task 1 s s]. *)
Lemma rider_encode_shapeP (A : seq (nat * nat)) (k m : nat) (t : task) :
  t \in rider_encode A k m ->
  [\/ exists a b y, [/\ (a, b) \in A, 0 < y <= b, y != a.+1
                      & t = Task 1 (y * size A) (b * size A)],
      exists a b, [/\ (a, b) \in A, a < b
                    & t = Task 1 (a * size A + k - 1) (b * size A)]
    | t = Task 1 (size A) (size A)].
Proof.
rewrite /rider_encode mem_cat => /orP[|/nseqP[-> _]]; last by apply: Or33.
rewrite /encode /= => /flattenP[bl /mapP[[a b] HabA ->] Hbl].
move: Hbl; rewrite /block /= => /mapP[y Hy ->].
move: Hy; rewrite mem_index_iota ltnS => /andP[Hy1 Hyb].
case: (eqVneq y a.+1) => [Ey|Ny].
- by apply: Or32; exists a, b; split=> //; lia.
- by apply: Or31; exists a, b, y; split=> //; rewrite Hy1 Hyb.
Qed.

(** An ordinary block task demands the same at [x·s + (k−1)] as at [x·s]. *)
Lemma task_dem_ordinary_delta (s k b x y : nat) :
  0 < s -> 1 < k -> k <= s ->
  task_dem (Task 1 (y * s) (b * s)) (x * s + (k - 1))
  = task_dem (Task 1 (y * s) (b * s)) (x * s).
Proof.
move=> Hs Hk Hks.
have Hk0 : 0 < k by lia.
have -> : x * s + (k - 1) = x * s + k - 1 by lia.
by rewrite task_dem_ordinary_offset // task_dem_ordinary_diag.
Qed.

(** So does a rider. *)
Lemma task_dem_rider_delta (s k x : nat) :
  0 < s -> 1 < k -> k <= s ->
  task_dem (Task 1 s s) (x * s + (k - 1)) = task_dem (Task 1 s s) (x * s).
Proof.
move=> Hs Hk Hks.
have Hr : k - 1 < s by lia.
by rewrite task_dem_rider_window // -[x * s]addn0 task_dem_rider_window.
Qed.

(** The count [⌊(x−a)/b⌋ + 1] exceeds [⌊(x−a−1)/b⌋ + 1] by one if
    [x ≡ a (mod b)], and equals it otherwise. *)
Lemma hp_offset_split (a b x : nat) :
  0 < b -> a < b ->
  (if a <= x then (x - a) %/ b + 1 else 0)
  = (if a.+1 <= x then (x - a.+1) %/ b + 1 else 0) + (x %% b == a).
Proof.
move=> Hb Hab.
have Hamod : a %% b = a by rewrite modn_small.
case: (boolP (a.+1 <= x)) => [Hax1|Hax1].
- rewrite (ltnW Hax1) /=.
  have -> : (x %% b == a) = ((x - a) %% b == 0).
    by rewrite -[in LHS]Hamod (eqn_mod_dvd b (ltnW Hax1)) /dvdn.
  have Hsub : x - a = (x - a.+1).+1 by lia.
  have Hd := divn_eq (x - a.+1) b.
  have Hr := ltn_pmod (x - a.+1) Hb.
  case: (boolP ((x - a) %% b == 0)) => H0; move: H0; rewrite Hsub; nia.
- case: (boolP (a <= x)) => [Hax|Hax].
  + have -> : x = a by lia.
    by rewrite subnn div0n Hamod eqxx.
  + suff -> : (x %% b == a) = false by [].
    apply/negbTE/negP => /eqP Heq.
    by have := leq_mod x b; lia.
Qed.

(** The hard-point task of [(a,b)] gains exactly the indicator
    [x ≡ a (mod b)]. *)
Lemma task_dem_hp_delta (s k a b x : nat) :
  0 < s -> 1 < k -> k <= s -> a < b ->
  task_dem (Task 1 (a * s + k - 1) (b * s)) (x * s + (k - 1))
  = task_dem (Task 1 (a * s + k - 1) (b * s)) (x * s) + (x %% b == a).
Proof.
move=> Hs Hk Hks Hab.
have -> : x * s + (k - 1) = x * s + k - 1 by lia.
rewrite task_dem_hardpoint_offset // task_dem_hardpoint_diag //.
by apply: hp_offset_split; lia.
Qed.

(** The hard-point test on each shape: an ordinary block task has a deadline
    ≡ 0 (mod s), and [k−1 > 0], ... *)
Lemma is_hp_ordinary (s k c y b : nat) :
  1 < k -> is_hp s k (Task c (y * s) (b * s)) = false.
Proof.
by move=> Hk; rewrite /is_hp /tdl /= modnMl; apply/negbTE/negP => /eqP; lia.
Qed.

(** ... while the deadline of the hard-point task is ≡ k−1 (mod s), ... *)
Lemma is_hp_hardpoint (s k c a b : nat) :
  1 < k -> k <= s -> is_hp s k (Task c (a * s + k - 1) (b * s)) = true.
Proof.
move=> Hk Hks; rewrite /is_hp /tdl /=.
have -> : a * s + k - 1 = a * s + (k - 1) by lia.
by rewrite modnMDl modn_small ?eqxx //; lia.
Qed.

(** ... and [recover] reads its congruence [(a,b)] back. *)
Lemma recover_hardpoint (s k c a b : nat) :
  0 < s -> 1 < k -> recover s k (Task c (a * s + k - 1) (b * s)) = (a, b).
Proof.
move=> Hs Hk; rewrite /recover /tdl /tper /=.
have -> : a * s + k - 1 - (k - 1) = a * s by lia.
by rewrite !mulnK.
Qed.

(** [scp_hits] of a bin's congruences, as a sum over the tasks of the bin. *)
Lemma scp_hits_cong_of (s k x : nat) (ts : seq task) :
  scp_hits (cong_of s k ts) x
  = \sum_(t <- ts) (if is_hp s k t
                    then (x %% (recover s k t).2 == (recover s k t).1 : nat)
                    else 0).
Proof.
elim: ts => [|t ts IH]; first by rewrite /scp_hits big_nil.
rewrite big_cons -IH /scp_hits /cong_of /=.
by case: (is_hp s k t) => /=; rewrite ?add0n.
Qed.

(** The increment of one task, uniformly over the three shapes. *)
Lemma rider_task_dem_offset_eq (A : seq (nat * nat)) (k m x : nat) (t : task) :
  1 < k -> k <= size A -> t \in rider_encode A k m ->
  task_dem t (x * size A + (k - 1))
  = task_dem t (x * size A)
    + (if is_hp (size A) k t
       then (x %% (recover (size A) k t).2 == (recover (size A) k t).1 : nat)
       else 0).
Proof.
move=> Hk Hks Ht.
have Hs : 0 < size A by lia.
case: (rider_encode_shapeP Ht)
  => [[a [b [y [_ _ _ ->]]]]|[a [b [_ Hab ->]]]|->].
- by rewrite is_hp_ordinary //= addn0 task_dem_ordinary_delta.
- by rewrite is_hp_hardpoint // recover_hardpoint //= task_dem_hp_delta.
- by rewrite is_hp_rider //= addn0 task_dem_rider_delta.
Qed.

(** For any sub-multiset [bin] of the encoding, the demand at [x·s + (k−1)]
    equals the demand at [x·s] plus the number of hard points of [bin] whose
    congruence [x] satisfies. *)
Lemma bin_dbf_offset_eq (A : seq (nat * nat)) (k m x : nat) (bin : seq task) :
  1 < k -> k <= size A ->
  {subset bin <= rider_encode A k m} ->
  dbf bin (x * size A + (k - 1))
  = dbf bin (x * size A) + scp_hits (cong_of (size A) k bin) x.
Proof.
move=> Hk Hks Hsub.
transitivity (\sum_(t <- bin) (task_dem t (x * size A)
    + (if is_hp (size A) k t
       then (x %% (recover (size A) k t).2 == (recover (size A) k t).1 : nat)
       else 0))).
- rewrite /dbf; apply: eq_big_seq => t /Hsub Ht.
  exact: (rider_task_dem_offset_eq x Hk Hks Ht).
- by rewrite big_split scp_hits_cong_of /dbf.
Qed.

(** ** §6 Soundness: feasibility gives a good partition

    Let a feasible m-partition of the encoding be given. At [x·s] the bins'
    demands sum to [m·(x·s)] and each is at most [x·s], so each equals [x·s]
    ([all_eq_of_sum]). The candidate partition of [A] is
    [map (cong_of s k) bins], a permutation of [A] in m parts by §3. If [k]
    congruences of one part had a common solution [x], that bin would demand at
    least [x·s + k] at the horizon [x·s + (k−1)] by §5, contradicting its
    feasibility. *)
Theorem rider_sound (A : seq (nat * nat)) (k m : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A -> 0 < m ->
  pedf_feasible (rider_encode A k m) m ->
  partitioned_scp_yes A k m.
Proof.
move=> Hpairs Hk Hks Hm [bins [Pperm Psize Pfeas]].
exists [seq cong_of (size A) k b | b <- bins]; split.
- rewrite -cong_of_flatten.
  apply: (perm_trans (cong_of_perm (size A) k Pperm)).
  by rewrite (cong_of_rider_encode m Hk Hks Hpairs).
- by rewrite size_map.
- move=> p /mapP[b bIn ->] [x Hx].
  have Hsub : {subset b <= rider_encode A k m}.
    move=> t tb; rewrite -(perm_mem Pperm); apply/flattenP; by exists b.
  have Hsum : \sum_(c <- bins) dbf c (x * size A) = size bins * (x * size A).
    by rewrite (dbf_bins_sum _ Pperm) rider_encode_dbf_diag // Psize.
  have Hride : dbf b (x * size A) = x * size A.
    apply: (@all_eq_of_sum _ bins (fun c => dbf c (x * size A)) (x * size A)) => //.
    by move=> c cIn; exact: (Pfeas c cIn (x * size A)).
  have Hspike := bin_dbf_offset_eq x Hk Hks Hsub.
  have Hfeasb := Pfeas b bIn (x * size A + (k - 1)).
  lia.
Qed.

(** ** §7 The bin of a good part

    A part [p] becomes the bin with the whole block of every congruence of [p]
    and [s − size p] riders. The closed form below gives its demand at every
    horizon [q·s + r] with [r < s]. *)

(** The bin of a part [p] at calibration [s]. It is used at [s := size A] with [p]
    a part of [A], so that [size p <= s]. *)
Definition good_bin (s k : nat) (p : seq (nat * nat)) : seq task :=
  flatten [seq block s k ab.1 ab.2 | ab <- p] ++ nseq (s - size p) (Task 1 s s).

(** At [q·s + r] with [r < s], the bin demands [q·s], plus the number of
    congruences of [p] that [q] satisfies if [k−1 ≤ r]. *)
Lemma good_bin_dbf_closed (s k : nat) (p : seq (nat * nat)) (q r : nat) :
  (forall ab, ab \in p -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= s -> size p <= s -> r < s ->
  dbf (good_bin s k p) (q * s + r) = q * s + (k.-1 <= r) * scp_hits p q.
Proof.
move=> Hpairs Hk Hks Hsz Hr.
have Hs : 0 < s by lia.
rewrite /good_bin dbf_cat dbf_flatten big_map dbf_nseq task_dem_rider_window //.
transitivity
  (\sum_(ab <- p) (q + (k.-1 <= r) * (q %% ab.2 == ab.1)) + (s - size p) * q).
  congr (_ + _); apply: eq_big_seq => ab Hab.
  move: (Hpairs ab Hab) => [Hb Hab2].
  by rewrite block_dbf_closed.
rewrite big_split /=.
have -> : \sum_(ab <- p) q = q * size p.
  by rewrite big_const_seq iter_addn_0 count_predT.
have -> : \sum_(ab <- p) ((k.-1 <= r) * (q %% ab.2 == ab.1))
          = (k.-1 <= r) * scp_hits p q.
  rewrite -big_distrr /=; congr (_ * _).
  rewrite /scp_hits -sum1_count [RHS]big_mkcond /=.
  by apply: eq_bigr => ab _; case: (q %% ab.2 == ab.1).
nia.
Qed.

(** If [p] is not in SCP, its bin is feasible. For [r < k−1] the demand is
    [q·s ≤ l]; otherwise it is [q·s + scp_hits p q] with
    [scp_hits p q ≤ k − 1 ≤ r]. *)
Lemma good_bin_feasible (s k : nat) (p : seq (nat * nat)) :
  (forall ab, ab \in p -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= s -> size p <= s ->
  ~ scp_yes p k ->
  feasible (good_bin s k p).
Proof.
move=> Hpairs Hk Hks Hsz Hno l.
have Hs : 0 < s by lia.
have Hr : l %% s < s by rewrite ltn_mod.
have Hhits : scp_hits p (l %/ s) < k.
  rewrite ltnNge; apply/negP => Hge.
  by apply: Hno; exists (l %/ s).
rewrite {1}(divn_eq l s) good_bin_dbf_closed //.
have Hl := divn_eq l s.
case: (boolP (k.-1 <= l %% s)) => Hkr.
- rewrite mul1n; nia.
- rewrite mul0n addn0; nia.
Qed.

(** ** §8 The bins form a partition of the encoding

    The blocks of all parts together are [encode A k], and the riders of all bins
    together are the [(m−1)·s] riders of the pad, since
    [Σ_j (s − |p_j|) = m·s − s]. *)

(** Flattening a flatten of maps is one map over the flattened index list. *)
Lemma flatten_map_flatten (T1 T2 : Type) (g : T1 -> seq T2)
    (ps : seq (seq T1)) :
  flatten [seq flatten (map g p) | p <- ps] = flatten (map g (flatten ps)).
Proof. by elim: ps => [//|p ps IH] /=; rewrite map_cat flatten_cat IH. Qed.

(** A permutation of index lists induces a permutation of the flattened maps. *)
Lemma perm_flatten_map (T1 T2 : eqType) (g : T1 -> seq T2) (s1 s2 : seq T1) :
  perm_eq s1 s2 -> perm_eq (flatten (map g s1)) (flatten (map g s2)).
Proof. by move=> P; apply/perm_flatten/perm_map. Qed.

(** Flattening concatenations is, up to permutation, the concatenation of the two
    flattened halves. *)
Lemma flatten_cat_split (T1 : Type) (T2 : eqType)
    (f g : T1 -> seq T2) (ps : seq T1) :
  perm_eq (flatten [seq f p ++ g p | p <- ps])
          (flatten (map f ps) ++ flatten (map g ps)).
Proof.
elim: ps => [//|p ps IH] /=.
rewrite -!catA perm_cat2l perm_sym perm_catCA perm_cat2l perm_sym.
exact: IH.
Qed.

(** Flattening constant lists adds their lengths. *)
Lemma flatten_nseq_sum (T1 T2 : Type) (c : T1 -> nat) (x : T2)
    (ps : seq T1) :
  flatten [seq nseq (c p) x | p <- ps] = nseq (\sum_(p <- ps) c p) x.
Proof.
by elim: ps => [|p ps IH] /=; rewrite ?big_nil // big_cons nseqD IH.
Qed.

(** The part sizes of a partition sum to the size of the partitioned
    multiset, ... *)
Lemma parts_size_sum (T : eqType) (parts : seq (seq T)) (A : seq T) :
  perm_eq (flatten parts) A ->
  \sum_(p <- parts) size p = size A.
Proof.
by move=> P; rewrite -(perm_size P) size_flatten /shape sumnE big_map.
Qed.

(** ... so every part has size at most [s = size A]. *)
Lemma part_size_le (T : eqType) (parts : seq (seq T)) (A p : seq T) :
  perm_eq (flatten parts) A -> p \in parts -> size p <= size A.
Proof.
move=> P Hp; rewrite -(parts_size_sum P) (big_rem _ Hp) /=.
exact: leq_addr.
Qed.

(** The numbers of riders [s − |p_j|] sum to [m·s − s]. *)
Lemma parts_pad_sum (T : eqType) (parts : seq (seq T)) (A : seq T) :
  perm_eq (flatten parts) A ->
  \sum_(p <- parts) (size A - size p) = size parts * size A - size A.
Proof.
move=> P.
have Hsplit : \sum_(p <- parts) (size A - size p) + \sum_(p <- parts) size p
              = \sum_(p <- parts) size A.
  rewrite -big_split /=; apply: eq_big_seq => p Hp.
  by rewrite subnK //; apply: part_size_le P Hp.
move: Hsplit.
rewrite (parts_size_sum P) big_const_seq iter_addn_0 count_predT.
by move=> H; lia.
Qed.

(** For any m-partition of [A], the union of the bins is the encoding, up to
    permutation. *)
Lemma rider_witness_perm (A : seq (nat * nat)) (k m : nat)
    (parts : seq (seq (nat * nat))) :
  perm_eq (flatten parts) A -> size parts = m ->
  perm_eq (flatten [seq good_bin (size A) k p | p <- parts])
          (rider_encode A k m).
Proof.
move=> P Hm.
rewrite /good_bin /rider_encode.
apply: perm_trans (flatten_cat_split _ _ _) _.
apply: perm_cat.
- rewrite flatten_map_flatten.
  exact: perm_flatten_map P.
- rewrite flatten_nseq_sum (parts_pad_sum P) Hm mulnBl mul1n.
  exact: perm_refl.
Qed.

(** ** §9 Completeness: a good partition gives a feasible partition

    The bins are [good_bin (size A) k p_j] for the parts [p_j]. They partition
    the encoding by §8 and are feasible by §7. *)
Theorem rider_complete (A : seq (nat * nat)) (k m : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A -> 0 < m ->
  partitioned_scp_yes A k m ->
  pedf_feasible (rider_encode A k m) m.
Proof.
move=> Hpairs Hk Hks Hm [parts [Pperm Psize Pno]].
exists [seq good_bin (size A) k p | p <- parts]; split.
- exact: rider_witness_perm Pperm Psize.
- by rewrite size_map.
- move=> b /mapP[p pIn ->].
  apply: good_bin_feasible => //.
  + move=> ab Hab; apply: Hpairs.
    by rewrite -(perm_mem Pperm); apply/flattenP; exists p.
  + exact: part_size_le Pperm pIn.
  + exact: Pno.
Qed.

(** ** §10 Correctness of the reduction

    For a PARTITIONED-SCP instance with [a < b] for every congruence and
    [1 < k ≤ size A], and for any [m > 0], the encoding is partitioned-feasible
    on [m] processors iff [A] has a good m-partition. *)
Theorem pedf_rider_correct (A : seq (nat * nat)) (k m : nat) :
  (forall ab, ab \in A -> 0 < ab.2 /\ ab.1 < ab.2) ->
  1 < k -> k <= size A -> 0 < m ->
  (pedf_feasible (rider_encode A k m) m <-> partitioned_scp_yes A k m).
Proof.
move=> Hpairs Hk Hks Hm.
by split; [exact: rider_sound | exact: rider_complete].
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Print Assumptions dbf_perm.
Print Assumptions all_eq_of_sum.
Print Assumptions dbf_bins_sum.
Print Assumptions task_dem_rider_window.
Print Assumptions dbf_nseq.
Print Assumptions rider_encode_size.
Print Assumptions cong_of_cat.
Print Assumptions cong_of_flatten.
Print Assumptions cong_of_perm.
Print Assumptions cong_of_block.
Print Assumptions cong_of_encode.
Print Assumptions is_hp_rider.
Print Assumptions cong_of_nseq.
Print Assumptions cong_of_rider_encode.
Print Assumptions rider_encode_dbf_diag.
Print Assumptions rider_encode_shapeP.
Print Assumptions task_dem_ordinary_delta.
Print Assumptions task_dem_rider_delta.
Print Assumptions hp_offset_split.
Print Assumptions task_dem_hp_delta.
Print Assumptions is_hp_ordinary.
Print Assumptions is_hp_hardpoint.
Print Assumptions recover_hardpoint.
Print Assumptions scp_hits_cong_of.
Print Assumptions rider_task_dem_offset_eq.
Print Assumptions bin_dbf_offset_eq.
Print Assumptions rider_sound.
Print Assumptions good_bin_dbf_closed.
Print Assumptions good_bin_feasible.
Print Assumptions flatten_map_flatten.
Print Assumptions perm_flatten_map.
Print Assumptions flatten_cat_split.
Print Assumptions flatten_nseq_sum.
Print Assumptions parts_size_sum.
Print Assumptions part_size_le.
Print Assumptions parts_pad_sum.
Print Assumptions rider_witness_perm.
Print Assumptions rider_complete.
Print Assumptions pedf_rider_correct.
