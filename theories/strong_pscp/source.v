(** * The source problem ∃∀-3-DNF and its preprocessing

    PAPER: the source problem of Theorem 11 and the paragraph "Preprocessing" of
    Section B.5.2.

    [sigma2_yes nx ny phi] is [∃x ∀y φ(x,y)] with [φ] a DNF whose terms have at
    most 3 literals. This is the problem B₂ of Stockmeyer (1976, Theorem 4.1) and
    Wrathall (1976). That it is Σ₂ᵖ-complete is cited, not proved here.

    The preprocessing turns [φ] into the clause set [ψ := ¬φ], merges duplicate
    literals inside a clause, and appends a tautological clause
    [t₀ = y* ∨ ¬y*] on a fresh universal variable. If there are still fewer than
    two clauses it appends a second one. [MM] is the number of clauses after
    padding; [xx] and [kk] are the parameters [x] and [k] of the paper.

    The rest of the development reaches the source problem only through
    [sigma2_yes_unsat]:

        sigma2_yes nx ny phi
          <-> exists ax, forall ay, ~~ cnf_eval (clauses nx ny phi)
                                       (split_asg nx ax ay).

    [dnf_wf] is the side condition on the input: every term has at most 3
    distinct literals and every variable index is [< nx + ny]. *)

From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 The source problem

    A literal is a pair (variable index, pin); it is true under [asg] iff [asg]
    gives the variable that pin. The convention is the same for the DNF [φ] and
    the CNF [ψ]. *)

Definition lit := (nat * bool)%type.
Definition dnf := seq (seq lit).

(** A clause set. The type is that of [dnf]; the name records which of the two
    readings is meant. *)
Definition cnf := seq (seq lit).

Definition sat_lit (asg : nat -> bool) (l : lit) : bool := asg l.1 == l.2.

(** Evaluation of a term and of a DNF. *)
Definition sat_term (asg : nat -> bool) (t : seq lit) : bool :=
  all (sat_lit asg) t.
Definition dnf_eval (phi : dnf) (asg : nat -> bool) : bool :=
  has (sat_term asg) phi.

Definition sat_clause (asg : nat -> bool) (cl : seq lit) : bool :=
  has (sat_lit asg) cl.
Definition cnf_eval (cs : cnf) (asg : nat -> bool) : bool :=
  all (sat_clause asg) cs.

(** Variables [0 .. nx-1] are existential, [nx .. nx+ny-1] universal; the
    padding below introduces the universal variables [nx+ny] and, only when
    needed, [nx+ny+1]. *)
Definition split_asg (nx : nat) (ax ay : nat -> bool) : nat -> bool :=
  fun v => if v < nx then ax v else ay v.

Definition sigma2_yes (nx ny : nat) (phi : dnf) : Prop :=
  exists ax, forall ay, dnf_eval phi (split_asg nx ax ay).

(** ** §2 Preprocessing and parameters *)

Definition neg_lit (l : lit) : lit := (l.1, ~~ l.2).

(** Removal of duplicates, keeping the first occurrence of each element
    (MathComp's [undup] keeps the last). The order matters only because a
    literal's slot index is its position in the clause. *)
Definition dedup (s : seq lit) : seq lit := rev (undup (rev s)).

(** [psi phi] is the clause set of [¬φ]: the term [ℓ₁ ∧ ℓ₂ ∧ ℓ₃] gives the
    clause [¬ℓ₁ ∨ ¬ℓ₂ ∨ ¬ℓ₃], with duplicate literals merged. Without the merge
    a term such as [x ∧ x ∧ y ∧ y] would give a clause with four slots. *)
Definition psi (phi : dnf) : cnf := [seq dedup [seq neg_lit l | l <- t] | t <- phi].

(** The tautological clause [t₀ = y* ∨ ¬y* ] on variable [v]. *)
Definition taut (v : nat) : seq lit := [:: (v, false); (v, true)].

(** The term it is the negation of, [y* ∧ ¬y*], which is identically false. *)
Definition fterm (v : nat) : seq lit := [:: (v, true); (v, false)].

(** Padding: append [t₀] on the fresh universal variable [nx+ny]; if the input
    was empty, append a second such clause on [nx+ny+1]. *)
Definition pad (nx ny : nat) (cs : cnf) : cnf :=
  if size cs == 0 then [:: taut (nx + ny); taut (nx + ny).+1]
  else rcons cs (taut (nx + ny)).

(** The same padding applied to [φ]. *)
Definition padphi (nx ny : nat) (phi : dnf) : dnf :=
  if size phi == 0 then [:: fterm (nx + ny); fterm (nx + ny).+1]
  else rcons phi (fterm (nx + ny)).

(** The clause set from which the graph is built. *)
Definition clauses (nx ny : nat) (phi : dnf) : cnf := pad nx ny (psi phi).

(** The index of the tautological clause [t₀] in [clauses]: the first appended
    clause. *)
Definition t0idx (phi : dnf) : nat := size phi.

Definition MM (nx ny : nat) (phi : dnf) : nat := size (clauses nx ny phi).
Definition xx (nx ny : nat) (phi : dnf) : nat := maxn (MM nx ny phi - 1) nx.+1.
Definition kk (nx ny : nat) (phi : dnf) : nat := xx nx ny phi + nx + 1.

(** ** §3 Well-formedness

    At most 3 distinct literals per term, and every variable index in range. The
    first condition makes every slot smaller than the prime that carries it.

    [dnf_wf] is the condition on the source instance; [cnf_wf] is the condition
    that [cnf_wf_clauses] establishes for the padded clause set. *)

Definition dnf_wf (nx ny : nat) (phi : dnf) : bool :=
  all (fun t => (size (undup t) <= 3) && all (fun l => l.1 < nx + ny) t) phi.

Definition cnf_wf (nv : nat) (cs : cnf) : bool :=
  all (fun cl => [&& uniq cl, size cl <= 3 & all (fun l => l.1 < nv) cl]) cs.

(** ** §4 Padding and merging do not change the truth value

    [dnf_eval_padphi] is about the padding of [φ], [cnf_eval_pad] about the
    padding of [ψ], and [psi_padphi] shows that the two paddings give the same
    clause set. *)

Lemma sat_term_fterm asg v : sat_term asg (fterm v) = false.
Proof. by rewrite /sat_term /fterm /sat_lit /=; case: (asg v). Qed.

Lemma sat_clause_taut asg v : sat_clause asg (taut v).
Proof. by rewrite /sat_clause /taut /sat_lit /=; case: (asg v). Qed.

Lemma cnf_eval_rcons asg cs cl :
  cnf_eval (rcons cs cl) asg = sat_clause asg cl && cnf_eval cs asg.
Proof. by rewrite /cnf_eval all_rcons. Qed.

Lemma dnf_eval_rcons asg phi t :
  dnf_eval (rcons phi t) asg = sat_term asg t || dnf_eval phi asg.
Proof. by rewrite /dnf_eval has_rcons. Qed.

Lemma cnf_eval_taut2 asg v w : cnf_eval [:: taut v; taut w] asg.
Proof.
by rewrite /cnf_eval /sat_clause /taut /sat_lit /=; case: (asg v); case: (asg w).
Qed.

Lemma dnf_eval_fterm2 asg v w : dnf_eval [:: fterm v; fterm w] asg = false.
Proof.
by rewrite /dnf_eval /sat_term /fterm /sat_lit /=; case: (asg v); case: (asg w).
Qed.

(** Padding a clause set does not change its truth value under any assignment. *)
Lemma cnf_eval_pad nx ny cs asg : cnf_eval (pad nx ny cs) asg = cnf_eval cs asg.
Proof.
rewrite /pad; case: ifP => [/eqP /size0nil -> | _]; last first.
  by rewrite cnf_eval_rcons sat_clause_taut.
by rewrite cnf_eval_taut2.
Qed.

(** Padding a DNF does not change its truth value under any assignment. *)
Lemma dnf_eval_padphi nx ny phi asg :
  dnf_eval (padphi nx ny phi) asg = dnf_eval phi asg.
Proof.
rewrite /padphi; case: ifP => [/eqP /size0nil -> | _]; last first.
  by rewrite dnf_eval_rcons sat_term_fterm.
by rewrite dnf_eval_fterm2.
Qed.

Lemma sigma2_yes_padphi nx ny phi :
  sigma2_yes nx ny (padphi nx ny phi) <-> sigma2_yes nx ny phi.
Proof.
by split=> -[ax H]; exists ax => ay; move: (H ay); rewrite dnf_eval_padphi.
Qed.

(** *** Merging duplicates *)

Lemma dedup_uniq s : uniq (dedup s).
Proof. by rewrite /dedup rev_uniq undup_uniq. Qed.

Lemma mem_dedup s : dedup s =i s.
Proof. by move=> x; rewrite /dedup mem_rev mem_undup mem_rev. Qed.

Lemma size_dedup s : size (dedup s) = size (undup s).
Proof.
rewrite /dedup size_rev; apply/perm_size/perm_undup => x; exact: mem_rev.
Qed.

Lemma dedup_id s : uniq s -> dedup s = s.
Proof. by move=> u; rewrite /dedup undup_id ?rev_uniq // revK. Qed.

Lemma sat_clause_dedup asg s : sat_clause asg (dedup s) = sat_clause asg s.
Proof. by rewrite /sat_clause (eq_has_r (mem_dedup s)). Qed.

(** Padding [φ] and padding [ψ] give the same clauses in the same order. *)
Lemma uniq_taut v : uniq (taut v).
Proof. by rewrite /taut /= andbT inE xpair_eqE andbF. Qed.

Lemma map_neg_fterm v : [seq neg_lit l | l <- fterm v] = taut v.
Proof. by []. Qed.

Lemma psi_fterm v : dedup [seq neg_lit l | l <- fterm v] = taut v.
Proof. by rewrite map_neg_fterm (dedup_id (uniq_taut v)). Qed.

Lemma psi_nil : psi [::] = [::].
Proof. by []. Qed.

Lemma psi_cons t phi :
  psi (t :: phi) = dedup [seq neg_lit l | l <- t] :: psi phi.
Proof. by []. Qed.

Lemma psi_rcons phi t :
  psi (rcons phi t) = rcons (psi phi) (dedup [seq neg_lit l | l <- t]).
Proof. by rewrite /psi map_rcons. Qed.

Lemma size_psi phi : size (psi phi) = size phi.
Proof. by rewrite /psi size_map. Qed.

Lemma psi_padphi nx ny phi : psi (padphi nx ny phi) = pad nx ny (psi phi).
Proof.
rewrite /padphi /pad size_psi; case: ifP => _; last first.
  by rewrite psi_rcons psi_fterm.
by rewrite !psi_cons psi_nil !psi_fterm.
Qed.

(** ** §5 De Morgan *)

Lemma sat_clause_neg asg t :
  sat_clause asg (dedup [seq neg_lit l | l <- t]) = ~~ sat_term asg t.
Proof.
rewrite sat_clause_dedup /sat_clause /sat_term has_map -has_predC.
by apply: eq_has => l /=; rewrite /sat_lit /neg_lit /=; case: (asg l.1); case: l.2.
Qed.

Lemma cnf_eval_psi phi asg : cnf_eval (psi phi) asg = ~~ dnf_eval phi asg.
Proof.
rewrite /cnf_eval /psi /dnf_eval all_map -all_predC.
by apply: eq_all => t /=; rewrite sat_clause_neg.
Qed.

Theorem cnf_eval_clauses nx ny phi asg :
  cnf_eval (clauses nx ny phi) asg = ~~ dnf_eval phi asg.
Proof. by rewrite /clauses cnf_eval_pad cnf_eval_psi. Qed.

(** The formula is true iff, for some assignment to the existential variables, the
    padded clause set is unsatisfiable. *)
Theorem sigma2_yes_unsat nx ny phi :
  sigma2_yes nx ny phi
  <-> exists ax, forall ay, ~~ cnf_eval (clauses nx ny phi) (split_asg nx ax ay).
Proof.
split=> -[ax H]; exists ax => ay; move: (H ay); by rewrite cnf_eval_clauses negbK.
Qed.

(** ** §6 Sizes and the parameters *)

Lemma size_pad nx ny cs : size (pad nx ny cs) = maxn (size cs).+1 2.
Proof. by rewrite /pad; case: cs => [| c cs] //=; rewrite size_rcons; lia. Qed.

Lemma MME nx ny phi : MM nx ny phi = maxn (size phi).+1 2.
Proof. by rewrite /MM /clauses size_pad /psi size_map. Qed.

(** There are at least two clauses, so [Π₀ = {π₁ … π_{M-1}}] is not empty. *)
Lemma MM_ge2 nx ny phi : 2 <= MM nx ny phi.
Proof. by rewrite MME leq_maxr. Qed.

Lemma MM_gt0 nx ny phi : 0 < MM nx ny phi.
Proof. by apply: leq_trans (MM_ge2 nx ny phi). Qed.

(** [t₀] is a clause of the padded set, and it is the tautological one. *)
Lemma t0idx_lt nx ny phi : t0idx phi < MM nx ny phi.
Proof. by rewrite MME /t0idx leq_max leqnn. Qed.

Lemma nth_t0idx nx ny phi :
  nth [::] (clauses nx ny phi) (t0idx phi) = taut (nx + ny).
Proof.
rewrite /clauses /pad /psi /t0idx size_map.
case: phi => [| t phi] //=.
by rewrite nth_rcons !size_map ltnn eqxx.
Qed.

(** Clause [t₀] contains no existential literal. *)
Lemma t0_no_x nx ny phi :
  all (fun l => nx <= l.1) (nth [::] (clauses nx ny phi) (t0idx phi)).
Proof. by rewrite nth_t0idx /taut /= !leq_addr. Qed.

(** [x = max(M-1, p+1)] and [k = x + p + 1]. *)

Lemma MM_pred_le_xx nx ny phi : MM nx ny phi - 1 <= xx nx ny phi.
Proof. exact: leq_maxl. Qed.

Lemma MM_le_xx1 nx ny phi : MM nx ny phi <= (xx nx ny phi).+1.
Proof. by have := MM_pred_le_xx nx ny phi; have := MM_gt0 nx ny phi; lia. Qed.

(** The bound [x ≥ p+1], used in [Pi_Rho_diff]. *)
Lemma nx_lt_xx nx ny phi : nx < xx nx ny phi.
Proof. exact: leq_maxr. Qed.

Lemma xx_gt0 nx ny phi : 0 < xx nx ny phi.
Proof. exact: leq_ltn_trans (leq0n nx) (nx_lt_xx nx ny phi). Qed.

Lemma kkE nx ny phi : kk nx ny phi = (xx nx ny phi + nx).+1.
Proof. by rewrite /kk addn1. Qed.

Lemma kk_pred nx ny phi : kk nx ny phi - 1 = xx nx ny phi + nx.
Proof. by rewrite kkE subn1. Qed.

Lemma kk_gt1 nx ny phi : 1 < kk nx ny phi.
Proof. by rewrite kkE ltnS addn_gt0 xx_gt0. Qed.

Lemma kk_gt0 nx ny phi : 0 < kk nx ny phi.
Proof. exact: ltnW (kk_gt1 nx ny phi). Qed.

(** The number of anchors: [2k-2 = 2x + 2p]. *)
Lemma anchors_card nx ny phi :
  2 * kk nx ny phi - 2 = 2 * xx nx ny phi + 2 * nx.
Proof. by rewrite /kk; lia. Qed.

(** [2x > x + p = k-1], so Π and Ρ cannot have the same colour. *)
Lemma Pi_Rho_diff nx ny phi : kk nx ny phi - 1 < 2 * xx nx ny phi.
Proof. by have := nx_lt_xx nx ny phi; rewrite kk_pred; lia. Qed.

(** ** §7 Well-formedness survives the preprocessing *)

Lemma neg_lit_inj : injective neg_lit.
Proof. by move=> [v b] [w c] [] -> /negb_inj ->. Qed.

Lemma size_undup_neg t :
  size (undup [seq neg_lit l | l <- t]) = size (undup t).
Proof. by rewrite (undup_map_inj neg_lit_inj) size_map. Qed.

Lemma cnf_wf_mono nv nv' cs : nv <= nv' -> cnf_wf nv cs -> cnf_wf nv' cs.
Proof.
move=> le /allP H; apply/allP => cl hcl /=.
have /and3P[h1 h2 h3] := H cl hcl; rewrite h1 h2 /=.
by apply/allP => l hl; apply: leq_trans le; apply: (allP h3).
Qed.

Lemma cnf_wf_psi nx ny phi : dnf_wf nx ny phi -> cnf_wf (nx + ny) (psi phi).
Proof.
rewrite /dnf_wf /cnf_wf /psi all_map => /allP H; apply/allP => t ht /=.
have /andP[h1 h2] := H t ht.
rewrite dedup_uniq size_dedup size_undup_neg h1 /=.
apply/allP => l; rewrite mem_dedup => /mapP[l' hl' ->].
by rewrite /neg_lit /=; apply: (allP h2).
Qed.

Lemma wf_clause_taut nv v :
  v < nv -> [&& uniq (taut v), size (taut v) <= 3 & all (fun l => l.1 < nv) (taut v)].
Proof. by move=> h; rewrite uniq_taut /taut /= h. Qed.

Lemma cnf_wf_taut2 nv v w : v < nv -> w < nv -> cnf_wf nv [:: taut v; taut w].
Proof.
move=> hv hw; apply/allP => cl; rewrite !inE => /orP[] /eqP ->;
  exact: wf_clause_taut.
Qed.

(** The padded clause set is well formed over the [nx + ny + 2] variables it can
    mention. *)
Theorem cnf_wf_clauses nx ny phi :
  dnf_wf nx ny phi -> cnf_wf (nx + ny).+2 (clauses nx ny phi).
Proof.
move=> wf; have wpsi : cnf_wf (nx + ny).+2 (psi phi).
  by apply: cnf_wf_mono (cnf_wf_psi wf); apply: leqW.
have h0 : nx + ny < (nx + ny).+2 by apply: leqW.
rewrite /clauses /pad; case: ifP => _.
  by apply: cnf_wf_taut2 => //; apply: ltnSn.
rewrite /cnf_wf all_rcons; apply/andP; split; last exact: wpsi.
exact: wf_clause_taut.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check sigma2_yes_unsat.
Print Assumptions sigma2_yes_unsat.
Check cnf_eval_clauses.
Print Assumptions cnf_eval_clauses.
Check dnf_eval_padphi.
Print Assumptions dnf_eval_padphi.
Check psi_padphi.
Print Assumptions psi_padphi.
Check MM_ge2.
Print Assumptions MM_ge2.
Check cnf_wf_clauses.
Print Assumptions cnf_wf_clauses.
Check anchors_card.
Print Assumptions anchors_card.
Check Pi_Rho_diff.
Print Assumptions Pi_Rho_diff.
Check sigma2_yes_padphi.
Print Assumptions sigma2_yes_padphi.
Check cnf_eval_psi.
Print Assumptions cnf_eval_psi.
Check MME.
Print Assumptions MME.
Check nth_t0idx.
Print Assumptions nth_t0idx.
Check t0idx_lt.
Print Assumptions t0idx_lt.
Check t0_no_x.
Print Assumptions t0_no_x.
Check MM_pred_le_xx.
Print Assumptions MM_pred_le_xx.
Check MM_le_xx1.
Print Assumptions MM_le_xx1.
Check nx_lt_xx.
Print Assumptions nx_lt_xx.
Check kk_gt1.
Print Assumptions kk_gt1.
Check kk_pred.
Print Assumptions kk_pred.
