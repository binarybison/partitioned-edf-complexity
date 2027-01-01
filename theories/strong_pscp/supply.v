(** * A prime supply exists

    PAPER: Section B.7.2: the premise on the primes holds for a suitable supply
    on every instance, and both answers occur.

    - [prime_supply_core_exists] (§1 to §3): for every instance there is a
      supply with clauses 1 to 4 of [pool.prime_supply_spec]. It enumerates the
      primes above a bound, using MathComp's [prime_above].
    - [prime_supply_spec_exists] (§4 to §6): there is a supply with all five
      clauses if the window [plo .. pcap] contains enough primes. This condition,
      [supply_ok], is decidable. It is checked here by computation on two
      instances, and [density.v] derives it for every instance from
      [density_hyp].
    - §7: on the true formula [forced.phi0] the constructed instances are
      yes-instances, and on the false formula [colouring.phi1] they are not. *)

From HB Require Import structures.
From mathcomp Require Import boot order zify.
From Stdlib Require Import Lia.
From PartitionedEDF.uniprocessor Require Import scp_reduction.
From PartitionedEDF.transformation Require Import partitioned_scp pscp_crt
  pscp_link pedf_rider_reduction pedf_sigma2_capstone.
From PartitionedEDF.strong_pscp Require Import source graph pool forced
  colouring hardness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** ** §1 A constructive enumeration of primes

    [prime_above m] gives a prime greater than [m]. Iterating it gives a strictly
    increasing sequence of primes. *)

Definition pabove (m : nat) : nat := s2val (prime_above m).

Lemma pabove_gt m : m < pabove m.
Proof. exact: (s2valP (prime_above m)). Qed.

Lemma pabove_prime m : prime (pabove m).
Proof. exact: (s2valP' (prime_above m)). Qed.

(** [piter base n] is the [n]-th iterate of [pabove] from [base]. *)
Fixpoint piter (base n : nat) : nat :=
  if n is n'.+1 then pabove (piter base n') else base.

Lemma piter_S base n : piter base n < piter base n.+1.
Proof. exact: pabove_gt. Qed.

Lemma piter_lt base m n : m < n -> piter base m < piter base n.
Proof.
elim: n => // n IH; rewrite ltnS leq_eqVlt => /orP[/eqP->|h].
- exact: piter_S.
- exact: ltn_trans (IH h) (piter_S base n).
Qed.

Lemma piter_ge base n : base <= piter base n.
Proof.
by elim: n => //= n IH; apply: leq_trans IH _; apply: ltnW; exact: piter_S.
Qed.

Lemma piter_inj base : injective (piter base).
Proof.
move=> m n e; case: (ltngtP m n) => // h.
- by move: (piter_lt base h); rewrite e ltnn.
- by move: (piter_lt base h); rewrite e ltnn.
Qed.
Arguments piter_inj : clear implicits.

(** [pnth base n] is prime, greater than [base], and injective in [n]. *)
Definition pnth (base n : nat) : nat := piter base n.+1.

Lemma pnth_prime base n : prime (pnth base n).
Proof. exact: pabove_prime. Qed.

Lemma pnth_gt base n : base < pnth base n.
Proof. exact: leq_ltn_trans (piter_ge base n) (piter_S base n). Qed.

Lemma pnth_inj base : injective (pnth base).
Proof.
move=> m n e; have e' : piter base m.+1 = piter base n.+1 := e.
exact: succn_inj (piter_inj base _ _ e').
Qed.
Arguments pnth_inj : clear implicits.

(** ** §2 Names inject into [nat] *)

Definition pname_code (nm : pname) : nat := pickle nm.

Lemma pname_code_inj : injective pname_code.
Proof. exact: (pcan_inj pickleK). Qed.

(** ** §3 Clauses 1 to 4, on every instance *)

(** The core and clause 5 together are the full supply. *)
Lemma prime_supply_specI nx ny phi pr :
  prime_supply_core nx ny phi pr ->
  (forall nm, nm \in pool_all nx ny phi ->
     pr nm <= pool_size nx ny phi * (pool_size nx ny phi).*2) ->
  prime_supply_spec nx ny phi pr.
Proof. by case=> h1 h2 h3 h4 h5; split. Qed.

(** A starting point above all three lower bounds. *)
Definition core_base (nx ny : nat) (phi : dnf) : nat :=
  maxn 4 (maxn (2 * nx) (ninst nx ny phi)).

Definition pr_core (nx ny : nat) (phi : dnf) (nm : pname) : nat :=
  pnth (core_base nx ny phi) (pname_code nm).

Lemma pr_core_gt nx ny phi nm : core_base nx ny phi < pr_core nx ny phi nm.
Proof. exact: pnth_gt. Qed.

Theorem prime_supply_core_exists nx ny phi :
  exists pr, prime_supply_core nx ny phi pr.
Proof.
exists (pr_core nx ny phi).
have hb : forall nm, core_base nx ny phi < pr_core nx ny phi nm := pr_core_gt nx ny phi.
have h4 : 4 <= core_base nx ny phi by rewrite /core_base leq_maxl.
have hx : 2 * nx <= core_base nx ny phi.
  by rewrite /core_base; apply: leq_trans (leq_maxl _ _) (leq_maxr _ _).
have ht : ninst nx ny phi <= core_base nx ny phi.
  by rewrite /core_base; apply: leq_trans (leq_maxr _ _) (leq_maxr _ _).
split.
- by move=> nm; rewrite /pr_core; apply: pnth_prime.
- by move=> a b e; apply: pname_code_inj; exact: (pnth_inj _ _ _ e).
- by move=> nm; have := hb nm; have := h4; lia.
- split.
  + by have := hb (nQ (t0idx phi)); have := h4; lia.
  + by have := hb nH; have := hx; lia.
  + by have := hb nT; have := ht; lia.
Qed.

(** ** §4 A table with an injective fallback

    The supply for the full specification assigns small primes to the names that
    the construction uses. All other names get primes of §1 above every value of
    the table, so that the map stays total and injective. *)

(** Look up [nm] in the table, and use [fb] if it is not there. *)

Definition tbl_lookup (tbl : seq pname) (vals : seq nat) (fb : pname -> nat)
    (nm : pname) : nat :=
  if nm \in tbl then nth 0 vals (index nm tbl) else fb nm.
Arguments tbl_lookup : clear implicits.

Lemma tbl_lookup_in (tbl : seq pname) (vals : seq nat) (fb : pname -> nat) nm :
  size vals = size tbl -> nm \in tbl -> tbl_lookup tbl vals fb nm \in vals.
Proof.
by move=> Esz h; rewrite /tbl_lookup h; apply: mem_nth; rewrite Esz index_mem.
Qed.
Arguments tbl_lookup_in : clear implicits.

Lemma tbl_lookup_out (tbl : seq pname) (vals : seq nat) (fb : pname -> nat) nm :
  nm \notin tbl -> tbl_lookup tbl vals fb nm = fb nm.
Proof. by rewrite /tbl_lookup => /negbTE ->. Qed.
Arguments tbl_lookup_out : clear implicits.

Lemma tbl_lookup_inj (tbl : seq pname) (vals : seq nat) (fb : pname -> nat) :
  uniq vals -> size vals = size tbl -> injective fb ->
  (forall nm v, v \in vals -> v < fb nm) ->
  injective (tbl_lookup tbl vals fb).
Proof.
move=> Uvals Esz Ifb Sep a b e.
case: (boolP (a \in tbl)) => ha; case: (boolP (b \in tbl)) => hb.
- move: e; rewrite /tbl_lookup ha hb => e.
  have la : index a tbl < size vals by rewrite Esz index_mem.
  have lb : index b tbl < size vals by rewrite Esz index_mem.
  have /eqP ei : index a tbl == index b tbl by rewrite -(nth_uniq 0 la lb Uvals) e.
  have Ea : nth a tbl (index a tbl) = a by apply: nth_index.
  have Eb : nth a tbl (index b tbl) = b by apply: nth_index.
  by rewrite -{1}Ea ei.
- have hv := tbl_lookup_in tbl vals fb a Esz ha.
  by move: (Sep b _ hv); rewrite e (tbl_lookup_out tbl vals fb b hb) ltnn.
- have hv := tbl_lookup_in tbl vals fb b Esz hb.
  by move: (Sep a _ hv); rewrite -e (tbl_lookup_out tbl vals fb a ha) ltnn.
- apply: Ifb; rewrite -(tbl_lookup_out tbl vals fb a ha).
  by rewrite -(tbl_lookup_out tbl vals fb b hb).
Qed.
Arguments tbl_lookup_inj : clear implicits.

(** ** §5 The supply for the full specification

    [pcap] is the bound of clause 5; [plo] is the largest of the lower bounds of
    clause 4, and at least 5; [pcand] are the primes in [plo .. pcap]; [ptbl] the
    names the construction uses; [pvals] the first [#ptbl] of the primes.
    [supply_ok] says that there are enough of them. *)

Definition plo (nx ny : nat) (phi : dnf) : nat :=
  maxn 5 (maxn (2 * nx) (ninst nx ny phi)).

Definition pcap (nx ny : nat) (phi : dnf) : nat :=
  pool_size nx ny phi * (pool_size nx ny phi).*2.

Definition ptbl (nx ny : nat) (phi : dnf) : seq pname := undup (pool_all nx ny phi).

Definition pcand (nx ny : nat) (phi : dnf) : seq nat :=
  [seq p <- iota (plo nx ny phi) ((pcap nx ny phi).+1 - plo nx ny phi) | prime p].

Definition pvals (nx ny : nat) (phi : dnf) : seq nat :=
  take (size (ptbl nx ny phi)) (pcand nx ny phi).

Definition pr_ex (nx ny : nat) (phi : dnf) : pname -> nat :=
  tbl_lookup (ptbl nx ny phi) (pvals nx ny phi)
             (fun nm => pnth (pcap nx ny phi) (pname_code nm)).

Definition supply_ok (nx ny : nat) (phi : dnf) : bool :=
  size (ptbl nx ny phi) <= size (pcand nx ny phi).

Section Witness.

Variables (nx ny : nat) (phi : dnf).
Hypothesis ok : supply_ok nx ny phi.

Local Notation LO := (plo nx ny phi).
Local Notation CAP := (pcap nx ny phi).
Local Notation TBL := (ptbl nx ny phi).
Local Notation VALS := (pvals nx ny phi).
Local Notation FB := (fun nm => pnth CAP (pname_code nm)).

(** The window is not empty. *)
Lemma tbl_size_gt0 : 0 < size TBL.
Proof. exact: pool_size_gt0. Qed.

Lemma lo_le_cap : LO <= CAP.
Proof.
rewrite leqNgt; apply/negP => h.
have : pcand nx ny phi = [::].
  rewrite /pcand; suff -> : (CAP.+1 - LO) = 0 by [].
  by apply/eqP; rewrite subn_eq0.
move=> hc; move: ok; rewrite /supply_ok hc /=.
by have := tbl_size_gt0; case: (size TBL).
Qed.

Lemma size_vals : size VALS = size TBL.
Proof. by rewrite /pvals size_takel. Qed.

Lemma vals_uniq : uniq VALS.
Proof. by apply: take_uniq; apply: filter_uniq; apply: iota_uniq. Qed.

(** Every value of the table is a prime between [LO] and [CAP]. *)
Lemma vals_spec v : v \in VALS -> [/\ prime v, LO <= v & v <= CAP].
Proof.
move=> /mem_take; rewrite /pcand mem_filter mem_iota => /andP[hp /andP[h1 h2]].
have hlc := lo_le_cap.
by split=> //; move: h2; rewrite subnKC ?ltnS //; lia.
Qed.

Lemma fb_inj : injective FB.
Proof. by move=> a b e; apply: pname_code_inj; exact: (pnth_inj _ _ _ e). Qed.

Lemma fb_sep nm v : v \in VALS -> v < FB nm.
Proof.
by move=> /vals_spec[_ _ hv]; apply: leq_ltn_trans hv (pnth_gt _ _).
Qed.

(** Every value of the supply is at least [LO], which gives clauses 3 and 4. *)
Lemma pr_ex_ge nm : LO <= pr_ex nx ny phi nm.
Proof.
rewrite /pr_ex; case: (boolP (nm \in TBL)) => h.
- by have [] := vals_spec (tbl_lookup_in TBL VALS FB nm size_vals h).
- rewrite (tbl_lookup_out TBL VALS FB nm h); apply: ltnW.
  by apply: leq_ltn_trans lo_le_cap (pnth_gt _ _).
Qed.

Lemma pr_ex_prime nm : prime (pr_ex nx ny phi nm).
Proof.
rewrite /pr_ex; case: (boolP (nm \in TBL)) => h.
- by have [] := vals_spec (tbl_lookup_in TBL VALS FB nm size_vals h).
- by rewrite (tbl_lookup_out TBL VALS FB nm h); apply: pnth_prime.
Qed.

Lemma pr_ex_inj : injective (pr_ex nx ny phi).
Proof.
apply: (tbl_lookup_inj TBL VALS FB vals_uniq size_vals fb_inj fb_sep).
Qed.

(** Clause 5: the names the construction uses are in the table. *)
Lemma pr_ex_cap nm : nm \in pool_all nx ny phi -> pr_ex nx ny phi nm <= CAP.
Proof.
move=> h; have hT : nm \in TBL by rewrite /ptbl mem_undup.
by have [] := vals_spec (tbl_lookup_in TBL VALS FB nm size_vals hT).
Qed.

Theorem pr_ex_spec : prime_supply_spec nx ny phi (pr_ex nx ny phi).
Proof.
apply: prime_supply_specI; last exact: pr_ex_cap.
have hge := pr_ex_ge.
have h5 : 5 <= LO by rewrite /plo leq_maxl.
have hx : 2 * nx <= LO.
  by rewrite /plo; apply: leq_trans (leq_maxl _ _) (leq_maxr _ _).
have ht : ninst nx ny phi <= LO.
  by rewrite /plo; apply: leq_trans (leq_maxr _ _) (leq_maxr _ _).
split.
- exact: pr_ex_prime.
- exact: pr_ex_inj.
- by move=> nm; have := hge nm; lia.
- split.
  + by have := hge (nQ (t0idx phi)); lia.
  + by have := hge nH; lia.
  + by have := hge nT; lia.
Qed.

End Witness.

(** ** §6 The full specification is satisfiable, given [supply_ok] *)

Theorem prime_supply_spec_exists nx ny phi :
  supply_ok nx ny phi -> exists pr, prime_supply_spec nx ny phi pr.
Proof. by move=> ok; exists (pr_ex nx ny phi); exact: pr_ex_spec. Qed.

(** For [phi0 = y ∨ ¬y] and [phi1 = y ∨ y] the construction uses 14 names, and the
    window [5 .. 392] contains 75 primes. *)

Example supply_ok_phi0 : supply_ok 0 1 phi0.
Proof. by vm_compute. Qed.

Example supply_ok_phi1 : supply_ok 0 1 phi1.
Proof. by vm_compute. Qed.

(** A supply with all five clauses exists for [phi0]. *)
Theorem prime_supply_example : exists pr, prime_supply_spec 0 1 phi0 pr.
Proof. exact: (prime_supply_spec_exists supply_ok_phi0). Qed.

Theorem prime_supply_example1 : exists pr, prime_supply_spec 0 1 phi1 pr.
Proof. exact: (prime_supply_spec_exists supply_ok_phi1). Qed.

(** ** §7 Both answers occur

    The formula [phi0] is true and [phi1] is false, so the left-hand sides of
    [strong_pscp_hard] and [pedf_sigma2_hard] are true on one and false on the
    other. *)

Corollary strong_pscp_hard_nonvacuous :
  exists pr, prime_supply_core 0 1 phi0 pr
    /\ (partitioned_scp_yes (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2
        <-> sigma2_yes 0 1 phi0)
    /\ partitioned_scp_yes (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2.
Proof.
have [pr ps] := prime_supply_core_exists 0 1 phi0.
have H := strong_pscp_hard ps dnf_wf_example.
by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_example.
Qed.

Corollary strong_pscp_hard_nonvacuous_no :
  exists pr, prime_supply_core 0 1 phi1 pr
    /\ (partitioned_scp_yes (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2
        <-> sigma2_yes 0 1 phi1)
    /\ ~ partitioned_scp_yes (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2.
Proof.
have [pr ps] := prime_supply_core_exists 0 1 phi1.
have H := strong_pscp_hard ps dnf_wf_no.
by exists pr; split=> //; split=> // hy; apply: sigma2_no_example; apply/H.
Qed.

Corollary pedf_sigma2_hard_nonvacuous :
  exists pr, prime_supply_core 0 1 phi0 pr
    /\ (pedf_feasible (rider_encode (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2) 2
        <-> sigma2_yes 0 1 phi0)
    /\ pedf_feasible (rider_encode (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2) 2.
Proof.
have [pr ps] := prime_supply_core_exists 0 1 phi0.
have H := pedf_sigma2_hard ps dnf_wf_example.
by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_example.
Qed.

Corollary pedf_sigma2_hard_nonvacuous_no :
  exists pr, prime_supply_core 0 1 phi1 pr
    /\ (pedf_feasible (rider_encode (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2) 2
        <-> sigma2_yes 0 1 phi1)
    /\ ~ pedf_feasible (rider_encode (encodeA 0 1 phi1 pr) (kk 0 1 phi1) 2) 2.
Proof.
have [pr ps] := prime_supply_core_exists 0 1 phi1.
have H := pedf_sigma2_hard ps dnf_wf_no.
by exists pr; split=> //; split=> // hy; apply: sigma2_no_example; apply/H.
Qed.

(** The theorems without a premise on the supply: for every well-formed formula
    there is a supply for which the constructed instance decides it. *)
Corollary strong_pscp_hard_exists nx ny phi :
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (partitioned_scp_yes (encodeA nx ny phi pr) (kk nx ny phi) 2
        <-> sigma2_yes nx ny phi).
Proof.
move=> wf; have [pr ps] := prime_supply_core_exists nx ny phi.
by exists pr; split=> //; exact: strong_pscp_hard ps wf.
Qed.

Corollary pedf_sigma2_hard_exists nx ny phi :
  dnf_wf nx ny phi ->
  exists pr, prime_supply_core nx ny phi pr
    /\ (pedf_feasible (rider_encode (encodeA nx ny phi pr) (kk nx ny phi) 2) 2
        <-> sigma2_yes nx ny phi).
Proof.
move=> wf; have [pr ps] := prime_supply_core_exists nx ny phi.
by exists pr; split=> //; exact: pedf_sigma2_hard ps wf.
Qed.

(** The same for the full supply, with the modulus bound. *)
Corollary strong_pscp_hard_poly_nonvacuous :
  exists pr, prime_supply_spec 0 1 phi0 pr
    /\ partitioned_scp_yes (encodeA 0 1 phi0 pr) (kk 0 1 phi0) 2
    /\ (forall i, bv 0 1 phi0 pr i
                  <= (pool_size 0 1 phi0 * (pool_size 0 1 phi0).*2) ^ 7).
Proof.
have [pr ps] := prime_supply_example.
have [H Hb] := strong_pscp_hard_poly ps dnf_wf_example.
by exists pr; split=> //; split=> //; apply/H; exact: sigma2_yes_example.
Qed.

(** ** Assumptions

    Each [Print Assumptions] below reports "Closed under the global context":
    the statement depends on no axioms. *)
Check prime_supply_core_exists.
Print Assumptions prime_supply_core_exists.

Check prime_supply_coreW.
Print Assumptions prime_supply_coreW.
Check prime_supply_specI.
Print Assumptions prime_supply_specI.

Check prime_supply_spec_exists.
Print Assumptions prime_supply_spec_exists.

Check prime_supply_example.
Print Assumptions prime_supply_example.

Check strong_pscp_hard_nonvacuous.
Print Assumptions strong_pscp_hard_nonvacuous.
Check strong_pscp_hard_nonvacuous_no.
Print Assumptions strong_pscp_hard_nonvacuous_no.

Check pedf_sigma2_hard_nonvacuous.
Print Assumptions pedf_sigma2_hard_nonvacuous.
Check pedf_sigma2_hard_nonvacuous_no.
Print Assumptions pedf_sigma2_hard_nonvacuous_no.

Check strong_pscp_hard_poly_nonvacuous.
Print Assumptions strong_pscp_hard_poly_nonvacuous.

Check strong_pscp_hard_exists.
Print Assumptions strong_pscp_hard_exists.
Check pedf_sigma2_hard_exists.
Print Assumptions pedf_sigma2_hard_exists.
