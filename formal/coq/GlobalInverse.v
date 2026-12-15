(** The full contact chart, curves.tex (2).
    The argument b/A passes through zero and may be arbitrarily
    negative after an earlier axial hit. The positive inverse below
    works on all real arguments, with no clamping. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export ChartInverse.
Local Open Scope R_scope.

(** For k >= 1 it is the power term that controls the derivative. *)
Lemma DF_global_bound p (hp:(2<=p)%nat) k (hk:0<k) :
    DF p k <= -(1/2).
Proof.
  destruct (Rle_dec k 1) as [h|h]; [exact (DF_bound p hp k (conj hk h))|].
  pose proof (F_p_lower _ hp).
  pose proof (Rle_pow k O (2*p-2) ltac:(lra) ltac:(lia)) as hpow.
  change (1<=k^(2*p-2)) in hpow.
  unfold DF.
  assert (left : -(2*INR p-1)/(2*INR p) <= -(1/2)).
  { apply Rmult_le_reg_r with (2*INR p); [lra|].
    replace ((-(2*INR p-1)/(2*INR p))*(2*INR p))
       with (-(2*INR p-1)) by (field; lra). lra. }
  assert (right : 0 < 1/(k*k)) by (apply Rdiv_lt_0_compat; nra).
  nra.
Qed.

Lemma F_global_bound p (hp:(2<=p)%nat) a b (hab:0<a<b) :
    b-a <= 2*(F p a-F p b).
Proof.
  destruct (MVT_cor2 (F p) (DF p) a b (proj2 hab)
    (fun k hk => F_deriv p hp k ltac:(lra))) as [k [eq range]].
  pose proof (DF_global_bound p hp k ltac:(lra)). nra.
Qed.

Lemma F_over p (hp:(2<=p)%nat) t (ht:0<=t) :
    0 < 1/(2*(t+1)) < 1 /\ t < F p (1/(2*(t+1))).
Proof.
  pose proof (F_p_lower p hp) as hp'.
  set (a:=1/(2*(t+1))).
  assert (ha:0<a<1).
  { split; [apply Rdiv_lt_0_compat; lra|].
    apply Rmult_lt_reg_r with (2*(t+1)); [lra|].
    replace (a*(2*(t+1))) with 1 by (unfold a;field;lra). lra. }
  split; [exact ha|].
  pose proof (pow_incr a 1 (2*p-1) ltac:(lra)) as hpow. rewrite pow1 in hpow.
  unfold F. apply Rmult_lt_reg_r with (2*INR p); [lra|].
  replace (((2*INR p-1)/a-a^(2*p-1))/(2*INR p)*(2*INR p))
    with ((2*INR p-1)*(2*(t+1))-a^(2*p-1)) by (unfold a;field;lra).
  nra.
Qed.

Lemma F_under p (hp:(2<=p)%nat) t (ht:0<=t) : F p (3+2*t) < -t.
Proof.
  pose proof (F_global_bound p hp 1 (3+2*t) ltac:(lra)).
  assert (h:F p 1<1).
  { pose proof (F_p_lower p hp). unfold F. rewrite pow1.
    apply Rmult_lt_reg_r with (2*INR p); [lra|].
    replace (((2*INR p-1)/1-1)/(2*INR p)*(2*INR p))
      with (2*INR p-2) by (field;lra). lra. }
  lra.
Qed.

(** Choose an explicit bracket for the intermediate value theorem. *)
Lemma F_preimage p (hp:(2<=p)%nat) b : { k:R | 0<k /\ F p k=b }.
Proof.
  destruct (F_over p hp _ (Rabs_pos b)) as [lo left].
  pose proof (F_under p hp _ (Rabs_pos b)) as right.
  pose proof (Rle_abs b). pose proof (Rle_abs (-b)) as nb. rewrite Rabs_Ropp in nb.
  assert (hc:forall k, 1/(2*(Rabs b+1))<=k<=3+2*Rabs b ->
      continuity_pt (fun x=> -F p x) k).
  { intros k hk. apply (continuity_pt_opp (F p)), derivable_continuous_pt.
    exists (DF p k). apply F_deriv; [exact hp|lra]. }
  destruct (f_interv_is_interv (fun x=> -F p x) (1/(2*(Rabs b+1))) (3+2*Rabs b)
    (-b) ltac:(lra) ltac:(cbn beta;lra) hc) as [k [hk eq]].
  exists k. split; lra.
Defined.

Definition Finv (p:nat) (b:R) : R :=
   match le_dec 2 p with
   | left hp => proj1_sig (F_preimage p hp b)
   | right _ => 1
   end.
Arguments Finv : simpl never.

Lemma Finv_spec p (hp:(2<=p)%nat) b : 0<Finv p b /\ F p (Finv p b)=b.
Proof.
  unfold Finv. destruct (le_dec 2 p) as [h|h]; [exact (proj2_sig (F_preimage p h b))|lia].
Qed.

Lemma Finv_pos p (hp:(2<=p)%nat) b : 0<Finv p b.
Proof. exact (proj1 (Finv_spec p hp b)). Qed.

Lemma Finv_right p (hp:(2<=p)%nat) b : F p (Finv p b)=b.
Proof. exact (proj2 (Finv_spec p hp b)). Qed.

Lemma Finv_left p (hp:(2<=p)%nat) k (hk:0<k) : Finv p (F p k)=k.
Proof.
  destruct (Finv_spec p hp (F p k)) as [h eq].
  destruct (Rtotal_order (Finv p (F p k)) k) as [lt|[e|gt]].
  - pose proof (F_decr p hp _ _ (conj h lt)). lra.
  - exact e.
  - pose proof (F_decr p hp _ _ (conj hk gt)). lra.
Qed.

Lemma Finv_decr p (hp:(2<=p)%nat) b c (h:b<c) : Finv p c<Finv p b.
Proof.
  destruct (Finv_spec p hp b) as [hb eb].
  destruct (Finv_spec p hp c) as [hc ec].
  destruct (Rtotal_order (Finv p c) (Finv p b)) as [lt|[e|gt]].
  - exact lt.
  - rewrite e in ec. lra.
  - pose proof (F_decr p hp _ _ (conj hb gt)). lra.
Qed.

Lemma Finv_lip p (hp:(2<=p)%nat) b c :
    Rabs (Finv p c-Finv p b) <= 2*Rabs(c-b).
Proof.
  destruct (Finv_spec p hp b) as [hb eb].
  destruct (Finv_spec p hp c) as [hc ec].
  destruct (Rtotal_order b c) as [lt|[e|gt]].
  - pose proof (Finv_decr p hp _ _ lt) as ord.
    pose proof (F_global_bound p hp _ _ (conj hc ord)).
    rewrite Rabs_left1 by lra. rewrite Rabs_pos_eq by lra. lra.
  - subst c. rewrite !Rminus_diag, Rabs_R0. lra.
  - pose proof (Finv_decr p hp _ _ gt) as ord.
    pose proof (F_global_bound p hp _ _ (conj hb ord)).
    rewrite Rabs_pos_eq by lra. rewrite Rabs_left1 by lra. lra.
Qed.

Lemma Finv_deriv p (hp:(2<=p)%nat) b :
    derivable_pt_lim (Finv p) b (1/DF p (Finv p b)).
Proof.
  destruct (Finv_spec p hp b) as [hb eb].
  set (lo:=Finv p b/2). set (hi:=Finv p b+1).
  assert (ends:0<lo<Finv p b /\ Finv p b<hi) by (unfold lo,hi;lra).
  assert (span:F p hi<b<F p lo).
  { pose proof (F_decr p hp lo (Finv p b) (proj1 ends)).
    pose proof (F_decr p hp (Finv p b) hi (conj hb (proj2 ends))). lra. }
  assert (order:lo<hi) by lra.
  assert (dec : forall x y, lo<=x -> x<y -> y<=hi -> F p y < F p x).
  { intros. apply F_decr; [exact hp|lra]. }
  assert (ok : forall t, F p hi<=t -> t<=F p lo -> lo<=Finv p t<=hi).
  { intros t ht hu. destruct (Finv_spec p hp t) as [pt et].
    split.
    - destruct (Rle_dec lo (Finv p t)) as [yes|no]; [exact yes|].
      pose proof (F_decr p hp (Finv p t) lo ltac:(lra)). lra.
    - destruct (Rle_dec (Finv p t) hi) as [yes|no]; [exact yes|].
      pose proof (F_decr p hp hi (Finv p t) ltac:(lra)). lra. }
  assert (reg:forall k,lo<=k<=hi -> derivable_pt (F p) k).
  { intros k hk. exists (DF p k). apply F_deriv; [exact hp|lra]. }
  assert (inv:forall t,F p hi<=t -> t<=F p lo ->comp (F p) (Finv p) t = id t).
  { intros. exact (Finv_right p hp t). }
  assert (dg : forall h:derivable_pt (F p) (Finv p b),
    derive_pt (F p) (Finv p b) h = DF p (Finv p b)).
  { intro h. apply derive_pt_eq. exact (F_deriv p hp _ hb). }
  pose proof (derive_pt_recip_interv_decr (F p) (Finv p) lo hi b order
    span dec ok reg inv ltac:(rewrite dg; pose proof (DF_negative p hp _ hb); lra)) as eq.
  rewrite (dg (reg (Finv p b)
    (derive_pt_recip_interv_prelim1_1_decr (F p) (Finv p) lo hi b
      order span dec ok inv))) in eq.
  exact (derive_pt_eq_1 _ _ _ _ eq).
Qed.

Lemma Finv_cont p (hp:(2<=p)%nat) b : continuity_pt (Finv p) b.
Proof.
  apply derivable_continuous_pt. exists (1/DF p (Finv p b)). exact (Finv_deriv p hp b).
Qed.

Lemma DF_cont p k (hk:0<k) : continuity_pt (DF p) k.
Proof.
  assert (ci:continuity_pt id k) by (apply derivable_continuous_pt,derivable_pt_id).
  apply (continuity_pt_scal (fun x=>1/(x*x)+x^(2*p-2))).
  apply (continuity_pt_plus (fun x=>1/(x*x)) (fun x=>x^(2*p-2))).
  - apply (continuity_pt_div (fct_cte 1) (mult_fct id id)).
    + apply continuity_pt_const. intros a b. reflexivity.
    + apply continuity_pt_mult; assumption.
    + unfold mult_fct,id. nra.
  - apply derivable_continuous_pt. eexists. apply derivable_pt_lim_pow.
Qed.

Lemma Finv_deriv_cont p (hp:(2<=p)%nat) b :
    continuity_pt (fun y=>1/DF p (Finv p y)) b.
Proof.
  apply (continuity_pt_div (fct_cte 1) (comp (DF p) (Finv p))).
  - apply continuity_pt_const. intros a c. reflexivity.
  - apply continuity_pt_comp; [apply Finv_cont|apply DF_cont,Finv_pos]; exact hp.
  - unfold comp. pose proof (DF_negative p hp _ (Finv_pos p hp b)). lra.
Qed.
