(** Inverse of the contact coordinate in equation (2), curves.tex.
    On a compact subinterval [a,1] of the positive axis we also obtain
    a uniform lower bound for |F'| and continuity of the clamped inverse
    at both endpoints. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
Open Scope R_scope.

Definition F (p:nat) (k:R) :=
  ((2*INR p-1)/k - k^(2*p-1))/(2*INR p).
Definition DF (p:nat) (k:R) :=
  -(2*INR p-1)/(2*INR p)*(1/(k*k) + k^(2*p-2)).

Lemma F_p_lower (p:nat) (hp:(2<=p)%nat) : 2 <= INR p.
Proof. pose proof (le_INR _ _ hp). simpl in H. lra. Qed.

Theorem F_deriv (p:nat) (hp:(2<=p)%nat) (k:R) (hk:0<k) :
  derivable_pt_lim (F p) k (DF p k).
Proof.
  pose proof (F_p_lower p hp).
  pose proof (derivable_pt_lim_div (fct_cte (2*INR p-1)) id k 0 1
     (derivable_pt_lim_const _ _) (derivable_pt_lim_id k)
     ltac:(unfold id; lra)) as d1.
  pose proof (derivable_pt_lim_pow k (2*p-1)) as d2.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ d1 d2) as d.
  pose proof (derivable_pt_lim_div_scal _ _ _ (2*INR p) d) as dd.
  replace (Nat.pred (2*p-1)) with (2*p-2)%nat in dd by lia.
  rewrite minus_INR, mult_INR in dd by lia.
  replace (INR 2) with 2 in dd by (simpl; ring).
  replace (INR 1) with 1 in dd by reflexivity.
  unfold Rsqr, id, fct_cte in dd.
  unfold DF.
  replace (-(2*INR p-1)/(2*INR p)*(1/(k*k)+k^(2*p-2)))
    with (((0*k-1*(2*INR p-1))/(k*k) -
        (2*INR p - 1)*k^(2*p-2))/(2*INR p)) by (field; lra).
  exact dd.
Qed.

Lemma DF_negative (p:nat) (hp:(2<=p)%nat) (k:R) (hk:0<k) :
    DF p k < 0.
Proof.
  pose proof (F_p_lower p hp). unfold DF.
  assert (left : -(2*INR p-1)/(2*INR p) < 0).
  { apply Rmult_lt_reg_r with (r:=2*INR p); [lra|].
    replace ((-(2*INR p-1)/(2*INR p))*(2*INR p))
       with (-(2*INR p-1)) by (field; lra). lra. }
  assert (right : 0 < 1/(k*k)+k^(2*p-2)).
  { pose proof (pow_lt k (2*p-2) hk).
    assert (0 < 1/(k*k)) by (apply Rdiv_lt_0_compat; nra). lra. }
  nra.
Qed.

Theorem F_decr (p:nat) (hp:(2<=p)%nat) (a b:R) (hab:0<a<b) :
    F p b < F p a.
Proof.
  destruct (MVT_cor2 (F p) (DF p) a b (proj2 hab)
    (fun k hk => F_deriv p hp k ltac:(lra))) as [k [eq range]].
  pose proof (DF_negative p hp k ltac:(lra)). nra.
Qed.

Lemma DF_bound (p:nat) (hp:(2<=p)%nat) (k:R) (hk:0<k<=1) :
    DF p k <= -(1/2).
Proof.
  pose proof (F_p_lower p hp). unfold DF.
  assert (left : -(2*INR p-1)/(2*INR p) <= -(1/2)).
  { apply Rmult_le_reg_r with (r:=2*INR p); [lra|].
    replace ((-(2*INR p-1)/(2*INR p))*(2*INR p))
       with (-(2*INR p-1)) by (field; lra). lra. }
  assert (right : 1 <= 1/(k*k)+k^(2*p-2)).
  { pose proof (pow_lt k (2*p-2) (proj1 hk)).
    pose proof (Rinv_le_contravar (k*k) 1 ltac:(nra) ltac:(nra)).
    rewrite Rinv_1 in H1. unfold Rdiv. lra. }
  nra.
Qed.

Lemma F_bound (p:nat) (hp:(2<=p)%nat) (a b:R)
    (ha:0<a) (hab:a<=b) (hb:b<=1) :
    b-a <= 2*(F p a-F p b).
Proof.
  destruct hab as [lt|eq]; [|subst; lra].
  destruct (MVT_cor2 (F p) (DF p) a b lt
    (fun k hk => F_deriv p hp k ltac:(lra))) as [k [eq range]].
  pose proof (DF_bound p hp k ltac:(lra)). nra.
Qed.

Lemma F_abs_bound (p:nat) (hp:(2<=p)%nat) (a b:R)
    (ha:0<a<=1) (hb:0<b<=1) :
    Rabs (b-a) <= 2*Rabs (F p b-F p a).
Proof.
  destruct (Rle_dec a b) as [le|gt].
  - pose proof (F_bound p hp a b (proj1 ha) le (proj2 hb)).
    rewrite Rabs_pos_eq by lra. rewrite Rabs_left1 by lra. lra.
  - pose proof (F_bound p hp b a (proj1 hb) ltac:(lra) (proj2 ha)).
    rewrite Rabs_left1 by lra. rewrite Rabs_pos_eq by lra. lra.
Qed.

Lemma F_clip_bound (lo hi x y:R) (hx:lo<=x<=hi) :
   Rabs (Rmin (Rmax y lo) hi - x) <= Rabs (y-x).
Proof.
  pose proof (Rle_abs (y-x)).
  pose proof (Rle_abs (-(y-x))) as neg. rewrite Rabs_Ropp in neg.
  apply Rabs_le. unfold Rmin, Rmax. repeat destruct Rle_dec; lra.
Qed.

Theorem chart_inverse (p:nat) (hp:(2<=p)%nat) (a:R) (ha:0<a<1) :
  exists g:R->R,
    (forall k:R, a<=k<=1 -> g (F p k)=k) /\
    (forall s:R, F p 1<=s<=F p a ->
         a<=g s<=1 /\ F p (g s)=s /\ continuity_pt g s) /\
    (forall s:R, F p 1<s<F p a ->
         derivable_pt_lim g s (1 / DF p (g s))).
Proof.
  pose proof (F_decr p hp a 1 ha) as ends.
  set (clip := fun s => Rmin (Rmax s (F p 1)) (F p a)).
  assert (span : forall s, F p 1 <= clip s <= F p a).
  { intros s. unfold clip. split; [apply Rmin_glb; [apply Rmax_r|lra]|apply Rmin_r]. }
  assert (fixclip : forall s, F p 1<=s<=F p a -> clip s = s).
  { intros s hs. unfold clip. rewrite Rmax_left,Rmin_left; lra. }
  assert (reg : forall k, a<=k<=1 -> derivable_pt (F p) k).
  { intros k hk. exists (DF p k). apply F_deriv; [exact hp|lra]. }
  assert (negcont : forall k, a<=k<=1 -> continuity_pt (fun x => -F p x) k).
  { intros k hk. apply (continuity_pt_opp (F p)).
    apply derivable_continuous_pt. exact (reg k hk). }
  assert (negspan : forall s, -F p a <= -clip s <= -F p 1).
  { intro s. specialize (span s). lra. }
  pose (witness := fun s => f_interv_is_interv (fun x=> -F p x)
    a 1 (-clip s) (proj2 ha) (negspan s) negcont).
  pose (g := fun s => proj1_sig (witness s)).
  assert (data : forall s, a<=g s<=1 /\ F p (g s)=clip s).
  { intros s. destruct (proj2_sig (witness s)) as [hk eq].
    split; [exact hk|]. unfold g. lra. }
  assert (back : forall s, F p 1<=s<=F p a -> F p (g s)=s).
  { intros s hs. rewrite (proj2 (data s)). apply fixclip,hs. }
  exists g. split.
  - intros k hk.
    pose proof (F_bound p hp a k (proj1 ha) (proj1 hk) (proj2 hk)).
    pose proof (F_bound p hp k 1 ltac:(lra) (proj2 hk) (Rle_refl 1)).
    pose proof (back (F p k) ltac:(lra)) as eq.
    pose proof (proj1 (data (F p k))) as range.
    pose proof (F_abs_bound p hp k (g (F p k)) ltac:(lra) ltac:(lra)) as close.
    rewrite eq in close. replace (F p k - F p k) with 0 in close by ring.
    rewrite Rabs_R0 in close.
    destruct (Req_dec (g (F p k)) k) as [yes|bad]; [exact yes|].
    pose proof (Rabs_pos_lt (g (F p k)-k) ltac:(lra)). lra.
  - split.
    + intros s hs. split; [exact (proj1 (data s))|]. split; [exact (back s hs)|].
      intros eps ep. exists (eps/2). split; [lra|].
      intros y [_ hy]. change (Rabs (y-s)<eps/2) in hy.
      change (Rabs (g y-g s)<eps).
      pose proof (F_clip_bound _ _ s y hs) as clipped.
      change (Rabs (clip y - s) <= Rabs (y-s)) in clipped.
      pose proof (proj1 (data s)) as rs. destruct (data y) as [ry ey].
      pose proof (F_abs_bound p hp (g s) (g y) ltac:(lra) ltac:(lra)) as close.
      rewrite ey, (back s hs) in close. lra.
    + intros s hs.
      assert (dec : forall x y, a<=x -> x<y -> y<=1 -> F p y < F p x).
      { intros. apply F_decr; [exact hp|lra]. }
      assert (ok : forall t, F p 1<=t -> t<=F p a -> a<=g t<=1)
        by (intros; exact (proj1 (data t))).
      assert (inv : forall t, F p 1<=t -> t<=F p a -> comp (F p) g t = id t).
      { intros t ht hu. exact (back t (conj ht hu)). }
      assert (gs : 0 < g s) by (pose proof (proj1 (data s)); lra).
      assert (dg : forall h:derivable_pt (F p) (g s),
                 derive_pt (F p) (g s) h = DF p (g s)).
      { intro h. apply derive_pt_eq. exact (F_deriv p hp (g s) gs). }
      pose proof (derive_pt_recip_interv_decr (F p) g a 1 s (proj2 ha)
        hs dec ok reg inv ltac:(rewrite dg; pose proof (DF_negative p hp _ gs); lra)) as eq.
      rewrite (dg (reg (g s)
        (derive_pt_recip_interv_prelim1_1_decr (F p) g a 1 s
          (proj2 ha) hs dec ok inv))) in eq.
      exact (derive_pt_eq_1 _ _ _ _ eq).
Qed.
