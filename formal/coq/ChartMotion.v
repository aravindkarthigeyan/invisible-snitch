(** Contact coordinates during a rightward run, equation (2) of the
    manuscript. The chart parameter k is positive. Its derivative
    comes from differentiating the inverse of F on the positive ray. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model.
Local Open Scope R_scope.

Definition cx (p:nat) (s k:R) := s*(1/k - k^(2*p-1))/2.
Definition cy (p:nat) (s k:R) := s*k^(p-1).
Definition chartTarget (p:nat) (s:R) (k:R->R) : Path :=
  fun t => (t + cx p s (k t), cy p s (k t)).
Definition straight : Path := fun t => (t,0).

(** Derivatives in the scalar chart parameter, before composition
    with time. These formulas also give continuity for arbitrary p. *)
Lemma cx_derivative (p:nat) (s r:R) (hr:0<r) :
    derivable_pt_lim (cx p s) r
      (s*(-1/(r*r) - INR (2*p-1)*r^(2*p-2))/2).
Proof.
  pose proof (derivable_pt_lim_div (fct_cte 1) id r 0 1
    (derivable_pt_lim_const 1 r) (derivable_pt_lim_id r) ltac:(unfold id; lra)) as hi.
  unfold fct_cte, id, Rsqr in hi.
  replace (0*r - 1*1) with (-1) in hi by ring.
  pose proof (derivable_pt_lim_pow r (2*p-1)) as hpow.
  replace (Nat.pred (2*p-1)) with (2*p-2)%nat in hpow by lia.
  exact (derivable_pt_lim_div_scal _ _ _ 2
    (derivable_pt_lim_scal _ s _ _ (derivable_pt_lim_minus _ _ _ _ _ hi hpow))).
Qed.

Lemma cy_derivative (p:nat) (s r:R) :
    derivable_pt_lim (cy p s) r (s*(INR (p-1)*r^(p-2))).
Proof.
  pose proof (derivable_pt_lim_pow r (p-1)) as hpow.
  replace (Nat.pred (p-1)) with (p-2)%nat in hpow by lia.
  exact (derivable_pt_lim_scal _ s _ _ hpow).
Qed.

Theorem chart_continuous (p:nat) (s:R) (k:R->R) (t:R)
    (hk:0<k t) (hc:continuity_pt k t) :
    ContinuousAt (chartTarget p s k) t.
Proof.
  split.
  - exact (continuity_pt_plus _ _ _
      (cont_d id t _ (derivable_pt_lim_id t))
      (continuity_pt_comp k (cx p s) t hc
         (cont_d _ _ _ (cx_derivative p s _ hk)))).
  - exact (continuity_pt_comp k (cy p s) t hc
      (cont_d _ _ _ (cy_derivative p s _))).
Qed.

Lemma chart_velocity (p:nat) (s:R) (k:R->R) (t d:R)
    (hk:0<k t) (hd:derivable_pt_lim k t d) :
    Velocity (chartTarget p s k) t
      (1 + s*(-1/(k t*k t)-INR (2*p-1)*(k t)^(2*p-2))/2*d)
      (s*(INR (p-1)*(k t)^(p-2))*d).
Proof.
  split.
  - exact (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_id t)
      (derivable_pt_lim_comp _ _ _ _ _ hd (cx_derivative p s _ hk))).
  - exact (derivable_pt_lim_comp _ _ _ _ _ hd (cy_derivative p s _)).
Qed.

(** The Euclidean range matches the positive branch of (2). *)
Lemma contact_powers (p:nat) (r:R) (hp:(2<=p)%nat) :
    r^(2*p-1)=r*r^(2*p-2) /\
    r^(2*p-2)=r^(p-1)*r^(p-1) /\
    r^(p-1)=r*r^(p-2).
Proof.
  repeat split.
  - replace (2*p-1)%nat with (S (2*p-2)) by lia. reflexivity.
  - rewrite <- pow_add. f_equal. lia.
  - replace (p-1)%nat with (S (p-2)) by lia. reflexivity.
Qed.

Theorem chart_length (p:nat) (s r:R) (hp:(2<=p)%nat) (hs:0<s) (hr:0<r) :
    length (cx p s r) (cy p s r) = s*(1/r + r^(2*p-1))/2.
Proof.
  destruct (contact_powers p r hp) as [h1 [h2 _]].
  unfold length, length2, cx, cy.
  rewrite h1,h2.
  replace (s*(1/r-r*(r^(p-1)*r^(p-1)))/2 *
           (s*(1/r-r*(r^(p-1)*r^(p-1)))/2) + s*r^(p-1)*(s*r^(p-1)))
    with (Rsqr (s*(1/r + r*(r^(p-1)*r^(p-1)))/2))
    by (unfold Rsqr; field; lra).
  apply sqrt_Rsqr.
  assert (0 < 1/r) by (apply Rdiv_lt_0_compat; lra).
  assert (0 <= r * (r^(p-1)*r^(p-1)))
    by (apply Rmult_le_pos; [lra|apply Rle_0_sqr]).
  nra.
Qed.

Lemma chart_separated (p:nat) (s:R) (k:R->R) (t:R)
    (hs:0<s) (hk:0<k t) : chartTarget p s k t <> straight t.
Proof.
  intros he. pose proof (f_equal (@snd R R) he) as hy.
  change (s*(k t)^(p-1)=0) in hy.
  pose proof (pow_lt _ (p-1) hk). nra.
Qed.

(** Elementary algebra of the inverse derivative. All divisions are
    by nonzero reals under the stated sign conditions. *)
Lemma chart_inverse_rate (P s r A:R)
    (hP:1<P) (hs:0<s) (hr:0<r) (hA:0<A) :
    (-(1-((P-1)/P)^2)/s) *
      (1 / (-(2*P-1)/(2*P)*(1/(r*r)+A))) =
    2*r^2 / (P*s*(1+r^2*A)).
Proof.
  assert (0 < 1+r^2*A) by
      (pose proof (Rmult_lt_0_compat (r^2) A ltac:(nra) hA); lra).
  field. repeat split; nra.
Qed.

Lemma contact_algebra (P s r A y:R)
    (hP:1<P) (hs:0<s) (hr:0<r) (hA:0<A) :
    let d := 2*r^2 / (P*s*(1+r^2*A)) in
    let V := (P-1)/P in
    let rho := s*(1/r+r*A)/2 in
    1 + s*(-1/(r*r)-(2*P-1)*A)/2*d =
        V*(s*(1/r-r*A)/2)/rho /\
    s*((P-1)*y)*d = V*(s*(r*y))/rho.
Proof.
  cbv zeta.
  assert (0 < 1+r^2*A) by
      (pose proof (Rmult_lt_0_compat (r^2) A ltac:(nra) hA); lra).
  split; field; repeat split; nra.
Qed.

Theorem chart_motion (p:nat) (s:R) (k:R->R) (t:R)
    (hp:(2<=p)%nat) (hs:0<s) (hk:0<k t)
    (hd:derivable_pt_lim k t
      ( (-(1-((INR p-1)/INR p)^2)/s) *
        (1 / (-(2*INR p-1)/(2*INR p)*(1/(k t*k t)+(k t)^(2*p-2)))) )) :
    Outward ((INR p-1)/INR p) straight (chartTarget p s k) t.
Proof.
  pose proof (lt_1_INR p hp) as hP.
  pose proof (pow_lt (k t) (2*p-2) hk) as hA.
  rewrite (chart_inverse_rate _ _ _ _ hP hs hk hA) in hd.
  pose proof (chart_velocity p s k t _ hk hd) as h.
  assert (e1 : INR (2*p-1) = 2*INR p-1).
  { rewrite minus_INR by lia. rewrite mult_INR.
    change ((1+1)*INR p-1=2*INR p-1). ring. }
  assert (e2 : INR (p-1)=INR p-1).
  { rewrite minus_INR by lia. reflexivity. }
  rewrite e1,e2 in h.
  destruct (contact_algebra (INR p) s (k t) ((k t)^(2*p-2))
     ((k t)^(p-2)) hP hs hk hA) as [ex ey].
  rewrite ex, ey in h.
  unfold Outward. cbv zeta.
  replace (X (chartTarget p s k) t - X straight t) with (cx p s (k t))
    by (unfold X, chartTarget, straight; simpl fst; ring).
  replace (Y (chartTarget p s k) t - Y straight t) with (cy p s (k t))
    by (unfold Y, chartTarget, straight; simpl snd; ring).
  rewrite chart_length by assumption.
  unfold cx, cy.
  destruct (contact_powers p (k t) hp) as [h1 [_ h2]].
  rewrite h1, h2. exact h.
Qed.

