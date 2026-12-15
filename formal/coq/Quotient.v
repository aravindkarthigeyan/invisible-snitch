(* The product-division lemma of curves.tex, lines 565--575.
   Real functions are defined on R. Derivative and norm hypotheses are
   required only at points of the stated closed interval. The anchor
   is interior for the C2 argument, as it is for I = [-1,3].

   Write S_U for the continuous secant U(x)/(x-a) and
   D_U = U' - S_U. At and away from the anchor we prove
     (UW/(x-a))'  = U'W' - D_U D_W
     (UW/(x-a))'' = U'' S_W + S_U W'' + 2 D_U D_W/(x-a).
   The second identity only needs |D_U| <= ||U''|| * |x-a|;
   no second derivative of either secant is required. *)
From Coq Require Import Reals Psatz Field.
Open Scope R_scope.

Definition vanishing_secant (a : R) (u du : R -> R) (x : R) :=
  if Req_EM_T x a then du a else u x / (x-a).
Definition secant_error (a : R) (u du : R -> R) (x : R) :=
  du x - vanishing_secant a u du x.
Definition quotient_product (a : R) (u w : R -> R) (x : R) :=
  u x * w x / (x-a).
Definition quotient_first (a : R) (u du w dw : R -> R) (x : R) :=
  du x * dw x - secant_error a u du x * secant_error a w dw x.
Definition quotient_second (a : R) (u du ddu w dw ddw : R -> R) (x : R) :=
  ddu x * vanishing_secant a w dw x + vanishing_secant a u du x * ddw x
  + 2 * quotient_product a (secant_error a u du) (secant_error a w dw) x.

Lemma vanishing_secant_at a u du : vanishing_secant a u du a = du a.
Proof. unfold vanishing_secant; destruct Req_EM_T; congruence. Qed.

Lemma secant_error_at a u du : secant_error a u du a = 0.
Proof. unfold secant_error. rewrite vanishing_secant_at. ring. Qed.

Lemma vanishing_secant_off a u du x (h : x <> a) :
    vanishing_secant a u du x = u x / (x-a).
Proof. unfold vanishing_secant; destruct Req_EM_T; congruence. Qed.

Lemma quotient_zero a u w : quotient_product a u w a = 0.
Proof. unfold quotient_product, Rdiv. rewrite Rminus_diag_eq, Rinv_0; ring. Qed.

Lemma anchor_shift a x :
    derivable_pt_lim (fun y => y-a) x 1.
Proof.
  pose proof (derivable_pt_lim_minus id (fct_cte a) x 1 0
    (derivable_pt_lim_id x) (derivable_pt_lim_const a x)) as H.
  rewrite Rminus_0_r in H. exact H.
Qed.

Lemma vanishing_secant_derivative a u du x
    (hx : x <> a) (hd : derivable_pt_lim u x (du x)) :
    derivable_pt_lim (vanishing_secant a u du) x (secant_error a u du x/(x-a)).
Proof.
  eapply (derivable_pt_lim_locally_ext (u / (fun y => (y-a)%R))%F _
    x (x-Rabs (x-a)) (x+Rabs (x-a))).
  - pose proof (Rabs_pos_lt (x-a) ltac:(lra)). lra.
  - intros z Hz. symmetry. apply vanishing_secant_off.
    destruct (Rle_dec a x).
    + rewrite Rabs_right in Hz by lra. lra.
    + rewrite Rabs_left in Hz by lra. lra.
  - pose proof (derivable_pt_lim_div u (fun y => y-a) x (du x) 1 hd
      (anchor_shift a x) ltac:(lra)) as H.
    unfold secant_error. rewrite vanishing_secant_off by assumption.
    replace ((du x - u x / (x-a)) / (x-a))
      with ((du x*(x-a)-1*u x)/Rsqr (x-a)) by (unfold Rsqr; field; lra).
    exact H.
Qed.

Lemma vanishing_secant_cont a u du x (hu : u a = 0)
    (hd : derivable_pt_lim u x (du x)) :
    continuity_pt (vanishing_secant a u du) x.
Proof.
  destruct (Req_EM_T x a) as [->|hx].
  - intros eps he. destruct (hd eps he) as [r Hr].
    exists r. split; [apply cond_pos|].
    intros y [[_ hy] hyr]. change R in y.
    change (Rabs (y-a) < r) in hyr.
    change (Rabs (vanishing_secant a u du y - vanishing_secant a u du a) < eps).
    rewrite vanishing_secant_at, vanishing_secant_off by auto.
    specialize (Hr (y-a) ltac:(lra) hyr).
    replace (a+(y-a)) with y in Hr by ring.
    rewrite hu, Rminus_0_r in Hr. exact Hr.
  - apply derivable_continuous_pt.
    eexists. exact (vanishing_secant_derivative a u du x hx hd).
Qed.

Lemma quotient_derivative a u du w dw x (hu : u a = 0) (hw : w a = 0)
    (hu' : derivable_pt_lim u x (du x))
    (hw' : derivable_pt_lim w x (dw x)) :
    derivable_pt_lim (quotient_product a u w) x (quotient_first a u du w dw x).
Proof.
  destruct (Req_EM_T x a) as [->|hx].
  - pose proof (continuity_pt_mult _ _ a (vanishing_secant_cont a u du a hu hu')
      (vanishing_secant_cont a w dw a hw hw')) as H.
    intros eps he. destruct (H eps he) as [r [hr Hr]].
    exists (mkposreal r hr). intros h hn hsmall.
    specialize (Hr (a+h) ltac:(split; [split; [exact I|lra]|];
      change (Rabs (a+h-a) < r); replace (a+h-a) with h by ring; exact hsmall)).
    change (Rabs (vanishing_secant a u du (a+h)*vanishing_secant a w dw (a+h)
        - vanishing_secant a u du a*vanishing_secant a w dw a) < eps) in Hr.
    rewrite !vanishing_secant_at, !vanishing_secant_off in Hr by lra.
    unfold quotient_first. rewrite !secant_error_at, quotient_zero.
    unfold quotient_product.
    replace (a+h-a) with h in * by ring.
    replace ((u (a+h)*w (a+h)/h-0)/h - (du a * dw a - 0*0))
      with (u (a+h)/h * (w (a+h)/h) - du a*dw a) by (field; lra).
    exact Hr.
  - pose proof (derivable_pt_lim_div (u*w)%F (fun y => y-a) x
      (du x*w x + u x*dw x) 1
      (derivable_pt_lim_mult u w x _ _ hu' hw') (anchor_shift a x)
      ltac:(lra)) as H.
    replace (quotient_first a u du w dw x)
      with (((du x*w x+u x*dw x)*(x-a)-1*(u x*w x))/Rsqr (x-a)).
    + exact H.
    + unfold quotient_first, secant_error, Rsqr.
      rewrite !vanishing_secant_off by assumption. field; lra.
Qed.

(* Norms at every point of a closed interval. Each derivative is
   represented by an explicit function and certified as a limit. *)
Definition bounded_C1 (l r K : R) (u du : R -> R) :=
  forall x:R, l <= x <= r -> derivable_pt_lim u x (du x) /\
  continuity_pt du x /\ Rabs (u x) <= K /\ Rabs (du x) <= K.
Definition bounded_C2 (l r K : R) (u du ddu : R -> R) :=
  bounded_C1 l r K u du /\ bounded_C1 l r K du ddu.


Lemma secant_mvt l r K a u du x
    (hf : bounded_C1 l r K u du) (hu : u a = 0)
    (ha : l <= a <= r) (hx : l <= x <= r) :
    exists c:R, l <= c <= r /\ Rabs (x-c) <= Rabs (x-a) /\
      vanishing_secant a u du x = du c.
Proof.
  destruct (Rtotal_order x a) as [H|[->|H]].
  - destruct (MVT_cor2 u du x a H
      (fun c hc => proj1 (hf c ltac:(lra)))) as [c [He Hc]].
    exists c. split; [lra|]. split.
    + rewrite !Rabs_left by lra. lra.
    + rewrite vanishing_secant_off by lra.
      rewrite hu in He.
      replace (u x) with (du c * (x-a)) by nra. field; lra.
  - exists a. split; [lra|]. split; [lra| apply vanishing_secant_at].
  - destruct (MVT_cor2 u du a x H
      (fun c hc => proj1 (hf c ltac:(lra)))) as [c [He Hc]].
    exists c. split; [lra|]. split.
    + rewrite !Rabs_right by lra. lra.
    + rewrite vanishing_secant_off by lra. rewrite hu, Rminus_0_r in He.
      rewrite He. field; lra.
Qed.

Lemma secant_bound l r K a u du x
    (hf : bounded_C1 l r K u du) (hu : u a = 0)
    (ha : l <= a <= r) (hx : l <= x <= r) :
    Rabs (vanishing_secant a u du x) <= K.
Proof.
  destruct (secant_mvt l r K a u du x hf hu ha hx) as [c [hc [_ He]]].
  rewrite He. exact (proj2 (proj2 (proj2 (hf c hc)))).
Qed.

Lemma secant_rem_bound l r K a u du ddu x
    (hf : bounded_C2 l r K u du ddu) (hu : u a = 0)
    (ha : l <= a <= r) (hx : l <= x <= r) :
    Rabs (secant_error a u du x) <= K*Rabs (x-a).
Proof.
  destruct hf as [hf hd].
  destruct (secant_mvt l r K a u du x hf hu ha hx) as [c [hc [he He]]].
  unfold secant_error. rewrite He.
  destruct (MVT_abs du ddu c x) as [y [H Ho]].
  - intros y Hy. unfold Rmin,Rmax in Hy.
    exact (proj1 (hd y ltac:(repeat destruct Rle_dec; lra))).
  - assert (hy : l <= y <= r).
    { unfold Rmin, Rmax in Ho. repeat destruct Rle_dec; lra. }
    rewrite H. apply Rmult_le_compat; try apply Rabs_pos.
    + exact (proj2 (proj2 (proj2 (hd y hy)))).
    + exact he.
Qed.

Lemma secant_error_cont a u du x (hu : u a = 0)
    (hu' : derivable_pt_lim u x (du x)) (hcont : continuity_pt du x) :
    continuity_pt (secant_error a u du) x.
Proof.
  exact (continuity_pt_minus _ _ x hcont (vanishing_secant_cont a u du x hu hu')).
Qed.

Lemma secant_rem_coarse l r K a u du x
    (hf : bounded_C1 l r K u du) (hu : u a = 0)
    (ha : l <= a <= r) (hx : l <= x <= r) :
    Rabs (secant_error a u du x) <= 2*K.
Proof.
  pose proof (secant_bound l r K a u du x hf hu ha hx).
  pose proof (proj2 (proj2 (proj2 (hf x hx)))).
  unfold secant_error, Rminus.
  eapply Rle_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp. lra.
Qed.

Theorem quotient_C1 l r A B a u du w dw
    (ha : l <= a <= r) (hu : u a = 0) (hw : w a = 0)
    (hU : bounded_C1 l r A u du) (hW : bounded_C1 l r B w dw) :
    bounded_C1 l r (5*A*B) (quotient_product a u w) (quotient_first a u du w dw).
Proof.
  intros x hx.
  destruct (hU x hx) as [hdu [cu [Bu Bdu]]].
  destruct (hW x hx) as [hdw [cw [Bw Bdw]]].
  split; [exact (quotient_derivative a u du w dw x hu hw hdu hdw)|].
  split.
  - exact (continuity_pt_minus _ _ x (continuity_pt_mult _ _ x cu cw)
      (continuity_pt_mult _ _ x (secant_error_cont a u du x hu hdu cu)
                                (secant_error_cont a w dw x hw hdw cw))).
  - assert (HA : 0 <= A) by (pose proof (Rabs_pos (u x)); lra).
    assert (HB : 0 <= B) by (pose proof (Rabs_pos (w x)); lra).
    split.
    + replace (quotient_product a u w x) with (u x * vanishing_secant a w dw x).
      * rewrite Rabs_mult.
        apply Rle_trans with (A*B); [|nra].
        apply Rmult_le_compat; try apply Rabs_pos; [assumption|].
        exact (secant_bound l r B a w dw x hW hw ha hx).
      * destruct (Req_EM_T x a) as [->|hn].
        -- rewrite hu, quotient_zero. ring.
        -- rewrite vanishing_secant_off by assumption.
           unfold quotient_product, Rdiv. ring.
    + unfold quotient_first, Rminus.
      eapply Rle_trans; [apply Rabs_triang|].
      rewrite Rabs_Ropp, !Rabs_mult.
      replace (5*A*B) with (A*B+(2*A)*(2*B)) by ring.
      apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos;
        try assumption.
      * exact (secant_rem_coarse l r A a u du x hU hu ha hx).
      * exact (secant_rem_coarse l r B a w dw x hW hw ha hx).
Qed.

(* If one vanishing factor has a linear bound, the quotient tends to
   zero at the anchor whenever the other factor is continuous there. *)
Lemma quotient_linear a u w x A
    (hx : Rabs (u x) <= A * Rabs (x-a)) :
    Rabs (quotient_product a u w x) <= A * Rabs (w x) \/ x = a.
Proof.
  destruct (Req_EM_T x a) as [->|hn]; [right; reflexivity|left].
  assert (hp : 0 < Rabs (x-a)) by (apply Rabs_pos_lt; lra).
  apply (Rmult_le_reg_r _ _ _ hp).
  rewrite <- Rabs_mult.
  replace (quotient_product a u w x * (x-a)) with (u x*w x)
    by (unfold quotient_product; field; lra).
  rewrite Rabs_mult.
  replace (A*Rabs (w x)*Rabs (x-a)) with ((A*Rabs (x-a))*Rabs (w x)) by ring.
  apply Rmult_le_compat_r; [apply Rabs_pos | exact hx].
Qed.

Lemma quotient_linear_bound a u w x A (hA : 0 <= A)
    (hx : Rabs (u x) <= A * Rabs (x-a)) :
    Rabs (quotient_product a u w x) <= A * Rabs (w x).
Proof.
  destruct (quotient_linear a u w x A hx) as [h| ->]; [exact h|].
  rewrite quotient_zero, Rabs_R0. apply Rmult_le_pos; [assumption|apply Rabs_pos].
Qed.

Lemma quotient_linear_cont l r a A u w (ha : l < a < r)
    (hA : 0 <= A) (hw : w a = 0) (hc : continuity_pt w a)
    (h : forall x:R, l <= x <= r -> Rabs (u x) <= A * Rabs (x-a)) :
    continuity_pt (quotient_product a u w) a.
Proof.
  intros eps heps.
  assert (hE : 0 < eps/(A+1)) by (apply Rdiv_lt_0_compat; lra).
  destruct (hc _ hE) as [d [hd Hd]].
  exists (Rmin d (Rmin (a-l) (r-a))). split.
  - unfold Rmin. repeat destruct Rle_dec; lra.
  - intros y [Hy hsmall]. change R in y.
    change (Rabs (y-a) < Rmin d (Rmin (a-l) (r-a))) in hsmall.
    assert (hy : Rabs (y-a) < d /\ Rabs (y-a) < a-l /\ Rabs (y-a) < r-a).
    { unfold Rmin in hsmall. repeat destruct Rle_dec; lra. }
    pose proof (Rabs_def2 _ _ (proj1 (proj2 hy))).
    pose proof (Rabs_def2 _ _ (proj2 (proj2 hy))).
    specialize (Hd y (conj Hy (proj1 hy))).
    change (Rabs (w y - w a) < eps/(A+1)) in Hd.
    rewrite hw, Rminus_0_r in Hd.
    change (Rabs (quotient_product a u w y-quotient_product a u w a) < eps).
    rewrite quotient_zero, Rminus_0_r.
    eapply Rle_lt_trans; [apply (quotient_linear_bound _ _ _ _ A hA (h y ltac:(lra)))|].
    pose proof (Rmult_lt_compat_r (A+1) _ _ ltac:(lra) Hd) as Hmult.
    replace (eps/(A+1)*(A+1)) with eps in Hmult by (field; lra).
    pose proof (Rabs_pos (w y)). nra.
Qed.

Lemma vanishing_product_deriv a u w (hu : u a = 0)
    (hc : continuity_pt (quotient_product a u w) a) :
    derivable_pt_lim (u*w)%F a 0.
Proof.
  intros eps heps. destruct (hc eps heps) as [r [hr Hr]].
  exists (mkposreal r hr). intros h hn hsmall.
  specialize (Hr (a+h) ltac:(split; [split; [exact I|lra]|];
    change (Rabs (a+h-a) < r); replace (a+h-a) with h by ring; exact hsmall)).
  change (Rabs (quotient_product a u w (a+h)-quotient_product a u w a) < eps) in Hr.
  rewrite quotient_zero in Hr.
  unfold quotient_product in Hr. replace (a+h-a) with h in Hr by ring.
  unfold mult_fct. rewrite hu, Rmult_0_l, !Rminus_0_r. rewrite Rminus_0_r in Hr. exact Hr.
Qed.

Lemma quotient_second_deriv a u du ddu w dw ddw x
    (hdu : derivable_pt_lim u x (du x)) (hddu : derivable_pt_lim du x (ddu x))
    (hdw : derivable_pt_lim w x (dw x)) (hddw : derivable_pt_lim dw x (ddw x))
    (hc : x = a -> continuity_pt
      (quotient_product a (secant_error a u du) (secant_error a w dw)) a) :
    derivable_pt_lim (quotient_first a u du w dw) x
      (quotient_second a u du ddu w dw ddw x).
Proof.
  pose proof (derivable_pt_lim_mult du dw x (ddu x) (ddw x) hddu hddw) as H1.
  destruct (Req_EM_T x a) as [->|hx].
  - pose proof (vanishing_product_deriv a _ _ (secant_error_at a u du)
      (hc eq_refl)) as H2.
    unfold quotient_second. rewrite !vanishing_secant_at, quotient_zero.
    replace (ddu a*dw a+du a*ddw a + 2*0)
      with (ddu a*dw a+du a*ddw a - 0) by ring.
    exact (derivable_pt_lim_minus _ _ a _ _ H1 H2).
  - pose proof (derivable_pt_lim_minus _ _ x _ _ hddu
        (vanishing_secant_derivative a u du x hx hdu)) as Hu.
    pose proof (derivable_pt_lim_minus _ _ x _ _ hddw
        (vanishing_secant_derivative a w dw x hx hdw)) as Hw.
    pose proof (derivable_pt_lim_mult _ _ x _ _ Hu Hw) as H2.
    pose proof (derivable_pt_lim_minus _ _ x _ _ H1 H2) as H.
    unfold minus_fct, mult_fct in H.
    match type of H with
    | derivable_pt_lim _ _ ?v => replace (quotient_second a u du ddu w dw ddw x) with v
    end.
    + exact H.
    + unfold quotient_second, quotient_product, secant_error.
      field; lra.
Qed.

Theorem quotient_C2 l r A B a u du ddu w dw ddw
    (ha : l < a < r) (hu : u a = 0) (hw : w a = 0)
    (hU : bounded_C2 l r A u du ddu) (hW : bounded_C2 l r B w dw ddw) :
    bounded_C2 l r (6*A*B) (quotient_product a u w)
      (quotient_first a u du w dw) (quotient_second a u du ddu w dw ddw).
Proof.
  assert (ha' : l <= a <= r) by lra.
  pose proof (quotient_C1 l r A B a u du w dw ha' hu hw (proj1 hU) (proj1 hW)) as H1.
  assert (HA : 0 <= A).
  { pose proof (Rabs_pos (u a)). pose proof (proj1 hU a ha'). lra. }
  assert (HB : 0 <= B).
  { pose proof (Rabs_pos (w a)). pose proof (proj1 hW a ha'). lra. }
  assert (HK : 5*A*B <= 6*A*B) by nra.
  assert (hanchor : continuity_pt
    (quotient_product a (secant_error a u du) (secant_error a w dw)) a).
  { destruct (proj1 hW a ha') as [hdw [cdw _]].
    apply (quotient_linear_cont l r a A); try assumption.
    - apply secant_error_at.
    - exact (secant_error_cont a w dw a hw hdw cdw).
    - intros y hy. exact (secant_rem_bound l r A a u du ddu y hU hu ha' hy). }
  split.
  - intros x hx. destruct (H1 x hx) as [h1 [h2 [h3 h4]]].
    split; [exact h1|]. split; [exact h2 | split; lra].
  - intros x hx.
    destruct (proj1 hU x hx) as [hdu [cdu _]].
    destruct (proj1 hW x hx) as [hdw [cdw _]].
    destruct (proj2 hU x hx) as [hddu [cddu [_ Bddu]]].
    destruct (proj2 hW x hx) as [hddw [cddw [_ Bddw]]].
    split.
    + apply quotient_second_deriv; try assumption. intros. exact hanchor.
    + split.
      * assert (Hc : continuity_pt
          (quotient_product a (secant_error a u du) (secant_error a w dw)) x).
        { destruct (Req_EM_T x a) as [->|hn]; [exact hanchor|].
          refine (continuity_pt_div _ (fun y => y-a) x
            (continuity_pt_mult _ _ x (secant_error_cont a u du x hu hdu cdu)
              (secant_error_cont a w dw x hw hdw cdw)) _ _).
          - apply derivable_continuous_pt. exists 1. apply anchor_shift.
          - lra. }
        assert (ct : continuity_pt (fct_cte 2) x).
        { apply derivable_continuous_pt. exists 0. apply derivable_pt_lim_const. }
        exact (continuity_pt_plus _ _ x
          (continuity_pt_plus _ _ x
            (continuity_pt_mult _ _ x cddu (vanishing_secant_cont a w dw x hw hdw))
            (continuity_pt_mult _ _ x (vanishing_secant_cont a u du x hu hdu) cddw))
          (continuity_pt_mult _ _ x ct Hc)).
      * split.
        -- pose proof (proj2 (proj2 (proj2 (H1 x hx)))). lra.
        -- unfold quotient_second.
           eapply Rle_trans; [apply Rabs_triang|].
           apply Rle_trans with ((A*B+A*B) + 2*(A*(2*B))); [|right; ring].
           apply Rplus_le_compat.
           ++ eapply Rle_trans; [apply Rabs_triang|].
              rewrite !Rabs_mult.
              apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos;
                try assumption.
              ** exact (secant_bound l r B a w dw x (proj1 hW) hw ha' hx).
              ** exact (secant_bound l r A a u du x (proj1 hU) hu ha' hx).
           ++ rewrite Rabs_mult, (Rabs_right 2) by lra.
              apply Rmult_le_compat_l; [lra|].
              eapply Rle_trans.
              ** apply (quotient_linear_bound _ _ _ _ A HA).
                 exact (secant_rem_bound l r A a u du ddu x hU hu ha' hx).
              ** apply Rmult_le_compat_l; [exact HA|].
                 exact (secant_rem_coarse l r B a w dw x (proj1 hW) hw ha' hx).
Qed.
