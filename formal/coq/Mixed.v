(** Moving the anchor through the chain of weighted averages.
    This proves the mixed transform relation without swapping high
    order derivatives across the contact diagonal. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Means.
Local Open Scope R_scope.

Lemma mixed_trace_d (f:Field) (hf:GX f) x a t :
  derivable_pt_lim (traceF f x a) t (traceF (Dx f) x a t * (x-a)).
Proof.
  exact (derivable_pt_lim_comp _ (fun z=>f z a) _ _ _
     (mix_deriv x a t) (proj1 (proj2 hf) _ _)).
Qed.

(** Differentiate (j+1) t^j (f-C), where C is the j-th mean of f.
    Its endpoint at t=0 vanishes, even when j=0, by the trace identity. *)
Lemma mixed_aux_algebra j (t w d u v:R)
    (he:t*w*v=INR (S j)*d) :
    INR (S j)*((INR j*t^Nat.pred j)*d + t^j*(u*w-v*w)) =
     w * (density j t * (u - (1 / INR (S j))*v)).
Proof.
  unfold density.
  assert (hn:0<INR (S j)) by (apply lt_0_INR; lia).
  replace (w * (INR (S j)*t^j * (u - (1 / INR (S j))*v)))
    with (w * t^j * (INR (S j)*u-v)) by (field; lra).
  replace (INR (S j)*((INR j*t^Nat.pred j)*d+t^j*(u*w-v*w)))
    with (INR j*t^Nat.pred j*(INR (S j)*d)+INR (S j)*t^j*(u*w-v*w)) by ring.
  rewrite <- he. rewrite S_INR. destruct j.
  - cbn [INR pow]. ring.
  - change (INR (S j)*t^j*(t*w*v)+(INR (S j)+1)*(t*t^j)*(u*w-v*w) =
                 w*(t*t^j)*((INR (S j)+1)*u-v)). ring.
Qed.

Lemma mixed_aux_D j f (hf:GX f) x a t :
    derivable_pt_lim
      (fun s=>INR (S j)*(s^j*(traceF f x a s-traceF (avg j f) x a s))) t
      ((x-a)*(density j t*(traceF (Dx f) x a t -
         (1 / INR (S j))*traceF (Dx (avg j f)) x a t))).
Proof.
  rewrite <- mixed_aux_algebra with
      (d:=traceF f x a t-traceF (avg j f) x a t).
  - exact (derivable_pt_lim_scal _ _ _ _ (derivable_pt_lim_mult _ _ _ _ _
      (derivable_pt_lim_pow _ _)
      (derivable_pt_lim_minus _ _ _ _ _ (mixed_trace_d _ hf x a t)
        (mixed_trace_d _ (avg_gx j f hf) x a t)))).
  - unfold traceF. rewrite <- avg_euler by exact hf.
    replace (a+t*(x-a)-a) with (t*(x-a)) by ring. reflexivity.
Qed.

Theorem avg_dx_correction j f (hf:GX f) x a :
    avg j (Dx f) x a - Dx (avg j f) x a =
    (1 / INR (S j))*avg j (Dx (avg j f)) x a.
Proof.
  pose proof (proj2 (proj2 hf)) as hx.
  pose proof (proj2 (proj2 (avg_gx j f hf))) as hy.
  destruct (Req_dec x a) as [->|hn].
  - rewrite (avg_diag j _ hx), (avg_diag j _ hy), avg_dx by exact hf.
    unfold avgDx. rewrite (avg_diag _ _ hx), (S_INR (S j)).
    pose proof (lt_0_INR (S j) ltac:(lia)). field; lra.
  - pose proof (trace_cont _ hx x a) as u.
    pose proof (trace_cont _ hy x a) as v.
    pose proof (int01_ftc _ _ (mixed_aux_D j f hf x a)
         (pm_mult_c _ _ (pm_const_c _)
           (pm_mult_c _ _ (density_c j)
             (pm_minus_c _ _ u (pm_mult_c _ _ (pm_const_c _) v))))) as E.
    rewrite (int01_scale _ _ (pm_mult_c _ _ (density_c j)
             (pm_minus_c _ _ u (pm_mult_c _ _ (pm_const_c _) v)))) in E.
    fold (powerMean j (fun t=>traceF (Dx f) x a t-
          1/INR (S j)*traceF (Dx (avg j f)) x a t)) in E.
    rewrite (pm_sub _ _ _ u (pm_mult_c _ _ (pm_const_c _) v)),
            (pm_scale _ _ _ v) in E.
    assert (h1:forall F:Field, traceF F x a 1=F x a).
    { intro F. unfold traceF. replace (a+1*(x-a)) with x by ring. reflexivity. }
    assert (h0:forall F:Field, traceF F x a 0=F a a).
    { intro F. unfold traceF. replace (a+0*(x-a)) with a by ring. reflexivity. }
    rewrite !h1, !h0, (avg_diag j _ (proj1 hf)), pow1 in E.
    rewrite Rminus_diag, Rmult_0_r, Rmult_0_r, Rminus_0_r, Rmult_1_l in E.
    rewrite <- (avg_euler j f hf x a) in E.
    apply Rmult_eq_reg_l with (x-a); [|lra].
    unfold avg in *. nra.
Qed.

Lemma avg_dt_correction j f (hx:GX f) (ht:GT f) x a :
    Dt (avg j f) x a =
    avg j (Dt f) x a + (1 / INR (S j))*avg j (Dx (avg j f)) x a.
Proof.
  rewrite avg_dt by assumption. unfold avgDa.
  rewrite <- (avg_dx j _ hx x a). pose proof (avg_dx_correction j f hx x a).
  lra.
Qed.

(** The inner averages supply the same correction at each level.
    No spatial derivative of Dt h occurs in this identity. *)
Theorem mixed_chain k j h (hx:GX h) (ht:GT h) x a :
    Dt (avgs j k h) x a =
      avgs j k (Dt h) x a + INR k / INR (S j)*avg j (Dx (avgs j k h)) x a.
Proof.
  revert j x a. induction k as [|k ih]; intros j x a.
  - cbn [avgs]. change (Dt h x a=Dt h x a+0/INR (S j)*avg j (Dx h) x a).
    unfold Rdiv. ring.
  - cbn [avgs].
    set (F:=avgs (S j) k h). set (G:=avgs (S j) k (Dt h)).
    pose proof (avgs_gx (S j) k h hx) as hF.
    pose proof (avgs_time (S j) k h hx ht) as tF.
    pose proof (avgs_joint (S j) k (Dt h) (proj2 ht)) as cG.
    pose proof (proj2 (proj2 (avg_gx j _ hF))) as cD.
    pose proof (lt_0_INR (S j) ltac:(lia)) as h1.
    pose proof (lt_0_INR (S (S j)) ltac:(lia)) as h2.
    assert (step:Dt F = fun y b=>G y b+INR k/INR(S j)*Dx (avg j F) y b).
    { apply functional_extensionality. intro y. apply functional_extensionality.
      intro b. rewrite (avg_dx j _ hF). unfold avgDx, F, G.
      rewrite (ih (S j) y b). field; lra. }
    rewrite (avg_dt_correction j F hF tF x a), step.
    rewrite (avg_add _ _ _ cG (jc_scale _ _ cD)),
      (avg_scale _ _ _ cD), (S_INR k). unfold F,G. field; lra.
Qed.

Lemma mixed_zero p h (hx:GX h) (ht:GT h) x a :
    (x-a)*Dt (avgs O p h) x a =
      (x-a)*avgs O p (Dt h) x a + INR p*(avgs O p h x a-h a a).
Proof.
  rewrite (mixed_chain p O h hx ht).
  pose proof (avg_ftc _ (avgs_gx O p h hx) x a) as E.
  rewrite (avgs_diag _ _ _ (proj1 hx) a) in E.
  rewrite <- E. replace (INR (S O)) with 1 by reflexivity. field.
Qed.

