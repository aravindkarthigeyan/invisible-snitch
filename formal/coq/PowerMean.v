(** Riemann integral and order properties of the power means. *)
From Coq Require Import Reals Psatz Field Classical_Prop FunctionalExtensionality.
From Snitch Require Export AverageDef.
Local Open Scope R_scope.

Lemma int01_value g (h : continuity g) (p : Riemann_integrable g 0 1) :
    int01 g = RiemannInt p.
Proof.
  unfold int01. destruct (ClassicalDedekindReals.sig_not_dec _);
  [apply RiemannInt_P5|contradiction].
Qed.

Lemma int01_ftc f g (d : forall t, derivable_pt_lim f t (g t))
    (c : continuity g) :
    int01 g = f 1 - f 0.
Proof.
  assert (df : derivable f) by (intro t; exists (g t); apply d).
  assert (E : derive f df = g).
  { apply functional_extensionality. intro t. apply derive_pt_eq_0, d. }
  assert (C : continuity (derive f df)) by now rewrite E.
  rewrite <- E.
  exact (eq_trans (int01_value _ C (RiemannInt_P32 (@mkC1 f df C) 0 1))
        (@FTC_Riemann (@mkC1 f df C) 0 1 _)).
Qed.

Lemma int01_linear f g k (u : continuity f) (v : continuity g) :
   int01 (fun t => f t + k * g t) = int01 f + k * int01 g.
Proof.
  pose (a := @RiemannInt_P6 f 0 1 Rlt_0_1 (fun t _ => u t)).
  pose (b := @RiemannInt_P6 g 0 1 Rlt_0_1 (fun t _ => v t)).
  pose (c := RiemannInt_P10 k a b).
  assert (C : continuity (fun t => f t + k*g t)).
  { intro t. exact (continuity_pt_plus _ _ _ (u t) (continuity_pt_scal _ k _ (v t))). }
  rewrite (int01_value _ u a), (int01_value _ v b), (int01_value _ C c).
  apply RiemannInt_P13.
Qed.

Lemma int01_mono f g (u : continuity f) (v : continuity g)
    (h : forall t, 0 <= t <= 1 -> f t <= g t) :
    int01 f <= int01 g.
Proof.
  rewrite (int01_value _ u (@RiemannInt_P6 f 0 1 Rlt_0_1 (fun t _ => u t))),
          (int01_value _ v (@RiemannInt_P6 g 0 1 Rlt_0_1 (fun t _ => v t))).
  apply RiemannInt_P19; [lra|intros; apply h; lra].
Qed.

Lemma pm_const_c (k:R) : continuity (fun _ : R => k).
Proof. intros t. apply continuity_pt_const. intros x y. reflexivity. Qed.

Lemma pm_plus_c (f g:R->R) (hf:continuity f) (hg:continuity g) :
    continuity (fun t=>f t + g t).
Proof. intro t. exact (continuity_pt_plus _ _ _ (hf t) (hg t)). Qed.

Lemma pm_minus_c (f g:R->R) (hf:continuity f) (hg:continuity g) :
    continuity (fun t=>f t - g t).
Proof. intro t. exact (continuity_pt_minus _ _ _ (hf t) (hg t)). Qed.

Lemma pm_mult_c (f g:R->R) (hf:continuity f) (hg:continuity g) :
    continuity (fun t=>f t * g t).
Proof. intro t. exact (continuity_pt_mult _ _ _ (hf t) (hg t)). Qed.

Lemma pm_pow_c n : continuity (fun t=>t^n).
Proof. apply derivable_continuous, derivable_pow. Qed.

Lemma pm_id_c : continuity (fun t : R => t).
Proof. apply derivable_continuous, derivable_id. Qed.

Lemma density_c j : continuity (density j).
Proof. unfold density. apply pm_mult_c; [apply pm_const_c|apply pm_pow_c]. Qed.

Lemma density_D j t : derivable_pt_lim (fun s => s^(S j)) t (density j t).
Proof. exact (derivable_pt_lim_pow t (S j)). Qed.

Lemma density_one j : int01 (density j) = 1.
Proof.
  rewrite (int01_ftc _ _ (density_D j) (density_c j)).
  rewrite pow1. cbn [pow]. ring.
Qed.

Lemma pm_const j (k:R) : powerMean j (fun _ => k) = k.
Proof.
  unfold powerMean.
  rewrite (int01_ftc (fun t => t^(S j)*k)).
  - rewrite pow1. cbn [pow]. ring.
  - intros t. pose proof (derivable_pt_lim_mult _ _ _ _ _
       (density_D j t) (derivable_pt_lim_const k t)) as D.
    rewrite Rmult_0_r, Rplus_0_r in D. exact D.
  - apply pm_mult_c; [apply density_c|apply pm_const_c].
Qed.

Lemma pm_ext j (f g:R->R) (e:forall t, f t = g t) :
    powerMean j f = powerMean j g.
Proof. now rewrite (functional_extensionality _ _ e). Qed.

Lemma pm_linear j f g k (cf : continuity f) (cg : continuity g) :
   powerMean j (fun t => f t + k*g t) = powerMean j f + k*powerMean j g.
Proof.
  unfold powerMean.
  rewrite <- (int01_linear _ _ k (pm_mult_c _ _ (density_c j) cf)
            (pm_mult_c _ _ (density_c j) cg)).
  f_equal. apply functional_extensionality; intro t; ring.
Qed.

Lemma pm_scale j g k (cg : continuity g) :
  powerMean j (fun t => k*g t) = k*powerMean j g.
Proof.
  pose proof (pm_linear j _ _ k (pm_const_c 0) cg) as L.
  rewrite pm_const, Rplus_0_l in L. rewrite <- L. apply pm_ext. intro t. ring.
Qed.

Lemma pm_add j f g (cf : continuity f) (cg : continuity g) :
  powerMean j (fun t=>f t + g t) = powerMean j f + powerMean j g.
Proof.
  pose proof (pm_linear j _ _ 1 cf cg) as L.
  rewrite Rmult_1_l in L. rewrite <- L. apply pm_ext. intro t. ring.
Qed.

Lemma pm_sub j f g (cf : continuity f) (cg : continuity g) :
  powerMean j (fun t=>f t - g t) = powerMean j f - powerMean j g.
Proof.
  pose proof (pm_linear j _ _ (-1) cf cg) as L.
  replace (powerMean j f - powerMean j g) with
      (powerMean j f + -1 * powerMean j g) by ring.
  rewrite <- L. apply pm_ext. intro t. ring.
Qed.

Lemma pm_mono j f g (cf : continuity f) (cg : continuity g)
    (h : forall t, 0 <= t <= 1 -> f t <= g t) :
    powerMean j f <= powerMean j g.
Proof.
  apply int01_mono.
  - exact (pm_mult_c _ _ (density_c j) cf).
  - exact (pm_mult_c _ _ (density_c j) cg).
  - intros t ht. apply Rmult_le_compat_l; [|now apply h].
    unfold density. apply Rmult_le_pos; [apply pos_INR|apply pow_le; lra].
Qed.

Lemma pm_bound j f K (cf : continuity f)
    (h : forall t, 0 <= t <= 1 -> Rabs (f t) <= K) :
    Rabs (powerMean j f) <= K.
Proof.
  assert (L : forall t, 0 <= t <= 1 -> -K <= f t <= K).
  { intros t ht. specialize (h t ht). unfold Rabs in h. destruct Rcase_abs; lra. }
  pose proof (pm_mono j _ _ (pm_const_c (-K)) cf (fun t ht => proj1 (L t ht))) as A.
  pose proof (pm_mono j _ _ cf (pm_const_c K) (fun t ht => proj2 (L t ht))) as B.
  rewrite pm_const in A,B. apply Rabs_le. lra.
Qed.

Lemma pm_near j f g K (cf : continuity f) (cg : continuity g)
    (h : forall t, 0 <= t <= 1 -> Rabs (f t-g t) <= K) :
    Rabs (powerMean j f-powerMean j g) <= K.
Proof.
  rewrite <- (pm_sub _ _ _ cf cg).
  exact (pm_bound _ _ _ (pm_minus_c _ _ cf cg) h).
Qed.

Lemma int01_scale f k (cf : continuity f) :
   int01 (fun t=>k*f t) = k*int01 f.
Proof.
  assert (Z : int01 (fun _=>0) = 0).
  { rewrite (int01_value _ (pm_const_c 0) (RiemannInt_P14 0 1 0)).
    transitivity (0*(1-0)). exact (@RiemannInt_P15 0 1 0 _). ring. }
  pose proof (int01_linear _ _ k (pm_const_c 0) cf) as L.
  rewrite Z, Rplus_0_l in L. rewrite <- L. f_equal. apply functional_extensionality.
  intro t; ring.
Qed.

Lemma pm_shift j f (cf:continuity f) :
  powerMean j (fun t=>t*f t) = INR(S j)/INR(S(S j))*powerMean (S j) f.
Proof.
  unfold powerMean. rewrite <- (int01_scale _ _ (pm_mult_c _ _ (density_c (S j)) cf)).
  f_equal. apply functional_extensionality. intro t. unfold density.
  change (INR (S j) * t^j * (t * f t) =
    INR(S j)/INR(S(S j)) * (INR (S(S j)) * (t*t^j) * f t)).
  field. apply Rgt_not_eq. apply lt_0_INR. lia.
Qed.


(** Local fundamental theorem. No differentiability is needed beyond
    the closed integration interval. *)
Lemma int01_ftc_on f g (d : forall t, 0<=t<=1 -> derivable_pt_lim f t (g t))
    (c : continuity g) :
    int01 g = f 1 - f 0.
Proof.
  pose (h := Rlt_le _ _ Rlt_0_1).
  pose (p := @FTC_P1 g 0 1 h (fun t _ => c t)).
  pose (P := @primitive g 0 1 h p).
  assert (dP : forall t, 0<=t<=1 -> derivable_pt_lim P t (g t)).
  { exact (fun t => @RiemannInt_P28 g 0 1 t h (fun s _ => c s)). }
  rewrite (int01_value _ c (@RiemannInt_P6 g 0 1 Rlt_0_1 (fun t _=>c t))).
  rewrite (@RiemannInt_P20 g 0 1 h p _). fold P.
  destruct (MVT_cor2 (f-P)%F (fun s=>g s-g s) 0 1 Rlt_0_1
    (fun s hs=>derivable_pt_lim_minus _ _ _ _ _ (d s hs) (dP s hs)))
      as [t [E _]]. unfold minus_fct in E. lra.
Qed.

Lemma pm_local_primitive (f:R->R) l r (lr:l<=r) (cf : continuity f) :
  exists F, forall t, l<=t<=r -> derivable_pt_lim F t (f t).
Proof.
  exists (@primitive f l r lr (@FTC_P1 f l r lr (fun t _=>cf t))).
  exact (fun t => @RiemannInt_P28 f l r t lr (fun s _ => cf s)).
Qed.

(** Differentiating a parameter-dependent mean when all integrands
    and their derivatives are continuous and difference quotients
    approximate the derivative uniformly in the averaging variable. *)
Lemma pm_deriv j (f:R->R->R) (g:R->R) x
    (cf : forall y, continuity (f y)) (cg:continuity g)
    (d : forall e:R, 0 < e -> exists r:R, 0 < r /\
      forall h, h<>0 -> Rabs h<r -> forall t, 0<=t<=1 ->
      Rabs ((f (x+h) t - f x t)/h - g t) <= e) :
    derivable_pt_lim (fun y=>powerMean j (f y)) x (powerMean j g).
Proof.
  intros e he. destruct (d (e/2) ltac:(lra)) as [r [rp D]].
  exists (mkposreal _ rp). intros h hn hr.
  pose proof (pm_minus_c _ _ (cf (x+h)) (cf x)) as C.
  pose proof (pm_near j _ _ (e/2)
     (pm_mult_c _ _ (pm_const_c (/h)) C) cg) as M.
  specialize (M ltac:(intros t ht; specialize (D h hn hr t ht); unfold Rdiv in D; rewrite Rmult_comm in D; exact D)).
  cbv beta in M. rewrite (pm_scale _ _ _ C), (pm_sub _ _ _ (cf (x+h)) (cf x)) in M.
  rewrite Rmult_comm in M. apply Rle_lt_trans with (e/2); [exact M|lra].
Qed.
