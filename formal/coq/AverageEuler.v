(** The weighted primitive formula does not require a derivative
    of the field. In particular it applies to a continuous time partial. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export AverageCore.
Local Open Scope R_scope.

Definition primitive_density (j:nat) (f:Field) (a y:R) :=
    INR (S j) * (y-a)^j * f y a.

Lemma primitive_density_cont j f a (hf:JC f) :
  continuity (primitive_density j f a).
Proof.
  assert (cy : continuity (fun t => (t-a)^j)).
  { intros t. exact (continuity_pt_comp _ _ _
       (pm_minus_c _ _ pm_id_c (pm_const_c a) t) (pm_pow_c j _)). }
  assert (cf : continuity (fun t=> f t a)).
  { intro t. exact (jc_path _ _ _ _ hf (pm_id_c t) (pm_const_c _ t)). }
  exact (pm_mult_c _ _ (pm_mult_c _ _ (pm_const_c _) cy) cf).
Qed.

Lemma mix_deriv y a t :
    derivable_pt_lim (mix y a) t (y-a).
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _
       (derivable_pt_lim_const a t)
       (derivable_pt_lim_mult _ _ _ _ _ (derivable_pt_lim_id t)
             (derivable_pt_lim_const (y-a) t))) as D.
  unfold id, fct_cte in D. replace (0+(1*(y-a)+t*0)) with (y-a) in D by ring.
  exact D.
Qed.

Lemma avg_primitive j f (hf:JC f) a y l r F
    (da : l<=a<=r) (dy : l<=y<=r)
    (d : forall u, l<=u<=r -> derivable_pt_lim F u (primitive_density j f a u)) :
  (y-a)^(S j)*avg j f y a = F y-F a.
Proof.
  unfold avg, powerMean.
  pose proof (pm_mult_c _ _ (density_c j) (trace_cont _ hf y a)) as C.
  rewrite <- (int01_scale _ _ C).
  rewrite (int01_ftc_on (fun t=> F (mix y a t))).
  - unfold mix. replace (a+1*(y-a)) with y by ring.
    replace (a+0*(y-a)) with a by ring. reflexivity.
  - intros t ht. assert (b : l<=mix y a t<=r).
    { unfold mix. destruct (Rle_dec a y); nra. }
    pose proof (derivable_pt_lim_comp _ _ _ _ _ (mix_deriv y a t)
        (d _ b)) as D.
    replace ((y-a)^(S j)*(density j t*traceF f y a t)) with
        (primitive_density j f a (mix y a t)*(y-a)).
    + exact D.
    + unfold primitive_density, mix, traceF, density.
      replace (a+t*(y-a)-a) with (t*(y-a)) by ring.
      rewrite Rpow_mult_distr. cbn [pow]. ring.
  - exact (pm_mult_c _ _ (pm_const_c _) C).
Qed.

Lemma anchor_power_deriv j x a :
   derivable_pt_lim (fun y=>(y-a)^(S j)) x (INR (S j)*(x-a)^j).
Proof.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id x)
       (derivable_pt_lim_const a x)) as D.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ D (derivable_pt_lim_pow _ (S j))) as E.
  rewrite Rminus_0_r, Rmult_1_r in E. exact E.
Qed.

Theorem avg_euler_cont j f (hf:JC f) x a (hne:x<>a) :
  derivable_pt_lim (fun y=>avg j f y a) x
                   (INR (S j)*(f x a-avg j f x a)/(x-a)).
Proof.
  pose (r := Rabs(x-a)). assert (rp : 0<r) by (unfold r; apply Rabs_pos_lt; lra).
  pose (l := a-3*r). pose (u := a+3*r).
  assert (la:l<=a<=u) by (unfold l,u; lra).
  assert (bd:forall y, x-r<y<x+r -> l<=y<=u /\ y<>a).
  { intros y hy. unfold l,u,r in *. unfold Rabs in *. destruct Rcase_abs; lra. }
  assert (lx : l<=x<=u) by exact (proj1 (bd x ltac:(lra))).
  destruct (pm_local_primitive _ l u ltac:(lra)
      (primitive_density_cont j f a hf)) as [F D].
  assert (neq : forall y:R, y<>a -> (y-a)^(S j)<>0).
  { intros y n. apply pow_nonzero; lra. }
  eapply (derivable_pt_lim_locally_ext (fun y=>(F y-F a)/(y-a)^(S j)) _
    x (x-r) (x+r)); [lra| |].
  - intros y hy. destruct (bd y hy) as [ly n].
    rewrite <- (avg_primitive j f hf a y l u F la ly D).
    field; auto.
  - pose proof (derivable_pt_lim_div _ _ _ _ _
      (derivable_pt_lim_minus _ _ _ _ _ (D x lx)
         (derivable_pt_lim_const (F a) x))
      (anchor_power_deriv j x a) (neq _ hne)) as A.
    unfold minus_fct, fct_cte in A.
    rewrite <- (avg_primitive j f hf a x l u F la lx D) in A.
    replace (INR (S j)*(f x a-avg j f x a)/(x-a)) with
      (((primitive_density j f a x-0)*(x-a)^(S j) -
         INR (S j)*(x-a)^j*((x-a)^(S j)*avg j f x a))/Rsqr ((x-a)^(S j))).
    + exact A.
    + unfold primitive_density, Rsqr. cbn [pow].
      field. repeat split; try lra; apply pow_nonzero; lra.
Qed.
