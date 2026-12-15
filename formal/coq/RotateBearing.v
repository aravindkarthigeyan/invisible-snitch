(** Shift a narrow half-angle interval into the positive chart.
    The direction at -b may be auxiliary. No minimizer is required. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export StereoDef Similarity JetBounds.
Local Open Scope R_scope.

Definition shifted_t (b t:R) := (t+b)/(1-b*t).
Definition turn_cos (b:R) := (1-b*b)/(1+b*b).
Definition turn_sin (b:R) := -(2*b)/(1+b*b).

Theorem turn_unit b : turn_cos b*turn_cos b+turn_sin b*turn_sin b=1.
Proof. unfold turn_cos,turn_sin. field; nra. Qed.

Lemma shifted_denom b t (hb:0<b<=1/4) (ht:Rabs t<=b) :
    3/4<=1-b*t<=5/4.
Proof.
  pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as h. rewrite Rabs_Ropp in h.
  split; nra.
Qed.

Theorem turn_stereo b t r (hb:0<b<=1/4) (ht:Rabs t<=b) :
    stereo t r=similarity 1 (turn_cos b) (turn_sin b) (stereo (shifted_t b t) r).
Proof.
  pose proof (shifted_denom _ _ hb ht).
  unfold stereo,similarity. cbn [fst snd].
  unfold shifted_t,turn_cos,turn_sin.
  assert (e:0<(1-b*t)*(1-b*t)+(t+b)*(t+b)) by nra.
  assert (e':0<1+b*b+t*t+b*b*t*t) by nra.
  f_equal; field; repeat split; nra.
Qed.

Theorem shifted_t_range b t (hb:0<b<=1/4) (ht:Rabs t<=b) :
    0<=shifted_t b t<=3*b.
Proof.
  pose proof (shifted_denom _ _ hb ht).
  pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as h. rewrite Rabs_Ropp in h.
  assert (eq:shifted_t b t*(1-b*t)=t+b) by (unfold shifted_t;field;lra).
  split;apply (Rmult_le_reg_r (1-b*t));nra.
Qed.

Theorem shifted_t_gap b t u (hb:0<b<=1/4) (ht:Rabs t<=b) (hu:Rabs u<=b)
    (h:t<=u) : (u-t)/2<=shifted_t b u-shifted_t b t.
Proof.
  pose proof (shifted_denom _ _ hb ht). pose proof (shifted_denom _ _ hb hu).
  set (D:=(1-b*t)*(1-b*u)).
  assert (hd:0<D<=2) by (unfold D;split;nra).
  apply (Rmult_le_reg_r D); [lra|].
  replace ((shifted_t b u-shifted_t b t)*D) with ((1+b*b)*(u-t))
    by (unfold shifted_t,D;field;lra).
  pose proof (Rmult_le_compat_r (u-t) D 2 ltac:(lra) (proj2 hd)).
  pose proof (Rmult_le_pos (b*b) (u-t) ltac:(nra) ltac:(lra)). nra.
Qed.

Theorem shifted_t_deriv b f x v (hb:0<b<=1/4) (ht:Rabs(f x)<=b)
    (df:derivable_pt_lim f x v) :
    exists k, 1/2<=k /\ derivable_pt_lim (fun z=>shifted_t b (f z)) x (k*v).
Proof.
  pose proof (shifted_denom _ _ hb ht).
  set (D:=1-b*f x).
  assert (pd:0<D*D<=2) by (unfold D;split;nra).
  exists ((1+b*b)/(D*D)). split.
  - apply (Rmult_le_reg_r (D*D)); [lra|].
    replace ((1+b*b)/(D*D)*(D*D)) with (1+b*b) by (field;nra). nra.
  - pose proof (derivable_pt_lim_plus _ _ _ _ _ df (derivable_pt_lim_const b x)) as dn.
    pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const 1 x)
      (derivable_pt_lim_scal _ b _ _ df)) as dd.
    pose proof (derivable_pt_lim_div _ _ _ _ _ dn dd
      ltac:(change (1-b*f x<>0);lra)) as h.
    unfold plus_fct,minus_fct,mult_real_fct,div_fct,fct_cte,Rsqr in h.
    replace ((1+b*b)/(D*D)*v) with
      (((v+0)*(1-b*f x)-(0-b*v)*(f x+b))/((1-b*f x)*(1-b*f x)))
       by (unfold D;field;lra).
    exact h.
Qed.

Theorem shifted_t_smooth j b K f (hb:0<b<=1/4) (hf:Small j K f)
    (bound:forall x,0<=x<=1->Rabs(f x)<=b) :
    exists L,Small j L (fun x=>shifted_t b (f x)).
Proof.
  pose proof (sm_nonneg _ _ _ hf).
  pose proof (sm_sum _ _ _ _ _ hf (small_constant j _ b (Rle_refl _))) as num.
  pose proof (sm_diff _ _ _ _ _ (small_constant j 1 1 ltac:(rewrite Rabs_R1;lra))
      (sm_scale j K b f hf)) as den.
  rewrite Rabs_right in den by lra.
  destruct (sm_recip j (1+b*K) (3/4) ltac:(nra) ltac:(lra)) as [L [_ inv]].
  eexists. exact (sm_prod _ _ _ _ _ num (inv _ den
      (fun x hx=>proj1 (shifted_denom _ _ hb (bound x hx))))).
Qed.
