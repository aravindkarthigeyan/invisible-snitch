(** Extension across the two time endpoints. Reflection is slowed
    outside [0,3/2] so that every reflected argument stays inside.
    Thus no off-window estimates or derivatives are required. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Joint Geometry.
Local Open Scope R_scope.

Definition tc (a:R) := Rmax 0 (Rmin a (3/2)).
Definition warp (u:R) := u/(1+Rabs u).
Definition rate_warp (u:R) := 1/((1+Rabs u)*(1+Rabs u)).
Definition reflected (a:R) := tc a - warp (a-tc a).
Definition te (f:Field) : Field := fun x a=>2*f x (tc a)-f x (reflected a).
Definition te_t (g:Field) : Field :=
  fun x a=>g x (reflected a)*rate_warp (a-tc a).

Lemma tc_in a (ha:window a) : tc a=a.
Proof. unfold tc. unfold window in ha. rewrite Rmin_left, Rmax_right; lra. Qed.

Lemma reflected_in a (ha:window a) : reflected a=a.
Proof.
  unfold reflected, warp. rewrite tc_in by assumption.
  rewrite Rminus_diag, Rabs_R0. field.
Qed.

Lemma te_preserves f x a (ha:window a): te f x a=f x a.
Proof. unfold te. rewrite tc_in, reflected_in by assumption. ring. Qed.

Lemma te_t_preserves g x a (ha:window a): te_t g x a=g x a.
Proof.
  unfold te_t, rate_warp. rewrite reflected_in, tc_in by assumption.
  rewrite Rminus_diag, Rabs_R0. field.
Qed.

Lemma warp_sign u (hu:u<>0) :
  (0<u -> 0<warp u<1) /\ (u<0 -> -1<warp u<0).
Proof.
  unfold warp. pose proof (Rabs_pos u).
  assert (heq : (u/(1+Rabs u))*(1+Rabs u)=u) by (field; lra).
  pose proof (Rle_abs u). pose proof (Rle_abs (-u)) as h. rewrite Rabs_Ropp in h.
  split; intros; split; apply Rmult_lt_reg_r with (1+Rabs u); nra.
Qed.

Lemma tc_out a (ha:a<0 \/ 3/2<a) :
    a-tc a<>0 /\ 0<reflected a<3/2 /\
    exists l r, l<a<r /\ forall b, l<b<r -> tc b=tc a.
Proof.
  unfold reflected. destruct ha as [hl|hr].
  - assert (eq:tc a=0) by (unfold tc; rewrite Rmin_left, Rmax_left; lra).
    rewrite eq. pose proof (proj2 (warp_sign (a-0) ltac:(lra)) ltac:(lra)).
    split; [lra|]. split; [lra|]. exists (a-1),0. split; [lra|].
    intros b hb. unfold tc. rewrite Rmin_left, Rmax_left; lra.
  - assert (eq:tc a=3/2) by (unfold tc; rewrite Rmin_right, Rmax_right; lra).
    rewrite eq. pose proof (proj1 (warp_sign (a-3/2) ltac:(lra)) ltac:(lra)).
    split; [lra|]. split; [lra|]. exists (3/2),(a+1). split; [lra|].
    intros b hb. unfold tc. rewrite Rmin_right, Rmax_right; lra.
Qed.

Lemma tc_cont : continuity tc.
Proof.
  intros x eps he. exists eps. split; [exact he|]. intros y [_ hy].
  change (Rabs(y-x)<eps) in hy. change (Rabs(tc y-tc x)<eps).
  destruct (Rabs_def2 _ _ hy).
  apply Rabs_def1; unfold tc, Rmax, Rmin; repeat destruct Rle_dec; lra.
Qed.

Lemma warp_cont : continuity warp.
Proof.
  intro x. apply (continuity_pt_div id (fun u=>1+Rabs u)).
  - apply derivable_continuous_pt,derivable_pt_id.
  - apply (continuity_pt_plus (fct_cte 1) Rabs).
    + apply continuity_pt_const. intros y z; reflexivity.
    + intros eps heps. exists eps. split; [assumption|].
      intros y [_ hy]. exact (Rle_lt_trans _ _ _ (Rabs_triang_inv2 y x) hy).
  - pose proof (Rabs_pos x). lra.
Qed.

Lemma tc_jc : JC (fun _ a=>tc a).
Proof. exact (jc_comp _ _ jc_a (fun x a=>tc_cont a)). Qed.

Lemma reflected_jc : JC (fun _ a=>reflected a).
Proof.
  exact (jc_sub _ _ tc_jc (jc_comp _ warp (jc_sub _ _ jc_a tc_jc)
      (fun x a=>warp_cont _))).
Qed.

Lemma te_jc f (hf:JC f) : JC (te f).
Proof.
  exact (jc_sub _ _ (jc_scale 2 _ (jc_map _ _ _ hf jc_x tc_jc))
                 (jc_map _ _ _ hf jc_x reflected_jc)).
Qed.

Lemma te_t_jc g (hg:JC g) : JC (te_t g).
Proof.
  assert (ca : continuity Rabs).
  { intros x eps heps. exists eps. split; [assumption|].
    intros y [_ hy]. exact (Rle_lt_trans _ _ _ (Rabs_triang_inv2 y x) hy). }
  pose proof (jc_add _ _ (jc_const 1)
    (jc_comp _ Rabs (jc_sub _ _ jc_a tc_jc) (fun _ _=>ca _))) as c.
  exact (jc_mul _ _ (jc_map _ _ _ hg jc_x reflected_jc)
    (jc_div _ _ (jc_const 1) (jc_mul _ _ c c)
       (fun x a=>ltac:(pose proof (Rabs_pos (a-tc a)); nra)))).
Qed.

Lemma warp_D u (hu:u<>0) : derivable_pt_lim warp u (rate_warp u).
Proof.
  unfold rate_warp. destruct (Rdichotomy _ _ hu) as [hl|hr].
  - rewrite Rabs_left by lra.
    apply (derivable_pt_lim_locally_ext (fun t=>t/(1-t)) _ u (u-1) 0);
      [lra|intros z hz; unfold warp; rewrite Rabs_left by lra; reflexivity|].
    pose proof (derivable_pt_lim_div _ _ _ _ _ (derivable_pt_lim_id u)
      (derivable_pt_lim_minus _ _ _ _ _
        (derivable_pt_lim_const 1 u) (derivable_pt_lim_id u))
        ltac:(unfold minus_fct,id,fct_cte; lra)) as dh.
    unfold minus_fct, id, fct_cte, Rsqr in dh.
    replace (1*(1-u) - (0-1)*u) with 1 in dh by ring. exact dh.
  - rewrite Rabs_right by lra.
    apply (derivable_pt_lim_locally_ext (fun t=>t/(1+t)) _ u 0 (u+1));
      [lra|intros z hz; unfold warp; rewrite Rabs_right by lra; reflexivity|].
    pose proof (derivable_pt_lim_div _ _ _ _ _ (derivable_pt_lim_id u)
      (derivable_pt_lim_plus _ _ _ _ _
        (derivable_pt_lim_const 1 u) (derivable_pt_lim_id u))
        ltac:(unfold plus_fct,id,fct_cte; lra)) as dh.
    unfold plus_fct, id, fct_cte, Rsqr in dh.
    replace (1*(1+u) - (0+1)*u) with 1 in dh by ring. exact dh.
Qed.

Lemma te_space f df (hd:HasX f df) : HasX (te f) (te df).
Proof.
  intros x a. exact (derivable_pt_lim_minus _ _ _ _ _
      (derivable_pt_lim_scal _ 2 _ _ (hd x (tc a))) (hd x (reflected a))).
Qed.

Lemma te_time_off f g
    (he:forall x a,0<a<3/2 -> derivable_pt_lim (f x) a (g x a))
    x a (h0:a<>0) (h1:a<>3/2) : derivable_pt_lim (te f x) a (te_t g x a).
Proof.
  destruct (Rlt_dec 0 a) as [h|h].
  1: destruct (Rlt_dec a (3/2)) as [h'|h'].
  { rewrite te_t_preserves by (unfold window; lra).
    apply (derivable_pt_lim_locally_ext (f x) _ _ 0 (3/2)).
    + lra.
    + intros y hy. symmetry. apply te_preserves. unfold window. lra.
    + apply he. lra. }
  all: destruct (tc_out a ltac:(lra)) as [hn [hr [l [r [hs hlocal]]]]].
  all: apply (derivable_pt_lim_locally_ext (fun b=>2*f x (tc a)
                   - f x (tc a-warp (b-tc a))) _ a l r);
       [exact hs|intros b hb; unfold te,reflected; rewrite (hlocal b hb); reflexivity|].
  all: pose proof (derivable_pt_lim_minus _ _ _ _ _
       (derivable_pt_lim_const (tc a) a)
       (derivable_pt_lim_comp (id-fct_cte (tc a))%F warp a (1-0) _
          (derivable_pt_lim_minus _ _ _ _ _
             (derivable_pt_lim_id a) (derivable_pt_lim_const (tc a) a))
          (warp_D _ hn))) as dr.
  all: pose proof (derivable_pt_lim_minus _ _ _ _ _
       (derivable_pt_lim_const (2*f x (tc a)) a)
       (derivable_pt_lim_comp _ (f x) _ _ _ dr (he x _ hr))) as dt.
  all: unfold te_t; replace (g x (reflected a)*rate_warp (a-tc a))
       with (0 - g x (reflected a)*(0 - rate_warp (a-tc a)*(1-0))) by ring; exact dt.
Qed.

(** Recover a missing derivative at a seam by taking a secant to a
    nearby point, then applying the MVT strictly between its endpoints. *)
Lemma seam_D (f g:R->R) (a:R)
    (ha:a=0 \/ a=3/2) (cf:continuity f) (cg:continuity g)
    (hd:forall x:R, x<>0 -> x<>3/2 -> derivable_pt_lim f x (g x)) :
    derivable_pt_lim f a (g a).
Proof.
  intros eps he. destruct (cg a eps he) as [d [hpos hb]].
  exists (mkposreal (Rmin 1 d) (Rmin_pos 1 d ltac:(lra) hpos)).
  intros h hn hsmall. change (Rabs h < Rmin 1 d) in hsmall.
  pose proof (Rmin_l 1 d). pose proof (Rmin_r 1 d).
  destruct (Rabs_def2 _ _ hsmall).
  assert (hs : exists x, x<>a /\ Rabs(x-a)<d /\ f (a+h) - f a = g x*h).
  { destruct (Rdichotomy h 0 hn) as [hl|hr].
    - destruct (interval_slope f g (a+h) a ltac:(lra)
        (fun t _ => cf t) (fun t ht => hd t ltac:(lra) ltac:(lra)))
        as [x [hx eq]]. exists x. split; [lra|]. split.
      + rewrite Rabs_left by lra. lra.
      + nra.
    - destruct (interval_slope f g a (a+h) ltac:(lra)
        (fun t _ => cf t) (fun t ht => hd t ltac:(lra) ltac:(lra)))
        as [x [hx eq]]. exists x. split; [lra|]. split.
      + rewrite Rabs_right by lra. lra.
      + nra. }
  destruct hs as [x [hx [hxd eq]]].
  rewrite eq. replace (g x*h/h) with (g x) by (field; assumption).
  exact (hb x (conj (conj I (not_eq_sym hx)) hxd)).
Qed.

Lemma jc_section (f:Field) (cf:JC f) x : continuity (f x).
Proof.
  intros a eps he. destruct (cf x a eps he) as [d [hd hb]].
  exists d. split; [exact hd|]. intros b [_ ha].
  exact (hb x b ltac:(rewrite Rminus_diag,Rabs_R0; lra) ha).
Qed.

Lemma te_time f g (cf:JC f) (cg:JC g)
    (he:forall x a,0<a<3/2 -> derivable_pt_lim (f x) a (g x a)) :
    HasT (te f) (te_t g).
Proof.
  intros x a. destruct (Req_dec a 0), (Req_dec a (3/2)).
  4: apply (te_time_off f g he x a); assumption.
  all: exact (seam_D _ _ a ltac:(lra) (jc_section _ (te_jc f cf) x)
            (jc_section _ (te_t_jc g cg) x) (te_time_off f g he x)).
Qed.

Theorem time_extend (f g:Field) (m:R) (hf:Reg m f) (hg:JC g)
    (he:forall x a,0<a<3/2 -> derivable_pt_lim (f x) a (g x a)) :
    exists F:Field, Reg m F /\ GT F /\
      (forall x a, window a -> F x a=f x a /\ Dt F x a=g x a).
Proof.
  destruct hf as [[cf [df cdf]] [bf [bdf lf]]].
  pose proof (te_space _ _ df) as hx. pose proof (te_time _ _ cf hg he) as ht.
  assert (ex : Dx (te f)=te (Dx f)).
  { apply functional_extensionality. intro x. apply functional_extensionality.
    intro a. exact (diff_eq _ _ _ (hx x a)). }
  assert (et : Dt (te f)=te_t g).
  { apply functional_extensionality. intro x. apply functional_extensionality.
    intro a. exact (diff_eq _ _ _ (ht x a)). }
  exists (te f). split.
  - unfold Reg, GX. rewrite ex. split.
    + exact (conj (te_jc f cf) (conj hx (te_jc _ cdf))).
    + split.
      * intros x a ha. rewrite te_preserves by assumption. exact (bf x a ha).
      * split.
        -- intros x a ha. rewrite te_preserves by assumption. exact (bdf x a ha).
        -- intros x y a ha. rewrite !te_preserves by assumption. exact (lf x y a ha).
  - split.
    + unfold GT. rewrite et. exact (conj ht (te_t_jc _ hg)).
    + intros x a ha. rewrite et, te_preserves, te_t_preserves by assumption.
      split; reflexivity.
Qed.

