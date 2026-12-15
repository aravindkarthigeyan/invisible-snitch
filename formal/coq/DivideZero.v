(** Division by the coordinate in the landing argument of curves.tex.
    On [0,1] a tower of j+1 bounded derivatives gives a divided
    difference with j bounded derivatives, including at zero. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Main Model Initial Average Flatten.
Local Open Scope R_scope.

Definition originMean (m:nat) (d:R->R) (x:R) :=
  avg m (initField d) x 0.

Lemma origin_mean_cont m d (hc:continuity d) : continuity (originMean m d).
Proof.
  intro x. exact (jc_path _ id (fun _=>0) x (avg_joint m _ (init_joint _ hc))
     (pm_id_c x) (pm_const_c _ x)).
Qed.

Lemma origin_mean_bound m d B (hc:continuity d)
    (hb:forall x,0<=x<=1 -> Rabs (d x)<=B) x (hx:0<=x<=1) :
    Rabs (originMean m d x)<=B.
Proof.
  apply (pm_bound _ _ _ (trace_cont _ (init_joint _ hc) x 0)).
  intros t ht. unfold traceF,initField. apply hb. nra.
Qed.

(** The primitive is defined on the entire line by x times the mean.
    The value of its derivative at zero follows from continuity. *)
Lemma origin_primitive d (hc:continuity d) c x :
    derivable_pt_lim (fun y=>c+y*originMean O d y) x (d x).
Proof.
  destruct (Req_dec x 0) as [->|hn].
  - intros e he.
    destruct (origin_mean_cont O d hc 0 e he) as [u [hu close]].
    exists (mkposreal u hu). intros h hh hd.
    specialize (close h ltac:(split; [split; [exact I|congruence]|];
          change (Rabs(h-0)<u); now rewrite Rminus_0_r)).
    change (Rabs(originMean O d h-originMean O d 0)<e) in close.
    replace (originMean O d 0) with (d 0) in close by
      (symmetry; exact (avg_diag O _ (init_joint _ hc) 0)).
    replace ((c+(0+h)*originMean O d (0+h)-(c+0*originMean O d 0))/h)
        with (originMean O d h) by (rewrite Rplus_0_l;field;assumption).
    exact close.
  - pose proof (avg_euler_cont O _ (init_joint _ hc) x 0 hn) as hd.
    pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const c x)
       (derivable_pt_lim_mult id _ _ _ _ (derivable_pt_lim_id x) hd)) as h.
    change (derivable_pt_lim (fun y=>c+y*originMean O d y) x
      (0+(1*originMean O d x + x*(1*(d x-originMean O d x)/(x-0))))) in h.
    replace (0+(1*originMean O d x+x*(1*(d x-originMean O d x)/(x-0))))
        with (d x) in h by (field;lra). exact h.
Qed.

Lemma origin_primitive_agrees f d (hc:continuity d)
    (hd:forall x,0<=x<=1 -> derivable_pt_lim f x (d x)) x (hx:0<=x<=1) :
    f 0+x*originMean O d x=f x.
Proof.
  destruct hx as [[hl|eq] hu]; [|subst;ring].
  assert (hz:forall t,0<=t<=x ->
          derivable_pt_lim (fun y=>f 0+y*originMean O d y-f y) t 0).
  { intros t ht.
    pose proof (derivable_pt_lim_minus _ _ _ _ _
       (origin_primitive _ hc (f 0) t) (hd t ltac:(lra))) as D.
    rewrite Rminus_diag in D. exact D. }
  destruct (MVT_cor2 _ (fun _=>0) 0 x hl hz) as [t [eq _]]. lra.
Qed.

Lemma origin_mean_deriv m f d (hc:continuity d)
    (hd:forall x, derivable_pt_lim f x (d x)) x :
    derivable_pt_lim (originMean m f) x
      (INR(S m)/INR(S(S m))*originMean (S m) d x).
Proof.
  assert (eq:Dx (initField f)=initField d).
  { apply functional_extensionality. intro y.
    apply functional_extensionality. intro a. exact (diff_eq _ _ _ (hd y)). }
  assert (gx:GX (initField f)).
  { unfold GX. rewrite eq. split.
    - apply init_joint. intro y. exact (cont_d _ _ _ (hd y)).
    - split; [intros y a; exact (hd y)|now apply init_joint]. }
  pose proof (avg_has_x m _ gx x 0) as D. rewrite eq in D. exact D.
Qed.

(** Extend the highest derivative by clamping, and recover each lower
    derivative by a primitive. The bounds are needed only on [0,1]. *)
Lemma extend_origin_means j B f (hf:Small j B f) :
    exists g, continuity g /\ (forall x,0<=x<=1 -> g x=f x) /\
    (forall m, Small j B (originMean m g)).
Proof.
  revert f hf. induction j; intros f hf.
  - set (g:=fun x=>f (pin x)).
    assert (cg:continuity g).
    { intro x. apply (continuity_pt_comp pin f).
      - intros e he. exists e. split; [exact he|].
        intros y [_ hy]. change (Rabs(y-x)<e) in hy.
        change (Rabs(pin y-pin x)<e). pose proof (pin_contraction y x). lra.
      - exact (proj1 (sm_head _ _ _ hf _ (pin_range x))). }
    exists g. split; [exact cg|]. split.
    + intros x hx. unfold g. now rewrite pin_id.
    + intro m. split; [|exact I]. intros x hx. split; [exact (origin_mean_cont _ _ cg x)|].
      apply (origin_mean_bound _ _ _ cg); [|exact hx].
      intros y _. exact (proj2 (sm_head _ _ _ hf _ (pin_range y))).
  - destruct (proj2 hf) as [f' [hdf hf']].
    destruct (IHj _ hf') as [d [cd [eq ih]]].
    set (g:=fun x=>f 0+x*originMean O d x).
    assert (dg:forall x,derivable_pt_lim g x (d x)) by (apply origin_primitive, cd).
    assert (cg:continuity g) by (intro x; exact (cont_d _ _ _ (dg x))).
    assert (eg:forall x,0<=x<=1 -> g x=f x).
    { intros x hx. refine (origin_primitive_agrees _ _ cd _ x hx).
      intros y hy. rewrite (eq y hy). exact (hdf y hy). }
    exists g. split; [exact cg|]. split; [exact eg|].
    intro m. split.
    + intros x hx. split; [exact (origin_mean_cont _ _ cg x)|].
      apply (origin_mean_bound _ _ _ cg); [|exact hx].
      intros y hy. rewrite (eg y hy). exact (proj2 (sm_head _ _ _ hf y hy)).
    + exists (fun x=>INR(S m)/INR(S(S m))*originMean (S m) d x).
      split; [intros x _; apply (origin_mean_deriv _ _ _ cd dg)|].
      apply (small_increase _ _ _ _ (sm_scale _ _ _ _ (ih (S m)))).
      pose proof (proj2 (sm_head _ _ _ hf 0 ltac:(lra))).
      pose proof (Rabs_pos (f 0)). pose proof (avg_ratio m).
      rewrite Rabs_right by lra. nra.
Qed.

(** The bound need not increase, even at the endpoint. *)
Theorem divide_zero_bound j B f (hf:Small (S j) B f) :
    exists g, Small j B g /\ forall x,0<=x<=1 -> f x-f 0=x*g x.
Proof.
  destruct (proj2 hf) as [f' [df hf']].
  destruct (extend_origin_means _ _ _ hf') as [d [cd [eq h]]].
  exists (originMean O d). split; [apply h|].
  assert (dg:forall x,0<=x<=1 -> derivable_pt_lim f x (d x)).
  { intros x hx. rewrite (eq x hx). exact (df x hx). }
  intros x hx. pose proof (origin_primitive_agrees _ _ cd dg x hx). lra.
Qed.

Theorem divide_zero j B f (hf:Small (S j) B f) :
    exists g K, 0<K /\ Small j K g /\ forall x,0<=x<=1 -> f x-f 0=x*g x.
Proof.
  destruct (divide_zero_bound _ _ _ hf) as [g [hg eq]].
  pose proof (proj2 (sm_head _ _ _ hf 0 ltac:(lra))).
  pose proof (Rabs_pos (f 0)). exists g,(B+1). split; [lra|].
  split; [apply (small_increase _ _ _ _ hg);lra|exact eq].
Qed.
