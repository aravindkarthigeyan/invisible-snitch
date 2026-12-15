(** The divided difference of a smooth function on (0,1) is smooth
    through every interior anchor. No endpoint regularity is assumed.
    Local extensions are chosen separately for each derivative order. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export InverseSmooth.
From Snitch Require Import Initial Average DivideZero Model.
Local Open Scope R_scope.

Fixpoint wide_order (j:nat) (f:R->R) : Prop :=
  continuity f /\
  match j with
  | O=> True
  | S n=> exists g, (forall x,derivable_pt_lim f x (g x)) /\ wide_order n g
  end.

Lemma wide_cont j f (hf:wide_order j f) : continuity f.
Proof. destruct j; exact (proj1 hf). Qed.

Lemma wide_scale j f c (hf:wide_order j f) :
    wide_order j (fun x=>c*f x).
Proof.
  revert f hf. induction j as [|j ih]; intros f hf; split.
  1,3: intro x; apply continuity_pt_scal; exact (proj1 hf x).
  - exact I.
  - destruct (proj2 hf) as [d [der h]].
    exists (fun x=>c*d x). split; [|exact (ih d h)].
    intro x. exact (derivable_pt_lim_scal _ c _ _ (der x)).
Qed.

(** Clamp only the highest derivative. Taking global primitives gives
    compatible lower derivatives on the entire closed subinterval. *)
Lemma wide_extension j f l r (hf:Corder j f) (hl:0<l) (ho:l<r) (hr:r<1) :
    exists F,wide_order j F /\ forall x,l<=x<=r -> F x=f x.
Proof.
  revert f hf. induction j as [|j ih]; intros f hf.
  - set (p:=fun x=>Rmax l (Rmin x r)).
    assert (bounds:forall x,l<=p x<=r).
    { intro x. unfold p,Rmax,Rmin. repeat destruct Rle_dec; lra. }
    assert (lip:forall x y,Rabs (p x-p y)<=Rabs (x-y)).
    { intros x y. apply Rabs_le. pose proof (Rle_abs (x-y)).
      pose proof (Rle_abs (-(x-y))) as q. rewrite Rabs_Ropp in q.
      unfold p,Rmax,Rmin. repeat destruct Rle_dec; lra. }
    exists (fun x=>f (p x)). split.
    + split; [|exact I]. intro x. apply (continuity_pt_comp p f).
      * intros e he. exists e. split; [exact he|]. intros y [_ hy].
        exact (Rle_lt_trans _ _ _ (lip y x) hy).
      * apply (corder_cont _ _ hf). pose proof (bounds x). lra.
    + intros x hx. unfold p. rewrite Rmin_left, Rmax_right; lra || reflexivity.
  - destruct (proj2 hf) as [df [der hd]].
    destruct (ih df hd) as [D [wd eq]].
    set (F:=fun x=>0+x*originMean O D x).
    assert (d:forall x,derivable_pt_lim F x (D x)) by
       (apply origin_primitive; exact (wide_cont _ _ wd)).
    exists (fun x=>F x-(F l-f l)). split.
    + assert (hd':forall x,derivable_pt_lim (fun u=>F u-(F l-f l)) x (D x)).
      { intro x. pose proof (derivable_pt_lim_minus _ _ _ _ _ (d x)
          (derivable_pt_lim_const (F l-f l) x)) as b. now rewrite Rminus_0_r in b. }
      split; [intro x; exact (cont_d _ _ _ (hd' x))|].
      exists D. exact (conj hd' wd).
    + intros x hx. destruct (Req_dec x l) as [->|hn]; [ring|].
      assert (zero:forall t,l<=t<=x -> derivable_pt_lim (fun z=>F z-f z) t 0).
      { intros t ht. pose proof (derivable_pt_lim_minus _ _ _ _ _ (d t)
          (der t ltac:(lra))) as D0.
        rewrite (eq t ltac:(lra)), Rminus_diag in D0. exact D0. }
      destruct (MVT_cor2 _ (fun _=>0) l x ltac:(lra) zero) as [t [q _]]. lra.
Qed.

(** Local descriptions yield a single derivative tower via uniqueness
    of the pointwise derivative on each overlap. *)
Lemma corder_of_wide_local j f
    (local:forall x,0<x<1 -> exists l r F,l<x<r /\ wide_order j F /\
        (forall t,l<t<r -> F t=f t)) : Corder j f.
Proof.
  revert f local. induction j as [|j ih]; intros f local; split.
  1,3: intros x hx; destruct (local x hx) as [l [r [F [inside [w eq]]]]];
       apply (continuity_pt_locally_ext F _ (Rmin (x-l) (r-x)));
       [apply Rmin_glb_lt;lra|intros y hy; apply eq; unfold Rdist in hy;
         apply Rabs_def2 in hy;pose proof (Rmin_l (x-l) (r-x));
         pose proof (Rmin_r (x-l) (r-x));lra|exact (proj1 w x)].
  - exact I.
  - exists (diff f). split.
    + intros x hx. destruct (local x hx) as [l [r [F [inside [[_ [D [d w]]] eq]]]]].
      pose proof (derivable_pt_lim_locally_ext F f x l r _ inside eq (d x)) as h.
      rewrite (diff_eq _ _ _ h). exact h.
    + apply ih. intros x hx. destruct (local x hx) as [l [r [F [inside [[_ [D [d w]]] eq]]]]].
      exists l,r,D. split; [exact inside|]. split; [exact w|].
      intros t ht. symmetry. apply diff_eq. exact (derivable_pt_lim_locally_ext _ _ _ _ _ _ ht eq (d t)).
Qed.

Lemma wide_space f D (h:forall x,derivable_pt_lim f x (D x)) (hc:continuity D) :
    GX (initField f) /\ Dx (initField f)=initField D.
Proof.
  assert (ex:Dx (initField f)=initField D).
  { apply functional_extensionality. intro x. apply functional_extensionality.
    intro a. exact (diff_eq _ _ _ (h x)). }
  split; [|exact ex]. unfold GX. rewrite ex. split.
  - apply init_joint. intro x. exact (cont_d _ _ _ (h x)).
  - split; [intros x a;exact (h x)|exact (init_joint _ hc)].
Qed.

Lemma wide_mean j f a m (hf:wide_order j f) :
    wide_order j (fun x=>avg m (initField f) x a).
Proof.
  revert f m hf. induction j as [|j ih]; intros f m hf; split.
  1,3: intro x; exact (jc_path _ id (fun _=>a) x
                  (avg_joint m _ (init_joint _ (proj1 hf))) (pm_id_c x) (pm_const_c _ x)).
  - exact I.
  - destruct (proj2 hf) as [D [der w]].
    destruct (wide_space _ _ der (wide_cont _ _ w)) as [gx dx].
    exists (fun x=>INR (S m)/INR (S (S m))*avg (S m) (initField D) x a).
    split.
    + intro x. pose proof (avg_has_x m _ gx x a) as h.
      rewrite dx in h. exact h.
    + apply wide_scale. exact (ih D _ w).
Qed.

Definition interior_secant (f:R->R) (a t:R) :=
   if Req_EM_T t a then diff f a else (f t-f a)/(t-a).

(** Each finite estimate loses only one derivative. *)
Theorem interior_secant_order j f a (hf:Corder (S j) f) (ha:0<a<1) :
    Corder j (interior_secant f a).
Proof.
  apply corder_of_wide_local. intros x hx.
  set (l:=Rmin x a/2). set (r:=(1+Rmax x a)/2).
  assert (la:0<l /\ l<a /\ l<x) by (unfold l,Rmin;destruct Rle_dec;lra).
  assert (ra:r<1 /\ a<r /\ x<r) by (unfold r,Rmax;destruct Rle_dec;lra).
  destruct (wide_extension (S j) f l r hf ltac:(lra) ltac:(lra) ltac:(lra))
    as [F [[_ [D [der w]]] eq]].
  exists l,r,(fun t=>avg O (initField D) t a).
  split; [lra|]. split; [exact (wide_mean _ _ _ _ w)|].
  intros t ht. unfold interior_secant. destruct (Req_EM_T t a) as [->|hn].
  - rewrite (avg_diag O _ (init_joint _ (wide_cont _ _ w))).
    symmetry. apply diff_eq.
    exact (derivable_pt_lim_locally_ext F f a l r (D a) ltac:(lra)
      (fun y hy=>eq y ltac:(lra)) (der a)).
  - destruct (wide_space _ _ der (wide_cont _ _ w)) as [gx dx].
    pose proof (avg_ftc _ gx t a) as h. rewrite dx in h.
    change ((t-a)*avg O (initField D) t a=F t-F a) in h.
    rewrite (eq t ltac:(lra)),(eq a ltac:(lra)) in h.
    rewrite <- h. field. lra.
Qed.

Theorem divide_interior (f:R->R) (a:R) (hf:forall n,Corder n f) (ha:0<a<1) :
    exists g:R->R, (forall n,Corder n g) /\
      (forall t,0<t<1 -> f t-f a=(t-a)*g t) /\ derivable_pt_lim f a (g a).
Proof.
  exists (interior_secant f a). split; [intro n; apply interior_secant_order;auto|].
  split.
  - intros t ht. unfold interior_secant. destruct (Req_EM_T t a) as [->|hn]; [ring|field;lra].
  - destruct (proj2 (hf 1%nat)) as [D [d _]]. specialize (d a ha).
    unfold interior_secant. destruct (Req_EM_T a a);[|contradiction].
    rewrite (diff_eq _ _ _ d). exact d.
Qed.

Corollary divide_interior_zero (f:R->R) (a:R) (hf:forall n,Corder n f)
    (ha:0<a<1) (hz:derivable_pt_lim f a 0) :
    exists g:R->R, (forall n,Corder n g) /\
      (forall t,0<t<1 -> f t-f a=(t-a)*g t) /\ g a=0.
Proof.
  destruct (divide_interior f a hf ha) as [g [cg [eq d]]].
  exists g. split; [exact cg|]. split; [exact eq|].
  exact (uniqueness_limite _ _ _ _ d hz).
Qed.
