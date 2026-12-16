(** Moving the seam of a smooth loop to a prescribed label.
    Integer reduction is used only to select representatives. Locally
    the reparametrized loop always agrees with one smooth affine chart,
    including across the original seam. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export OrdinaryMotion.
From Snitch Require Import DivideInterior SegmentInverse.
Local Open Scope R_scope.

Definition loop_index (l h x:R) := Int_part ((x-l)/h).
Definition loop_rep (l h x:R) := x - IZR (loop_index l h x)*h.

Lemma loop_rep_inside l h x (ph:0<h) : l<=loop_rep l h x<l+h.
Proof.
  unfold loop_rep,loop_index. pose proof (base_Int_part ((x-l)/h)) as b.
  assert (e:(x-l)/h*h=x-l) by (field;lra). split;nra.
Qed.

Lemma unit_integer (z:Z) (hz:-1<IZR z<1) : z=0%Z.
Proof.
  assert (a:(-1<z)%Z) by (apply lt_IZR;exact (proj1 hz)).
  assert (b:(z<1)%Z) by (apply lt_IZR;exact (proj2 hz)). lia.
Qed.

Lemma loop_rep_unique l h x v (k:Z) (ph:0<h) (inside:l<=v<l+h)
    (eq:x=v+IZR k*h) : loop_rep l h x=v.
Proof.
  pose proof (loop_rep_inside l h x ph) as bounds.
  assert (d:loop_rep l h x-v=IZR (k-loop_index l h x)*h).
  { rewrite minus_IZR. unfold loop_rep. lra. }
  assert (z:(k-loop_index l h x=0)%Z) by (apply unit_integer;split;nra).
  rewrite z in d. change (loop_rep l h x-v=0*h) in d. lra.
Qed.

Lemma loop_rep_period l h x (ph:0<h) : loop_rep l h (x+h)=loop_rep l h x.
Proof.
  apply (loop_rep_unique _ _ _ _ (loop_index l h x+1) ph (loop_rep_inside l h x ph)).
  rewrite plus_IZR. unfold loop_rep. change (IZR 1) with 1. ring.
Qed.

Section Shift.
Variables (P:Path) (l r a:R).
Hypotheses (hl:0<l) (ha:l<=a<r) (hr:r<1)
  (reg:RegularParam l r P) (loop:IsLoop l r P).
Let h:=r-l.
Let phi (x:R) := a+2*h*(x-1/4).
Let Q (x:R) := P (loop_rep l h (phi x)).

Lemma shifted_value x v (k:Z) (inside:0<v /\ l-h<v<r)
    (eq:phi x=v+IZR k*h) : Q x=P v.
Proof.
  assert (ph:0<h) by (unfold h;lra).
  unfold Q. destruct (Rle_dec l v).
  - rewrite (loop_rep_unique l h (phi x) v k ph);[reflexivity|unfold h;lra|exact eq].
  - rewrite (loop_rep_unique l h (phi x) (v+h) (k-1) ph).
    + apply (proj2 loop); [lra|]. unfold h in *. lra.
    + lra.
    + rewrite minus_IZR. change (IZR 1) with 1. rewrite eq. ring.
Qed.

Lemma shifted_local x :
   exists v d, v=loop_rep l h (phi x) /\ l<=v<r /\ 0<d /\
   (forall t,x-d<t<x+d ->
     l/2<v+2*h*(t-x)<r /\ Q t=P (v+2*h*(t-x))).
Proof.
  assert (ph:0<h) by (unfold h;lra).
  set (v:=loop_rep l h (phi x)).
  assert (bounds:l<=v<r).
  { pose proof (loop_rep_inside l h (phi x) ph). fold v in H. unfold h in *. lra. }
  set (b:=Rmin (Rmin (l/2) h) (r-v)).
  assert (p:0<b /\ b<=l/2 /\ b<=h /\ b<=r-v)
    by (unfold b,Rmin;repeat destruct Rle_dec;lra).
  exists v,(b/(2*h)). split;[reflexivity|]. split;[exact bounds|]. split;[apply Rdiv_lt_0_compat;lra|].
  intros t ht. assert (eq:2*h*(b/(2*h))=b) by (field;lra).
  assert (small:-b<2*h*(t-x)<b) by (split;nra).
  split;[lra|].
  apply (shifted_value t _ (loop_index l h (phi x)));[lra|].
  unfold v,loop_rep,phi. ring.
Qed.

Lemma shifted_smooth n (f:Point->R) (sm:Corder n (fun t=>f (P t))) :
    Corder n (fun t=>f (Q t)).
Proof.
  destruct (wide_extension n _ (l/2) r sm ltac:(lra) ltac:(lra) hr)
      as [F [wf agree]].
  apply corder_of_wide_local. intros x hx.
  destruct (shifted_local x) as (v & d & _ & bounds & pd & local).
  exists (x-d),(x+d),(fun t=>F (v-2*h*x+2*h*t)).
  split;[lra|]. split;[now apply wide_affine|].
  intros t ht. destruct (local t ht) as [inside eq].
  replace (v-2*h*x+2*h*t) with (v+2*h*(t-x)) by ring.
  rewrite agree by lra. now rewrite eq.
Qed.

Lemma shifted_deriv (f:Point->R) x dx
    (df:derivable_pt_lim (fun t=>f (P t)) (loop_rep l h (phi x)) dx) :
    derivable_pt_lim (fun t=>f (Q t)) x (dx*(2*h)).
Proof.
  destruct (shifted_local x) as (v & d & rep & bounds & pd & local).
  rewrite <-rep in df.
  eapply (derivable_pt_lim_locally_ext (fun t=>f (P (v+2*h*(t-x))))
       _ x (x-d) (x+d)); [lra| |].
  - intros t ht. now rewrite (proj2 (local _ ht)).
  - apply (derivable_pt_lim_comp _ (fun t=>f (P t)) _ _ _ (seg_affine v (2*h) x x)).
    replace (v+2*h*(x-x)) with v by ring. exact df.
Qed.

Lemma shifted_reg : RegularParam (1/4) (3/4) Q.
Proof.
  split.
  - intro n. destruct (proj1 reg n) as [cx cy].
    split;[exact (shifted_smooth n fst cx)|exact (shifted_smooth n snd cy)].
  - intros t ht. assert (ph:0<h) by (unfold h;lra).
    pose proof (loop_rep_inside l h (phi t) ph) as inside.
    assert (e:l+h=r) by (unfold h;ring).
    destruct (proj2 reg (loop_rep l h (phi t)) ltac:(lra))
      as (dx & dy & [vx vy] & pos).
    exists (dx*(2*h)),(dy*(2*h)). split.
    + split; [exact (shifted_deriv fst _ _ vx)|exact (shifted_deriv snd _ _ vy)].
    + replace (dx*(2*h)*(dx*(2*h))+dy*(2*h)*(dy*(2*h)))
        with ((dx*dx+dy*dy)*(2*h)^2) by ring.
      apply Rmult_lt_0_compat; [exact pos|nra].
Qed.

Lemma shifted_loop : IsLoop (1/4) (3/4) Q.
Proof.
  assert (ph:0<h) by (unfold h;lra).
  assert (e:l+h=r) by (unfold h;ring).
  split.
  - intros x y hx hy same.
    pose proof (loop_rep_inside l h (phi x) ph) as bx.
    pose proof (loop_rep_inside l h (phi y) ph) as by'.
    pose proof (proj1 loop _ _ ltac:(rewrite <-e;exact bx)
       ltac:(rewrite <-e;exact by') same) as reps.
    set (k:=(loop_index l h (phi x)-loop_index l h (phi y))%Z).
    assert (eq:2*(x-y)=IZR k).
    { apply Rmult_eq_reg_r with h; [|lra]. unfold k. rewrite minus_IZR.
      unfold loop_rep,phi in *. lra. }
    assert (k=0%Z) by (apply unit_integer;lra).
    rewrite H in eq. change (2*(x-y)=0) in eq. lra.
  - intros x hx endx. unfold Q.
    replace (phi (x+(3/4-1/4))) with (phi x+h) by (unfold phi;field).
    now rewrite loop_rep_period.
Qed.

Lemma shifted_trace z : (exists x,l<=x<=r /\ z=P x) <->
    (exists x,1/4<=x<=3/4 /\ z=Q x).
Proof.
  assert (ph:0<h) by (unfold h;lra).
  assert (e:l+h=r) by (unfold h;ring).
  split.
  - intros [x [bounds ->]].
    destruct (Rlt_dec x a) as [lt|ge].
    + set (t:=1/4+(x+h-a)/(2*h)).
      assert (et:phi t=x+h) by (unfold phi,t;field;lra).
      exists t. split; [unfold phi in et;split;nra|].
      symmetry. apply (shifted_value _ _ 1); [lra|]. change (IZR 1) with 1. lra.
    + set (t:=1/4+(x-a)/(2*h)).
      assert (et:phi t=x) by (unfold phi,t;field;lra).
      exists t. split; [unfold phi in et;split;nra|].
      destruct (Req_dec x r) as [->|ne].
      * assert (seam:P r=P l). { replace r with (l+(r-l)) at 1 by ring. apply (proj2 loop);lra. } rewrite seam.
        symmetry. apply (shifted_value _ _ 1);[lra|]. change (IZR 1) with 1. lra.
      * symmetry. apply (shifted_value _ _ 0);[lra|]. change (IZR 0) with 0. lra.
  - intros [x [_ ->]]. exists (loop_rep l h (phi x)).
    pose proof (loop_rep_inside l h (phi x) ph). split;[lra|reflexivity].
Qed.

Lemma shifted_start : loop_rep l h (phi (1/4))=a.
Proof.
  apply (loop_rep_unique l h _ _ 0);[unfold h;lra|unfold h;lra|].
  change (IZR 0) with 0. unfold phi. ring.
Qed.

Lemma shifted_end : loop_rep l h (phi (3/4))=a.
Proof.
  apply (loop_rep_unique l h _ _ 1);[unfold h;lra|unfold h;lra|].
  change (IZR 1) with 1. unfold phi. field.
Qed.

Theorem unwrap_loop d v (eq:P a=(d,0)) (dy:derivable_pt_lim (Y P) a v)
    (nz:v<>0) :
   exists (Z:Path) w, RegularParam (1/4) (3/4) Z /\
      IsLoop (1/4) (3/4) Z /\ Z (1/4)=(d,0) /\ Z (3/4)=(d,0) /\
      w<>0 /\ derivable_pt_lim (Y Z) (1/4) w /\ derivable_pt_lim (Y Z) (3/4) w /\
      (forall z,(exists x,l<=x<=r /\ z=P x) <-> (exists x,1/4<=x<=3/4 /\ z=Z x)).
Proof.
  exists Q,(v*(2*h)). split;[exact shifted_reg|]. split;[exact shifted_loop|].
  split;[unfold Q;now rewrite shifted_start|].
  split;[unfold Q;now rewrite shifted_end|].
  split;[unfold h;apply Rmult_integral_contrapositive;split;lra|].
  split;[apply (shifted_deriv snd);now rewrite shifted_start|].
  split;[apply (shifted_deriv snd);now rewrite shifted_end|].
  exact shifted_trace.
Qed.
End Shift.
