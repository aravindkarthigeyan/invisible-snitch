(** Glue the two endpoint extensions to the unchanged survivor formula,
    then put the resulting open neighborhood back on the unit interval. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export OpeningEnds.
From Snitch Require Import DivideInterior.
Local Open Scope R_scope.

Definition opens_near (P:Path) t :=
    forall n,exists d,0<d /\ path_extension n P t d.

Lemma open_here (P Q:Path) l r x (inside:l<x<r)
    (eq:forall t,l<t<r -> P t=Q t)
    (op:opens_near P x) : opens_near Q x.
Proof.
  intro n. destruct (op n) as (d & hd & F & cx & cy & same).
  set (e:=Rmin d (Rmin (x-l) (r-x))).
  assert (eb:0<e /\ e<=d /\ e<=x-l /\ e<=r-x).
  { unfold e,Rmin. repeat destruct Rle_dec;lra. }
  exists e. split; [lra|]. exists F.
  split; [exact cx|]. split; [exact cy|]. intros t ht.
  rewrite same by lra. apply eq. apply Rabs_def2 in ht. lra.
Qed.

Lemma velocity_here (P Q:Path) l r x u v (inside:l<x<r)
    (eq:forall t,l<t<r -> P t=Q t)
    (vel:Velocity P x u v) : Velocity Q x u v.
Proof.
  split.
  - refine (derivable_pt_lim_locally_ext _ _ _ _ _ _ inside _ (proj1 vel)).
    intros t ht. unfold X. now rewrite eq.
  - refine (derivable_pt_lim_locally_ext _ _ _ _ _ _ inside _ (proj2 vel)).
    intros t ht. unfold Y. now rewrite eq.
Qed.

Lemma opens_velocity (P:Path) a (op:opens_near P a) : exists u v,Velocity P a u v.
Proof.
  destruct (op 1%nat) as (d & pd & F & (_ & dx & derx & _) & (_ & dy & dery & _) & eq).
  exists (dx a),(dy a). apply (velocity_here F _ (a-d) (a+d) a).
  - lra.
  - intros t ht. apply eq,Rabs_def1; lra.
  - split; [apply derx|apply dery].
Qed.

(** A compact subinterval with smooth extensions can be put into the
    form used by RegularParam and IsArc, retaining the entire trace. *)
Lemma restrict_open_arc (P:Path) l r step (lr:l<r) (pos:0<step)
    (op:forall x,l-step<x<r+step -> opens_near P x)
    (reg:forall x,l<=x<=r -> exists u v,Velocity P x u v /\ 0<u*u+v*v)
    (arc:IsArc l r P) :
    exists (Q:Path) L R0,0<L /\ L<R0 /\ R0<1 /\
      RegularParam L R0 Q /\ IsArc L R0 Q /\
      (forall z,(exists t,l<=t<=r /\ z=P t) <->
                 (exists t,L<=t<=R0 /\ z=Q t)).
Proof.
  set (a:=l-step). set (h:=r-l+2*step). set (m:=fun t=>a+h*t).
  assert (ph:0<h) by (unfold h;lra).
  assert (md:forall t,derivable_pt_lim m t h).
  { intro t. pose proof (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_const a t)
      (derivable_pt_lim_scal id h t 1 (derivable_pt_lim_id t))) as d.
    rewrite Rplus_0_l,Rmult_1_r in d. exact d. }
  assert (range:forall t,0<t<1 -> l-step<m t<r+step).
  { intros t ht. unfold m,a,h;nra. }
  set (L:=(l-a)/h). set (R0:=(r-a)/h).
  assert (lo:m L=l) by (unfold m,L;field;lra).
  assert (hi:m R0=r) by (unfold m,R0;field;lra).
  assert (bounds:0<L /\ L<R0 /\ R0<1).
  { unfold m,h,a in lo,hi. split; [nra|]. split;nra. }
  assert (map:forall t,L<=t<=R0 -> l<=m t<=r).
  { intros t ht. unfold m in *. split;nra. }
  set (Q:=fun t=>P (m t)).
  exists Q,L,R0. split; [lra|]. split; [lra|]. split; [lra|]. split.
  - split.
    + intro n. apply path_extension_smooth. intros t ht.
      destruct (op _ (range t ht) n) as (d & pd & F & cx & cy & eq).
      exists (d/h). split;[apply Rdiv_lt_0_compat;assumption|].
      exists (fun t=>F (m t)). split; [exact (wide_affine _ _ a h cx)|].
      split; [exact (wide_affine _ _ a h cy)|]. intros u hu.
      unfold Q. apply eq. replace (m u-m t) with (h*(u-t)) by (unfold m;ring).
      rewrite Rabs_mult,Rabs_right by lra.
      assert (id:h*(d/h)=d) by (field;lra). nra.
    + intros t ht. destruct (reg _ (map _ ht)) as (u & v & vel & nz).
      exists (u*h),(v*h). split.
      * exact (conj (derivable_pt_lim_comp _ _ _ _ _ (md t) (proj1 vel))
                    (derivable_pt_lim_comp _ _ _ _ _ (md t) (proj2 vel))).
      * replace (u*h*(u*h)+v*h*(v*h)) with ((u*u+v*v)*h^2) by ring.
        apply Rmult_lt_0_compat; [exact nz|nra].
  - split.
    + intros x y hx hy eq. pose proof (arc _ _ (map _ hx) (map _ hy) eq) as same.
      apply Rmult_eq_reg_l with h;[unfold m in same;lra|lra].
    + intro z. split.
      * intros [x [hx ->]]. exists ((x-a)/h). split.
        -- unfold L,R0,Rdiv. pose proof (Rinv_0_lt_compat _ ph). split;nra.
        -- unfold Q,m. replace (a+h*((x-a)/h)) with x by (field;lra). reflexivity.
      * intros [x [hx ->]]. exists (m x). exact (conj (map _ hx) eq_refl).
Qed.

Lemma glue_seam p (hp:(2<=p)%nat) P d s (hd:0<d)
    (reg:RegularParam (1/4) (3/4) P)
    (safe:forall t,1/4<t<3/4 -> ~struck p (cutTime p d) (slowedLoop p P t))
    (left:seam_chart p P d (1/4) 1 s) (right:seam_chart p P d (3/4) (-1) s) :
    exists (Q:Path) step,0<step /\
      (forall t,1/4-step<t<3/4+step -> opens_near Q t) /\
      (forall t,1/4<=t<=3/4 -> exists u v,Velocity Q t u v /\ 0<u*u+v*v) /\
      Q (1/4)=cut_end (normalized p) s /\
      Q (3/4)=cut_end (normalized p) (-s) /\
      (forall t,1/4<t<3/4 -> Q t=endAfter p (cutTime p d) (slowedLoop p P t)).
Proof.
  destruct left as (F & b & pb & start & (u & v & df & nzf) & fl & os).
  destruct right as (G & c & pc & finish & (w & z & dg & nzg) & gr & oe).
  set (step:=Rmin b (Rmin c (1/4))).
  assert (hstep:0<step /\ step<=b /\ step<=c /\ step<=1/4).
  { unfold step,Rmin. repeat destruct Rle_dec;lra. }
  set (M:=fun t=>endAfter p (cutTime p d) (slowedLoop p P t)).
  set (Q:=fun t=>if Rle_dec t (1/4) then F t else
                 if Rle_dec (3/4) t then G t else M t).
  assert (fstL:forall t,1/4-step<t<1/4+step -> F t=Q t).
  { intros t ht. unfold Q. destruct Rle_dec; [reflexivity|].
    destruct Rle_dec; [lra|]. apply fl. lra. }
  assert (sndR:forall t,3/4-step<t<3/4+step -> G t=Q t).
  { intros t ht. unfold Q. destruct Rle_dec; [lra|].
    destruct Rle_dec; [reflexivity|]. apply gr. lra. }
  assert (middle:forall t,1/4<t<3/4 -> M t=Q t).
  { intros t ht. unfold Q. repeat destruct Rle_dec;try lra;reflexivity. }
  pose proof (Rlt_le _ _ (cutTime_pos _ hp _ hd)) as pt.
  assert (op:forall t,1/4-step<t<3/4+step -> opens_near Q t).
  { intros t ht. destruct (Rle_dec t (1/4)).
    - refine (open_here F Q _ _ _ _ fstL _); [lra|].
      intros n. apply os,Rabs_def1;lra.
    - destruct (Rle_dec (3/4) t).
      + refine (open_here G Q _ _ _ _ sndR _); [lra|].
        intros nn. apply oe,Rabs_def1;lra.
      + refine (open_here M Q _ _ _ _ middle _); [lra|].
        destruct (ordinary_local p hp _ pt _ (slowed_smooth p hp P reg)
          t ltac:(lra) (safe t ltac:(lra))) as (k & pk & _ & ext).
        intro nn. exists k. exact (conj pk (proj2 (ext nn))). }
  exists Q,step. split; [lra|]. split; [exact op|]. split.
  - intros t ht. destruct (Req_dec t (1/4)) as [->|ne].
    + exists u,v. split; [refine (velocity_here _ _ _ _ _ _ _ _ fstL df);lra|exact nzf].
    + destruct (Req_dec t (3/4)) as [->|nr].
      * exists w,z. split; [refine (velocity_here _ _ _ _ _ _ _ _ sndR dg);lra|exact nzg].
      * destruct (opens_velocity Q t (op t ltac:(lra))) as (x & y & vel).
        destruct (slowed_regular p hp P reg t ltac:(lra)) as (a & h & dq & pos).
        exists x,y. split;[exact vel|].
        refine (Rlt_le_trans _ _ _ pos (tangent_on_segment _ _ _ _ _ _ _ dq vel
          ((t+3/4)/2) ltac:(lra) _)).
        intros i hi. rewrite <- (middle t ltac:(lra)), <- (middle i ltac:(lra)).
        exact (endAfter_expands p hp _ pt _ _ (safe i ltac:(lra)) (safe t ltac:(lra))).
  - split.
    + rewrite <-fstL,start,Rmult_1_r by lra. reflexivity.
    + split.
      * rewrite <-sndR,finish by lra. replace (s* -1) with (-s) by ring. reflexivity.
      * intros t ht. symmetry. now apply middle.
Qed.
