(** The physical equations in the rotating frame, curves.tex 194-223.
    Time t below is physical time. The clock k(t) satisfies k'=v/r.
    Consequently r'=v alpha and angle'=beta k' are exactly the stated
    controls for the logarithm of the radius and the angle in k time. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export FrameDef Model.
From Snitch Require Import Metric Glue.
Local Open Scope R_scope.

Definition spinX (a x y:R) := x*cos a-y*sin a.
Definition spinY (a x y:R) := x*sin a+y*cos a.

Lemma spin_norm a x y : spinX a x y^2+spinY a x y^2=x^2+y^2.
Proof.
  pose proof (sin2_cos2 a) as h. unfold Rsqr in h.
  unfold spinX,spinY.
  replace ((x*cos a-y*sin a)^2+(x*sin a+y*cos a)^2)
    with ((x^2+y^2)*(sin a*sin a + cos a*cos a)) by ring.
  rewrite h. ring.
Qed.

Lemma spin_cancel a x y u w :
  (spinX a x y=spinX a u w /\ spinY a x y=spinY a u w) <-> x=u /\ y=w.
Proof.
  split.
  - intros [hx hy]. pose proof (spin_norm a (x-u) (y-w)) as h.
    replace (spinX a (x-u) (y-w)) with (spinX a x y-spinX a u w) in h by (unfold spinX;ring).
    replace (spinY a (x-u) (y-w)) with (spinY a x y-spinY a u w) in h by (unfold spinY;ring).
    rewrite hx,hy in h. pose proof (Rle_0_sqr (x-u)). pose proof (Rle_0_sqr (y-w)). unfold Rsqr in *. split;nra.
  - intros [-> ->]. auto.
Qed.

Definition frame_hunter (P:Path) (r angle:R->R) : Path :=
  fun t=>(X P t-r t*cos (angle t), Y P t-r t*sin (angle t)).

Definition frame_target (P:Path) (angle k x y:R->R) : Path :=
  fun t=>(X P t+spinX (angle t) (x (k t)) (y (k t)),
          Y P t+spinY (angle t) (x (k t)) (y (k t))).

Record FrameAt (v alpha beta:R) (P:Path) (r angle k:R->R) (t:R) : Prop := {
  frame_pos : 0<r t;
  frame_clock_D : derivable_pt_lim k t (v/r t);
  frame_radius_D : derivable_pt_lim r t (v*alpha);
  frame_angle_D : derivable_pt_lim angle t (beta*(v/r t));
  frame_center_D : Velocity P t (v*cos (angle t)) (v*sin (angle t))
}.

Lemma frame_speed v alpha beta P r angle k t
    (ha:FrameAt v alpha beta P r angle k t) :
  Velocity (frame_hunter P r angle) t
    (spinX (angle t) (v*(1-alpha)) (-v*beta))
    (spinY (angle t) (v*(1-alpha)) (-v*beta)).
Proof.
  destruct ha as [hr _ dr da [dx dy]].
  pose proof (derivable_pt_lim_minus _ _ _ _ _ dx
    (derivable_pt_lim_mult _ _ _ _ _ dr
      (derivable_pt_lim_comp _ _ _ _ _ da (derivable_pt_lim_cos _)))) as gx.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ dy
    (derivable_pt_lim_mult _ _ _ _ _ dr
      (derivable_pt_lim_comp _ _ _ _ _ da (derivable_pt_lim_sin _)))) as gy.
  unfold comp in gx,gy. split.
  - match type of gx with derivable_pt_lim _ _ ?u =>
      replace (spinX (angle t) (v*(1-alpha)) (-v*beta)) with u by
        (unfold spinX; field; lra) end. exact gx.
  - match type of gy with derivable_pt_lim _ _ ?u =>
      replace (spinY (angle t) (v*(1-alpha)) (-v*beta)) with u by
        (unfold spinY; field; lra) end. exact gy.
Qed.

Definition frame_control (v alpha beta:R) :=
  (alpha=0 /\ beta=0) \/ (alpha=1 /\ beta=1) \/
  (alpha=1/(v/(1+v)) /\ beta=0).

Lemma frame_controls_safe v alpha beta (hv:0<v<1)
    (h:frame_control v alpha beta) :
    0<=alpha /\ v^2*((1-alpha)^2+beta^2)<=1.
Proof.
  destruct h as [[-> ->]|[[-> ->]|[-> ->]]]; try (split;nra).
  replace (1/(v/(1+v))) with ((1+v)/v) by (field;lra).
  split; [left;apply Rdiv_lt_0_compat;lra|]. right. field;lra.
Qed.

Theorem frame_admissible v alpha beta P r angle k T
    (hT:0<=T) (h0:frame_hunter P r angle 0=origin)
    (h:forall t,0<=t<=T -> FrameAt v alpha beta P r angle k t)
    (safe:v^2*((1-alpha)^2+beta^2)<=1) :
    Admissible (frame_hunter P r angle) T.
Proof.
  apply speed_to_chord; [exact h0|exact hT| |].
  - intros t ht. destruct (frame_speed _ _ _ _ _ _ _ _ (h t ht)) as [dx dy].
    exact (conj (cont_d _ _ _ dx) (cont_d _ _ _ dy)).
  - intros t ht. eexists. eexists. split.
    + exact (frame_speed _ _ _ _ _ _ _ _ (h t ltac:(lra))).
    + rewrite spin_norm. nra.
Qed.

Lemma frame_velocity v alpha beta P r angle k t x y dx dy
    (ha:FrameAt v alpha beta P r angle k t)
    (hx:derivable_pt_lim x (k t) dx) (hy:derivable_pt_lim y (k t) dy) :
  let u:=v+(v/r t)*(dx-beta*y (k t)) in
  let w:=(v/r t)*(dy+beta*x (k t)) in
  Velocity (frame_target P angle k x y) t
    (spinX (angle t) u w) (spinY (angle t) u w).
Proof.
  cbv zeta. destruct ha as [hr dk _ da [dz dw]].
  pose proof (derivable_pt_lim_comp _ _ _ _ _ dk hx) as fx.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ dk hy) as fy.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ da (derivable_pt_lim_cos _)) as dc.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ da (derivable_pt_lim_sin _)) as ds.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ dz (derivable_pt_lim_minus _ _ _ _ _
    (derivable_pt_lim_mult _ _ _ _ _ fx dc) (derivable_pt_lim_mult _ _ _ _ _ fy ds))) as gx.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ dw (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_mult _ _ _ _ _ fx ds) (derivable_pt_lim_mult _ _ _ _ _ fy dc))) as gy.
  unfold comp in gx,gy. split.
  - match type of gx with derivable_pt_lim _ _ ?u =>
      match goal with |- derivable_pt_lim _ _ ?z =>
         replace z with u by (unfold spinX;ring) end end. exact gx.
  - match type of gy with derivable_pt_lim _ _ ?u =>
      match goal with |- derivable_pt_lim _ _ ?z =>
         replace z with u by (unfold spinY;ring) end end. exact gy.
Qed.

Lemma frame_gap r x y a (hr:0<r) :
    length (spinX a (r+x) y) (spinY a (r+x) y)=r*frameD r x y.
Proof.
  unfold length,length2.
  replace (spinX a (r+x) y*spinX a (r+x) y + spinY a (r+x) y*spinY a (r+x) y)
      with (Rsqr (r * frameD r x y)).
  - apply sqrt_Rsqr. apply Rmult_le_pos; [lra|apply sqrt_pos].
  - unfold Rsqr.
    replace (r*frameD r x y*(r*frameD r x y)) with (r^2*(frameD r x y)^2) by ring.
    unfold frameD. rewrite pow2_sqrt by (apply Rplus_le_le_0_compat;apply pow2_ge_0).
    transitivity ((r+x)^2+y^2); [field;lra|].
    rewrite <- (spin_norm a (r+x) y). ring.
Qed.

Lemma frame_separated v alpha beta P r angle k t x y
    (ha:FrameAt v alpha beta P r angle k t)
    (forward:0<1+x (k t)/r t) :
    frame_target P angle k x y t <> frame_hunter P r angle t.
Proof.
  pose proof (frame_pos _ _ _ _ _ _ _ _ ha) as hr.
  intros eq. unfold frame_target, frame_hunter in eq. injection eq as ex ey.
  assert (spinX (angle t) (r t+x (k t)) (y (k t))=spinX (angle t) 0 0 /\
          spinY (angle t) (r t+x (k t)) (y (k t))=spinY (angle t) 0 0).
  { unfold spinX,spinY in *. split; nra. }
  apply spin_cancel in H. destruct H.
  replace (x (k t)) with (-r t) in forward by lra.
  replace (-r t/r t) with (-1) in forward by (field;lra). lra.
Qed.

Lemma frame_ode v P r angle k t x y (hr:0<r t) :
  let d:=frameD (r t) (x (k t)) (y (k t)) in
  let u:=v*(r t+x (k t))/(r t*d) in
  let w:=v*y (k t)/(r t*d) in
  Outward v (frame_hunter P r angle) (frame_target P angle k x y) t <->
  Velocity (frame_target P angle k x y) t (spinX (angle t) u w) (spinY (angle t) u w).
Proof.
  unfold Outward. cbv zeta.
  replace (X (frame_target P angle k x y) t-X (frame_hunter P r angle) t)
    with (spinX (angle t) (r t+x (k t)) (y (k t)))
    by (unfold X, frame_target,frame_hunter;cbn [fst];unfold spinX;ring).
  replace (Y (frame_target P angle k x y) t-Y (frame_hunter P r angle) t)
    with (spinY (angle t) (r t+x (k t)) (y (k t)))
    by (unfold Y, frame_target,frame_hunter;cbn [snd];unfold spinY;ring).
  rewrite frame_gap by assumption.
  unfold spinX,spinY,Rdiv.
  match goal with |- Velocity _ _ ?u ?w <-> Velocity _ _ ?u' ?w' =>
      replace u with u' by ring; replace w with w' by ring end. reflexivity.
Qed.

Lemma frame_field_identity v beta r x y dx dy (hv:0<v) (hr:0<r)
    (forward:0<1+x/r) :
   (v+v/r*(dx-beta*y)=v*(r+x)/(r*frameD r x y) /\
    v/r*(dy+beta*x)=v*y/(r*frameD r x y)) <->
   (dx=frameX beta r x y /\ dy=frameY beta r x y).
Proof.
  assert (p:0<(1+x/r)^2+(y/r)^2).
  { pose proof (pow2_ge_0 (y/r)). pose proof (pow_lt _ 2 forward). lra. }
  pose proof (sqrt_lt_R0 _ p) as pd. fold (frameD r x y) in pd.
  pose proof (pow2_sqrt _ (Rlt_le _ _ p)) as sd. fold (frameD r x y) in sd.
  unfold frameX,frameY. set (d:=frameD r x y) in *.
  assert (fact:y^2=r^2*(d+1+x/r)*(d-(1+x/r))).
  { replace (r^2*(d+1+x/r)*(d-(1+x/r))) with (r^2*(d^2-(1+x/r)^2)) by ring.
    rewrite sd. field;lra. }
  rewrite fact.
  replace (r^2*(d+1+x/r)*(d-(1+x/r))/(r*d*(d+1+x/r))) with
    (r-(r+x)/d).
  2: { apply Rmult_lt_compat_r with (r:=r) in forward; [|lra].
       replace ((1+x/r)*r) with (r+x) in forward by (field;lra). field. nra. }
  split.
  - intros [ex ey]. split; apply (Rmult_eq_reg_l (v/r)).
    + replace (v/r*(beta*y-(r-(r+x)/d))) with
        (v/r*(beta*y)-v+v*(r+x)/(r*d)) by (field;lra).
      rewrite <- ex. ring.
    + apply Rgt_not_eq. apply Rdiv_lt_0_compat; lra.
    + replace (v/r*(-beta*x+y/d)) with
        (-v/r*(beta*x)+v*y/(r*d)) by (field;lra).
      rewrite <- ey. unfold Rdiv. ring.
    + apply Rgt_not_eq. apply Rdiv_lt_0_compat; lra.
  - intros [-> ->]. split; field;lra.
Qed.

Lemma frame_velocity_equal S t a b u w (h:Velocity S t a b) :
    Velocity S t u w <-> a=u /\ b=w.
Proof.
  split.
  - intros [x y]. exact (conj (uniqueness_limite _ _ _ _ (proj1 h) x)
      (uniqueness_limite _ _ _ _ (proj2 h) y)).
  - intros [<- <-]. exact h.
Qed.

(** Physical velocity is equivalent to (3), with the offsets and
    their derivatives evaluated at clock time k(t). The forward
    condition excludes collision and the opposite axial singularity. *)
Theorem frame_equivalence v alpha beta P r angle k t x y dx dy
    (hv:0<v) (ha:FrameAt v alpha beta P r angle k t)
    (hx:derivable_pt_lim x (k t) dx) (hy:derivable_pt_lim y (k t) dy)
    (forward:0<1+x (k t)/r t) :
    Outward v (frame_hunter P r angle) (frame_target P angle k x y) t <->
    dx=frameX beta (r t) (x (k t)) (y (k t)) /\
    dy=frameY beta (r t) (x (k t)) (y (k t)).
Proof.
  pose proof (frame_pos _ _ _ _ _ _ _ _ ha) as hr.
  pose proof (frame_velocity _ _ _ _ _ _ _ _ _ _ _ _ ha hx hy) as vel.
  cbv zeta in vel.
  rewrite (frame_ode _ _ _ _ _ _ _ _ hr).
  rewrite (frame_velocity_equal _ _ _ _ _ _ vel), spin_cancel.
  exact (frame_field_identity _ _ _ _ _ _ _ hv hr forward).
Qed.

(** Construct the clock for a single constant control. This gives
    finite physical duration for each prescribed positive duration L
    of the auxiliary clock, without an upper bound on L. *)
Definition run_radius (r0 alpha s:R) := r0*exp (alpha*s).
Definition run_angle (a0 beta s:R) := a0+beta*s.

Lemma frame_clock_exists v r0 alpha L (hv:0<v) (hr:0<r0)
    (ha:0<=alpha) (hl:0<L) :
  exists (T:R) (k:R->R), 0<T /\ k 0=0 /\ k T=L /\
    forall t, 0<=t<=T ->
      derivable_pt_lim k t (v/(r0+v*alpha*t)) /\
      r0+v*alpha*t=run_radius r0 alpha (k t).
Proof.
  destruct ha as [ha|eq].
  - exists (r0*(exp (alpha*L)-1)/(v*alpha)),
      (fun t=>ln ((r0+v*alpha*t)/r0)/alpha).
    pose proof (exp_increasing 0 (alpha*L) ltac:(nra)) as big. rewrite exp_0 in big.
    split; [apply Rdiv_lt_0_compat;nra|]. split.
    + replace ((r0+v*alpha*0)/r0) with 1 by (field;lra).
      rewrite ln_1. field;lra.
    + split.
      * replace ((r0+v*alpha*(r0*(exp (alpha*L)-1)/(v*alpha)))/r0)
          with (exp (alpha*L)) by (field;lra).
        rewrite ln_exp. field;lra.
      * intros t ht.
        assert (rp:0<r0+v*alpha*t) by (pose proof (Rmult_lt_0_compat v alpha hv ha);nra).
        assert (ratio:0<(r0+v*alpha*t)/r0) by (apply Rdiv_lt_0_compat;lra).
        split.
        -- pose proof (derivable_pt_lim_div_scal _ _ _ alpha
             (derivable_pt_lim_comp _ _ _ _ _
               (derivable_pt_lim_div_scal _ _ _ r0 (derivable_pt_lim_plus _ _ _ _ _
                  (derivable_pt_lim_const r0 t)
                  (derivable_pt_lim_scal id (v*alpha) t 1 (derivable_pt_lim_id t))))
               (derivable_pt_lim_ln _ ratio))) as d.
           replace (v/(r0+v*alpha*t)) with
             (/ ((r0+v*alpha*t)/r0)*((0+v*alpha*1)/r0)/alpha) by (field;lra).
           exact d.
        -- unfold run_radius. replace (alpha*(ln ((r0+v*alpha*t)/r0)/alpha)) with
             (ln ((r0+v*alpha*t)/r0)) by (field;lra).
           rewrite exp_ln by assumption. field;lra.
  - subst alpha. exists (r0*L/v),(fun t=>v/r0*t).
    split; [apply Rdiv_lt_0_compat;nra|]. split; [ring|].
    split; [field;lra|]. intros t ht. split.
    + pose proof (derivable_pt_lim_scal id (v/r0) t 1 (derivable_pt_lim_id t)) as d.
      replace (v/(r0+v*0*t)) with (v/r0*1) by (field;lra). exact d.
    + unfold run_radius. rewrite Rmult_0_l,exp_0. ring.
Qed.

Lemma frame_primitive T init (f:R->R) (ht:0<=T)
    (cf:forall t,0<=t<=T -> continuity_pt f t) :
  exists g, g 0=init /\ forall t,0<=t<=T -> derivable_pt_lim g t (f t).
Proof.
  pose (G:=@primitive f 0 T ht (@FTC_P1 f 0 T ht cf)).
  exists (fun t=>G t + (init-G 0)). split; [ring|]. intros t h.
  pose proof (@RiemannInt_P28 f 0 T t ht cf h) as d. fold G in d.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ d (derivable_pt_lim_const (init-G 0) t)) as e.
  now rewrite Rplus_0_r in e.
Qed.

Theorem frame_realization v r0 a0 alpha beta L (hv:0<v<1) (hr:0<r0)
    (hl:0<L) (ctrl:frame_control v alpha beta) :
   exists T P r angle k, 0<T /\ k 0=0 /\ k T=L /\
     Admissible (frame_hunter P r angle) T /\
     (forall t,0<=t<=T -> FrameAt v alpha beta P r angle k t /\
       0<=k t<=L /\ r t=run_radius r0 alpha (k t) /\
       angle t=run_angle a0 beta (k t)).
Proof.
  destruct (frame_controls_safe _ _ _ hv ctrl) as [ha safe].
  destruct (frame_clock_exists v r0 alpha L (proj1 hv) hr ha hl)
    as [T [k [pt [h0 [hT dk]]]]].
  set (r:=fun t=>r0+v*alpha*t) in *.
  set (angle:=fun t=>run_angle a0 beta (k t)).
  assert (pr:forall t,0<=t<=T -> 0<r t).
  { intros t ht. unfold r. pose proof (Rmult_le_pos v alpha ltac:(lra) ha). nra. }
  assert (da:forall t,0<=t<=T -> derivable_pt_lim angle t (beta*(v/r t))).
  { intros t ht. pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const a0 t)
        (derivable_pt_lim_scal _ beta _ _ (proj1 (dk t ht)))) as d.
    rewrite Rplus_0_l in d. exact d. }
  assert (ca:forall t,0<=t<=T -> continuity_pt angle t).
  { intros t ht. exact (cont_d _ _ _ (da t ht)). }
  destruct (frame_primitive T (r 0*cos (angle 0)) (fun t=>v*cos (angle t)) ltac:(lra)
    (fun t ht=>continuity_pt_scal _ v t (continuity_pt_comp angle cos t (ca t ht)
      (cont_d _ _ _ (derivable_pt_lim_cos _))))) as [g [hg dg]].
  destruct (frame_primitive T (r 0*sin (angle 0)) (fun t=>v*sin (angle t)) ltac:(lra)
    (fun t ht=>continuity_pt_scal _ v t (continuity_pt_comp angle sin t (ca t ht)
      (cont_d _ _ _ (derivable_pt_lim_sin _))))) as [f [hf df]].
  set (P:=fun t=>(g t,f t)).
  assert (run:forall t,0<=t<=T -> FrameAt v alpha beta P r angle k t).
  { intros t ht. constructor.
    - exact (pr _ ht).
    - exact (proj1 (dk _ ht)).
    - pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const r0 t)
        (derivable_pt_lim_scal id (v*alpha) _ 1 (derivable_pt_lim_id t))) as d.
      rewrite Rmult_1_r,Rplus_0_l in d. exact d.
    - exact (da t ht).
    - exact (conj (dg t ht) (df t ht)). }
  assert (incr:forall t u,0<=t -> t<=u -> u<=T -> k t<=k u).
  { intros t u ht [tu| ->] hu; [|lra].
    destruct (MVT_cor2 k (fun s=>v/r s) t u tu
     (fun s hs=>proj1 (dk s ltac:(lra)))) as [s [e hs]].
    assert (0<v/r s) by (apply Rdiv_lt_0_compat; [lra|apply pr;lra]). nra. }
  exists T,P,r,angle,k. split; [exact pt|]. split; [exact h0|]. split; [exact hT|].
  split.
  - refine (frame_admissible _ _ _ _ _ _ _ _ ltac:(exact (Rlt_le _ _ pt)) _ run safe).
    unfold frame_hunter, X, Y, P, origin. cbn [fst snd]. rewrite hg,hf. f_equal;ring.
  - intros t ht. split; [exact (run _ ht)|].
    split; [pose proof (incr 0 t ltac:(lra) (proj1 ht) (proj2 ht));
      pose proof (incr t T (proj1 ht) (proj2 ht) ltac:(lra));lra|].
    exact (conj (proj2 (dk t ht)) eq_refl).
Qed.

Definition frame_offset r a x y : Point := (spinX a (r+x) y,spinY a (r+x) y).

Lemma frame_relative P r angle k x y t :
   let S:=frame_target P angle k x y in let H:=frame_hunter P r angle in
   (X S t-X H t,Y S t-Y H t) =
     frame_offset (r t) (angle t) (x (k t)) (y (k t)).
Proof.
  cbv zeta. unfold X,Y,frame_target,frame_hunter. cbn [fst snd].
  unfold frame_offset,spinX,spinY. f_equal;ring.
Qed.

Definition offset_solution r0 alpha beta L (x y:R->R) :=
  forall s,0<=s<=L ->
   let r:=run_radius r0 alpha s in
   0<1+x s/r /\
   derivable_pt_lim x s (frameX beta r (x s) (y s)) /\
   derivable_pt_lim y s (frameY beta r (x s) (y s)).

(** Convert an entire family of offset solutions to a physical prefix.
    T and the hunter are common to all labels. No hypothesis requires
    a pre-existing physical trajectory. *)
Theorem frame_prepares v r0 a0 alpha beta L C D (hv:0<v<1) (hr:0<r0)
    (hl:0<L) (ctrl:frame_control v alpha beta)
    (solutions:forall z,C z -> exists x y:R->R,
        z=frame_offset r0 a0 (x 0) (y 0) /\
        offset_solution r0 alpha beta L x y /\
        D (frame_offset (run_radius r0 alpha L) (run_angle a0 beta L) (x L) (y L))) :
    Prepared v C D.
Proof.
  destruct (frame_realization _ _ a0 _ _ _ hv hr hl ctrl)
    as [T [P [r [a [k [pt [k0 [kt [adm run]]]]]]]]].
  exists (frame_hunter P r a), T. split; [exact adm|]. split.
  - intros t ht. destruct (frame_speed _ _ _ _ _ _ _ _ (proj1 (run t ht))) as [dx dy].
    exact (conj (cont_d _ _ _ dx) (cont_d _ _ _ dy)).
  - intros z hz. destruct (solutions z hz) as [x [y [init [sol done]]]].
    right. exists (frame_target P a k x y).
    assert (data:forall t,0<=t<=T -> 0<1+x (k t)/r t /\
      derivable_pt_lim x (k t) (frameX beta (r t) (x (k t)) (y (k t))) /\
      derivable_pt_lim y (k t) (frameY beta (r t) (x (k t)) (y (k t)))).
    { intros t ht. destruct (run _ ht) as [_ [ks [ry _]]].
      rewrite ry. exact (sol _ ks). }
    split.
    + destruct (run 0 ltac:(lra)) as [_ [_ [rstart astart]]].
      pose proof (frame_relative P r a k x y 0) as e. cbv zeta in e.
      rewrite rstart,astart,k0 in e. unfold run_radius,run_angle in e.
      rewrite !Rmult_0_r,exp_0,Rmult_1_r,Rplus_0_r,<-init in e.
      unfold X,Y in e. rewrite (proj1 adm) in e. cbn [origin fst snd] in e.
      rewrite !Rminus_0_r in e. rewrite <- e. symmetry. apply surjective_pairing.
    + split.
      * intros t ht. destruct (data _ ht) as [_ [dx dy]].
        destruct (frame_velocity _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (run t ht)) dx dy) as [f g].
        exact (conj (cont_d _ _ _ f) (cont_d _ _ _ g)).
      * split.
        -- intros t ht. exact (frame_separated _ _ _ _ _ _ _ _ x y
             (proj1 (run t ht)) (proj1 (data t ht))).
        -- split.
           ++ intros t ht. destruct (data t ltac:(lra)) as [fr [dx dy]].
              apply (proj2 (frame_equivalence _ _ _ _ _ _ _ _ _ _ _ _ (proj1 hv)
                 (proj1 (run t ltac:(lra))) dx dy fr)). auto.
           ++ destruct (run T ltac:(lra)) as [_ [_ [rend aend]]].
              rewrite frame_relative,rend,aend,kt. exact done.
Qed.

(** The prescribed center is itself a target. *)
Theorem frame_center_outward v alpha beta P r angle k t
    (ha:FrameAt v alpha beta P r angle k t) :
   Outward v (frame_hunter P r angle) P t.
Proof.
  destruct ha as [hr _ _ _ hp].
  assert (gap:length (r t*cos (angle t)) (r t*sin (angle t))=r t).
  { unfold length,length2.
    pose proof (sin2_cos2 (angle t)) as h. unfold Rsqr in h.
    replace (r t*cos (angle t)*(r t*cos (angle t)) + r t*sin (angle t)*(r t*sin (angle t)))
        with (Rsqr (r t)).
    - apply sqrt_Rsqr. lra.
    - unfold Rsqr. replace (r t*r t) with
        (r t*r t*(sin (angle t)*sin (angle t)+cos (angle t)*cos (angle t)))
      by (rewrite h;ring). ring. }
  unfold Outward. cbv zeta.
  replace (X P t-X (frame_hunter P r angle) t) with (r t*cos (angle t))
    by (unfold X,frame_hunter; cbn [fst];unfold X;ring).
  replace (Y P t-Y (frame_hunter P r angle) t) with (r t*sin (angle t))
    by (unfold Y,frame_hunter; cbn [snd];unfold Y;ring).
  rewrite gap. replace (v*(r t*cos (angle t))/r t) with (v*cos (angle t)) by (field;lra).
  replace (v*(r t*sin (angle t))/r t) with (v*sin (angle t)) by (field;lra).
  exact hp.
Qed.
