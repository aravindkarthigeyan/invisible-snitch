(** Choosing a regular ray that actually meets a loop. Use a farthest
    point of the loop and align its bearing horizontally. Its nonzero
    tangent is perpendicular to the radial direction, so nearby
    bearings fill an open interval. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export RayFamily RotateFamily Similarity.
From Snitch Require Import Geometry.
Local Open Scope R_scope.

Lemma curves_exclude_origin C (hc:FamilyOfCurves C) : ~C origin.
Proof.
  induction hc as [C no|A B C ha ho hb ih disj un].
  - apply no.
  - rewrite un. tauto.
Qed.

(** A maximum at an endpoint is treated at the left seam. Periodicity
    provides the local maximum on both sides needed for Fermat's rule. *)
Lemma loop_peak P l r (hl:0<l) (lr:l<r) (hr:r<1)
    (reg:RegularParam l r P) (loop:IsLoop l r P) :
    exists x dx dy, l<=x<r /\ Velocity P x dx dy /\
      0<dx*dx+dy*dy /\ X P x*dx+Y P x*dy=0.
Proof.
  set (g:=fun a=>norm2 (X P a) (Y P a)).
  assert (cont:forall t,l<=t<=r -> continuity_pt g t).
  { intros t ht. destruct (proj2 reg _ ht) as [dx [dy [[hx hy] _]]].
    exact (cont_d _ _ _ (norm2_D _ _ _ _ _ hx hy)). }
  pose proof (proj2 loop) as per.
  assert (period:forall t,0<t -> t+(r-l)<1 -> g t=g (t+(r-l))).
  { intros t ht ht'. unfold g,X,Y. now rewrite (per t ht ht'). }
  assert (eq:g l=g r).
  { pose proof (period l hl ltac:(lra)) as h. now replace (l+(r-l)) with r in h by ring. }
  assert (ext:exists x,l<=x<r /\ forall y,l<=y<=r -> g y<=g x).
  { destruct (continuity_ab_maj g _ _ (Rlt_le _ _ lr) cont) as [a [ma ha]].
    destruct (Req_dec a r) as [->|h].
    - exists l. split; [lra|]. rewrite eq. exact ma.
    - exists a. split; [lra|exact ma]. }
  destruct ext as [x [hx mx]].
  destruct (proj2 reg x ltac:(lra)) as [dx [dy [vel sp]]].
  pose proof (norm2_D _ _ _ _ _ (proj1 vel) (proj2 vel)) as dg.
  assert (max:forall t,Rmax 0 (2*l-r)<t -> t<r -> g t<=g x).
  { intros t low hi. pose proof (Rmax_l 0 (2*l-r)). pose proof (Rmax_r 0 (2*l-r)).
    destruct (Rle_dec l t).
    - apply mx. lra.
    - rewrite period by lra. apply mx. lra. }
  assert (lt:Rmax 0 (2*l-r)<x) by (unfold Rmax;destruct Rle_dec;lra).
  pose (pr:=exist (derivable_pt_lim g x) _ dg).
  pose proof (deriv_maximum g _ _ _ pr lt (proj2 hx) max) as n.
  rewrite (derive_pt_eq_0 _ _ _ _ dg) in n.
  exists x,dx,dy. split; [exact hx|]. split; [exact vel|]. split; lra.
Qed.

Lemma align_peak P x dx dy (ne:P x<>origin) (vel:Velocity P x dx dy)
    (sp:0<dx*dx+dy*dy) (dot:X P x*dx+Y P x*dy=0) :
   exists c d m, c*c+d*d=1 /\
      0<c*X P x-d*Y P x /\ d*X P x+c*Y P x=0 /\
      derivable_pt_lim (fun a=>d*X P a+c*Y P a) x m /\ m<>0.
Proof.
  set (u:=X P x). set (v:=Y P x). fold u v in dot.
  assert (pos:0<u*u+v*v).
  { destruct (Req_dec u 0), (Req_dec v 0); try nra.
    exfalso. apply ne. unfold u,v,X,Y in *. destruct (P x). cbn in *. now subst. }
  set (s:=sqrt (u*u+v*v)).
  assert (hs:0<s) by (apply sqrt_lt_R0;exact pos).
  assert (ss:s*s=u*u+v*v) by (apply sqrt_def;lra).
  set (c:=u/s). set (d:= -v/s).
  exists c,d,(d*dx+c*dy). split.
  - unfold c,d. field_simplify_eq;nra.
  - split.
    + unfold c,d. change (0<u/s*u- -v/s*v).
      replace (u/s*u - -v/s*v) with ((u*u+v*v)/s) by (field;lra).
      now apply Rdiv_lt_0_compat.
    + split; [unfold c,d,u,v;field;lra|]. split.
      * exact (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_scal _ d _ _ (proj1 vel))
             (derivable_pt_lim_scal _ c _ _ (proj2 vel))).
      * intro eq.
        assert (cross:u*dy-v*dx=0).
        { replace (u*dy-v*dx) with (s*(d*dx+c*dy)) by (unfold c,d;field;lra).
          rewrite eq. ring. }
        pose proof (Rmult_lt_0_compat _ _ pos sp) as positive.
        replace ((u*u+v*v)*(dx*dx+dy*dy)) with
            ((u*dx+v*dy)^2+(u*dy-v*dx)^2) in positive by ring.
        rewrite dot,cross in positive. lra.
Qed.

Lemma slopes_near_zero (U W:R->R) x r m (hx:x<r)
    (cu:forall y,x<=y<=r -> continuity_pt U y)
    (cw:forall y,x<=y<=r -> continuity_pt W y)
    (hu:0<U x) (hw:W x=0)
    (hd:derivable_pt_lim W x m) (hm:m<>0) :
    exists a b,a<b /\ forall t,a<t<b ->
       exists y,x<=y<=r /\ 0<U y /\ W y=t*U y.
Proof.
  destruct (simple_zero_isolated W x m hw hd hm) as [e [pe unique]].
  destruct (cu x ltac:(lra) _ hu) as [d [pd close]].
  set (y:=x+Rmin (r-x) (Rmin (e/2) (d/2))).
  assert (ys:x<y /\ y<=r /\ y-x<e /\ y-x<d).
  { unfold y,Rmin. repeat destruct Rle_dec; lra. }
  assert (away:W y<>0).
  { intro eq. pose proof (unique y ltac:(apply Rabs_def1;lra) eq). lra. }
  assert (pos:forall z,x<=z<=y -> 0<U z).
  { intros z hz. destruct (Req_dec z x) as [->|hn]; [exact hu|].
    specialize (close z ltac:(split;[split;[exact I|lra]|apply Rabs_def1;lra])).
    change (Rabs(U z-U x)<U x) in close. apply Rabs_def2 in close. lra. }
  set (s:=W y/U y).
  pose proof (pos y ltac:(lra)) as py.
  assert (se:s*U y=W y) by (unfold s;field;lra).
  assert (ct:forall t z,x<=z<=y -> continuity_pt (fun z=>W z-t*U z) z).
  { intros t z hz. exact (continuity_pt_minus _ _ _ (cw z ltac:(lra))
      (continuity_pt_scal _ t _ (cu z ltac:(lra)))). }
  destruct (Rlt_dec s 0).
  - exists s,0. split; [assumption|]. intros t ht.
    destruct (IVT_interv (fun z=>- (W z-t*U z)) x y
      (fun z hz=>continuity_pt_opp _ _ (ct t z hz)) (proj1 ys)
      ltac:(nra) ltac:(nra)) as [z [hz eq]].
    exists z. split; [lra|]. split; [exact (pos _ hz)|lra].
  - exists 0,s. split; [nra|]. intros t ht.
    destruct (IVT_interv _ _ _ (ct t) (proj1 ys) ltac:(nra) ltac:(nra))
      as [z [hz eq]].
    exists z. split; [lra|]. split; [exact (pos _ hz)|lra].
Qed.

(** D may consist of all loop labels, or of any larger family avoiding
    the origin and containing the displayed loop. *)
Definition ContainsLoop (D:Family) :=
  exists P l r, 0<l /\ l<r /\ r<1 /\ RegularParam l r P /\
    IsLoop l r P /\ forall y,l<=y<=r -> D (P y).

Theorem loop_span D (ho:~D origin) (hd:ContainsLoop D) :
    exists c d a b,c*c+d*d=1 /\ a<b /\
      forall t,a<t<b -> exists z,Image 1 c d D z /\ OnRay t z.
Proof.
  destruct hd as [P [l [r [hl [lr [hr [reg [loop hD]]]]]]]].
  destruct (loop_peak _ _ _ hl lr hr reg loop) as [x [dx [dy [hx [vel [sp dot]]]]]].
  assert (ne:P x<>origin) by (intro eq;apply ho;rewrite <-eq;apply hD;lra).
  destruct (align_peak _ _ _ _ ne vel sp dot) as [c [d [m [rot [pos [zero [der nm]]]]]]].
  set (U:=fun y=>c*X P y-d*Y P y).
  set (W:=fun y=>d*X P y+c*Y P y).
  assert (cont:forall y,x<=y<=r -> continuity_pt U y /\ continuity_pt W y).
  { intros y hy. destruct (proj2 reg y ltac:(lra)) as [u [v [[px py] _]]].
    pose proof (cont_d _ _ _ px) as cx. pose proof (cont_d _ _ _ py) as cy.
    split.
    - exact (continuity_pt_minus _ _ _ (continuity_pt_scal _ c _ cx)
              (continuity_pt_scal _ d _ cy)).
    - exact (continuity_pt_plus _ _ _ (continuity_pt_scal _ d _ cx)
              (continuity_pt_scal _ c _ cy)). }
  destruct (slopes_near_zero U W x r m (proj2 hx)
    (fun y h=>proj1 (cont y h)) (fun y h=>proj2 (cont y h)) pos zero der nm)
      as [a [b [ab meet]]].
  exists c,d,a,b. split; [exact rot|]. split; [exact ab|].
  intros t ht. destruct (meet t ht) as [y [hy [uy wy]]].
  exists (similarity 1 c d (P y)). split.
  - exists (P y). split; [apply hD;lra|reflexivity].
  - change (0<1*U y /\ 1*W y=t*(1*U y)). rewrite !Rmult_1_l. tauto.
Qed.

(** D selects the labels whose first encounter terminates the run.
    Earlier crossings in C outside D are allowed. Coordinates in the
    conclusion are in the rotated frame. *)
Theorem loop_ray_exists C (hc:FamilyOfCurves C) (D:Family)
    (sub:forall z,D z -> C z) (hd:ContainsLoop D) :
  exists c d t,c*c+d*d=1 /\ GoodFamily t (Image 1 c d C) /\
      exists z,Image 1 c d D z /\ OnRay t z /\
        forall y,Image 1 c d D y -> OnRay t y ->
          fst z<=fst y /\ (fst z=fst y -> z=y).
Proof.
  assert (ho:~D origin) by (intro h; exact (curves_exclude_origin _ hc (sub _ h))).
  destruct (loop_span _ ho hd) as [c [d [a [b [rot [ab meet]]]]]].
  assert (isub:forall z,Image 1 c d D z -> Image 1 c d C z).
  { intros z [x [h ->]]. exists x. split; [exact (sub x h)|reflexivity]. }
  destruct (generic_first_crossing _ (rotate_family c d rot C hc)
    _ isub a b ab meet) as [t [_ result]].
  exists c,d,t. split; [exact rot|exact result].
Qed.
