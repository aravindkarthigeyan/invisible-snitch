(** A smooth parameter with nonzero velocity gives actual embedded arcs
    on sufficiently short closed subintervals, including one-sided
    intervals at an endpoint with a smooth extension. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export Model Main RationalArc.
Local Open Scope R_scope.

Definition arc_image (P:Path) (l r:R) : Family :=
   fun z=>exists x,l<=x<=r /\ z=P x.

Lemma arc_positive_near f a (hf:continuity_pt f a) (hp:0<f a) :
   exists d,0<d /\ forall x,Rabs(x-a)<d -> 0<f x.
Proof.
  destruct (hf _ hp) as [d [hd near]]. exists d. split; [exact hd|].
  intros x hx. destruct (Req_dec x a) as [->|ne]; [exact hp|].
  specialize (near x ltac:(split;[split;[exact I|lra]|exact hx])).
  change (Rabs(f x-f a)<f a) in near. apply Rabs_def2 in near. lra.
Qed.

Lemma arc_nonzero_near P a (ca:ContinuousAt P a) (nz:P a<>origin) :
   exists d,0<d /\ forall x,Rabs(x-a)<d -> P x<>origin.
Proof.
  set (f:=fun x=>X P x*X P x+Y P x*Y P x).
  assert (cf:continuity_pt f a) by exact (continuity_pt_plus _ _ _
    (continuity_pt_mult _ _ _ (proj1 ca) (proj1 ca))
    (continuity_pt_mult _ _ _ (proj2 ca) (proj2 ca))).
  assert (pos:0<f a).
  { unfold f,X,Y. destruct (P a) as [u v]. cbn.
    destruct (Req_dec u 0), (Req_dec v 0);try nra. subst. contradiction (nz eq_refl). }
  destruct (arc_positive_near _ _ cf pos) as [d [hd ok]].
  exists d. split; [exact hd|]. intros x hx eq. specialize (ok _ hx).
  unfold f,X,Y in ok. rewrite eq in ok. unfold origin in ok. cbn in ok. lra.
Qed.

(** Project onto the fixed tangent at a. Its derivative is bounded
    below by half the squared speed at a throughout a neighborhood. *)
Lemma tangent_control (P:Path) a u v
    (hs:Corder 1 (X P) /\ Corder 1 (Y P)) (ha:0<a<1)
    (hv:Velocity P a u v) (speed:0<u*u+v*v) :
    exists delta,0<delta /\
      forall x,Rabs(x-a)<delta -> 0<x<1 /\
        exists dx dy,Velocity P x dx dy /\ (u*u+v*v)/2<u*dx+v*dy.
Proof.
  destruct hs as [[_ [dx [xp xs]]] [_ [dy [yp ys]]]].
  set (g:=fun t=>u*dx t+v*dy t-(u*u+v*v)/2).
  assert (cont:continuity_pt g a).
  { exact (continuity_pt_minus _ _ _
      (continuity_pt_plus _ _ _ (continuity_pt_scal _ u _ (proj1 xs a ha))
         (continuity_pt_scal _ v _ (proj1 ys a ha)))
      (cont_d _ _ _ (derivable_pt_lim_const _ _))). }
  assert (pos:0<g a).
  { unfold g. rewrite (uniqueness_limite _ _ _ _ (xp _ ha) (proj1 hv)),
       (uniqueness_limite _ _ _ _ (yp _ ha) (proj2 hv)). lra. }
  destruct (arc_positive_near _ _ cont pos) as [d [pd ok]].
  exists (Rmin d (Rmin a (1-a))). split; [apply Rmin_pos;[exact pd|apply Rmin_pos;lra]|].
  intros x hx. specialize (ok x (Rlt_le_trans _ _ _ hx (Rmin_l _ _))).
  pose proof (Rmin_r d (Rmin a (1-a))). pose proof (Rmin_l a (1-a)).
  pose proof (Rmin_r a (1-a)). apply Rabs_def2 in hx.
  assert (h:0<x<1) by lra.
  split; [exact h|]. exists (dx x),(dy x).
  split; [exact (conj (xp x h) (yp x h))|unfold g in ok;lra].
Qed.

Theorem local_arc_control (P:Path) a u v
    (hs:Corder 1 (X P) /\ Corder 1 (Y P)) (ha:0<a<1)
    (hv:Velocity P a u v) (speed:0<u*u+v*v) (nz:P a<>origin) :
    exists delta,0<delta /\
    (forall x,Rabs(x-a)<delta -> 0<x<1 /\ P x<>origin /\
      exists dx dy,Velocity P x dx dy /\ 0<dx*dx+dy*dy) /\
    (forall x y,Rabs(x-a)<delta -> Rabs(y-a)<delta -> x<y ->
      (u*u+v*v)/2*(y-x)<u*(X P y-X P x)+v*(Y P y-Y P x)).
Proof.
  destruct (tangent_control _ _ _ _ hs ha hv speed) as [d [pd ok]].
  destruct (arc_nonzero_near P a
    (conj (cont_d _ _ _ (proj1 hv)) (cont_d _ _ _ (proj2 hv))) nz) as [e [pe avoid]].
  exists (Rmin d e). split; [apply Rmin_pos;assumption|]. split.
  - intros x hx. destruct (ok x (Rlt_le_trans _ _ _ hx (Rmin_l _ _)))
      as [unit [dx [dy [der inc]]]].
    split; [exact unit|]. split; [exact (avoid _ (Rlt_le_trans _ _ _ hx (Rmin_r _ _)))|].
    exists dx,dy. split; [exact der|].
    destruct (Req_dec dx 0), (Req_dec dy 0);nra.
  - intros x y hx hy lt.
    assert (near:forall t,x<=t<=y -> Rabs(t-a)<d).
    { apply Rabs_def2 in hx,hy. pose proof (Rmin_l d e).
      intros t ht. apply Rabs_def1;lra. }
    destruct hs as [[_ [dx [xp _]]] [_ [dy [yp _]]]].
    set (g:=fun t=>u*X P t+v*Y P t).
    set (dg:=fun t=>u*dx t+v*dy t).
    assert (der:forall t,x<=t<=y -> derivable_pt_lim g t (dg t)).
    { intros t ht. pose proof (proj1 (ok _ (near t ht))) as unit.
      exact (derivable_pt_lim_plus _ _ _
         _ _ (derivable_pt_lim_scal _ u _ _ (xp t unit))
             (derivable_pt_lim_scal _ v _ _ (yp t unit))). }
    destruct (MVT_cor2 g dg x y lt der) as [t [eq ht]].
    destruct (ok _ (near t ltac:(lra))) as [unit [b [c [[db dc] inc]]]].
    rewrite <- (uniqueness_limite _ _ _ _ (xp _ unit) db),
      <- (uniqueness_limite _ _ _ _ (yp _ unit) dc) in inc.
    pose proof (Rmult_lt_compat_r (y-x) _ _ ltac:(lra) inc).
    unfold g,dg in eq. nra.
Qed.

Theorem local_arc_subinterval (P:Path) a u v
    (hs:forall n,Corder n (X P) /\ Corder n (Y P)) (ha:0<a<1)
    (hv:Velocity P a u v) (speed:0<u*u+v*v) (nz:P a<>origin) :
    exists delta,0<delta /\ forall l r,
      a-delta<l -> l<r -> r<a+delta ->
      0<l /\ r<1 /\ RegularParam l r P /\ IsArc l r P /\
      Component (arc_image P l r) /\ ~arc_image P l r origin.
Proof.
  destruct (local_arc_control _ _ _ _ (hs 1%nat) ha hv speed nz) as [d [pd [ctrl inc]]].
  exists d. split; [exact pd|]. intros l r hl lr hr.
  assert (near:forall x,l<=x<=r -> Rabs(x-a)<d)
    by (intros;apply Rabs_def1;lra).
  assert (left:0<l) by exact (proj1 (proj1 (ctrl l (near l ltac:(lra))))).
  assert (right:r<1) by exact (proj2 (proj1 (ctrl r (near r ltac:(lra))))).
  assert (reg:RegularParam l r P).
  { split; [exact hs|]. intros x hx. exact (proj2 (proj2 (ctrl _ (near _ hx)))). }
  assert (arc:IsArc l r P).
  { assert (ne:forall x y,l<=x<=r -> l<=y<=r -> x<y -> P x<>P y).
    { intros x y hx hy lt eq. specialize (inc _ _ (near x hx) (near y hy) lt).
      unfold X,Y in inc. rewrite eq in inc. rewrite !Rminus_diag in inc.
      pose proof (Rmult_lt_0_compat (u*u+v*v) (y-x) speed ltac:(lra)). nra. }
    intros x y hx hy eq. destruct (Rtotal_order x y) as [lt|[e|gt]].
    - contradiction (ne x y hx hy lt eq).
    - exact e.
    - contradiction (ne y x hy hx gt (eq_sym eq)). }
  split; [exact left|]. split; [exact right|]. split; [exact reg|]. split; [exact arc|].
  split.
  - exists P,l,r. split; [exact left|]. split; [exact lr|]. split; [exact right|].
    split; [exact reg|]. split; [left;exact arc|intro;reflexivity].
  - intros [x [hx eq]]. exact (proj1 (proj2 (ctrl _ (near _ hx))) (eq_sym eq)).
Qed.

Theorem local_arc (P:Path) a u v
    (hs:forall n,Corder n (X P) /\ Corder n (Y P)) (ha:0<a<1)
    (hv:Velocity P a u v) (speed:0<u*u+v*v) (nz:P a<>origin) :
    exists delta,0<delta /\ forall l r,l<=a<=r -> l<r -> r-l<delta ->
      0<l /\ r<1 /\ RegularParam l r P /\ IsArc l r P /\
      Component (arc_image P l r) /\ ~arc_image P l r origin.
Proof.
  destruct (local_arc_subinterval _ _ _ _ hs ha hv speed nz) as [d [pd ok]].
  exists d. split; [exact pd|]. intros l r hl lr width. apply ok;lra.
Qed.

(** Useful for two new limiting endpoints. Distinct center values
    provide a single radius on which the two arcs are disjoint. *)
Lemma scalar_apart_near f g a (cf:continuity_pt f a) (cg:continuity_pt g a)
    (ne:f a<>g a) :
    exists d,0<d /\ forall x y,Rabs(x-a)<d -> Rabs(y-a)<d -> f x<>g y.
Proof.
  set (e:=Rabs(f a-g a)/3).
  assert (pe:0<e) by (unfold e;pose proof (Rabs_pos_lt (f a-g a) ltac:(lra));lra).
  destruct (cf _ pe) as [r [pr fr]]. destruct (cg _ pe) as [s [ps gs]].
  exists (Rmin r s). split; [apply Rmin_pos;lra|]. intros x y hx hy eq.
  assert (fx:Rabs(f x-f a)<e).
  { destruct (Req_dec x a) as [->|nx]; [now rewrite Rminus_diag,Rabs_R0|].
    apply fr. split; [split; [exact I|lra]|exact (Rlt_le_trans _ _ _ hx (Rmin_l _ _))]. }
  assert (gy:Rabs(g y-g a)<e).
  { destruct (Req_dec y a) as [->|ny]; [now rewrite Rminus_diag,Rabs_R0|].
    apply gs. split; [split; [exact I|lra]|exact (Rlt_le_trans _ _ _ hy (Rmin_r _ _))]. }
  apply Rabs_def2 in fx,gy. unfold e in *.
  destruct (Rcase_abs (f a-g a)); [rewrite Rabs_left in * by lra|rewrite Rabs_right in * by lra];lra.
Qed.

Lemma paths_apart_near P Q a (cp:ContinuousAt P a) (cq:ContinuousAt Q a)
    (ne:P a<>Q a) :
    exists d,0<d /\ forall x y,Rabs(x-a)<d -> Rabs(y-a)<d -> P x<>Q y.
Proof.
  destruct (Req_dec (X P a) (X Q a)) as [same|diff].
  - assert (diff:Y P a<>Y Q a).
    { intro eq. apply ne. unfold X,Y in *. destruct (P a),(Q a). cbn in *. congruence. }
    destruct (scalar_apart_near _ _ _ (proj2 cp) (proj2 cq) diff) as [d [pd ok]].
    exists d. split; [exact pd|]. intros x y hx hy eq. apply (ok _ _ hx hy). unfold Y. now rewrite eq.
  - destruct (scalar_apart_near _ _ _ (proj1 cp) (proj1 cq) diff) as [d [pd ok]].
    exists d. split; [exact pd|]. intros x y hx hy eq. apply (ok _ _ hx hy). unfold X. now rewrite eq.
Qed.

Theorem local_arc_pair (P Q:Path) a
    (reg:forall F,F=P \/ F=Q ->
      (forall n,Corder n (X F) /\ Corder n (Y F)) /\ F a<>origin /\
      exists u v,Velocity F a u v /\ 0<u*u+v*v)
    (ha:0<a<1) (ne:P a<>Q a) :
   exists delta,0<delta /\ forall l r,a-delta<l -> l<r -> r<a+delta ->
      (forall z,arc_image P l r z -> ~arc_image Q l r z) /\
      FamilyOfCurves (fun z=>arc_image P l r z \/ arc_image Q l r z).
Proof.
  destruct (reg P (or_introl eq_refl)) as [sp [np [u [v [vp ep]]]]].
  destruct (reg Q (or_intror eq_refl)) as [sq [nq [w [k [vq eq]]]]].
  destruct (local_arc_subinterval _ _ _ _ sp ha vp ep np) as [r1 [p1 cp]].
  destruct (local_arc_subinterval _ _ _ _ sq ha vq eq nq) as [r2 [p2 cq]].
  destruct (paths_apart_near P Q a
    (conj (cont_d _ _ _ (proj1 vp)) (cont_d _ _ _ (proj2 vp)))
    (conj (cont_d _ _ _ (proj1 vq)) (cont_d _ _ _ (proj2 vq))) ne)
    as [r3 [p3 apart]].
  exists (Rmin r1 (Rmin r2 r3)). split; [apply Rmin_pos;[exact p1|now apply Rmin_pos]|].
  intros l r hl lr hr.
  pose proof (Rmin_l r1 (Rmin r2 r3)). pose proof (Rmin_r r1 (Rmin r2 r3)).
  pose proof (Rmin_l r2 r3). pose proof (Rmin_r r2 r3).
  destruct (cp l r ltac:(lra) lr ltac:(lra)) as [_ [_ [_ [_ [pc pn]]]]].
  destruct (cq l r ltac:(lra) lr ltac:(lra)) as [_ [_ [_ [_ [qc qn]]]]].
  assert (disj:forall z,arc_image P l r z -> ~arc_image Q l r z).
  { intros z [x [hx ->]] [y [hy eq']].
    exact (apart x y ltac:(apply Rabs_def1;lra) ltac:(apply Rabs_def1;lra) eq'). }
  split; [exact disj|].
  apply (add_curve (arc_image P l r) (arc_image Q l r)); try assumption; [|intro;tauto].
  apply (add_curve (arc_image Q l r) (fun _=>False)); try assumption.
  - apply empty_curves. intro. tauto.
  - intros. tauto.
  - intro. tauto.
Qed.
