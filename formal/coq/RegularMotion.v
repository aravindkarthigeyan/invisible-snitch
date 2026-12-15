(** A physical motion which does not decrease chord lengths cannot
    decrease tangent lengths, even at one-sided endpoints. This check
    needs only differentiability at the point of interest. We pass to
    the limit of squared secant speeds along a geometric sequence. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Main RationalArc CompletedSeparation.
From Snitch Require Import OffAxis.
Local Open Scope R_scope.

Lemma secant_converges f a d (df:derivable_pt_lim f a d) (h:nat->R)
    (cv:Un_cv h 0) (nz:forall n,h n<>0) :
    Un_cv (fun n=>(f (a+h n)-f a)/h n) d.
Proof.
  intros e he. destruct (df e he) as [[delta pd] hd].
  destruct (cv delta pd) as [N c]. exists N. intros n hn.
  specialize (c n hn). unfold R_dist in c. rewrite Rminus_0_r in c.
  exact (hd (h n) (nz n) c).
Qed.

Lemma secant_speed (P:Path) a u v (vel:Velocity P a u v) (h:nat->R)
    (cv:Un_cv h 0) (nz:forall n,h n<>0) :
    Un_cv (fun n=>sqdist (P (a+h n)) (P a)/(h n*h n)) (u*u+v*v).
Proof.
  pose proof (secant_converges _ _ _ (proj1 vel) h cv nz) as x.
  pose proof (secant_converges _ _ _ (proj2 vel) h cv nz) as y.
  refine (Un_cv_ext _ _ _ _
      (CV_plus _ _ _ _ (CV_mult _ _ _ _ x x) (CV_mult _ _ _ _ y y))).
  intro n. unfold sqdist,length2,X,Y. field. exact (nz n).
Qed.

Theorem tangent_comparison (P Q:Path) a u v s t (vel:Velocity P a u v)
    (motion:Velocity Q a s t) (h:nat->R) (cv:Un_cv h 0) (nz:forall n,h n<>0)
    (chords:forall n,sqdist (P (a+h n)) (P a)<=sqdist (Q (a+h n)) (Q a)) :
    u*u+v*v<=s*s+t*t.
Proof.
  refine (@Rle_cv_lim _ _ _ _ _ (secant_speed _ _ _ _ vel _ cv nz)
           (secant_speed _ _ _ _ motion _ cv nz)).
  intro n. unfold Rdiv. apply Rmult_le_compat_r; [|exact (chords n)].
  left. apply Rinv_0_lt_compat. specialize (nz n). nra.
Qed.

(** A single segment from the base parameter suffices, even if only
    the side pointing toward the lower endpoint is available. *)
Lemma tangent_on_segment (P Q:Path) a u v s t (vel:Velocity P a u v)
    (motion:Velocity Q a s t) b (ne:b<>a)
    (chords:forall x, (a<=x<=b \/ b<=x<=a) ->
        sqdist (P x) (P a)<=sqdist (Q x) (Q a)) :
    u*u+v*v<=s*s+t*t.
Proof.
  refine (tangent_comparison _ _ _ _ _ _ _ vel motion _ (cv_pow_half (b-a)) _ _).
  - intro n. pose proof (pow_lt 2 n ltac:(lra)). intro eq.
    apply ne. apply (Rmult_eq_reg_r (/2^n)); [|apply Rinv_neq_0_compat;lra].
    unfold Rdiv in eq. nra.
  - intro n. apply chords.
    pose proof (pow_incr 1 2 n ltac:(lra)) as h. rewrite pow1 in h.
    assert (ip:0</2^n) by (apply Rinv_0_lt_compat;lra).
    pose proof (Rinv_le_contravar 1 _ Rlt_0_1 h) as inv. rewrite Rinv_1 in inv.
    unfold Rdiv. destruct (Rle_dec a b); [left|right]; split; nra.
Qed.

Theorem tangent_on_interval (P Q:Path) l r a u v s t (lr:l<r) (ha:l<=a<=r)
    (vel:Velocity P a u v) (motion:Velocity Q a s t)
    (chords:forall x y, l<=x<=r -> l<=y<=r ->
        sqdist (P x) (P y)<=sqdist (Q x) (Q y)) :
    u*u+v*v<=s*s+t*t.
Proof.
  destruct (Req_dec a l) as [eq|ne].
  - apply (tangent_on_segment _ _ _ _ _ _ _ vel motion r ltac:(lra)).
    intros x hx. apply chords; lra.
  - apply (tangent_on_segment _ _ _ _ _ _ _ vel motion l ltac:(lra)).
    intros x hx. apply chords; lra.
Qed.

Theorem immersion_by_expansion (P Q:Path)
    (smooth:forall n,Corder n (X Q) /\ Corder n (Y Q))
    (chords:forall x y, 0<x<1 -> 0<y<1 ->
        sqdist (P x) (P y)<=sqdist (Q x) (Q y))
    a (ha:0<a<1) u v (vel:Velocity P a u v) (nz:0<u*u+v*v) :
    exists s t, Velocity Q a s t /\ 0<s*s+t*t /\ u*u+v*v<=s*s+t*t.
Proof.
  destruct (smooth 1%nat) as [[_ [dx [hx _]]] [_ [dy [hy _]]]].
  assert (dq:Velocity Q a (dx a) (dy a)) by exact (conj (hx _ ha) (hy _ ha)).
  assert (speed:u*u+v*v<=dx a*dx a+dy a*dy a).
  { apply (tangent_on_segment _ _ _ _ _ _ _ vel dq (a/2) ltac:(lra)).
    intros x h. apply chords; lra. }
  exists (dx a),(dy a). split; [exact dq|]. split; lra.
Qed.

Theorem endAfter_immersion p (hp:(2<=p)%nat) T (ht:0<=T) (P:Path)
    (safe:forall x,0<x<1 -> ~struck p T (P x))
    (smooth:forall n,Corder n (X (fun x=>endAfter p T (P x))) /\
                      Corder n (Y (fun x=>endAfter p T (P x))))
    a (ha:0<a<1) u v (vel:Velocity P a u v) (nz:0<u*u+v*v) :
    exists s t,Velocity (fun x=>endAfter p T (P x)) a s t /\
         0<s*s+t*t /\ u*u+v*v<=s*s+t*t.
Proof.
  refine (immersion_by_expansion _ _ smooth _ _ ha _ _ vel nz).
  intros x y hx hy. exact (endAfter_expands p hp T ht _ _ (safe _ hx) (safe _ hy)).
Qed.

Theorem regular_by_expansion (P Q:Path) l r (hl:0<l) (lr:l<r) (hr:r<1)
    (src:RegularParam l r P)
    (smooth:forall n,Corder n (X Q) /\ Corder n (Y Q))
    (chords:forall x y,l<=x<=r -> l<=y<=r ->
        sqdist (P x) (P y)<=sqdist (Q x) (Q y)) :
    RegularParam l r Q.
Proof.
  split; [exact smooth|]. intros a ha.
  destruct (proj2 src a ha) as [u [v [vel nz]]].
  destruct (smooth 1%nat) as [[_ [dx [hx _]]] [_ [dy [hy _]]]].
  assert (dq:Velocity Q a (dx a) (dy a)) by (split;[apply hx|apply hy];lra).
  pose proof (tangent_on_interval _ _ _ _ _ _ _ _ _ lr ha vel dq chords).
  exists (dx a),(dy a). split; [exact dq|lra].
Qed.

(** Distinct points with the same image would have zero distance. *)
Lemma expansion_equal (P Q:Path) x y
    (h:sqdist (P x) (P y)<=sqdist (Q x) (Q y))
    (eq:Q x=Q y) : P x=P y.
Proof.
  rewrite eq in h. unfold sqdist,length2 in h. rewrite !Rminus_diag in h.
  destruct (P x) as [a b], (P y) as [c d]. cbn [fst snd] in h.
  pose proof (Rle_0_sqr (a-c)). pose proof (Rle_0_sqr (b-d)).
  unfold Rsqr in *. f_equal; nra.
Qed.

(** No compactness argument or uniform separation from the hunter
    is needed. Smoothness of the moved curve is a separate input. *)
Theorem endAfter_component p (hp:(2<=p)%nat) T (ht:0<=T)
    C P l r (hl:0<l) (lr:l<r) (hr:r<1)
    (src:RegularParam l r P) (shape:IsArc l r P \/ IsLoop l r P)
    (trace:forall z,C z <-> exists a,l<=a<=r /\ z=P a)
    (safe:forall z,C z -> ~struck p T z)
    (smooth:forall n,Corder n (X (fun x=>endAfter p T (P x))) /\
                      Corder n (Y (fun x=>endAfter p T (P x)))) :
    Component (postWait p T C) /\ ~postWait p T C origin.
Proof.
  set (Q:=fun x=>endAfter p T (P x)) in *.
  assert (safe':forall a,l<=a<=r -> ~struck p T (P a)).
  { intros a ha. apply safe,trace. now exists a. }
  assert (chords:forall x y,l<=x<=r -> l<=y<=r ->
          sqdist (P x) (P y)<=sqdist (Q x) (Q y)).
  { intros x y hx hy. exact (endAfter_expands _ hp _ ht _ _ (safe' x hx) (safe' y hy)). }
  split.
  - exists Q,l,r. split;[exact hl|]. split;[exact lr|]. split;[exact hr|].
    split;[exact (regular_by_expansion _ _ _ _ hl lr hr src smooth chords)|].
    split.
    + destruct shape as [arc|[loop seam]].
      * left. intros x y hx hy eq. apply arc; [assumption|assumption|].
        exact (expansion_equal _ _ _ _ (chords x y hx hy) eq).
      * right. split.
        -- intros x y hx hy eq. apply loop; [assumption|assumption|].
           exact (expansion_equal _ _ _ _ (chords x y ltac:(lra) ltac:(lra)) eq).
        -- intros x hx ux. unfold Q. now rewrite seam by assumption.
    + intro z. rewrite (postWait_iff p hp T ht C z). split.
      * intros [x [cx [nx eq]]]. destruct (proj1 (trace _) cx) as [a [ha ->]].
        exists a. split; assumption.
      * intros [a [ha ->]]. exists (P a). split.
        -- apply trace. now exists a.
        -- split; [exact (safe' a ha)|reflexivity].
  - intro h. destruct (proj1 (postWait_iff p hp T ht C origin) h) as [x [_ [nx eq]]].
    exact (radial_alive _ _ (runEnd_nonzero p hp T ht _ nx) Rle_0_1 (eq_sym eq)).
Qed.

(** Off the axis, the available explicit formula also supplies the
    smoothness hypothesis. Arcs and loops are both covered. *)
Theorem off_axis_component p (hp:(2<=p)%nat) T (ht:0<=T)
    C P l r (hl:0<l) (lr:l<r) (hr:r<1)
    (src:RegularParam l r P) (shape:IsArc l r P \/ IsLoop l r P)
    (trace:forall z,C z <-> exists a,l<=a<=r /\ z=P a)
    (off:forall a,0<a<1 -> Y P a<>0) :
    Component (postWait p T C) /\ ~postWait p T C origin.
Proof.
  refine (endAfter_component p hp T ht C P l r hl lr hr src shape trace _
      (proj2 (off_axis_smooth _ hp T _ (proj1 src) off))).
  intros z cz. destruct (proj1 (trace _) cz) as [a [ha ->]].
  intros [eq _]. exact (off a ltac:(lra) eq).
Qed.
