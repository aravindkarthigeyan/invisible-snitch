(** A transverse crossing supplies its own smooth local coordinate.
    Use d*Y where d=Y'(a) to treat both orientations with a single
    increasing inverse. The rescaling keeps the entire new parameter
    interval strictly inside the original smooth chart. *)
From Coq Require Import Reals Ranalysis5 Field Psatz.
From Snitch Require Export InverseSmooth.
Local Open Scope R_scope.

Theorem corder_comp n f g (hf:Corder n f) (hg:Corder n g)
    (range:forall t,0<t<1 -> 0<g t<1) : Corder n (fun t=>f (g t)).
Proof.
  revert f g hf hg range. induction n; intros f g hf hg range; split.
  1,3: intros t ht; exact (continuity_pt_comp g f t
    (corder_cont _ _ hg _ ht) (corder_cont _ _ hf _ (range t ht))).
  - exact I.
  - pose proof (corder_drop _ _ hg) as g'.
    destruct hf as [_ [u [du hu]]], hg as [_ [v [dv hv]]].
    exists (fun t=>u (g t)*v t). split.
    + intros t ht. exact (derivable_pt_lim_comp _ _ _ _ _ (dv t ht) (du _ (range t ht))).
    + exact (corder_mult _ _ _ (IHn _ _ hu g' range) hv).
Qed.

Lemma crossing_cont (f:R->R) a e (h:continuity_pt f a) (he:0<e) :
    exists r,0<r /\ forall x,Rabs(x-a)<r -> Rabs(f x-f a)<e.
Proof.
  destruct (h e he) as [r [pos hnear]]. exists r. split; [exact pos|].
  intros x hx. destruct (Req_dec x a) as [->|ne].
  - rewrite Rminus_diag,Rabs_R0. exact he.
  - apply hnear. split; [split;[exact I|congruence]|exact hx].
Qed.

Lemma crossing_increasing F D b c (bc:b<c)
    (der:forall t,b<=t<=c -> derivable_pt_lim F t (D t))
    (pos:forall t,b<=t<=c -> 0<D t) :
    F b<F c /\ exists g, (forall y,F b<y<F c -> b<=g y<=c /\ F (g y)=y /\
        derivable_pt_lim g y (1/D (g y))) /\
      (forall x,b<=x<=c -> g(F x)=x).
Proof.
  assert (inc:forall x y,b<=x -> x<y -> y<=c -> F x<F y).
  { intros x y hx h hy. destruct (MVT_cor2 F D x y h (fun z hz=>der z ltac:(lra)))
      as [z [eq hz]]. pose proof (pos z ltac:(lra)). nra. }
  pose proof (inc b c (Rle_refl _) bc (Rle_refl _)) as ends.
  split; [exact ends|].
  assert (reg:forall x,b<=x<=c -> derivable_pt F x).
  { intros x hx. exists (D x). exact (der x hx). }
  assert (ct:forall x,b<=x<=c -> continuity_pt F x)
    by (intros x hx;apply derivable_continuous_pt;apply reg;exact hx).
  set (cl:=fun x=>Rmin (Rmax x (F b)) (F c)).
  assert (inbox:forall y,F b<=cl y<=F c).
  { intro y. unfold cl. split; [apply Rmin_glb; [apply Rmax_r|lra]|apply Rmin_r]. }
  pose (pre:=fun y=>f_interv_is_interv F b c (cl y) bc (inbox y) ct).
  pose (g:=fun y=>proj1_sig (pre y)).
  assert (ok:forall y,F b<=y -> y<=F c -> b<=g y<=c).
  { intros y _ _. exact (proj1 (proj2_sig (pre y))). }
  assert (inv:forall y,F b<=y -> y<=F c -> comp F g y=id y).
  { intros y hy hy'. change (F (proj1_sig (pre y))=y).
    rewrite (proj2 (proj2_sig (pre y))). unfold cl.
    rewrite Rmax_left,Rmin_left; lra. }
  exists g. split.
  - intros y hy.
    pose proof (ok y ltac:(lra) ltac:(lra)) as gy.
    split; [exact gy|]. split; [apply (inv y); lra|].
    assert (dd:forall h:derivable_pt F (g y),derive_pt F (g y) h=D (g y)).
    { intro h. apply derive_pt_eq. apply der. exact gy. }
    pose proof (derive_pt_recip_interv F g b c y bc hy inc ok reg inv
      ltac:(rewrite dd;pose proof (pos (g y) gy);lra)) as de.
    rewrite (dd (reg (g y) (derive_pt_recip_interv_prelim1_1 F g b c y bc hy inc ok inv))) in de.
    exact (derive_pt_eq_1 _ _ _ _ de).
  - intros x hx.
    assert (mono:forall x y,b<=x -> x<=y -> y<=c -> F x<=F y).
    { intros u v hu [lt|eq] hv; [left;apply inc;assumption|now subst v]. }
    pose proof (mono b x ltac:(lra) ltac:(lra) ltac:(lra)) as lo.
    pose proof (mono x c ltac:(lra) ltac:(lra) ltac:(lra)) as hi.
    pose proof (ok _ lo hi) as gx. assert (eq:F (g (F x))=F x) by exact (inv _ lo hi).
    destruct (Rtotal_order (g (F x)) x) as [lt|[e|gt]].
    + pose proof (inc _ _ (proj1 gx) lt (proj2 hx)). lra.
    + exact e.
    + pose proof (inc _ _ (proj1 hx) gt (proj2 gx)). lra.
Qed.

(** To bootstrap smoothness use the derivative provided at each finite
    order, identifying derivative witnesses by uniqueness at q(t). *)
Lemma crossing_bootstrap Y dY q e (hy:forall n,Corder n Y)
    (der:forall x,0<x<1 -> derivable_pt_lim Y x (dY x))
    (rng:forall t,0<t<1 -> 0<q t<1)
    (nz:forall t,0<t<1 -> dY (q t)<>0)
    (dq:forall t,0<t<1 -> derivable_pt_lim q t (e/dY (q t))) :
    forall n,Corder n q.
Proof.
  intro n. induction n; split.
  1,3: intros t ht; apply derivable_continuous_pt; exists (e/dY (q t)); exact (dq t ht).
  - exact I.
  - destruct (hy (S n)) as [_ [v [dv cv]]].
    assert (eq:forall t,0<t<1 -> v (q t)=dY (q t)).
    { intros t ht. exact (uniqueness_limite _ _ _ _ (dv _ (rng t ht)) (der _ (rng t ht))). }
    exists (fun t=>e/v (q t)). split.
    + intros t ht. rewrite eq by assumption. exact (dq _ ht).
    + apply corder_div; [apply corder_const|exact (corder_comp _ _ _ cv IHn rng)|].
      intros t ht. rewrite eq by assumption. apply nz,ht.
Qed.

Lemma crossing_bracket (Y D:R->R) (l a r d:R)
    (hl:0<l) (ha:l<a<r) (hr:r<1) (hz:Y a=0)
    (der:forall x,0<x<1 -> derivable_pt_lim Y x (D x))
    (cd:continuity_pt D a) (hd:D a=d) (nz:d<>0) :
    exists b c,l<b /\ b<a<c /\ c<r /\ d*Y b<0<d*Y c /\
      forall x,b<=x<=c -> 0<d*D x.
Proof.
  assert (cp:continuity_pt (fun x=>d*D x) a) by exact (continuity_pt_scal _ _ _ cd).
  destruct (crossing_cont _ _ (d*d) cp ltac:(nra)) as [rho [pr near]].
  set (h:=Rmin rho (Rmin (a-l) (r-a))/2).
  assert (size:0<h /\ h<rho /\ h<a-l /\ h<r-a).
  { unfold h. pose proof (Rmin_pos rho _ pr (Rmin_pos (a-l) (r-a) ltac:(lra) ltac:(lra))).
    pose proof (Rmin_l rho (Rmin (a-l) (r-a))).
    pose proof (Rmin_r rho (Rmin (a-l) (r-a))).
    pose proof (Rmin_l (a-l) (r-a)). pose proof (Rmin_r (a-l) (r-a)). lra. }
  assert (pos:forall x,a-h<=x<=a+h -> 0<d*D x).
  { intros x hx. specialize (near x ltac:(apply Rabs_def1;lra)).
    pose proof (Rabs_def2 _ _ near). rewrite hd in H. lra. }
  assert (inc:forall x y,a-h<=x -> x<y -> y<=a+h -> d*Y x<d*Y y).
  { intros x y lo lt hi.
    destruct (MVT_cor2 (fun z=>d*Y z) (fun z=>d*D z) x y lt
       (fun z h=>derivable_pt_lim_scal _ _ _ _ (der z ltac:(lra)))) as [z [eq hz']].
    pose proof (pos z ltac:(lra)). nra. }
  pose proof (inc (a-h) a ltac:(lra) ltac:(lra) ltac:(lra)) as left.
  pose proof (inc a (a+h) ltac:(lra) ltac:(lra) ltac:(lra)) as right.
  rewrite hz,Rmult_0_r in left,right.
  exists (a-h),(a+h). split; [lra|]. split; [lra|]. split; [lra|].
  split; [lra|exact pos].
Qed.

Lemma crossing_window d L U (hd:d<>0) (hu:L<0<U) :
    exists e,0<e /\ forall t,0<t<1 -> L<d*(e*(t-1/2))<U.
Proof.
  pose proof (Rabs_pos_lt d hd) as pd.
  set (a:=Rmin (-L) U).
  assert (pa:0<a) by (apply Rmin_pos;lra).
  assert (al:a<= -L) by apply Rmin_l. assert (au:a<=U) by apply Rmin_r.
  set (e:=a/Rabs d). assert (pe:0<e) by (apply Rdiv_lt_0_compat;assumption).
  exists e. split; [exact pe|]. intros t ht.
  assert (eq:Rabs(d*e)=a) by
    (rewrite Rabs_mult,(Rabs_right e) by lra;unfold e;field;lra).
  assert (bt:Rabs(t-1/2)<1) by (apply Rabs_def1;lra).
  assert (small:Rabs (d*(e*(t-1/2)))<a).
  { rewrite <-Rmult_assoc,Rabs_mult,eq. nra. }
  pose proof (Rabs_def2 _ _ small). lra.
Qed.

Theorem crossing_inverse (X Y:R->R) (l a r d:R)
    (hx:forall n,Corder n X) (hy:forall n,Corder n Y)
    (hl:0<l) (ha:l<a<r) (hr:r<1)
    (hz:Y a=0) (hd:derivable_pt_lim Y a d) (hn:d<>0) :
    exists (e delta:R) (q:R->R),0<e /\ 0<delta /\
      (forall t,0<t<1 -> l<q t<r) /\
      (forall n,Corder n q) /\
      (forall n,Corder n (fun t=>X(q t))) /\
      q (1/2)=a /\
      (forall t,0<t<1 -> Y(q t)=e*(t-1/2)) /\
      (forall x,Rabs(x-a)<delta -> 0<1/2+Y x/e<1 /\ q (1/2+Y x/e)=x).
Proof.
  destruct (hy 2%nat) as [cy [D [der cd]]].
  assert (aa:0<a<1) by lra.
  pose proof (uniqueness_limite _ _ _ _ (der a aa) hd) as da.
  destruct (crossing_bracket Y D l a r d hl ha hr hz der
    (proj1 cd a aa) da hn) as [b [c [lb [ab [cr [span pos]]]]]].
  destruct (crossing_increasing (fun x=>d*Y x) (fun x=>d*D x) b c ltac:(lra)
    (fun x h=>derivable_pt_lim_scal _ _ _ _ (der x ltac:(lra))) pos)
    as [_ [g [back inv]]].
  destruct (crossing_window _ _ _ hn span) as [e [pe inside]].
  set (w:=fun t=>d*(e*(t-1/2))). set (q:=fun t=>g (w t)).
  assert (rng:forall t,0<t<1 -> b<=q t<=c).
  { intros t ht. exact (proj1 (back _ (inside t ht))). }
  assert (open:forall t,0<t<1 -> 0<q t<1).
  { intros t ht. pose proof (rng _ ht). lra. }
  assert (nz:forall t,0<t<1 -> D(q t)<>0).
  { intros t ht. pose proof (pos _ (rng _ ht)). nra. }
  assert (dw:forall t,derivable_pt_lim w t (d*e)).
  { intro t. pose proof (derivable_pt_lim_scal _ d _ _
      (derivable_pt_lim_scal _ e _ _ (derivable_pt_lim_minus _ _ _ _ _
        (derivable_pt_lim_id t) (derivable_pt_lim_const (1/2) t)))) as h.
    rewrite Rminus_0_r,Rmult_1_r in h. exact h. }
  assert (dq:forall t,0<t<1 -> derivable_pt_lim q t (e/D (q t))).
  { intros t ht. pose proof (proj2 (proj2 (back _ (inside t ht)))) as dg.
    replace (e/D (q t)) with (1/(d*D (q t))*(d*e)) by (field;auto).
    exact (derivable_pt_lim_comp w g t _ _ (dw t) dg). }
  pose proof (crossing_bootstrap Y D q e hy der open nz dq) as smooth.
  destruct (crossing_cont Y a (e/2) (cy a aa) ltac:(lra)) as [rho [pr near]].
  exists e,(Rmin rho (Rmin (a-b) (c-a))),q.
  split; [exact pe|]. split; [repeat apply Rmin_pos;lra|].
  split; [intros t ht;pose proof (rng _ ht);lra|].
  split; [exact smooth|]. split; [intro n;exact (corder_comp n X q (hx n) (smooth n) open)|].
  split.
  - unfold q,w. replace (d*(e*(1/2-1/2))) with (d*Y a) by (rewrite hz;ring).
    apply inv;lra.
  - split.
    + intros t ht. apply (Rmult_eq_reg_l d); [|exact hn].
      exact (proj1 (proj2 (back _ (inside _ ht)))).
    + intros x hx'.
      pose proof (Rmin_l rho (Rmin (a-b) (c-a))).
      pose proof (Rmin_r rho (Rmin (a-b) (c-a))).
      pose proof (Rmin_l (a-b) (c-a)). pose proof (Rmin_r (a-b) (c-a)).
      pose proof (Rabs_def2 _ _ hx').
      specialize (near x ltac:(lra)). rewrite hz,Rminus_0_r in near.
      pose proof (Rabs_def2 _ _ near). split.
      * assert (eq:Y x/e*e=Y x) by (field;lra).
        split;apply (Rmult_lt_reg_r e);lra.
      * unfold q,w. replace (d*(e*(1/2+Y x/e-1/2))) with (d*Y x) by (field;lra).
        apply inv;lra.
Qed.
