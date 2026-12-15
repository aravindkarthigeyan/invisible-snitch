(** From transverse projection to true bearings, manuscript lines
    426--443. Use the tangent of the half-angle, the same chart as in
    StereoDef. All constants are independent of the parameter interval
    and of the number of arcs. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Geometry StereoDef Label InverseSmooth.
Local Open Scope R_scope.

Definition bearing (u y:R) := y/(length u y+u).

Lemma bearing_length u y :
    0<=length u y /\ length u y*length u y=u*u+y*y.
Proof.
  unfold length,length2. split; [apply sqrt_pos|apply sqrt_def;nra].
Qed.

Lemma bearing_stereo u y (hu:0<u) :
    stereo (bearing u y) (length u y)=(u,y).
Proof.
  destruct (bearing_length u y) as [hn he].
  set (r:=length u y) in *.
  assert (rp:0<r) by nra.
  set (t:=bearing u y).
  assert (e:t*(r+u)=y) by (unfold t,bearing,r;field;unfold r in hn;lra).
  assert (et:t*y=r-u).
  { apply (Rmult_eq_reg_r (r+u)); [|lra].
    replace (t*y*(r+u)) with (t*(r+u)*y) by ring. rewrite e. nra. }
  assert (eq:t*t*(r+u)=r-u) by (rewrite Rmult_assoc,e;exact et).
  unfold stereo. f_equal.
  - apply (Rmult_eq_reg_r (1+t*t)); [|nra].
    replace (r*(1-t*t)/(1+t*t)*(1+t*t)) with (r*(1-t*t)) by (field;nra). nra.
  - apply (Rmult_eq_reg_r (1+t*t)); [|nra].
    replace (r*(2*t)/(1+t*t)*(1+t*t)) with (r*(2*t)) by (field;nra).
    pose proof (f_equal (fun x=>t*x) et) as m. cbn beta in m. nra.
Qed.

Lemma stereo_bearing t r (hr:0<r) :
    bearing (fst (stereo t r)) (snd (stereo t r))=t.
Proof.
  unfold bearing. rewrite (stereo_length t r hr). unfold stereo. cbn [fst snd].
  replace (r+r*(1-t*t)/(1+t*t)) with (2*r/(1+t*t)) by (field;nra).
  field; nra.
Qed.

Lemma bearing_denom R0 M x y (hm:1<=M) (hR:2*M<=R0)
    (hx:Rabs x<=M) (hy:Rabs y<=M) :
    let u:=R0+x in let N:=length u y in let D:=N+u in
    0<u /\ u<=N /\ Rabs y<=N /\ R0<=D /\ Rabs(2*R0-D)<=3*M.
Proof.
  cbv zeta. destruct (bearing_length (R0+x) y) as [hn he].
  pose proof (Rle_abs x). pose proof (Rle_abs (-x)) as nx. rewrite Rabs_Ropp in nx.
  pose proof (Rle_abs y). pose proof (Rle_abs (-y)) as ny. rewrite Rabs_Ropp in ny.
  assert (hp:0<R0+x) by lra.
  assert (lo:R0+x<=length (R0+x) y) by nra.
  assert (hi:length (R0+x) y<=R0+x+M) by nra.
  repeat split; try lra; apply Rabs_le; split; nra.
Qed.

Lemma bearing_error R0 D x K (hp:0<R0) (hD:R0<=D)
    (he:Rabs (x*D)<=K) : Rabs x<=K/R0.
Proof.
  rewrite Rabs_mult,(Rabs_right D) in he by (pose proof (Rabs_pos x);lra).
  apply (Rmult_le_reg_r R0); [lra|].
  replace (K/R0*R0) with K by (field;lra).
  pose proof (Rabs_pos x). nra.
Qed.

Lemma bearing_value R0 M x y (hm:1<=M) (hR:2*M<=R0)
    (hx:Rabs x<=M) (hy:Rabs y<=M) :
    Rabs (bearing (R0+x) y)<=M/R0 /\
    Rabs (2*R0*bearing (R0+x) y-y)<=3*M^2/R0.
Proof.
  destruct (bearing_denom _ _ _ _ hm hR hx hy) as [_ [_ [_ [low err]]]].
  set (D:=length (R0+x) y+(R0+x)) in *.
  assert (e:bearing (R0+x) y*D=y) by (unfold bearing;fold D;field;lra).
  split.
  - apply (bearing_error R0 D _ _ ltac:(lra) low). now rewrite e.
  - apply (bearing_error R0 D _ _ ltac:(lra) low).
    replace ((2*R0*bearing (R0+x) y-y)*D) with ((2*R0-D)*y)
       by (rewrite !Rmult_minus_distr_r,(Rmult_assoc (2*R0) _ D),e;ring).
    rewrite Rabs_mult. pose proof (Rabs_pos (2*R0-D)). nra.
Qed.

Lemma bearing_rate M u y N dx dy (hm:1<=M) (hu:0<u) (hn:u<=N)
    (hy:Rabs y<=N) (hdx:Rabs dx<=M) (hdy:Rabs dy<=M) :
    Rabs ((u*dx+y*dy)/N+dx)<=3*M.
Proof.
  assert (d:Rabs ((u*dx+y*dy)/N)<=2*M).
  { apply (Rmult_le_reg_r N); [lra|].
    rewrite <- (Rabs_right N ltac:(lra)) at 2.
    rewrite <- Rabs_mult.
    replace ((u*dx+y*dy)/N*N) with (u*dx+y*dy) by (field;lra).
    eapply Rle_trans; [apply Rabs_triang|].
    rewrite !Rabs_mult,(Rabs_right u) by lra.
    pose proof (Rabs_pos y). nra. }
  eapply Rle_trans; [apply Rabs_triang|]. lra.
Qed.

Lemma bearing_D (R0:R) (X Y:R->R) t dx dy
    (dxX:derivable_pt_lim X t dx) (dyY:derivable_pt_lim Y t dy)
    (hp:0<R0+X t) :
    let u:=R0+X t in let N:=length u (Y t) in let D:=N+u in
    let dD:=(u*dx+Y t*dy)/N+dx in
    exists d, derivable_pt_lim (fun s=>bearing (R0+X s) (Y s)) t d /\
       d*D=dy-bearing u (Y t)*dD.
Proof.
  cbv zeta. set (U:=fun s=>R0+X s).
  assert (du:derivable_pt_lim U t dx).
  { pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const R0 t) dxX) as D.
    now rewrite Rplus_0_l in D. }
  set (N:=length (U t) (Y t)).
  assert (hn:0<N) by (unfold N,U;destruct (bearing_length (R0+X t) (Y t));nra).
  assert (ident:forall s, range (U s) (Y s)=length (U s) (Y s))
    by (intro s;unfold range,length,norm2,length2;f_equal;ring).
  assert (dn:derivable_pt_lim (fun s=>length (U s) (Y s)) t ((U t*dx+Y t*dy)/N)).
  { eapply (derivable_pt_lim_ext (fun s=>range (U s) (Y s))); [exact ident|].
    unfold N. rewrite <-ident. apply range_D; [rewrite ident| |]; assumption. }
  set (D:=N+U t).
  assert (pd:0<D) by (unfold D,U in *; lra).
  pose proof (derivable_pt_lim_plus _ _ _ _ _ dn du) as dD.
  pose proof (derivable_pt_lim_div _ _ _ _ _ dyY dD ltac:(exact (Rgt_not_eq _ _ pd))) as b.
  eexists. split; [exact b|].
  unfold bearing,Rsqr,plus_fct. fold (U t) N. fold D. field. lra.
Qed.

Theorem bearing_estimates (R0 M:R) (X Y:R->R) (t dx dy:R)
    (hm:1<=M) (hR:2*M<=R0) (hx:Rabs (X t)<=M) (hy:Rabs (Y t)<=M)
    (hdx:Rabs dx<=M) (hdy:Rabs dy<=M)
    (dxX:derivable_pt_lim X t dx) (dyY:derivable_pt_lim Y t dy) :
    Rabs(2*R0*bearing (R0+X t) (Y t)-Y t)<=3*M^2/R0 /\
    exists d, derivable_pt_lim (fun s=>2*R0*bearing (R0+X s) (Y s)) t d /\
      Rabs(d-dy)<=9*M^2/R0.
Proof.
  destruct (bearing_value _ _ _ _ hm hR hx hy) as [hb hv]. split; [exact hv|].
  destruct (bearing_denom _ _ _ _ hm hR hx hy) as [hu [hn [yn [lo err]]]].
  destruct (bearing_D R0 X Y t dx dy dxX dyY hu) as [z [dz eq]].
  pose proof (bearing_rate _ _ _ _ _ _ hm hu hn yn hdx hdy) as rate.
  set (u:=R0+X t) in *. set (N:=length u (Y t)) in *. set (D:=N+u) in *.
  set (dD:=(u*dx+Y t*dy)/N+dx) in *.
  set (b:=bearing u (Y t)) in *.
  assert (bt:Rabs(2*R0*b)<=2*M).
  { rewrite Rabs_mult,(Rabs_right (2*R0)) by lra.
    pose proof (Rmult_le_compat_r R0 _ _ ltac:(lra) hb) as h.
    replace (M/R0*R0) with M in h by (field;lra). lra. }
  exists (2*R0*z). split; [exact (derivable_pt_lim_scal _ _ _ _ dz)|].
  apply (bearing_error R0 D _ _ ltac:(lra) lo).
  replace ((2*R0*z-dy)*D) with ((2*R0-D)*dy+ -(2*R0*b*dD)).
  - eapply Rle_trans; [apply Rabs_triang|].
    rewrite Rabs_Ropp, (Rabs_mult (2*R0-D)),(Rabs_mult (2*R0*b)).
    pose proof (Rabs_pos (2*R0-D)). pose proof (Rabs_pos (2*R0*b)). nra.
  - replace ((2*R0*z-dy)*D) with (2*R0*(z*D)-dy*D) by ring.
    rewrite eq. ring.
Qed.

(** One quantitative distance threshold works for all points and
    derivatives with the same M. *)
Lemma bearing_distance M gap (hm:1<=M) (hg:0<gap) :
    exists L,0<L /\ forall R0,L<=R0 ->
      2*M<=R0 /\ 9*M^2/R0<=gap/2 /\ M/R0<=gap.
Proof.
  exists (Rmax (2*M) (18*M^2/gap)).
  pose proof (Rmax_l (2*M) (18*M^2/gap)).
  pose proof (Rmax_r (2*M) (18*M^2/gap)).
  split; [lra|]. intros R0 hR.
  assert (bound:18*M^2<=gap*R0).
  { pose proof (Rmult_le_compat_l gap (18*M^2/gap) R0 ltac:(lra) ltac:(lra)) as h.
    replace (gap*(18*M^2/gap)) with (18*M^2) in h by (field;lra). exact h. }
  split; [lra|]. split.
  - apply (Rmult_le_reg_r R0); [lra|].
    replace (9*M^2/R0*R0) with (9*M^2) by (field;lra). lra.
  - apply (Rmult_le_reg_r R0); [lra|].
    replace (M/R0*R0) with M by (field;lra). nra.
Qed.

(** Quantifying over one point from each arc gives a separation
    statement for every pair of their full bearing intervals. *)
Theorem bearing_gap R0 M gap x y u v (hm:1<=M) (hR:2*M<=R0)
    (hg:0<gap) (far:9*M^2/R0<=gap/2) (hx:Rabs x<=M) (hy:Rabs y<=M)
    (hu:Rabs u<=M) (hv:Rabs v<=M) (sep:gap<=v-y) :
  0<gap/(4*R0) /\ gap/(4*R0)<=bearing (R0+u) v-bearing (R0+x) y.
Proof.
  split; [apply Rdiv_lt_0_compat;lra|].
  pose proof (proj2 (bearing_value _ _ _ _ hm hR hx hy)) as h1.
  pose proof (proj2 (bearing_value _ _ _ _ hm hR hu hv)) as h2.
  pose proof (Rle_abs (2*R0*bearing (R0+x) y-y)).
  pose proof (Rle_abs (-(2*R0*bearing (R0+u) v-v))) as hh.
  rewrite Rabs_Ropp in hh.
  apply (Rmult_le_reg_r (4*R0)); [lra|].
  replace (gap/(4*R0)*(4*R0)) with gap by (field;lra).
  unfold Rdiv in h1,h2,far. lra.
Qed.

Definition projected (R0:R) (X Y:R->R) t := 2*R0*bearing (R0+X t) (Y t).

(** Orient either way with s = +1 or -1. The estimates hold at all
    parameters including endpoints and rule out both folds and stalls. *)
Theorem bearing_regular R0 M gap s a b (X Y dX dY:R->R)
    (hm:1<=M) (hR:2*M<=R0) (hg:0<gap) (far:9*M^2/R0<=gap/2)
    (sign:s*s=1)
    (data:forall t,a<=t<=b ->
      Rabs(X t)<=M /\ Rabs(Y t)<=M /\ Rabs(dX t)<=M /\ Rabs(dY t)<=M /\
      derivable_pt_lim X t (dX t) /\ derivable_pt_lim Y t (dY t) /\ gap<=s*dY t) :
    (forall t,a<=t<=b -> exists d,derivable_pt_lim (projected R0 X Y) t d /\
        gap/2<=s*d<=M+gap/2) /\
    (forall u v,a<=u -> u<v -> v<=b ->
       0<s*(bearing (R0+X v) (Y v)-bearing (R0+X u) (Y u))).
Proof.
  assert (reg:forall t,a<=t<=b -> exists d,derivable_pt_lim (projected R0 X Y) t d /\
        gap/2<=s*d<=M+gap/2).
  { intros t ht. destruct (data t ht) as [x [y [dx [dy [fx [fy sep]]]]]].
    destruct (bearing_estimates _ _ _ _ _ _ _ hm hR x y dx dy fx fy)
      as [_ [d [fd e]]].
    exists d. split; [exact fd|].
    pose proof (Rle_abs (d-dY t)). pose proof (Rle_abs (-(d-dY t))) as l.
    pose proof (Rle_abs (dY t)). pose proof (Rle_abs (-(dY t))) as l'.
    rewrite Rabs_Ropp in l,l'. assert (sg:s=1 \/ s= -1) by nra.
    destruct sg; subst s; lra. }
  split; [exact reg|]. intros u v hu huv hv.
  set (f:=fun z=>s*projected R0 X Y z).
  assert (dreg:forall z,u<=z<=v -> exists d,derivable_pt_lim f z d /\
         gap/2<=d<=M+gap/2).
  { intros z hz. destruct (reg z ltac:(lra)) as [d [D hd]].
    exists (s*d). exact (conj (derivable_pt_lim_scal _ _ _ _ D) hd). }
  assert (cf:forall z,u<=z<=v -> continuity_pt f z).
  { intros z hz. destruct (dreg z hz) as [d [D _]]. exact (cont_d _ _ _ D). }
  pose proof (proj1 (slope_bounds f u v (gap/2) (M+gap/2) (Rlt_le _ _ huv) cf
    (fun z hz=>dreg z ltac:(lra)))) as low.
  assert (pf:0<f v-f u) by nra. unfold f,projected in pf.
  apply (Rmult_lt_reg_l (2*R0)); [lra|]. nra.
Qed.

(** After fixing a sufficiently distant word there is no need for
    uniform higher order estimates on its offsets. Smoothness of the
    individual offsets suffices for both radius and bearing. *)
Lemma corder_sqrt n f (hf:Corder n f) (pos:forall t,0<t<1 -> 0<f t) :
    Corder n (fun t=>sqrt (f t)).
Proof.
  induction n.
  - split; [|exact I]. intros t ht.
    exact (continuity_pt_comp f sqrt t (corder_cont _ _ hf t ht)
      (continuity_pt_sqrt _ (Rlt_le _ _ (pos t ht)))).
  - specialize (IHn (corder_drop _ _ hf)).
    split; [exact (corder_cont _ _ IHn)|].
    destruct hf as [_ [d [dd cd]]].
    exists (fun t=>1/(2*sqrt(f t))*d t). split.
    + intros t ht. unfold Rdiv. rewrite Rmult_1_l.
      exact (derivable_pt_lim_comp _ _ _ _ _ (dd t ht)
        (derivable_pt_lim_sqrt _ (pos t ht))).
    + apply corder_mult; [|exact cd]. apply corder_div.
      * apply corder_const.
      * apply corder_mult; [apply corder_const|exact IHn].
      * intros t ht. pose proof (sqrt_lt_R0 _ (pos t ht)). lra.
Qed.

Theorem bearing_smooth n X Y (hx:Corder n X) (hy:Corder n Y)
    (pos:forall t,0<t<1 -> 0<X t) :
    Corder n (fun t=>length (X t) (Y t)) /\ Corder n (fun t=>bearing (X t) (Y t)).
Proof.
  assert (reg:Corder n (fun t=>length (X t) (Y t))).
  { unfold length,length2. apply corder_sqrt.
    - apply corder_plus;now apply corder_mult.
    - intros t ht. pose proof (pos t ht). nra. }
  split; [exact reg|]. unfold bearing.
  apply corder_div; [exact hy|now apply corder_plus|].
  intros t ht. pose proof (proj1 (bearing_length (X t) (Y t))).
  pose proof (pos t ht). lra.
Qed.
