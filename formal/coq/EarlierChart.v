(** Smooth completion of an earlier hit in a prescribed common
    parameter, with both orientations allowed. The factor multiplying
    the odd power need only be nonzero at the selected crossing. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export OrdinaryMotion BackCompletion.
From Snitch Require Import BackOrdinary DivideInterior SegmentInverse.
Local Open Scope R_scope.

Lemma centered_unscale (f:R->R) a h d (ph:0<h)
    (vel:derivable_pt_lim (fun t=>f (centered_label a h t)) (1/2) d) :
    derivable_pt_lim f a (d*/h).
Proof.
  set (r:=fun x=>1/2+/h*(x-a)).
  set (g:=fun t=>f (centered_label a h t)).
  assert (dr:derivable_pt_lim r a (/h)) by apply seg_affine.
  assert (dg:derivable_pt_lim g (r a) d).
  { replace (r a) with (1/2) by (unfold r;ring). exact vel. }
  eapply (derivable_pt_lim_ext (fun x=>g (r x))).
  - intro x. unfold g,r,centered_label. f_equal. field; lra.
  - exact (derivable_pt_lim_comp _ _ _ _ _ dr dg).
Qed.

Lemma earlier_scale_window p (hp:(2<=p)%nat) T (P:Path) a (ha:0<a<1)
    (sm:forall n,Corder n (X P) /\ Corder n (Y P)) (px:0<X P a)
    (late:cutTime p (X P a)<T) (g:R->R) (sg:forall n,Corder n g)
    (nz:g a<>0) (form:forall u,0<u<1 -> Y P u=(u-a)^(2*p-1)*g u) :
  exists h s,0<h /\ s*s=1 /\ forall t,0<t<1 ->
   let u:=centered_label a h t in 0<u<1 /\ 0<X P u /\
   0<s*g u /\ remainingB p (X P u) (Y P u) T<0.
Proof.
  assert (zero:Y P a=0).
  { rewrite (form _ ha),Rminus_diag,pow_i by lia. ring. }
  assert (orient:exists s:R,s*s=1 /\ 0<s*g a).
  { destruct (Rlt_dec (g a) 0);[exists (-1)|exists 1];split;lra. }
  destruct orient as [s [hs ps]].
  pose proof (corder_cont _ _ (proj1 (sm O)) _ ha) as cx.
  pose proof (corder_cont _ _ (proj2 (sm O)) _ ha) as cy.
  pose proof (remainingB_cont p T P a cx cy) as cb.
  set (B:=fun t=>remainingB p (X P t) (Y P t) T) in *.
  assert (neg:B a<0) by (unfold B;rewrite zero;apply back_remaining_neg;assumption).
  assert (cs:continuity_pt (fun t=>s*g t) a).
  { exact (continuity_pt_scal _ _ _ (corder_cont _ _ (sg O) _ ha)). }
  destruct (crossing_cont _ _ (X P a) cx px) as (b & pb & bx).
  destruct (crossing_cont _ _ (s*g a) cs ps) as (c & pc & cg).
  destruct (crossing_cont _ _ (-B a) cb ltac:(lra)) as (d & pd & db).
  set (h:=Rmin (Rmin b c) (Rmin d (Rmin a (1-a)))).
  pose proof (Rmin_l b c). pose proof (Rmin_r b c).
  pose proof (Rmin_l a (1-a)). pose proof (Rmin_r a (1-a)).
  pose proof (Rmin_l d (Rmin a (1-a))). pose proof (Rmin_r d (Rmin a (1-a))).
  pose proof (Rmin_l (Rmin b c) (Rmin d (Rmin a (1-a)))).
  pose proof (Rmin_r (Rmin b c) (Rmin d (Rmin a (1-a)))).
  fold h in H5,H6.
  assert (ph:0<h) by (unfold h; repeat apply Rmin_pos;lra).
  exists h,s. split; [exact ph|]. split; [exact hs|].
  intros t ht. cbv zeta. set (u:=centered_label a h t).
  assert (near:Rabs(u-a)<h) by (unfold u,centered_label;apply Rabs_def1;nra).
  specialize (bx u ltac:(lra)). specialize (cg u ltac:(lra)). specialize (db u ltac:(lra)).
  apply Rabs_def2 in bx,cg,db,near. repeat split;try lra. change (B u<0). lra.
Qed.

Lemma earlier_signed_form p (hp:(2<=p)%nat) s h g u
    (hs:s*s=1) :
    (h*u)^(2*p-1)*g=(s*g)*(s*h*u)^(2*p-1).
Proof.
  assert (s=1 \/ s= -1) by nra.
  destruct H as [->| ->]; [rewrite !Rmult_1_l; ring|].
  replace (-1*h*u) with (-(h*u)) by ring.
  rewrite back_power_odd by exact hp. ring.
Qed.

(** A single chart independent of the sign of the transverse
    derivative. The coefficient of the signed root is smooth and
    nonzero, but possibly negative if the orientation is reversed. *)
Lemma earlier_G_formula p (hp:(2<=p)%nat) (x y e:R->R) r
    (hx:forall n,Corder n x) (hy:forall n,Corder n y) (he:forall n,Corder n e)
    (px:forall t,0<t<1 -> 0<x t) (pe:forall t,0<t<1 -> 0<e t) (nr:r<>0)
    (form:forall t,0<t<1 -> y t=e t*(r*(t-1/2))^(2*p-1)) :
    let G:=fun t=>ordinaryG p (x t) (y t) in
    (forall t,0<t<1 -> t<>1/2 -> y t<>0) /\
    (forall n,Corder n G) /\ G (1/2)=0 /\
    exists v,v<>0 /\ derivable_pt_lim G (1/2) v.
Proof.
  intro G.
  assert (zero:y (1/2)=0).
  { rewrite (form (1/2) ltac:(lra)),Rminus_diag,Rmult_0_r,pow_i by lia. ring. }
  assert (zeroG:G (1/2)=0) by (unfold G,ordinaryG;rewrite zero;unfold Rdiv;ring).
  assert (ny:forall t,0<t<1 -> t<>1/2 -> y t<>0).
  { intros t ht ne. rewrite form by exact ht.
    apply Rmult_integral_contrapositive. split;[specialize (pe _ ht);lra|].
    apply pow_nonzero,Rmult_integral_contrapositive. split; lra. }
  set (m:=1/INR (2*p-1)). set (nu:=INR (p-1)/INR (2*p-1)).
  set (f:=fun t=>length (x t) (y t)+x t).
  assert (pos:forall t,0<t<1 -> 0<f t).
  { intros t ht. unfold f,length. pose proof (sqrt_pos (length2 (x t) (y t))).
    specialize (px _ ht). lra. }
  assert (cf:forall n,Corder n f).
  { intro n. exact (corder_plus _ _ _ (corder_length _ _ _ (hx n) (hy n) px) (hx n)). }
  set (a:=fun t=>r*Rpower (e t) m*Rpower (f t) nu).
  assert (ca:forall n,Corder n a).
  { intro n. apply corder_mult.
    - apply corder_mult;[apply corder_const|apply corder_rpower;auto].
    - apply corder_rpower;auto. }
  assert (agree:forall t,0<t<1 -> (t-1/2)*a t=G t).
  { intros t ht. destruct (Req_dec t (1/2)) as [->|ne]; [rewrite zeroG;ring|].
    unfold G. rewrite (ordinaryG_signed _ hp _ _ (ny t ht ne)).
    unfold a,m,f,nu,backG. rewrite (form t ht).
    rewrite (back_scaled_root p hp (e t) (r*(t-1/2)) (pe t ht)
      (Rmult_integral_contrapositive r (t-1/2) ltac:(split;lra))). ring. }
  split; [exact ny|]. split.
  - intro n. refine (corder_agree_inside n _ _ _ agree).
    exact (corder_mult _ _ _
       (corder_minus n _ _ (rational_smooth n _ rat_id) (corder_const n (1/2))) (ca n)).
  - split; [exact zeroG|]. exists (a (1/2)). split.
    + unfold a,Rpower. repeat (apply Rmult_integral_contrapositive; split);
        try assumption;apply Rgt_not_eq,exp_pos.
    + destruct (ca 1%nat) as [_ [da [d _]]].
      pose proof (derivable_pt_lim_mult _ _ _ _ _
          (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id (1/2))
           (derivable_pt_lim_const (1/2) (1/2))) (d (1/2) ltac:(lra))) as h.
      unfold minus_fct, id, fct_cte in h.
      replace ((1-0)*a (1/2)+(1/2-1/2)*da (1/2)) with (a (1/2)) in h by ring.
      exact (derivable_pt_lim_locally_ext _ _ (1/2) 0 1 _ ltac:(lra) agree h).
Qed.

Lemma earlier_G_center p (hp:(2<=p)%nat) T (P:Path) a (ha:0<a<1)
    (sm:forall n,Corder n (X P) /\ Corder n (Y P)) (px:0<X P a)
    (late:cutTime p (X P a)<T) (g:R->R) (sg:forall n,Corder n g)
    (nz:g a<>0) (form:forall u,0<u<1 -> Y P u=(u-a)^(2*p-1)*g u) :
  exists h,0<h /\
   let Z:=fun t=>P (centered_label a h t) in
   let G:=fun t=>ordinaryG p (X Z t) (Y Z t) in
   (forall t,0<t<1 -> 0<centered_label a h t<1 /\
      0<X Z t /\ remainingB p (X Z t) (Y Z t) T<0) /\
   (forall t,0<t<1 -> t<>1/2 -> Y Z t<>0) /\
   (forall n,Corder n G) /\ G (1/2)=0 /\
   exists v,v<>0 /\ derivable_pt_lim G (1/2) v.
Proof.
  destruct (earlier_scale_window p hp T P a ha sm px late g sg nz form)
    as (h & s & ph & hs & all).
  set (z:=centered_label a h).
  assert (rng:forall t,0<t<1 -> 0<z t<1) by (intros t ht;exact (proj1 (all t ht))).
  set (Z:=fun t=>P (z t)).
  pose proof (centered_path_smooth P a h sm rng) as sZ.
  exists h. split; [exact ph|]. cbv zeta. fold z Z.
  split.
  - intros t ht. destruct (all t ht) as [r [x [_ neg]]]. exact (conj r (conj x neg)).
  - apply (earlier_G_formula p hp (X Z) (Y Z) (fun t=>s*g (z t)) (s*h)).
    + intro n; apply sZ.
    + intro n; apply sZ.
    + intro n. apply corder_mult;[apply corder_const|]. apply corder_comp;
        [apply sg| |exact rng].
      unfold z,centered_label. apply corder_plus; [apply corder_const|].
      apply corder_mult; [apply corder_const|].
      apply corder_minus; [apply rational_smooth,rat_id|apply corder_const].
    + intros t ht; exact (proj1 (proj2 (all t ht))).
    + intros t ht; exact (proj1 (proj2 (proj2 (all t ht)))).
    + apply Rmult_integral_contrapositive;split;nra.
    + intros t ht. change (Y Z t) with (Y P (z t)). rewrite (form _ (rng t ht)).
      replace (z t-a) with (h*(t-1/2)) by (unfold z,centered_label;ring).
      now apply earlier_signed_form.
Qed.

(** Keep derivatives with their original signs. Waiting multiplies the
    transverse derivative by a positive number at the completed point. *)
Lemma earlier_wait_chart p G K
    (sg:forall n,Corder n G) (sk:forall n,Corder n K)
    (pk:forall t,0<t<1 -> 0<K t) (zero:G (1/2)=0)
    v (nv:v<>0) (d:derivable_pt_lim G (1/2) v) :
  let Q:=back_wait p G K in
  (forall n,Corder n (X Q) /\ Corder n (Y Q)) /\
  exists w,w<>0 /\ derivable_pt_lim (Y Q) (1/2) w.
Proof.
  intro Q.
  set (F:=back_point p G K).
  assert (sf:forall n,Corder n (X F) /\ Corder n (Y F))
    by (intro n;apply back_point_smooth;auto).
  assert (safe:forall t,0<t<1 -> F t<>origin)
    by (intros t ht;apply back_point_alive;now apply pk).
  assert (sw:forall n,Corder n (wait_factor 1 F))
    by (intro n;apply wait_factor_smooth; [apply sf|apply sf|exact safe]).
  split.
  - intro n. split.
    + exact (corder_mult _ _ _ (sw n) (proj1 (sf n))).
    + exact (corder_mult _ _ _ (sw n) (proj2 (sf n))).
  - pose proof (back_tangent p G K (1/2) v ltac:(lra) zero d (sk _)) as vel.
    pose proof (wait_factor_pos 1 F (1/2) Rle_0_1 (safe (1/2) ltac:(lra))) as pos.
    exists (wait_factor 1 F (1/2)*(v*K (1/2)^(p-1))). split.
    + apply Rmult_integral_contrapositive. split;[lra|].
      apply Rmult_integral_contrapositive. split; [exact nv|].
      apply pow_nonzero. pose proof (pk (1/2) ltac:(lra)). lra.
    + destruct (proj2 (sw 1%nat)) as [df [der _]].
      assert (z:Y F (1/2)=0) by (unfold Y,F; rewrite back_point_axis by assumption; reflexivity).
      fold F in vel.
      pose proof (derivable_pt_lim_mult _ _ _ _ _ (der (1/2) ltac:(lra)) vel) as h.
      rewrite z,Rmult_0_r,Rplus_0_l in h. exact h.
Qed.

Lemma common_chart_regular Q a h R (ph:0<h)
    (agree:forall t,0<t<1 -> R t=Q (centered_label a h t))
    (sr:forall n,Corder n (X R) /\ Corder n (Y R))
    (trans:exists v,v<>0 /\ derivable_pt_lim (Y R) (1/2) v) :
    (exists d,0<d /\ forall n,path_extension n Q a d) /\
    (exists dx dy,Velocity Q a dx dy /\ 0<dx*dx+dy*dy).
Proof.
  assert (sq:forall n,Corder n (fun t=>X Q (centered_label a h t)) /\
                     Corder n (fun t=>Y Q (centered_label a h t))).
  { intro n. split.
    - apply (corder_agree_inside _ _ _ (proj1 (sr n))). intros t ht.
      unfold X. now rewrite agree.
    - apply (corder_agree_inside _ _ _ (proj2 (sr n))). intros t ht.
      unfold Y. now rewrite agree. }
  split.
  - exists (h/4). split; [lra|]. intro n.
    exact (centered_path_extension n Q a h ph (proj1 (sq n)) (proj2 (sq n))).
  - destruct trans as (v & nv & vel).
    destruct (proj2 (proj1 (sq 1%nat))) as [d [der _]].
    assert (dy:derivable_pt_lim (fun t=>Y Q (centered_label a h t)) (1/2) v).
    { refine (derivable_pt_lim_locally_ext (Y R) _ (1/2) 0 1 _ ltac:(lra) _ vel).
      intros t ht. unfold Y. now rewrite agree. }
    exists (d (1/2)*/h),(v*/h). split.
    + split;apply centered_unscale;try exact ph; [apply der;lra|exact dy].
    + assert (nz:v*/h<>0) by (apply Rmult_integral_contrapositive;
           split; [exact nv|apply Rinv_neq_0_compat;lra]). nra.
Qed.

Theorem earlier_local p (hp:(2<=p)%nat) T (P Q:Path) a (ha:0<a<1)
    (sm:forall n,Corder n (X P) /\ Corder n (Y P)) (px:0<X P a)
    (late:cutTime p (X P a)<T) (g:R->R) (sg:forall n,Corder n g)
    (nz:g a<>0) (form:forall u,0<u<1 -> Y P u=(u-a)^(2*p-1)*g u)
    (center:Q a=(earlier_axial p T (X P a)-1,0))
    (physical:forall u,0<u<1 -> Y P u<>0 -> Q u=endAfter p T (P u)) :
    (exists d,0<d /\ forall n,path_extension n Q a d) /\
    (exists dx dy,Velocity Q a dx dy /\ 0<dx*dx+dy*dy).
Proof.
  destruct (earlier_G_center p hp T P a ha sm px late g sg nz form)
    as (h & ph & all & ny & sG & zG & v & nv & dG).
  set (Z:=fun t=>P (centered_label a h t)) in *.
  set (G:=fun t=>ordinaryG p (X Z t) (Y Z t)) in *.
  set (b:=fun t=>remainingB p (X Z t) (Y Z t) T).
  assert (rng:forall t,0<t<1 -> 0<centered_label a h t<1)
    by (intros t ht;exact (proj1 (all t ht))).
  assert (pos:forall t,0<t<1 -> 0<X Z t)
    by (intros t ht;exact (proj1 (proj2 (all t ht)))).
  assert (neg:forall t,0<t<1 -> b t<0)
    by (intros t ht;exact (proj2 (proj2 (all t ht)))).
  assert (sZ:forall n,Corder n (X Z) /\ Corder n (Y Z))
    by exact (centered_path_smooth P a h sm rng).
  assert (sb:forall j,Corder j b).
  { intro j. unfold b,remainingB,straightB. apply corder_minus;[|apply corder_const].
    apply corder_plus;[apply sZ|]. apply corder_mult;[apply corder_const|].
    apply corder_length;[apply sZ|apply sZ|exact pos]. }
  set (V:=normalized p). set (n:=(2*p-1)%nat).
  assert (hn:(1<=n)%nat) by (unfold n;lia).
  assert (pv:0<V<1) by (apply normalized_range;exact hp).
  assert (pc:0<1-V) by lra.
  set (K:=fun t=>backRoot n V (1-V) (b t) (G t)).
  assert (sk:forall j,Corder j K) by
    exact (backRoot_smooth n V (1-V) b G hn (proj1 pv) pc neg sb sG).
  assert (pk:forall t,0<t<1 -> 0<K t).
  { intros t ht. apply backRoot_pos; [exact hn|lra|exact pc|apply neg;exact ht]. }
  assert (root:forall t,0<t<1 ->
    (1-V)*K t^(n+1)+2*b t*K t=(1+V)*(G t)^2).
  { intros t ht. exact (backRoot_eq _ _ _ _ _ hn (proj1 pv) pc (neg t ht)). }
  destruct (earlier_wait_chart p G K sG sk pk zG v nv dG) as [sq trans].
  refine (common_chart_regular Q a h _ ph _ sq trans).
  intros t ht. destruct (Req_dec t (1/2)) as [->|ne].
  - assert (mid:centered_label a h (1/2)=a) by (unfold centered_label;ring).
    rewrite mid,center.
    pose proof (root (1/2) ltac:(lra)) as eq.
    change (b (1/2)) with (remainingB p (X P (centered_label a h (1/2)))
          (Y P (centered_label a h (1/2))) T) in eq.
    rewrite mid,(form _ ha),Rminus_diag,pow_i,Rmult_0_l in eq by lia.
    exact (proj2 (back_axis_formula p hp T (X P a) px G K (1/2) zG
        (pk (1/2) ltac:(lra)) eq)).
  - pose proof (ny t ht ne) as nonzero.
    rewrite (physical _ (rng _ ht) nonzero).
    assert (eq:back_point p G K t=runEnd p T (Z t)).
    { pose proof (root _ ht) as er.
      assert (signed:G t=backG p (X Z t) (Y Z t)) by (apply ordinaryG_signed;assumption).
      rewrite signed in er.
      rewrite (surjective_pairing (Z t)).
      change (backPoint p (G t) (K t)=runEnd p T (X Z t,Y Z t)).
      rewrite signed. symmetry. exact (back_chart _ hp _ _ _ _ nonzero (pk t ht) er). }
    unfold back_wait,endAfter. now rewrite eq.
Qed.
