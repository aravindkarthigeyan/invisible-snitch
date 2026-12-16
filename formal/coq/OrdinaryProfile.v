(** Regularity of the long-run profile, including its values at
    resolved positive-axis crossings.  The differential of (B,G)
    has trivial kernel throughout the chart rho-x>0. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Tracking EarlierChart.
From Snitch Require Import Geometry Bearing BackOrdinary.
Local Open Scope R_scope.

Lemma profile_exponent p (hp:(2<=p)%nat) :
    INR (p-1)/INR (2*p-1)*(1+normalized p)=normalized p.
Proof.
  unfold normalized. rewrite !minus_INR by lia. rewrite mult_INR.
  change (INR 2) with (1+1). change (INR 1) with 1.
  pose proof (lt_1_INR p hp). field; lra.
Qed.

Lemma profile_kernel x y r u w z V (pr:0<r) (pd:0<r-x) (pv:V<1)
    (sq:r*r=x*x+y*y) (dr:r*z=x*u+y*w)
    (db:u+V*z=0) (dg:w*(r-x)=y*V*z) : u=0 /\ w=0.
Proof.
  assert (zero:r*(r-x)*(1-V)*z=0).
  { replace (r*(r-x)*(1-V)*z) with
      ((r-x)*(r*z-(x*u+y*w)) + x*(r-x)*(u+V*z) +
       y*(w*(r-x)-y*V*z) + (x*x+y*y-r*r)*V*z) by ring.
    rewrite dr,db,dg,sq. ring. }
  assert (zz:z=0).
  { apply (Rmult_eq_reg_l (r*(r-x)*(1-V))); [rewrite Rmult_0_r;exact zero|].
    apply Rgt_not_eq. repeat apply Rmult_lt_0_compat;lra. }
  rewrite zz in db,dg. split; [lra|nra].
Qed.

Lemma profile_nondegenerate x y r u w z V k m
    (pr:0<r) (pd:0<r-x) (pv:V<1) (pm:0<m) (ex:k*(1+V)=V)
    (sq:r*r=x*x+y*y) (dr:r*z=x*u+y*w) (nz:0<u*u+w*w) :
    let D:=Rpower (r-x) k in
    let dx:= -m*((w*D-k*Rpower (r-x) (k-1)*(z-u)*y)/Rsqr D) in
    let dy:= m*(u+V*z)/(1-V) in 0<dx*dx+dy*dy.
Proof.
  intros D dx dy.
  cut (dx=0 -> dy=0 -> False).
  { intro impossible. destruct (Req_dec dx 0), (Req_dec dy 0); [exfalso;auto|nra..]. }
  intros zx zy.
  assert (db:u+V*z=0).
  { unfold dy,Rdiv in zy. apply Rmult_integral in zy.
    destruct zy as [zy|zy];[apply Rmult_integral in zy;lra|].
    elim (Rinv_neq_0_compat (1-V) ltac:(lra) zy). }
  assert (dd:D=(r-x)*Rpower (r-x) (k-1)).
  { replace (r-x) with (Rpower (r-x) 1) at 1 by (apply Rpower_1;assumption).
    rewrite <-Rpower_plus. replace (1+(k-1)) with k by ring. reflexivity. }
  assert (dg:w*(r-x)=y*V*z).
  { unfold dx,Rdiv in zx. apply Rmult_integral in zx.
    destruct zx as [bad|zx];[lra|]. apply Rmult_integral in zx.
    destruct zx as [zx|bad].
    - rewrite dd in zx.
      assert (ez:k*(z-u)=V*z).
      { replace (z-u) with ((1+V)*z) by lra. rewrite <-Rmult_assoc,ex. reflexivity. }
      apply (Rmult_eq_reg_l (Rpower (r-x) (k-1))); [|apply Rgt_not_eq,exp_pos].
      rewrite (Rmult_assoc y V z),<-ez. apply Rminus_diag_uniq.
      replace (Rpower (r-x) (k-1)*(w*(r-x))-Rpower (r-x) (k-1)*(y*(k*(z-u))))
        with (w*((r-x)*Rpower (r-x) (k-1))-k*Rpower (r-x) (k-1)*(z-u)*y)
          by ring. exact zx.
    - exfalso. refine (Rinv_neq_0_compat _ _ bad).
      apply Rgt_not_eq,Rsqr_pos_lt. apply Rgt_not_eq,exp_pos. }
  destruct (profile_kernel _ _ _ _ _ _ _ pr pd pv sq dr db dg). nra.
Qed.

Lemma profile_smooth_from_data p (hp:(2<=p)%nat) m (P:Path) n
    (cx:Corder n (X P))
    (cr:Corder n (fun t=>length (X P t) (Y P t)))
    (cg:Corder n (fun t=>ordinaryG p (X P t) (Y P t))) :
    let Q:=fun t=>profile p m (P t) in Corder n (X Q) /\ Corder n (Y Q).
Proof.
  intro Q. split.
  - exact (corder_mult n _ _ (corder_const _ (-m)) cg).
  - pose proof (normalized_range _ hp) as hv.
    refine (corder_div n _ _ (corder_mult n _ _ (corder_const n m)
      (corder_plus n _ _ cx (corder_mult n _ _ (corder_const n (normalized p)) cr)))
      (corder_const n (1-normalized p)) _). intros; lra.
Qed.

Lemma ordinary_profile_smooth p (hp:(2<=p)%nat) m (hm:0<m) (P:Path)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (pos:0<length (X P a) (Y P a)-X P a) :
    let Q:=fun t=>profile p m (P t) in
      exists d,0<d /\ forall n,path_extension n Q a d.
Proof.
  intro Q.
  pose proof (corder_cont _ _ (proj1 (smooth O)) _ ha) as cx.
  pose proof (corder_cont _ _ (proj2 (smooth O)) _ ha) as cy.
  assert (cl:continuity_pt (fun t=>length (X P t) (Y P t)) a).
  { apply (continuity_pt_comp (fun t=>length2 (X P t) (Y P t)) sqrt).
    - exact (continuity_pt_plus _ _ _ (continuity_pt_mult _ _ _ cx cx)
            (continuity_pt_mult _ _ _ cy cy)).
    - apply continuity_pt_sqrt. unfold length2; nra. }
  pose proof (continuity_pt_minus _ _ _ cl cx) as cd.
  destruct (centered_positive_pair _ _ _ ha cd cd pos pos) as (h & ph & rng).
  pose proof (centered_path_smooth P a h smooth (fun t ht=>proj1 (rng t ht))) as sb.
  set (B:=fun t=>P (centered_label a h t)).
  assert (pd:forall t,0<t<1 -> 0<length (X B t) (Y B t)-X B t)
    by (intros t ht;exact (proj1 (proj2 (rng t ht)))).
  exists (h/4). split; [lra|]. intro n.
  destruct (sb n) as [hx hy].
  pose proof (ordinary_length_smooth _ _ _ hx hy pd) as cr.
  pose proof (proj2 (ordinary_data_smooth p 0 _ _ _ hx hy pd)) as cg.
  destruct (profile_smooth_from_data p hp m B n hx cr cg) as [qx qy].
  exact (centered_path_extension n Q a h ph qx qy).
Qed.

Theorem ordinary_profile p (hp:(2<=p)%nat) m (hm:0<m) (P:Path)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (pos:0<length (X P a) (Y P a)-X P a)
    u v (vel:Velocity P a u v) (nz:0<u*u+v*v) :
    let Q:=fun t=>profile p m (P t) in
      (exists d,0<d /\ forall n,path_extension n Q a d) /\
      (exists dx dy,Velocity Q a dx dy /\ 0<dx*dx+dy*dy).
Proof.
  intro Q. split; [exact (ordinary_profile_smooth _ hp _ hm _ smooth _ ha pos)|].
  destruct vel as [dx dy].
  set (x:=X P a) in *. set (y:=Y P a) in *.
  set (r:=length x y) in *. set (V:=normalized p).
  set (k:=INR (p-1)/INR (2*p-1)). set (D:=Rpower (r-x) k).
  set (z:=(x*u+y*v)/r).
  destruct (bearing_length x y) as [nr sq]. fold r in nr,sq.
  assert (pr:0<r) by nra.
  assert (ident:forall s,range (X P s) (Y P s)=length (X P s) (Y P s))
    by (intro s;unfold range,length,norm2,length2;f_equal;ring).
  assert (dr:derivable_pt_lim (fun s=>length (X P s) (Y P s)) a z).
  { eapply (derivable_pt_lim_ext (fun s=>range (X P s) (Y P s)));[exact ident|].
    unfold z,r,x,y. rewrite <-ident. apply range_D;[rewrite ident| |];assumption. }
  exists (-m*((v*D-k*Rpower (r-x) (k-1)*(z-u)*y)/Rsqr D)), (m*(u+V*z)/(1-V)).
  split.
  - split.
    + pose proof (derivable_pt_lim_comp _ (fun b=>Rpower b k) _ _ _
        (derivable_pt_lim_minus _ _ _ _ _ dr dx)
        (derivable_pt_lim_power (r-x) k pos)) as dD.
      assert (nd:D<>0) by apply Rgt_not_eq,exp_pos.
      exact (derivable_pt_lim_scal _ (-m) a _
        (derivable_pt_lim_div _ _ _ _ _ dy dD nd)).
    + pose proof (derivable_pt_lim_mult _ _ _ _ _
        (derivable_pt_lim_scal _ m _ _ (derivable_pt_lim_plus _ _ _ _ _ dx
          (derivable_pt_lim_scal _ V _ _ dr))) (derivable_pt_lim_const (/(1-V)) a)) as db.
      rewrite Rmult_0_r,Rplus_0_r in db. exact db.
  - refine (profile_nondegenerate x y r u v z V k m pr pos
      (proj2 (normalized_range _ hp)) hm (profile_exponent p hp) sq _ nz).
    unfold z. field; lra.
Qed.

(** At a resolved hit the derivative of G is nonzero. This argument
    also works when the original path has zero velocity, as it will
    after applying the common power parameter. *)
Theorem signed_profile p (hp:(2<=p)%nat) m (hm:0<m) (P:Path)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (px:0<X P a) (g:R->R) (sg:forall n,Corder n g)
    (nz:g a<>0) (form:forall u,0<u<1 -> Y P u=(u-a)^(2*p-1)*g u) :
    let Q:=fun t=>profile p m (P t) in
      (exists d,0<d /\ forall n,path_extension n Q a d) /\
      (exists dx dy,Velocity Q a dx dy /\ 0<dx*dx+dy*dy).
Proof.
  intro Q.
  destruct (earlier_G_center p hp (cutTime p (X P a)+1) P a ha smooth px
    ltac:(lra) g sg nz form) as (h & ph & rng & _ & cg & _ & v & nv & dv).
  pose proof (centered_path_smooth P a h smooth (fun t ht=>proj1 (rng t ht))) as sb.
  set (B:=fun t=>P (centered_label a h t)).
  assert (sq:forall n,Corder n (fun t=>X Q (centered_label a h t)) /\
                    Corder n (fun t=>Y Q (centered_label a h t))).
  { intro n. destruct (sb n) as [hx hy].
    pose proof (corder_length n _ _ hx hy (fun t ht=>proj1 (proj2 (rng t ht)))) as cr.
    exact (profile_smooth_from_data p hp m B n hx cr (cg n)). }
  split.
  - exists (h/4). split;[lra|]. intro n.
    exact (centered_path_extension n Q a h ph (proj1 (sq n)) (proj2 (sq n))).
  - destruct (proj2 (proj2 (sq 1%nat))) as [d [dd _]].
    exists (-m*v*/h), (d (1/2)*/h). split.
    + split; apply centered_unscale;try exact ph.
      * exact (derivable_pt_lim_scal _ (-m) _ _ dv).
      * apply dd;lra.
    + assert (nonzero:-m*v*/h<>0).
      { apply Rmult_integral_contrapositive. split; [|apply Rinv_neq_0_compat;lra].
        apply Rmult_integral_contrapositive. split; lra. }
      nra.
Qed.
