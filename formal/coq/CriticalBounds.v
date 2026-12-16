(** Uniform approximation by a quadratic shear during the equal-speed
    straight run (5). Work in offsets relative to the center (R,0)
    and divide the *final* transverse coordinate by L=sqrt(kR).

    Write P=rho+X for the invariant, D=R/P and U=P/2-R.
    The crucial cancellation is
        2 v t / P = ln L - 2 U D (ln L / R).
    Thus the inverse of w exp(w^2/2) is applied to an argument that
    vanishes uniformly with its first derivative. No division by the
    initial ordinate is needed, even to obtain the scaled final one. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export CriticalRun CriticalLimits.
From Snitch Require Import Initial RadialGlue Bearing.
Local Open Scope R_scope.

Definition critical_scale k r := sqrt (k*r).
Definition critical_time v k r := r*ln (critical_scale k r)/v.
Definition critical_ideal k (A:FarArc) : FarArc :=
    {| ax:=fun u=>ax A u-k*(ay A u)^2/4;
       ay:=ay A |}.
Definition critical_arc v k r (A:FarArc) : FarArc :=
    let endpt:=fun u=>critical_end v (critical_time v k r) (r+ax A u) (ay A u) in
    {| ax:=fun u=>fst (endpt u)-r;
       ay:=fun u=>snd (endpt u)/critical_scale k r |}.

Definition crD r x y := / (length (1+/r*x) (/r*y)+(1+/r*x)).
Definition crU r x y := x+ /r*y*y*crD r x y*(/2).
Definition crZ r x y := /r*y*crD r x y.
Definition crA k r x y := crZ r x y*crZ r x y*(/2)
    +(-2)*(ln (critical_scale k r)/r)*crD r x y*crU r x y.
Definition crQ k r x y := critical_inv
    (critical_scale k r/r*y*crD r x y*exp (crA k r x y)).
Definition crY k r x y := y*exp (crA k r x y+(-1/2)*crQ k r x y*crQ k r x y).
Definition crX k r x y := crU r x y+(-k/2)*crD r x y*crY k r x y*crY k r x y.

Lemma critical_inv_zero : critical_inv 0=0.
Proof. replace 0 with (critical_G 0) at 1 by (unfold critical_G;ring). apply critical_left. Qed.

Lemma critical_inv_limit M f (h:arc_limit M f (fun _ _ _=>0)) :
    arc_limit M (fun r A u=>critical_inv (f r A u)) (fun _ _ _=>0).
Proof.
  apply (arc_limit_at _ _ _ h _ _ critical_inv_zero 1 1);[lra|lra|].
  intros x hx. eexists. split;[apply critical_inv_deriv|].
  set (w:=critical_inv x).
  assert (low:1<=exp (w*w/2)).
  { destruct (Req_dec (w*w/2) 0) as [->|ne];[rewrite exp_0;lra|].
    pose proof (exp_ineq1 _ ne). nra. }
  assert (dg:1<=critical_DG w).
  { unfold critical_DG. apply Rle_trans with (1*exp (w*w/2));[lra|].
    apply Rmult_le_compat_r;nra. }
  unfold Rdiv. rewrite Rmult_1_l,Rabs_inv,Rabs_pos_eq by lra.
  pose proof (Rinv_le_contravar _ _ Rlt_0_1 dg) as le. now rewrite Rinv_1 in le.
Qed.

Lemma critical_scale_info k r (hk:0<k) (hr:0<r) (late:/k<=r) :
    1<=critical_scale k r /\ 0<=ln (critical_scale k r)<=critical_scale k r /\
    critical_scale k r*critical_scale k r=k*r.
Proof.
  assert (one:1<=k*r) by (pose proof (Rinv_r k ltac:(lra));nra).
  pose proof (sqrt_sqrt (k*r) ltac:(lra)) as eq. pose proof (sqrt_pos (k*r)) as pos.
  fold (critical_scale k r) in eq,pos.
  assert (hi:1<=critical_scale k r) by nra.
  split;[exact hi|]. split;[|exact eq]. split.
  - destruct hi as [lt|<-];[pose proof (ln_increasing _ _ Rlt_0_1 lt);rewrite ln_1 in H;lra|rewrite ln_1;lra].
  - destruct (Req_dec (ln (critical_scale k r)) 0) as [->|ne]; [lra|].
    pose proof (exp_ineq1 _ ne) as bound. rewrite exp_ln in bound by lra. lra.
Qed.

Lemma critical_small_scalars k (hk:0<k) e (pe:0<e) :
    exists N,forall r,N<=r -> Rabs (/r)<=e /\ Rabs (critical_scale k r/r)<=e /\
      Rabs (ln (critical_scale k r)/r)<=e.
Proof.
  exists (Rmax (/k) (k/(e*e))). intros r hr.
  pose proof (Rmax_l (/k) (k/(e*e))). pose proof (Rmax_r (/k) (k/(e*e))).
  assert (pr:0<r) by (pose proof (Rinv_0_lt_compat _ hk);lra).
  destruct (critical_scale_info _ _ hk pr ltac:(lra)) as (one & log & eq).
  assert (lt:k<=e*e*r).
  { replace k with (e*e*(k/(e*e))) at 1 by (field;lra). apply Rmult_le_compat_l;nra. }
  assert (high:critical_scale k r<=e*r).
  { pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ pr) lt) as h. replace (e*e*r*r) with ((e*r)*(e*r)) in h by ring. assert (p:0<e*r) by nra. set (s:=e*r) in *. nra. }
  assert (solve:forall x,0<=x<=critical_scale k r -> Rabs (x/r)<=e).
  { intros x hx. rewrite Rabs_pos_eq by (unfold Rdiv;apply Rmult_le_pos;[lra|left;now apply Rinv_0_lt_compat]).
    apply Rmult_le_reg_r with r;[exact pr|]. replace (x/r*r) with x by (field;lra). lra. }
  replace (/r) with (1/r) by (unfold Rdiv;ring).
  split;[apply solve;lra|]. split;apply solve;lra.
Qed.

(** The three small scalars control every error. In particular y and
    y' may vanish anywhere, including simultaneously. *)
Lemma critical_limits k (hk:0<k) M (hm:0<M) :
   arc_limit M (fun r A u=>crX k r (ax A u) (ay A u)) (fun _ A=>ax (critical_ideal k A)) /\
   arc_limit M (fun r A u=>crY k r (ax A u) (ay A u)) (fun _ A=>ay A).
Proof.
  assert (delta:arc_limit M (fun r _ _=> / r) (fun _ _ _=>0)).
  { apply arc_limit_scalar. intros e pe.
    destruct (critical_small_scalars k hk e pe) as [N hn]. exists N.
    intros r hr. exact (proj1 (hn r hr)). }
  assert (s:arc_limit M (fun r _ _=>critical_scale k r/r) (fun _ _ _=>0)).
  { apply arc_limit_scalar. intros e pe.
    destruct (critical_small_scalars k hk e pe) as [N hn]. exists N.
    intros r hr. exact (proj1 (proj2 (hn r hr))). }
  assert (ell:arc_limit M (fun r _ _=>ln (critical_scale k r)/r) (fun _ _ _=>0)).
  { apply arc_limit_scalar. intros e pe.
    destruct (critical_small_scalars k hk e pe) as [N hn]. exists N.
    intros r hr. exact (proj2 (proj2 (hn r hr))). }
  pose proof (arc_limit_x _ hm) as x.
  pose proof (arc_limit_y _ hm) as y.
  pose proof (arc_limit_add _ _ _ _ _ (arc_limit_const M 1)
    (arc_limit_mul _ _ _ _ _ delta x)) as fx.
  pose proof (arc_limit_mul _ _ _ _ _ delta y) as fy.
  pose proof (arc_limit_add _ _ _ _ _
    (arc_limit_mul _ _ _ _ _ fx fx) (arc_limit_mul _ _ _ _ _ fy fy)) as sq.
  pose proof (arc_limit_sqrt _ _ (arc_limit_ext _ _ _ sq (fun _ _ _=>1)
    ltac:(intros;cbv beta;ring))) as root.
  pose proof (arc_limit_add _ _ _ _ _ root fx) as den.
  assert (D:arc_limit M (fun r A u=>crD r (ax A u) (ay A u)) (fun _ _ _=> /2)).
  { exact (arc_limit_recip _ _ (arc_limit_ext _ _ _ den (fun _ _ _=>2) ltac:(intros;cbv beta;ring))). }
  assert (U:arc_limit M (fun r A u=>crU r (ax A u) (ay A u)) (fun _ A=>ax A)).
  { pose proof (arc_limit_mul _ _ _ _ _ (arc_limit_mul _ _ _ _ _ fy y) D) as t.
    apply (arc_limit_ext _ _ _ (arc_limit_add _ _ _ _ _ x
      (arc_limit_mul _ _ _ _ _ t (arc_limit_const M (/2))))). intros;cbv beta;ring. }
  assert (Z:arc_limit M (fun r A u=>crZ r (ax A u) (ay A u)) (fun _ _ _=>0)).
  { apply (arc_limit_ext _ _ _ (arc_limit_mul _ _ _ _ _ fy D)). intros;cbv beta;ring. }
  assert (a:arc_limit M (fun r A u=>crA k r (ax A u) (ay A u)) (fun _ _ _=>0)).
  { pose proof (arc_limit_mul _ _ _ _ _ (arc_limit_mul _ _ _ _ _ Z Z)
      (arc_limit_const M (/2))) as t.
    pose proof (arc_limit_mul _ _ _ _ _ (arc_limit_const M (-2)) ell) as w.
    apply (arc_limit_ext _ _ _ (arc_limit_add _ _ _ _ _ t
      (arc_limit_mul _ _ _ _ _ (arc_limit_mul _ _ _ _ _ w D) U))). intros;cbv beta;ring. }
  assert (q:arc_limit M (fun r A u=>crQ k r (ax A u) (ay A u)) (fun _ _ _=>0)).
  { pose proof (arc_limit_mul _ _ _ _ _ (arc_limit_mul _ _ _ _ _ s y) D) as w.
    pose proof (arc_limit_mul _ _ _ _ _ w (arc_limit_exp _ _ a)) as small.
    exact (critical_inv_limit _ _ (arc_limit_ext _ _ _ small (fun _ _ _=>0) ltac:(intros;cbv beta;ring))). }
  assert (Y:arc_limit M (fun r A u=>crY k r (ax A u) (ay A u)) (fun _ A=>ay A)).
  { pose proof (arc_limit_mul _ _ _ _ _ (arc_limit_const M (-1/2)) q) as w.
    pose proof (arc_limit_add _ _ _ _ _ a (arc_limit_mul _ _ _ _ _ w q)) as small.
    pose proof (arc_limit_exp _ _ (arc_limit_ext _ _ _ small (fun _ _ _=>0)
      ltac:(intros;cbv beta;ring))) as factor.
    apply (arc_limit_ext _ _ _ (arc_limit_mul _ _ _ _ _ y factor)). intros;cbv beta;ring. }
  split;[|exact Y].
  pose proof (arc_limit_mul _ _ _ _ _ (arc_limit_const M (-k/2)) D) as w.
  apply (arc_limit_ext _ _ _ (arc_limit_add _ _ _ _ _ U
    (arc_limit_mul _ _ _ _ _ (arc_limit_mul _ _ _ _ _ w Y) Y))).
  intros r A u. unfold critical_ideal. cbv beta. cbn [ax]. field.
Qed.

Lemma cr_chart r x y (pr:0<r) (px:0<r+x) :
    let P:=critical_P (r+x) y in
    crD r x y=r/P /\ crU r x y=P/2-r /\ crZ r x y=bearing (r+x) y.
Proof.
  intro P. assert (pp:0<P) by exact (critical_P_pos _ _ px).
  destruct (bearing_length (r+x) y) as [pl len].
  assert (size:length (1+/r*x) (/r*y)=length (r+x) y/r).
  { unfold length,length2 at 1.
    replace ((1+/r*x)*(1+/r*x)+/r*y*(/r*y)) with
      (length (r+x) y/r*(length (r+x) y/r)) by (field_simplify_eq;nra).
    rewrite sqrt_square;[reflexivity|].
    unfold Rdiv. apply Rmult_le_pos;[exact pl|left;now apply Rinv_0_lt_compat]. }
  assert (D:crD r x y=r/P).
  { unfold crD. rewrite size.
    replace (length (r+x) y/r+(1+/r*x)) with (P/r) by (unfold P,critical_P;field;lra).
    field;lra. }
  split;[exact D|]. split.
  - assert (square:P*P-2*(r+x)*P=y*y) by (unfold P,critical_P;nra).
    unfold crU. rewrite D. field_simplify_eq;nra.
  - unfold crZ. rewrite D. change (/r*y*(r/P)=y/P). field;lra.
Qed.

Lemma cr_exponent v k r x y (hv:0<v) (pr:0<r) (px:0<r+x) :
    let P:=critical_P (r+x) y in let z:=bearing (r+x) y in
    crA k r x y+ln (critical_scale k r)=z*z/2+2*v/P*critical_time v k r.
Proof.
  intros P z. assert (pp:0<P) by exact (critical_P_pos _ _ px).
  destruct (cr_chart r x y pr px) as (D & U & Z).
  unfold crA,critical_time. rewrite D,U,Z. fold P z. field;lra.
Qed.

Lemma cr_exact v k r x y (hv:0<v) (pr:0<r) (px:0<r+x)
    (pl:0<critical_scale k r) (sl:critical_scale k r*critical_scale k r=k*r) :
    let w:=critical_end v (critical_time v k r) (r+x) y in
    fst w-r=crX k r x y /\ snd w/critical_scale k r=crY k r x y.
Proof.
  set (L:=critical_scale k r) in *.
  set (P:=critical_P (r+x) y). set (z:=bearing (r+x) y).
  set (t:=critical_time v k r). set (q:=critical_w v P z t).
  set (a:=crA k r x y).
  assert (pp:0<P) by exact (critical_P_pos _ _ px).
  destruct (cr_chart r x y pr px) as (D & U & Z). fold P z in D,U,Z.
  assert (eq:a+ln L=z*z/2+2*v/P*t) by exact (cr_exponent v k r x y hv pr px).
  assert (Q:crQ k r x y=q).
  { unfold crQ,q,critical_w,critical_G. fold L a.
    f_equal. rewrite Rmult_assoc with (r1:=z),<-exp_plus,<-eq,exp_plus,exp_ln by exact pl.
    rewrite D. change z with (y/P). field;lra. }
  set (Y:=crY k r x y).
  assert (Yform:Y=y*exp (a+(-1/2)*q*q)) by (unfold Y,crY;now rewrite Q).
  assert (Yeq:P*q=L*Y).
  { destruct (critical_log v P z t pp) as (_ & val & _). fold q in val.
    replace (z*z/2+2*v/P*t-q*q/2) with (ln L+(a+(-1/2)*q*q)) in val by lra.
    rewrite exp_plus,exp_ln in val by exact pl.
    rewrite val,Yform. change z with (y/P). field;lra. }
  change (P*(1-q*q)/2-r=crX k r x y /\ P*q/L=Y). split.
  - unfold crX. rewrite D,U. fold Y.
    assert (sq:P*P*q*q=k*r*Y*Y).
    { replace (P*P*q*q) with (P*q*(P*q)) by ring. rewrite Yeq,<-sl. ring. }
    field_simplify_eq;lra.
  - rewrite Yeq. field;lra.
Qed.

(** Transfer derivatives using equality on an open neighborhood of u,
    not just pointwise equality on [0,1]. *)
Lemma critical_replace f g h x r e (near:coord_close e f g)
    (cx:forall u,0<=u<=1 -> continuity_pt x u)
    (px:forall u,0<=u<=1 -> 0<r+x u)
    (eq:forall u,0<r+x u -> h u=g u) :
    coord_close e f h.
Proof.
  intros u hu. destruct (near u hu) as [b close].
  split;[now rewrite (eq u (px u hu))|].
  intros d der. destruct (close d der) as (w & dw & diff). exists w. split;[|exact diff].
  destruct (crossing_cont _ _ _ (cx u hu) (px u hu)) as [a [pa local]].
  apply (derivable_pt_lim_locally_ext g _ _ (u-a) (u+a));[lra| |exact dw].
  intros z hz. symmetry. apply eq.
  specialize (local z ltac:(apply Rabs_def1;lra)). apply Rabs_def2 in local. lra.
Qed.

Lemma critical_positive M r A (far:M+1<=r) (ha:Small 1 M (ax A))
    u (hu:0<=u<=1) : 0<r+ax A u.
Proof.
  pose proof (proj2 (sm_head _ _ _ ha u hu)) as b.
  pose proof (Rle_abs (-ax A u)) as le. rewrite Rabs_Ropp in le. lra.
Qed.

Lemma critical_norms j v k r A (px:forall u,0<=u<=1 -> 0<r+ax A u)
    (nx:finite_norm j (ax A)) (ny:finite_norm j (ay A)) :
    finite_norm j (ax (critical_arc v k r A)) /\
    finite_norm j (ay (critical_arc v k r A)).
Proof.
  destruct (critical_smooth j v (critical_time v k r) (fun u=>r+ax A u) _
     (fn_sum _ _ _ (fn_constant _ _) nx) ny px) as [fx fy].
  unfold critical_arc. cbn [ax ay]. split.
  - apply fn_diff;[exact fx|apply fn_constant].
  - unfold Rdiv. apply fn_mul;[exact fy|apply fn_constant].
Qed.

Theorem critical_close v (hv:0<v) k (hk:0<k) M (hm:1<=M) e (pe:0<e) :
    exists N,1<=N /\ forall r,N<=r ->
      1<=critical_scale k r /\ 0<=critical_time v k r /\
      forall j A,finite_norm j (ax A) -> finite_norm j (ay A) ->
        Small 1 M (ax A) -> Small 1 M (ay A) ->
        arc_close j e (critical_ideal k A) (critical_arc v k r A).
Proof.
  destruct (critical_limits k hk M ltac:(lra)) as [[_ x] [_ y]].
  destruct (x e pe) as [X bx]. destruct (y e pe) as [Y by'].
  exists (Rmax (Rmax (M+1) (/k)) (Rmax X Y)).
  split;[unfold Rmax;repeat destruct Rle_dec;lra|].
  intros r hr.
  assert (lb:M+1<=r /\ /k<=r /\ X<=r /\ Y<=r)
    by (unfold Rmax in hr;repeat destruct Rle_dec;lra).
  assert (pr:0<r) by lra.
  destruct (critical_scale_info k r hk pr ltac:(lra)) as (one & log & sl).
  split;[exact one|]. split.
  - unfold critical_time,Rdiv. apply Rmult_le_pos;[apply Rmult_le_pos;lra|].
    left. now apply Rinv_0_lt_compat.
  - intros j A nx ny sx sy.
    pose proof (critical_positive M r A ltac:(lra) sx) as px.
    destruct (critical_norms j v k r A px nx ny) as [fx fy].
    split;[exact fx|]. split;[exact fy|].
    pose proof (fun u hu=>proj1 (sm_head _ _ _ sx u hu)) as cx.
    specialize (bx r ltac:(lra) A (conj sx sy)).
    specialize (by' r ltac:(lra) A (conj sx sy)).
    split.
    + refine (critical_replace _ (fun u=>crX k r (ax A u) (ay A u)) _ _ _ _ _ cx px _).
      * apply first_difference. exact bx.
      * intros u pos. exact (proj1 (cr_exact v k r _ _ hv pr pos ltac:(lra) sl)).
    + refine (critical_replace _ (fun u=>crY k r (ax A u) (ay A u)) _ _ _ _ _ cx px _).
      * apply first_difference. exact by'.
      * intros u pos. exact (proj2 (cr_exact v k r _ _ hv pr pos ltac:(lra) sl)).
Qed.

(** Restore the transverse scale when using the physical trajectory.
    The same hunter and time work for every label of every arc. *)
Theorem critical_arc_survives v k r A u
    (px:0<r+ax A u) (pl:0<critical_scale k r) :
    let B:=critical_arc v k r A in
    survives v (critical_time v k r) (critical_hunter v)
      (r+ax A u,ay A u) (r+ax B u,critical_scale k r*ay B u).
Proof.
  set (w:=critical_end v (critical_time v k r) (r+ax A u) (ay A u)).
  change (survives v (critical_time v k r) (critical_hunter v)
    (r+ax A u,ay A u) (r+(fst w-r),critical_scale k r*(snd w/critical_scale k r))).
  replace (r+(fst w-r)) with (fst w) by ring.
  replace (critical_scale k r*(snd w/critical_scale k r)) with (snd w) by (field;lra).
  rewrite <-surjective_pairing. apply critical_survives. exact px.
Qed.
