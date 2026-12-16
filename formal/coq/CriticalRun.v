(** Exact equal-speed straight run, the first maneuver of (5).

    In relative coordinates P=length x y+x is invariant. Use the
    signed slope w=Y/P and G(w)=w exp(w^2/2). The flow becomes
        G(w(t)) = G(w(0)) exp(2vt/P).
    G is a smooth increasing bijection of the real line. This formula
    works on the positive axis too, with no division by the ordinate. *)
From Coq Require Import Reals Ranalysis5 Psatz Field.
From Snitch Require Export WordMotion.
From Snitch Require Import ArcGraph Initial Flatten.
Local Open Scope R_scope.

Definition critical_G w := w*exp (w*w/2).
Definition critical_DG w := (1+w*w)*exp (w*w/2).

Lemma critical_G_deriv w : derivable_pt_lim critical_G w (critical_DG w).
Proof.
  pose proof (derivable_pt_lim_id w) as idw.
  pose proof (derivable_pt_lim_div_scal _ _ _ 2
    (derivable_pt_lim_mult _ _ _ _ _ idw idw)) as h.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ h
    (derivable_pt_lim_exp _)) as k.
  pose proof (derivable_pt_lim_mult _ _ _ _ _ idw k) as d.
  unfold comp,mult_fct,id in d.
  match type of d with derivable_pt_lim _ _ ?x =>
      replace (critical_DG w) with x by (unfold critical_DG;field) end.
  exact d.
Qed.

Lemma critical_DG_pos w : 0<critical_DG w.
Proof. unfold critical_DG. apply Rmult_lt_0_compat; [nra|apply exp_pos]. Qed.

Lemma critical_G_incr a b (h:a<b) : critical_G a<critical_G b.
Proof.
  destruct (MVT_cor2 critical_G critical_DG a b h (fun t _=>critical_G_deriv t))
    as (c & eq & hc). pose proof (critical_DG_pos c). nra.
Qed.

Lemma critical_preimage b : {w:R | critical_G w=b}.
Proof.
  assert (boost:forall w,1<=exp (w*w/2)).
  { intro w. rewrite <-exp_0. destruct (Req_dec (w*w/2) 0) as [->|ne];
      [right;reflexivity|left;apply exp_increasing;nra]. }
  set (M:=Rabs b+1). pose proof (Rabs_pos b). pose proof (Rle_abs b).
  pose proof (Rle_abs (-b)) as hb. rewrite Rabs_Ropp in hb.
  assert (span:critical_G (-M)<=b<=critical_G M).
  { unfold critical_G. pose proof (boost M). pose proof (boost (-M)).
    unfold M in *. split;nra. }
  destruct (f_interv_is_interv critical_G (-M) M b ltac:(unfold M;lra)
    span (fun t _=>cont_d _ _ _ (critical_G_deriv t))) as (w & hw & eq).
  exists w. exact eq.
Defined.

Definition critical_inv b := proj1_sig (critical_preimage b).
Arguments critical_inv : simpl never.

Lemma critical_right b : critical_G (critical_inv b)=b.
Proof. exact (proj2_sig (critical_preimage b)). Qed.

Lemma critical_left w : critical_inv (critical_G w)=w.
Proof.
  pose proof (critical_right (critical_G w)).
  destruct (Rtotal_order (critical_inv (critical_G w)) w) as [lt|[eq|gt]].
  - pose proof (critical_G_incr _ _ lt). lra.
  - exact eq.
  - pose proof (critical_G_incr _ _ gt). lra.
Qed.

Lemma critical_inv_deriv b :
    derivable_pt_lim critical_inv b (1/critical_DG (critical_inv b)).
Proof.
  set (lo:=critical_inv b-1). set (hi:=critical_inv b+1).
  assert (ord:lo<hi) by (unfold lo,hi;lra).
  assert (span:critical_G lo<b<critical_G hi).
  { pose proof (critical_G_incr lo (critical_inv b) ltac:(unfold lo;lra)).
    pose proof (critical_G_incr (critical_inv b) hi ltac:(unfold hi;lra)).
    pose proof (critical_right b). lra. }
  assert (inc:forall x y,lo<=x -> x<y -> y<=hi -> critical_G x<critical_G y)
    by (intros; now apply critical_G_incr).
  assert (wf:forall t,critical_G lo<=t -> t<=critical_G hi -> lo<=critical_inv t<=hi).
  { intros t a d. pose proof (critical_right t). split.
    - destruct (Rle_dec lo (critical_inv t)); [assumption|].
      pose proof (critical_G_incr (critical_inv t) lo ltac:(lra)). lra.
    - destruct (Rle_dec (critical_inv t) hi); [assumption|].
      pose proof (critical_G_incr hi (critical_inv t) ltac:(lra)). lra. }
  assert (pr:forall t,lo<=t<=hi -> derivable_pt critical_G t)
    by (intros;exists (critical_DG t);apply critical_G_deriv).
  assert (inv:forall t,critical_G lo<=t -> t<=critical_G hi ->
      comp critical_G critical_inv t=id t) by (intros;apply critical_right).
  assert (dg:forall h:derivable_pt critical_G (critical_inv b),
      derive_pt critical_G (critical_inv b) h=critical_DG (critical_inv b)).
  { intro h. apply derive_pt_eq,critical_G_deriv. }
  pose proof (derive_pt_recip_interv critical_G critical_inv lo hi b ord
    span inc wf pr inv ltac:(rewrite dg;pose proof (critical_DG_pos (critical_inv b));lra)) as eq.
  rewrite (dg (pr (critical_inv b)
    (derive_pt_recip_interv_prelim1_1 critical_G critical_inv lo hi b
      ord span inc wf inv))) in eq.
  exact (derive_pt_eq_1 _ _ _ _ eq).
Qed.

Definition critical_P x y := length x y+x.
Definition critical_w v P z t := critical_inv (critical_G z*exp (2*v/P*t)).
Definition critical_coord P w : Point := (P*(1-w*w)/2,P*w).
Definition critical_end v T x y :=
  critical_coord (critical_P x y) (critical_w v (critical_P x y) (bearing x y) T).
Definition critical_hunter (v:R) : Path := fun t=>(v*t,0).
Definition critical_target (v P z:R) : Path :=
  fun t=>let w:=critical_w v P z t in (v*t+P*(1-w*w)/2,P*w).

Lemma critical_P_pos x y (hx:0<x) : 0<critical_P x y.
Proof. unfold critical_P. pose proof (proj1 (bearing_length x y)). lra. Qed.

Lemma critical_coord_start x y (hx:0<x) :
    critical_coord (critical_P x y) (bearing x y)=(x,y).
Proof.
  pose proof (critical_P_pos x y hx) as pp.
  set (P:=critical_P x y) in *.
  assert (h:P*P-y*y=2*x*P).
  { unfold P,critical_P. pose proof (proj2 (bearing_length x y)). nra. }
  unfold critical_coord. change (bearing x y) with (y/P). f_equal.
  - apply Rmult_eq_reg_r with (2*P); [|lra].
    replace (P*(1-y/P*(y/P))/2*(2*P)) with (P*P-y*y) by (field;lra). nra.
  - field;lra.
Qed.

Lemma critical_coord_length P w (pp:0<P) :
    length (P*(1-w*w)/2) (P*w)=P*(1+w*w)/2.
Proof.
  unfold length,length2. replace
    (P*(1-w*w)/2*(P*(1-w*w)/2)+P*w*(P*w)) with (Rsqr (P*(1+w*w)/2))
    by (unfold Rsqr;field).
  apply sqrt_Rsqr. assert (0<P*(1+w*w)) by (apply Rmult_lt_0_compat; nra). lra.
Qed.

Lemma critical_coord_invariant P w (pp:0<P) :
    critical_P (fst (critical_coord P w)) (snd (critical_coord P w))=P.
Proof.
  unfold critical_coord,critical_P. cbn [fst snd]. rewrite critical_coord_length by assumption. field.
Qed.

Lemma critical_w_start v P z : critical_w v P z 0=z.
Proof. unfold critical_w. rewrite Rmult_0_r,exp_0,Rmult_1_r. apply critical_left. Qed.

Lemma critical_w_deriv v P z t :
    let w:=critical_w v P z t in
    derivable_pt_lim (critical_w v P z) t ((2*v/P)*w/(1+w*w)).
Proof.
  set (b:=critical_G z*exp (2*v/P*t)).
  set (w:=critical_inv b).
  pose proof (derivable_pt_lim_scal id (2*v/P) t 1 (derivable_pt_lim_id t)) as dv.
  rewrite Rmult_1_r in dv.
  pose proof (derivable_pt_lim_scal _ (critical_G z) t _
    (derivable_pt_lim_comp _ _ _ _ _ dv (derivable_pt_lim_exp _))) as d.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ d (critical_inv_deriv b)) as sol.
  unfold comp,id,mult_real_fct in sol.
  replace (critical_G z*(exp (2*v/P*t)*(2*v/P))) with (b*(2*v/P)) in sol
    by (unfold b;ring).
  change (derivable_pt_lim (critical_w v P z) t (1/critical_DG w*(b*(2*v/P)))) in sol.
  change (derivable_pt_lim (critical_w v P z) t ((2*v/P)*w/(1+w*w))).
  replace ((2*v/P)*w/(1+w*w)) with (1/critical_DG w*(b*(2*v/P))); [exact sol|].
  assert (hb:b=w*exp (w*w/2)) by (symmetry;exact (critical_right b)).
  rewrite hb at 1. unfold critical_DG.
  generalize (2*v/P). intro k. field. pose proof (exp_pos (w*w/2)). split; nra.
Qed.

Lemma critical_target_law v P z t (pp:0<P) :
    Outward v (critical_hunter v) (critical_target v P z) t.
Proof.
  pose proof (critical_w_deriv v P z t) as dw. cbv zeta in dw.
  pose proof (derivable_pt_lim_scal _ P _ _ dw) as dy.
  pose proof (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_const 1 t)
     (derivable_pt_lim_mult _ _ _ _ _ dw dw)) as ds.
  pose proof (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_scal id v t 1 (derivable_pt_lim_id t))
    (derivable_pt_lim_div_scal _ _ _ 2
      (derivable_pt_lim_scal _ P _ _ ds))) as dx.
  unfold Outward. cbv zeta.
  set (w:=critical_w v P z t) in *.
  replace (X (critical_target v P z) t-X (critical_hunter v) t)
     with (P*(1-w*w)/2) by (unfold X,critical_target,critical_hunter,w;cbn [fst];ring).
  replace (Y (critical_target v P z) t-Y (critical_hunter v) t)
     with (P*w) by (unfold Y,critical_target,critical_hunter,w;cbn [snd];ring).
  rewrite critical_coord_length by assumption. split.
  - match type of dx with derivable_pt_lim _ _ ?u =>
      replace (v*(P*(1-w*w)/2)/(P*(1+w*w)/2)) with u by (field;split;nra) end.
    exact dx.
  - match type of dy with derivable_pt_lim _ _ ?u =>
      replace (v*(P*w)/(P*(1+w*w)/2)) with u by (field;split;nra) end.
    exact dy.
Qed.

Lemma critical_separated v P z t (pp:0<P) :
    critical_target v P z t<>critical_hunter v t.
Proof.
  unfold critical_target,critical_hunter. intro eq. injection eq as ex ey.
  set (w:=critical_w v P z t) in *.
  assert (w=0) by nra. rewrite H in ex. nra.
Qed.

Lemma critical_hunter_admissible v T (hv:0<=v<=1) (ht:0<=T) :
    Admissible (critical_hunter v) T /\
    (forall t,0<=t<=T -> ContinuousAt (critical_hunter v) t).
Proof.
  split.
  - split; [unfold critical_hunter,origin;now rewrite Rmult_0_r|].
    split;[exact ht|]. intros s t hs hst hT.
    unfold critical_hunter,sqdist,length2. cbn [fst snd].
    replace ((v*t-v*s)*(v*t-v*s)+(0-0)*(0-0)) with (v^2*(t-s)^2) by ring.
    rewrite <- (Rmult_1_l ((t-s)^2)) at 2. apply Rmult_le_compat_r; nra.
  - intros t _. split.
    + exact (cont_d _ _ _ (derivable_pt_lim_scal id v t 1 (derivable_pt_lim_id t))).
    + apply continuity_pt_const. intros a b. reflexivity.
Qed.

Theorem critical_survives v T x y (hx:0<x) :
    survives v T (critical_hunter v) (x,y) (critical_end v T x y).
Proof.
  pose proof (critical_P_pos x y hx) as pp.
  exists (critical_target v (critical_P x y) (bearing x y)). split.
  - unfold critical_target. rewrite critical_w_start,Rmult_0_r,Rplus_0_l.
    exact (critical_coord_start _ _ hx).
  - split.
    + intros t _. destruct (critical_target_law v _ (bearing x y) t pp) as [dx dy].
      exact (conj (cont_d _ _ _ dx) (cont_d _ _ _ dy)).
    + split; [intros t _;now apply critical_separated|].
      split; [intros t _;now apply critical_target_law|].
      unfold X,Y,critical_target,critical_hunter,critical_end,critical_coord. cbn [fst snd].
      f_equal;ring.
Qed.

(** The logarithmic representation and elapsed time identity, valid
    even on the axis. The exponential factor is strictly positive. *)
Lemma critical_log v P z t (pp:0<P) :
    let w:=critical_w v P z t in
    let a:=z*z/2+2*v/P*t-w*w/2 in
    0<exp a /\ w=z*exp a /\ 2*v*t=P*a+P*z*z*(exp a*exp a-1)/2.
Proof.
  cbv zeta. set (w:=critical_w v P z t).
  set (a:=z*z/2+2*v/P*t-w*w/2).
  assert (eq:w=z*exp a).
  { apply Rmult_eq_reg_r with (exp (w*w/2)); [|pose proof (exp_pos (w*w/2));lra].
    change (critical_G w=z*exp a*exp (w*w/2)).
    rewrite Rmult_assoc,<-exp_plus.
    replace (a+w*w/2) with (z*z/2+2*v/P*t) by (unfold a;ring).
    rewrite exp_plus,<-Rmult_assoc. exact (critical_right _). }
  split; [apply exp_pos|]. split; [exact eq|].
  replace (P*z*z*(exp a*exp a-1)) with (P*(w*w-z*z)) by (rewrite eq;ring).
  unfold a. field;lra.
Qed.

(** Smooth composition by bootstrapping a derivative that only uses
    the argument and the value of the function. *)
Lemma critical_composition (f:R->R) (d:R->R->R)
    (der:forall z,derivable_pt_lim f z (d z (f z)))
    (closed:forall j a b,finite_norm j a -> finite_norm j b ->
      finite_norm j (fun t=>d (a t) (b t))) j a (ha:finite_norm j a) :
    finite_norm j (fun t=>f (a t)).
Proof.
  revert a ha. induction j; intros a [K ha].
  - apply compact_small_zero. intros t ht.
    exact (continuity_pt_comp _ _ _ (proj1 (sm_head _ _ _ ha t ht))
        (cont_d _ _ _ (der (a t)))).
  - assert (ca:finite_norm j a) by (exists K;now apply sm_drop).
    destruct (proj2 ha) as (g & dg & small).
    set (h:=fun t=>d (a t) (f (a t))*g t).
    assert (diff:forall t,0<=t<=1 -> derivable_pt_lim (fun s=>f (a s)) t (h t)).
    { intros t ht. exact (derivable_pt_lim_comp _ _ _ _ _ (dg _ ht) (der (a t))). }
    destruct (compact_small_zero _ (fun t ht=>cont_d _ _ _ (diff t ht))) as [M cm].
    destruct (fn_mul _ _ _ (closed _ _ _ ca (IHj _ ca)) (ex_intro _ K small))
      as [N cn].
    exists (Rmax M N). split.
    + exact (proj1 (small_increase _ _ _ _ cm (Rmax_l _ _))).
    + exists h. exact (conj diff (small_increase _ _ _ _ cn (Rmax_r _ _))).
Qed.

Lemma critical_exp_smooth j f (hf:finite_norm j f) :
    finite_norm j (fun t=>exp (f t)).
Proof.
  apply (critical_composition exp (fun _ y=>y) derivable_pt_lim_exp);auto.
Qed.

Lemma critical_DG_smooth j f (hf:finite_norm j f) :
    finite_norm j (fun t=>critical_DG (f t)).
Proof.
  unfold critical_DG. apply fn_mul.
  - apply fn_sum; [apply fn_constant|now apply fn_mul].
  - apply critical_exp_smooth. unfold Rdiv.
    apply fn_mul; [now apply fn_mul|apply fn_constant].
Qed.

Lemma critical_inv_smooth j f (hf:finite_norm j f) :
    finite_norm j (fun t=>critical_inv (f t)).
Proof.
  apply (critical_composition _ (fun _ y=>1/critical_DG y) critical_inv_deriv); [|exact hf].
  intros n a b ha hb. unfold Rdiv. apply fn_mul; [apply fn_constant|].
  apply fn_inv; [now apply critical_DG_smooth|intros;apply critical_DG_pos].
Qed.

Theorem critical_smooth j v T x y
    (nx:finite_norm j x) (ny:finite_norm j y)
    (hx:forall t,0<=t<=1 -> 0<x t) :
    finite_norm j (fun t=>fst (critical_end v T (x t) (y t))) /\
    finite_norm j (fun t=>snd (critical_end v T (x t) (y t))).
Proof.
  destruct nx as [B bx],ny as [C by'].
  destruct (unit_positive_min _ (fun t ht=>proj1 (sm_head _ _ _ bx t ht)) hx)
    as (a & pa & low).
  destruct (polar_smooth _ _ _ _ _ pa
      (small_increase _ _ _ _ bx (Rmax_l B C)) (small_increase _ _ _ _ by' (Rmax_r B C)) low)
    as (K & len & angle).
  set (P:=fun t=>critical_P (x t) (y t)).
  set (z:=fun t=>bearing (x t) (y t)).
  assert (np:finite_norm j P) by (apply fn_sum;[now exists K|now exists B]).
  assert (nz:finite_norm j z) by (now exists K).
  assert (nw:finite_norm j (fun t=>critical_w v (P t) (z t) T)).
  { unfold critical_w. apply critical_inv_smooth,fn_mul.
    - unfold critical_G. apply fn_mul;[exact nz|]. apply critical_exp_smooth.
      unfold Rdiv. apply fn_mul;[now apply fn_mul|apply fn_constant].
    - apply critical_exp_smooth,fn_mul;[|apply fn_constant].
      unfold Rdiv. apply fn_mul;[apply fn_constant|]. apply fn_inv;[exact np|].
      intros t ht. now apply critical_P_pos,hx. }
  unfold critical_end,critical_coord. cbn [fst snd]. split.
  - unfold Rdiv at 1. apply fn_mul;[|apply fn_constant].
    apply fn_mul;[exact np|]. apply fn_diff;[apply fn_constant|].
    apply fn_mul;exact nw.
  - apply fn_mul; [exact np|exact nw].
Qed.
