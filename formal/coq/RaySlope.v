(** Generic rightward rays. Instead of truncating the singular
    slope y/x, use the globally defined ordinate y/rho of the direction
    on the unit circle, smooth away from the origin. For a forward
    crossing this value is a strictly increasing function of slope. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export RayDef.
From Snitch Require Import Geometry RationalArc CriticalValues.
Local Open Scope R_scope.

Definition ray_value (x y:R) := y/range x y.
Definition ray_rate (x y dx dy:R) := x*(x*dy-y*dx)/(range x y*range x y*range x y).
Definition ray_level (t:R) := ray_value 1 t.

Lemma ray_D (x y:R->R) t dx dy
    (hx:derivable_pt_lim x t dx) (hy:derivable_pt_lim y t dy)
    (hr:0<range (x t) (y t)) :
    derivable_pt_lim (fun a=>ray_value (x a) (y a)) t
      (ray_rate (x t) (y t) dx dy).
Proof.
  pose proof (range_D x y t dx dy hr hx hy) as dr.
  pose proof (derivable_pt_lim_div _ _ _ _ _ hy dr ltac:(lra)) as df.
  unfold ray_rate. unfold Rsqr in df.
  pose proof (range_sq (x t) (y t)) as eq. unfold norm2 in eq.
  replace (x t*(x t*dy-y t*dx)/(range (x t) (y t)*range (x t) (y t)*range (x t) (y t)))
    with ((dy*range (x t) (y t)-
      ((x t*dx+y t*dy)/range (x t) (y t))*y t)/(range (x t) (y t)*range (x t) (y t))).
  - exact df.
  - pose proof (f_equal (fun z=>dy*z) eq) as e. cbn beta in e.
    field_simplify_eq; nra.
Qed.

Lemma ray_rate_cont (x y dx dy:R->R) t
    (hx:derivable_pt_lim x t (dx t)) (hy:derivable_pt_lim y t (dy t))
    (cx:continuity_pt dx t) (cy:continuity_pt dy t) (hr:0<range (x t) (y t)) :
    continuity_pt (fun a=>ray_rate (x a) (y a) (dx a) (dy a)) t.
Proof.
  pose proof (cont_d _ _ _ hx) as px. pose proof (cont_d _ _ _ hy) as py.
  pose proof (cont_d _ _ _ (range_D x y t _ _ hr hx hy)) as cr.
  set (r:=fun a=>range (x a) (y a)).
  refine (continuity_pt_div (mult_fct x (minus_fct (mult_fct x dy) (mult_fct y dx)))
      (mult_fct (mult_fct r r) r) t _ _ _).
  - apply continuity_pt_mult; [exact px|]. apply continuity_pt_minus;
        apply continuity_pt_mult; assumption.
  - apply continuity_pt_mult; [apply continuity_pt_mult|];exact cr.
  - unfold mult_fct,r. apply Rgt_not_eq. apply Rmult_lt_0_compat; nra.
Qed.

Lemma ray_level_deriv t :
    derivable_pt_lim ray_level t (ray_rate 1 t 0 1).
Proof.
  exact (ray_D _ _ _ _ _ (derivable_pt_lim_const 1 t) (derivable_pt_lim_id t)
    ltac:(apply sqrt_lt_R0; unfold norm2,id,fct_cte; nra)).
Qed.

Lemma ray_level_incr a b (h:a<b) : ray_level a<ray_level b.
Proof.
  destruct (MVT_cor2 ray_level (fun t=>ray_rate 1 t 0 1) a b h
     (fun t _=>ray_level_deriv t)) as [t [e _]].
  assert (hr:0<range 1 t) by (apply sqrt_lt_R0; unfold norm2; nra).
  assert (hd:0<ray_rate 1 t 0 1).
  { unfold ray_rate. apply Rdiv_lt_0_compat; [lra|].
    apply Rmult_lt_0_compat; nra. }
  nra.
Qed.

Lemma ray_level_image a b v (ab:a<b) (gv:ray_level a<v<ray_level b) :
    exists t,a<t<b /\ ray_level t=v.
Proof.
  assert (con:continuity (fun t=>ray_level t-v)).
  { intro t. apply (continuity_pt_minus _ (fct_cte v)).
    - exact (cont_d _ _ _ (ray_level_deriv t)).
    - apply continuity_pt_const. intros x y. reflexivity. }
  destruct (IVT _ _ _ con ab ltac:(lra) ltac:(lra)) as [t [[h k] e]].
  exists t. destruct h as [h| ->], k as [k| <-]; split; lra.
Qed.

Lemma ray_image x y t (hx:0<x) (hy:y=t*x) :
  ray_value x y=ray_level t.
Proof.
  subst y.
  assert (hr:0<range 1 t) by (apply sqrt_lt_R0;unfold norm2;nra).
  assert (pr:0<=range x (t*x)) by apply sqrt_pos.
  pose proof (range_sq x (t*x)) as eq.
  pose proof (f_equal (fun z=>x^2*z) (range_sq 1 t)) as mul.
  cbn beta in mul. unfold norm2 in eq,mul.
  assert (e:range x (t*x)=x*range 1 t).
  { apply (Rmult_eq_reg_r (range x (t*x)+x*range 1 t)); nra. }
  unfold ray_level,ray_value. rewrite e. field; lra.
Qed.

Lemma ray_skip a b z (ab:a<b) :
   exists c d,a<c /\ c<d /\ d<b /\ forall w,c<w<d -> w<>z.
Proof.
  destruct (Rle_dec z ((a+b)/2)).
  - exists ((a+3*b)/4),((a+7*b)/8). repeat split; intros; lra.
  - exists ((7*a+b)/8),((3*a+b)/4). repeat split; intros; lra.
Qed.

Theorem generic_chart P l r (hl:0<l) (hm:l<r) (hr:r<1) (reg:RegularParam l r P)
    (ho:forall x,l<=x<=r -> P x<>origin) a b (hab:a<b) :
    exists u v,a<u /\ u<v /\ v<b /\ forall t,u<t<v ->
    (~OnRay t (P l) /\ ~OnRay t (P r) /\
     (forall x,l<=x<=r -> OnRay t (P x) -> exists dx dy,Velocity P x dx dy /\ dy-t*dx<>0)).
Proof.
  assert (pos:forall z, l<=z<=r -> 0<range (X P z) (Y P z)).
  { intros z hz. pose proof (ho z hz) as nz.
    unfold X,Y. destruct (P z) as [x y]. cbn [fst snd]. unfold origin in nz.
    apply sqrt_lt_R0. unfold norm2. destruct (Req_dec x 0), (Req_dec y 0);
      try congruence; nra. }
  destruct (proj1 reg 1%nat) as [[_ [dx [dx' [cx _]]]] [_ [dy [dy' [cy _]]]]].
  set (f:=fun z=>ray_value (X P z) (Y P z)).
  set (df:=fun z=>ray_rate (X P z) (Y P z) (dx z) (dy z)).
  assert (hd:forall z,l<=z<=r -> derivable_pt_lim f z (df z)).
  { intros z hz. exact (ray_D _ _ _ _ _ (dx' z ltac:(lra)) (dy' z ltac:(lra)) (pos z hz)). }
  assert (hcc:forall z,l<=z<=r -> continuity_pt df z).
  { intros z hz. exact (ray_rate_cont _ _ _ _ z (dx' z ltac:(lra)) (dy' z ltac:(lra))
    (cx z ltac:(lra)) (cy z ltac:(lra)) (pos z hz)). }
  destruct (regular_subinterval f df l r hm hd hcc _ _ (ray_level_incr _ _ hab))
    as [L [R0 [ao [ord [ob good]]]]].
  destruct (ray_skip _ _ (f l) ord) as [i [j [li [ij [jr skip_l]]]]].
  destruct (ray_skip _ _ (f r) ij) as [k [m [ik [km [mj skip_r]]]]].
  destruct (ray_level_image a b k hab ltac:(lra)) as [u [[au ub] key]].
  destruct (ray_level_image u b m ub ltac:(lra)) as [v [[uv vb] meq]].
  exists u,v. split; [exact au|]. split; [exact uv|]. split; [exact vb|].
  intros t [ut tv].
  pose proof (ray_level_incr _ _ ut). pose proof (ray_level_incr _ _ tv).
  assert (eval:forall z, OnRay t (P z) -> f z=ray_level t).
  { intros z [ex ey]. exact (ray_image _ _ _ ex ey). }
  split; [intro on; exact (skip_l (ray_level t) ltac:(lra) (eq_sym (eval _ on)))|].
  split; [intro on; exact (skip_r (ray_level t) ltac:(lra) (eq_sym (eval _ on)))|].
  intros z hz on. exists (dx z),(dy z).
  split; [split; [apply dx'|apply dy'];lra|].
  pose proof (good (ray_level t) ltac:(lra) z hz (eval z on)) as nz.
  intro eq. apply nz. unfold df,ray_rate.
  assert (ey:Y P z=t*X P z) by exact (proj2 on).
  rewrite ey. replace (X P z*dy z-t*X P z*dx z) with 0 by nra.
  unfold Rdiv. ring.
Qed.

Theorem generic_component C (hc:Component C) (ho:~C origin) a b (hab:a<b) :
    exists u v, a<u /\ u<v /\ v<b /\ forall t,u<t<v -> GoodDirection C t.
Proof.
  destruct hc as [P [l [r [hl [lr [hr [reg [form trace]]]]]]]].
  assert (nz:forall z, l<=z<=r -> P z<>origin).
  { intros z hz eq. apply ho. apply (proj2 (trace _)). exists z. split; congruence. }
  destruct (generic_chart P l r hl lr hr reg nz a b hab) as [u [v [au [uv [vb good]]]]].
  exists u,v. split; [exact au|]. split; [exact uv|]. split; [exact vb|].
  intros t ht. exists P,l,r. split; [exact hl|]. split; [exact lr|]. split; [exact hr|].
  split; [exact reg|]. split; [exact form|]. split; [exact trace|]. exact (good t ht).
Qed.
