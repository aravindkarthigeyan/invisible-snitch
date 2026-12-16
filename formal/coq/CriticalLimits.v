(** Uniform first-order limits on bounded families of arcs.
    Norms in this file just bound values and derivatives. Higher
    smoothness of the actual motion is proved independently. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export ArcStability.
From Snitch Require Import Initial CrossingInverse.
Local Open Scope R_scope.

Definition first_bound e (f:R->R) :=
  forall u,0<=u<=1 -> Rabs (f u)<=e /\
      exists d,derivable_pt_lim f u d /\ Rabs d<=e.

Lemma first_small e f (h:Small 1 e f) : first_bound e f.
Proof.
  intros u hu. split;[exact (proj2 (sm_head _ _ _ h u hu))|].
  destruct (proj2 h) as [d [der bd]]. exists (d u). exact (conj (der u hu) (proj2 (proj1 bd u hu))).
Qed.

Lemma first_const a e (ha:Rabs a<=e) : first_bound e (fun _=>a).
Proof.
  intros u hu. split;[exact ha|]. exists 0. split;[apply derivable_pt_lim_const|].
  rewrite Rabs_R0. pose proof (Rabs_pos a). lra.
Qed.

Lemma first_increase a b f (hf:first_bound a f) (le:a<=b) : first_bound b f.
Proof.
  intros u hu. destruct (hf u hu) as (bu & d & der & bd).
  split;[lra|exists d;split;[exact der|lra]].
Qed.

Lemma first_plus a b f g (hf:first_bound a f) (hg:first_bound b g) :
    first_bound (a+b) (fun u=>f u+g u).
Proof.
  intros u hu. destruct (hf u hu) as (bu & d & der & bd).
  destruct (hg u hu) as (bv & c & dec & bc).
  split;[pose proof (Rabs_triang (f u) (g u));lra|].
  exists (d+c). split;[exact (derivable_pt_lim_plus _ _ _ _ _ der dec)|].
  pose proof (Rabs_triang d c). lra.
Qed.

Lemma first_times a b f g (hf:first_bound a f) (hg:first_bound b g) :
    first_bound (2*a*b) (fun u=>f u*g u).
Proof.
  intros u hu. destruct (hf u hu) as (bu & d & der & bd).
  destruct (hg u hu) as (bv & c & dec & bc).
  assert (prod:forall x y,Rabs x<=a -> Rabs y<=b -> Rabs (x*y)<=a*b).
  { intros x y hx hy. rewrite Rabs_mult. apply Rmult_le_compat;
      [apply Rabs_pos|apply Rabs_pos|exact hx|exact hy]. }
  split.
  - pose proof (prod _ _ bu bv). pose proof (Rabs_pos (f u*g u)). lra.
  - exists (d*g u+f u*c). split;[exact (derivable_pt_lim_mult _ _ _ _ _ der dec)|].
    pose proof (Rabs_triang (d*g u) (f u*c)).
    pose proof (prod _ _ bd bv). pose proof (prod _ _ bu bc). lra.
Qed.

Lemma first_difference e f g (h:first_bound e (fun u=>g u-f u)) :
    coord_close e f g.
Proof.
  intros u hu. destruct (h u hu) as [b [d [der bd]]].
  split;[exact b|]. intros x dx. exists (d+x). split.
  - apply (derivable_pt_lim_ext (fun t=>g t-f t+f t));[intro;ring|].
    exact (derivable_pt_lim_plus _ _ _ _ _ der dx).
  - replace (d+x-x) with d by ring. exact bd.
Qed.

Definition ArcParam := R -> FarArc -> R -> R.
Definition ArcBall M (A:FarArc) := Small 1 M (ax A) /\ Small 1 M (ay A).
Definition arc_bounded M (f:ArcParam) :=
    exists K N,0<K /\ forall r,N<=r -> forall A,ArcBall M A -> first_bound K (f r A).
Definition arc_vanish M (f:ArcParam) :=
    forall e,0<e -> exists N,forall r,N<=r -> forall A,ArcBall M A -> first_bound e (f r A).
Definition arc_limit M (f g:ArcParam) :=
    arc_bounded M g /\ arc_vanish M (fun r A u=>f r A u-g r A u).

Lemma arc_limit_ext M f g (h:arc_limit M f g) (G:ArcParam)
    (eq:forall r A u,g r A u=G r A u) : arc_limit M f G.
Proof.
  assert (g=G) by (repeat (apply functional_extensionality;intro);apply eq).
  now subst G.
Qed.

Lemma arc_vanish_ext M f (h:arc_vanish M f) (F:ArcParam)
    (eq:forall r A u,f r A u=F r A u) : arc_vanish M F.
Proof.
  assert (f=F) by (repeat (apply functional_extensionality;intro);apply eq).
  now subst F.
Qed.

Lemma arc_bound_add M f g (hf:arc_bounded M f) (hg:arc_bounded M g) :
    arc_bounded M (fun r A u=>f r A u+g r A u).
Proof.
  destruct hf as (B & N & pb & bf),hg as (C & P & pc & bg).
  exists (B+C),(Rmax N P). split; [lra|].
  intros r hr A ha. pose proof (Rmax_l N P). pose proof (Rmax_r N P).
  exact (first_plus _ _ _ _ (bf r ltac:(lra) A ha) (bg r ltac:(lra) A ha)).
Qed.

Lemma arc_bound_mul M f g (hf:arc_bounded M f) (hg:arc_bounded M g) :
    arc_bounded M (fun r A u=>f r A u*g r A u).
Proof.
  destruct hf as (B & N & pb & bf),hg as (C & P & pc & bg).
  exists (2*B*C),(Rmax N P). split; [nra|].
  intros r hr A ha. pose proof (Rmax_l N P). pose proof (Rmax_r N P).
  exact (first_times _ _ _ _ (bf r ltac:(lra) A ha) (bg r ltac:(lra) A ha)).
Qed.

Lemma arc_vanish_add M f g (hf:arc_vanish M f) (hg:arc_vanish M g) :
    arc_vanish M (fun r A u=>f r A u+g r A u).
Proof.
  intros e pe. destruct (hf (e/2) ltac:(lra)) as [N bf].
  destruct (hg (e/2) ltac:(lra)) as [P bg].
  exists (Rmax N P). intros r hr A ha.
  pose proof (Rmax_l N P). pose proof (Rmax_r N P).
  replace e with (e/2+e/2) by field.
  exact (first_plus _ _ _ _ (bf r ltac:(lra) A ha) (bg r ltac:(lra) A ha)).
Qed.

Lemma arc_vanish_mul M f g (hf:arc_vanish M f) (hg:arc_bounded M g) :
    arc_vanish M (fun r A u=>f r A u*g r A u).
Proof.
  intros e pe. destruct hg as (K & P & pk & bg).
  destruct (hf (e/(2*K)) ltac:(apply Rdiv_lt_0_compat;lra)) as [N bf].
  exists (Rmax N P). intros r hr A ha.
  pose proof (Rmax_l N P). pose proof (Rmax_r N P).
  replace e with (2*(e/(2*K))*K) by (field;lra).
  exact (first_times _ _ _ _ (bf r ltac:(lra) A ha) (bg r ltac:(lra) A ha)).
Qed.

Lemma arc_limit_bound M f g (h:arc_limit M f g) : arc_bounded M f.
Proof.
  destruct h as [bg v]. destruct (v 1 ltac:(lra)) as [N b].
  assert (bf:arc_bounded M (fun r A u=>f r A u-g r A u)) by (exists 1,N;split;[lra|exact b]).
  replace f with (fun r A u=>f r A u-g r A u+g r A u).
  - exact (arc_bound_add _ _ _ bf bg).
  - repeat (apply functional_extensionality;intro). ring.
Qed.

Lemma arc_limit_add M f g F G (hf:arc_limit M f F) (hg:arc_limit M g G) :
    arc_limit M (fun r A u=>f r A u+g r A u) (fun r A u=>F r A u+G r A u).
Proof.
  split;[exact (arc_bound_add _ _ _ (proj1 hf) (proj1 hg))|].
  apply (arc_vanish_ext _ _ (arc_vanish_add _ _ _ (proj2 hf) (proj2 hg))).
  intros;ring.
Qed.

Lemma arc_limit_mul M f g F G (hf:arc_limit M f F) (hg:arc_limit M g G) :
    arc_limit M (fun r A u=>f r A u*g r A u) (fun r A u=>F r A u*G r A u).
Proof.
  split;[exact (arc_bound_mul _ _ _ (proj1 hf) (proj1 hg))|].
  pose proof (arc_vanish_mul _ _ _ (proj2 hf) (arc_limit_bound _ _ _ hg)) as left.
  pose proof (arc_vanish_mul _ _ _ (proj2 hg) (proj1 hf)) as right.
  apply (arc_vanish_ext _ _ (arc_vanish_add _ _ _ left right)).
  intros;ring.
Qed.

Lemma arc_limit_refl M f (h:arc_bounded M f) : arc_limit M f f.
Proof.
  split;[exact h|]. intros e pe. exists 0. intros r hr A ha.
  replace (fun u=>f r A u-f r A u) with (fun _:R=>0) by (apply functional_extensionality;intro;ring).
  apply first_const. rewrite Rabs_R0;lra.
Qed.

Lemma arc_limit_const M c : arc_limit M (fun _ _ _=>c) (fun _ _ _=>c).
Proof.
  apply arc_limit_refl. exists (Rabs c+1),0. split; [pose proof (Rabs_pos c);lra|].
  intros. apply first_const;lra.
Qed.

Lemma arc_limit_x M (hm:0<M) :
    arc_limit M (fun _ A=>ax A) (fun _ A=>ax A).
Proof.
  apply arc_limit_refl. exists M,0. split; [exact hm|].
  intros r hr A [ha _]. now apply first_small.
Qed.

Lemma arc_limit_y M (hm:0<M) :
    arc_limit M (fun _ A=>ay A) (fun _ A=>ay A).
Proof.
  apply arc_limit_refl. exists M,0. split; [exact hm|].
  intros r hr A [_ ha]. now apply first_small.
Qed.

Lemma arc_limit_scalar M (f:R->R)
    (h:forall e,0<e -> exists N,forall r,N<=r -> Rabs (f r)<=e) :
    arc_limit M (fun r _ _=>f r) (fun _ _ _=>0).
Proof.
  split;[exact (proj1 (arc_limit_const _ _))|].
  intros e pe. destruct (h _ pe) as [N eq]. exists N.
  intros r hr A ha. apply first_const. rewrite Rminus_0_r. exact (eq _ hr).
Qed.

(** Composition is only needed at constant limits. A bounded first
    derivative on a neighborhood suffices. *)
Lemma arc_limit_at M f a (h:arc_limit M f (fun _ _ _=>a))
    (phi:R->R) b (val:phi a=b) d K (pd:0<d) (pk:0<K)
    (loc:forall x,Rabs (x-a)<d -> exists y,derivable_pt_lim phi x y /\ Rabs y<=K) :
    arc_limit M (fun r A u=>phi (f r A u)) (fun _ _ _=>b).
Proof.
  subst b. split;[exact (proj1 (arc_limit_const _ _))|].
  intros e pe. destruct (loc a ltac:(rewrite Rminus_diag,Rabs_R0;exact pd)) as (v & dv & _).
  destruct (crossing_cont _ _ _ (cont_d _ _ _ dv) pe) as (c & pc & near).
  set (q:=Rmin (Rmin (d/2) (c/2)) (e/K)).
  assert (pq:0<q) by (unfold q;apply Rmin_pos;[apply Rmin_pos;lra|apply Rdiv_lt_0_compat;lra]).
  assert (bounds:q<d /\ q<c /\ q<=e/K) by (unfold q,Rmin;repeat destruct Rle_dec;lra).
  destruct (proj2 h q pq) as [N sm]. exists N.
  intros r hr A ha u hu.
  destruct (sm r hr A ha u hu) as (bu & z & dz & bz).
  destruct (loc (f r A u) ltac:(lra)) as (y & dy & by').
  split; [apply Rlt_le,near;lra|].
  assert (df:derivable_pt_lim (f r A) u z).
  { replace z with (z+0) by ring.
    apply (derivable_pt_lim_ext (fun t=>f r A t-a+a));[intro;ring|].
    exact (derivable_pt_lim_plus _ _ _ _ _ dz (derivable_pt_lim_const a u)). }
  exists (y*z-0). split.
  - exact (derivable_pt_lim_minus _ _ _ _ _
       (derivable_pt_lim_comp _ _ _ _ _ df dy) (derivable_pt_lim_const (phi a) u)).
  - rewrite Rminus_0_r,Rabs_mult.
    apply Rle_trans with (K*(e/K));[apply Rmult_le_compat;[apply Rabs_pos|apply Rabs_pos|lra|lra]|].
    right. field;lra.
Qed.

Lemma arc_limit_exp M f (h:arc_limit M f (fun _ _ _=>0)) :
    arc_limit M (fun r A u=>exp (f r A u)) (fun _ _ _=>1).
Proof.
  apply (arc_limit_at _ _ _ h exp 1 exp_0 1 (exp 1));[lra|apply exp_pos|].
  intros x hx. apply Rabs_def2 in hx. exists (exp x).
  split; [apply derivable_pt_lim_exp|].
  rewrite Rabs_pos_eq by (left;apply exp_pos). left. apply exp_increasing;lra.
Qed.

Lemma arc_limit_sqrt M f (h:arc_limit M f (fun _ _ _=>1)) :
    arc_limit M (fun r A u=>sqrt (f r A u)) (fun _ _ _=>1).
Proof.
  apply (arc_limit_at _ _ _ h sqrt 1 sqrt_1 (1/2) 1);[lra|lra|].
  intros x hx. apply Rabs_def2 in hx. exists (/ (2*sqrt x)).
  split;[apply derivable_pt_lim_sqrt;lra|].
  pose proof (sqrt_pos x). pose proof (sqrt_sqrt x ltac:(lra)).
  assert (one:1<=2*sqrt x) by nra.
  rewrite Rabs_inv,Rabs_pos_eq by lra.
  pose proof (Rinv_le_contravar _ _ Rlt_0_1 one) as b. rewrite Rinv_1 in b. exact b.
Qed.

Lemma arc_limit_recip M f (h:arc_limit M f (fun _ _ _=>2)) :
    arc_limit M (fun r A u=> / f r A u) (fun _ _ _=> / 2).
Proof.
  apply (arc_limit_at _ _ _ h Rinv (/2) eq_refl 1 1);[lra|lra|].
  intros x hx. apply Rabs_def2 in hx.
  pose proof (sm_recip_deriv id x 1 (derivable_pt_lim_id x) ltac:(unfold id;lra)) as d.
  eexists. split;[exact d|]. unfold id.
  pose proof (Rinv_le_contravar 1 x Rlt_0_1 ltac:(lra)) as b. rewrite Rinv_1 in b.
  pose proof (Rinv_0_lt_compat x ltac:(lra)). apply Rabs_le. split;nra.
Qed.
