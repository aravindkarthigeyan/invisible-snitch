(** A derivative estimate on scaled inputs gives the corresponding
    value estimate by integration on the radial segment. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnScaled.
Local Open Scope R_scope.
Definition TurnJac b (F dx dy:Field4) :=
  forall r l (x y:R->R) t i j,0<r -> 0<l ->
    Rabs (lowX r l (x t) (y t))<=b -> Rabs (lowY r l (x t) (y t))<=b ->
    derivable_pt_lim x t i -> derivable_pt_lim y t j ->
    derivable_pt_lim (fun u=>F r l (x u) (y u)) t
      (dx r l (x t) (y t)*i+dy r l (x t) (y t)*j).

Lemma turn_values M (pm:1<=M) b (pb:0<b) F dx dy
    (der:TurnJac b F dx dy) (zero:forall r l,0<r -> 0<l -> F r l 0 0=0)
    a c (hx:turn_lim M dx a) (hy:turn_lim M dy c) e (pe:0<e) :
    near_turn M (fun r l x y=>Rabs (F r l x y-(a*x+c*y))<e).
Proof.
  destruct (near_pair _ _ _ (zoom_box M b pb) (tl_linear _ pm _ _ _ _ hx hy e pe))
    as (d & pd & ok).
  exists d. split;[assumption|]. intros r l x y scales u v.
  pose (g:=fun t=>F r l (x*t) (y*t)).
  pose (h:=fun t=>dx r l (x*t) (y*t)*x+dy r l (x*t) (y*t)*y).
  assert (inbox:forall t z,0<=t<=1 -> Rabs z<=M -> Rabs (z*t)<=M).
  { intros t z ht hz. rewrite Rabs_mult,(Rabs_right t) by lra. pose proof (Rabs_pos z). nra. }
  pose proof (proj1 scales) as pr. pose proof (proj1 (proj2 scales)) as pl.
  assert (dg:forall t,0<=t<=1 -> derivable_pt_lim g t (h t)).
  { intros t ht. destruct (proj1 (ok _ _ _ _ scales (inbox t x ht u) (inbox t y ht v))) as [ex ey].
    apply (der r l (fun t=>x*t) (fun t=>y*t) t x y pr pl ex ey).
    - pose proof (derivable_pt_lim_scal id x t 1 (derivable_pt_lim_id t)) as k.
      now rewrite Rmult_1_r in k.
    - pose proof (derivable_pt_lim_scal id y t 1 (derivable_pt_lim_id t)) as k.
      now rewrite Rmult_1_r in k. }
  destruct (join_mvt g h 0 1 Rlt_0_1 (fun t ht=>cont_d _ _ _ (dg t ht))
    (fun t ht=>dg t ltac:(lra))) as (t & ht & eq).
  unfold g in eq. rewrite !Rmult_1_r,!Rmult_0_r,zero,Rminus_0_r,Rminus_0_r,Rmult_1_r
    in eq by assumption.
  rewrite eq. exact (proj2 (ok _ _ _ _ scales (inbox t x ltac:(lra) u) (inbox t y ltac:(lra) v))
    _ _ u v).
Qed.

Lemma turn_on_arc M (pm:1<=M) b (pb:0<b) F dx dy
    (der:TurnJac b F dx dy) (zero:forall r l,0<r -> 0<l -> F r l 0 0=0)
    a c (hx:turn_lim M dx a) (hy:turn_lim M dy c) e (pe:0<e) :
    exists d,0<d /\ forall r l,turn_scales d r l -> forall x y f,
    Small 1 M x -> Small 1 M y -> (forall t,f t=a*x t+c*y t) ->
    coord_close e f (fun t=>F r l (x t) (y t)).
Proof.
  destruct (near_pair _ _ _ (turn_values _ pm _ pb _ _ _ der zero _ _ hx hy e pe)
    (near_pair _ _ _ (zoom_box M b pb) (tl_linear _ pm _ _ _ _ hx hy e pe)))
    as (d & pd & ok).
  exists d. split;[assumption|]. intros r l scales x y f [vx [i [di bi]]] [vy [j [dj bj]]] eq t ht.
  destruct (ok r l _ _ scales (proj2 (vx t ht)) (proj2 (vy t ht)))
    as [value [[ex ey] speed]].
  split;[rewrite eq;now apply Rlt_le|].
  intros v dv.
  assert (df:derivable_pt_lim f t (a*i t+c*j t)).
  { eapply derivable_pt_lim_ext;[|exact (derivable_pt_lim_plus _ _ _ _ _
      (derivable_pt_lim_scal _ a _ _ (di t ht)) (derivable_pt_lim_scal _ c _ _ (dj t ht)))].
    intro z. symmetry. apply eq. }
  rewrite (uniqueness_limite _ _ _ _ dv df).
  eexists. split.
  - exact (der r l x y t _ _ (proj1 scales) (proj1 (proj2 scales)) ex ey (di t ht) (dj t ht)).
  - exact (Rlt_le _ _ (speed _ _ (proj2 (proj1 bi _ ht)) (proj2 (proj1 bj _ ht)))).
Qed.
