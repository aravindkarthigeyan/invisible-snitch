(** Existence and quantitative C0 stability for one frozen transport
    equation on the whole real line, curves.tex lines 595--610.

    The result asks only for C^{1,1} regularity in space and joint
    continuity of the coefficients and their spatial derivatives. For
    every point we construct a passing characteristic, and transport
    the graph value and the gradient separately. CharTaylor verifies a
    quadratic remainder along pairs of such characteristics. Time is
    clamped outside the working interval so the PDE is required on the
    interior and the initial condition at time zero. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Flow.
From Snitch Require Export CharSolve.
Open Scope R_scope.

Lemma ev_unwind_chain (f:Field) (X:R->R) (a u v:R)
    (reg:GX f) (dx:derivable_pt_lim X a u)
    (dy:derivable_pt_lim (fun t=>f (X t) t) a v) :
    derivable_pt_lim (f (X a)) a (v-u*Dx f (X a) a).
Proof.
  destruct reg as [_ [sp joint]].
  assert (cx:continuity_pt X a) by (apply derivable_continuous_pt; exists u; exact dx).
  pose proof (graph_secant_limit f (Dx f) X a cx sp (joint _ _)) as sec.
  pose proof (proj2 (derivable_pt_lim_D_in X (fun _=>u) a) dx) as Dx0.
  pose proof (proj2 (derivable_pt_lim_D_in (fun t=>f (X t) t) (fun _=>v) a) dy) as Dy0.
  rewrite Rmult_comm.
  apply (proj1 (derivable_pt_lim_D_in (f (X a)) (fun _=>v-Dx f (X a) a*u) a)).
  unfold D_in in *. eapply limit1_ext.
  2: exact (limit_minus _ _ _ _ _ _ Dy0 (limit_mul _ _ _ _ _ _ sec Dx0)).
  intros t _. unfold Rdiv. rewrite <-Rmult_assoc.
  rewrite (graph_secant_eq f (Dx f) (X a) (X t) t). ring.
Qed.

Theorem frozen_exists (m:R) (i:R->R) (u G:Field)
    (hm:0<m<=1) (hi:Reg (m/100) (initField i))
    (hu:Reg (1/100) u) (hg:Reg (m/100) G) :
    exists f, Reg m f /\ (forall x, f x 0=i x) /\
        forall x a, 0<a<3/2 ->
          derivable_pt_lim (f x) a (G x a-u x a*Dx f x a).
Proof.
  assert (data:SmallData m i u G) by (constructor; assumption).
  destruct (ev_field_exists m i u G data) as [f rep].
  pose proof (ev_reg m i u G data f rep) as rf.
  exists f. split; [exact rf|]. split; [exact (ev_at_init _ _ _ _ _ rep)|].
  intros x a ha. assert (ww:window a) by (unfold window; lra).
  destruct (ev_at _ _ _ _ _ rep x a ww) as [X [Y [D [tr [<- _]]]]].
  apply (ev_unwind_chain f X a _ _ (proj1 rf)).
  - exact (XT _ _ _ _ _ _ _ tr a ww).
  - apply (derivable_pt_lim_locally_ext Y _ a 0 (3/2) _ ha).
    + intros z hz. assert (wz:window z) by (unfold window; lra).
      symmetry. exact (ev_carry _ _ _ _ data f rep X Y D tr z z wz (clip_eq z wz)).
    + exact (YT _ _ _ _ _ _ _ tr a ww).
Qed.

Lemma ev_travel f u G X a (rf:GX f) (ha:0<a<3/2)
    (d:derivable_pt_lim (f (X a)) a (G (X a) a-u (X a) a*Dx f (X a) a))
    (w:R) (dx:derivable_pt_lim X a w) :
    derivable_pt_lim (fun t=>f (X t) t) a (G (X a) a+(w-u (X a) a)*Dx f (X a) a).
Proof.
  destruct rf as [_ [sp j]].
  pose proof (graph_chain f (Dx f)
     (fun x t=>G x t-u x t*Dx f x t) X a w dx sp d (j _ _)) as eq.
  replace (G (X a) a+(w-u (X a) a)*Dx f (X a) a)
    with (G (X a) a-u (X a) a*Dx f (X a) a+Dx f (X a) a*w) by ring.
  exact eq.
Qed.

Lemma ev_initial_bound (f d:R->R) (C:R)
    (cp:0<=C) (h0:f 0=0)
    (hc:forall a, window a -> continuity_pt f a)
    (hd:forall a, 0<a<3/2 -> derivable_pt_lim f a (d a))
    (bd:forall a, 0<a<3/2 -> Rabs (d a)<=C) :
    forall a, window a -> Rabs (f a)<=2*C.
Proof.
  intros a ha. unfold window in ha.
  destruct (Req_dec a 0) as [->|ne]; [rewrite h0,Rabs_R0; lra|].
  assert (pr:forall s, 0<s<a -> derivable_pt f s).
  { intros s hs. exists (d s). apply hd. lra. }
  assert (pi:forall s, 0<s<a -> derivable_pt id s).
  { intros s _. exists 1. apply derivable_pt_lim_id. }
  destruct (MVT f id 0 a pr pi ltac:(lra) (fun c h=>hc c ltac:(unfold window;lra))
    (fun c _=>derivable_continuous_pt _ _ (derivable_id c))) as [c [hc' eq]].
  rewrite (derive_pt_eq_0 _ _ _ _ (hd c ltac:(lra))),
          (derive_pt_eq_0 _ _ _ _ (derivable_pt_lim_id c)) in eq.
  unfold id in eq. replace (f a) with (a*d c) by lra.
  rewrite Rabs_mult,(Rabs_pos_eq a) by lra.
  specialize (bd c ltac:(lra)). nra.
Qed.

Theorem frozen_stable (m eu eG:R) (i:R->R) (u G v H f g:Field)
    (hm:0<m<=1) (hu:Reg (1/100) u)
    (hue:Close eu u v) (hge:Close eG G H)
    (rf:Reg m f) (rg:Reg m g)
    (if0:forall x,f x 0=i x) (ig0:forall x,g x 0=i x)
    (df:forall x a, 0<a<3/2 -> derivable_pt_lim (f x) a (G x a-u x a*Dx f x a))
    (dg:forall x a, 0<a<3/2 -> derivable_pt_lim (g x) a (H x a-v x a*Dx g x a)) :
    Close (2*(eG+m*eu)) f g.
Proof.
  intros x a ha. destruct (ev_path_through u hu x a ha) as [X [dx <-]].
  set (d:=fun t=>G (X t) t-H (X t) t-(u (X t) t-v (X t) t)*Dx g (X t) t).
  apply (ev_initial_bound (fun t=>f (X t) t-g (X t) t) d (eG+m*eu)); [| | | | |exact ha].
  - pose proof (hue 0 0 ev_at0). pose proof (hge 0 0 ev_at0).
    pose proof (Rabs_pos (u 0 0-v 0 0)). pose proof (Rabs_pos (G 0 0-H 0 0)). nra.
  - rewrite if0,ig0. ring.
  - intros t ht. pose proof (ev_path_cont _ _ dx t ht) as cx.
    exact (continuity_pt_minus _ _ _
       (ev_jc_path _ (proj1 (proj1 rf)) _ _ cx)
       (ev_jc_path _ (proj1 (proj1 rg)) _ _ cx)).
  - intros t ht. pose proof (dx t ltac:(unfold window;lra)) as dx'.
    pose proof (ev_travel f u G X t (proj1 rf) ht (df (X t) t ht) _ dx') as f'.
    pose proof (ev_travel g v H X t (proj1 rg) ht (dg (X t) t ht) _ dx') as g'.
    pose proof (derivable_pt_lim_minus _ _ _ _ _ f' g') as e.
    unfold d. replace (G (X t) t-H (X t) t-(u (X t) t-v (X t) t)*Dx g (X t) t)
      with (G (X t) t+(u (X t) t-u (X t) t)*Dx f (X t) t
        -(H (X t) t+(u (X t) t-v (X t) t)*Dx g (X t) t)) by ring.
    exact e.
  - intros t ht. assert (wt:window t) by (unfold window; lra).
    unfold d. eapply Rle_trans; [apply ev_minus_abs|].
    rewrite Rabs_mult, (Rmult_comm m eu).
    apply Rplus_le_compat; [exact (hge _ t wt)|].
    apply Rmult_le_compat; try apply Rabs_pos.
    + exact (hue _ t wt).
    + exact (proj1 (proj2 (proj2 rg)) _ t wt).
Qed.
