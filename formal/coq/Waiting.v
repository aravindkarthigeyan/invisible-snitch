(** Waiting at rest translates each surviving range by v*T, without
    changing the bearing. The stage handles every set of starting
    points, including the possible immediate hit at the origin. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Glue Geometry Uniqueness.
Local Open Scope R_scope.

Definition radial (r:R) (x:Point) : Point :=
  ((1+r/length (fst x) (snd x))*fst x, (1+r/length (fst x) (snd x))*snd x).

Definition expanded (r:R) (C:Family) :=
  fun z:Point=>exists x, C x /\ x<>origin /\ z=radial r x.

Lemma radial_zero P : radial 0 P=P.
Proof. destruct P as [x y]. unfold radial, Rdiv. cbn. f_equal; ring. Qed.

Lemma radial_positive x y (hn:(x,y)<>origin) : 0<length x y.
Proof.
  apply sqrt_lt_R0. unfold length2.
  destruct (Req_dec x 0), (Req_dec y 0); unfold origin in hn; try congruence; nra.
Qed.

Lemma radial_length r x y (hr:0<=r) (hl:0<length x y) :
    length (fst (radial r (x,y))) (snd (radial r (x,y))) = length x y+r.
Proof.
  set (d:=length x y).
  assert (e:x*x+y*y=d*d).
  { symmetry. apply sqrt_def. unfold length2. nra. }
  change (sqrt (length2 ((1+r/d)*x) ((1+r/d)*y)) = d+r).
  replace (length2 ((1+r/d)*x) ((1+r/d)*y)) with ((d+r)^2).
  - rewrite sqrt_pow2; unfold d; lra.
  - unfold length2. replace ((d+r)^2) with ((1+r/d)^2*(d*d)) by (field;unfold d;lra).
    rewrite <-e. ring.
Qed.

Lemma radial_alive P r (hn:P<>origin) (hr:0<=r) : radial r P<>origin.
Proof.
  destruct P as [x y]. pose proof (radial_positive _ _ hn) as hl.
  pose proof (radial_length r _ _ hr hl) as h.
  intro e. rewrite e in h.
  assert (z:length (fst origin) (snd origin)=0).
  { unfold length, length2, origin. cbn. rewrite Rmult_0_l, Rplus_0_l. exact sqrt_0. }
  lra.
Qed.

Definition waiting_target (v:R) (P:Point) : Path := fun t=>radial (v*t) P.

Lemma radial_component_derivative v d x t :
  derivable_pt_lim (fun u=>(1+v*u/d)*x) t (v*x/d).
Proof.
  eapply (derivable_pt_lim_ext (fun u=>x+(v*x/d)*u)).
  - intro u. unfold Rdiv. ring.
  - pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const x t)
            (derivable_pt_lim_scal id (v*x/d) t 1 (derivable_pt_lim_id t))) as h.
    rewrite Rplus_0_l,Rmult_1_r in h. exact h.
Qed.

Lemma waiting_cont v P t : ContinuousAt (waiting_target v P) t.
Proof.
  destruct P as [x y]. split; eapply cont_d; apply radial_component_derivative.
Qed.

Lemma waiting_outward v P t (hn:P<>origin) (hr:0<=v*t) :
  Outward v (fun _=>origin) (waiting_target v P) t.
Proof.
  destruct P as [x y].
  pose proof (radial_positive _ _ hn) as hl.
  unfold Outward,X,Y,waiting_target. cbv zeta. cbn [origin fst snd].
  rewrite !Rminus_0_r, radial_length by assumption.
  unfold radial. cbn [fst snd].
  replace (v*((1+v*t/length x y)*x)/(length x y+v*t)) with (v*x/length x y)
    by (field;lra).
  replace (v*((1+v*t/length x y)*y)/(length x y+v*t)) with (v*y/length x y)
    by (field;lra).
  split; apply radial_component_derivative.
Qed.

Theorem wait_stage v T C (hv:0<v) (ht:0<=T) :
    Stage v C (expanded (v*T) C) (fun _=>origin) T.
Proof.
  split.
  - split; [reflexivity|]. split; [exact ht|].
    intros s t _ _ _. unfold sqdist,length2,origin. cbn [fst snd]. pose proof (pow2_ge_0 (t-s)). lra.
  - split.
    + intros t _. split; apply continuity_pt_const; intros u w; reflexivity.
    + intros [x y] hx.
      assert (h:(x,y)=origin \/ (x,y)<>origin).
      { unfold origin. destruct (Req_dec x 0), (Req_dec y 0); [left|right|right|right]; congruence. }
      destruct h as [->|hn].
      * left. exists (fun _=>origin),0. split; [exact ht|]. apply origin_hit. reflexivity.
      * right. exists (waiting_target v (x,y)). split.
        -- unfold waiting_target. rewrite Rmult_0_r. apply radial_zero.
        -- split; [intros;apply waiting_cont|].
           split; [intros;apply radial_alive;[exact hn|nra]|].
           split; [intros;apply waiting_outward;[exact hn|nra]|].
           exists (x,y). split; [exact hx|]. split; [exact hn|].
           unfold X,Y. cbn [origin fst snd]. rewrite !Rminus_0_r. reflexivity.
Qed.

Theorem wait_increment v r C (hv:0<v) (hr:0<=r) :
    Stage v C (expanded r C) (fun _=>origin) (r/v).
Proof.
  assert (ht:0<=r/v).
  { destruct hr as [h|h]; [left; now apply Rdiv_lt_0_compat|subst;unfold Rdiv;lra]. }
  pose proof (wait_stage v (r/v) C hv ht) as W.
  replace (v*(r/v)) with r in W by (field;lra). exact W.
Qed.

(** Separation applies at the two endpoints by continuity. No
    derivatives at the endpoints are required. *)
Lemma model_separation v H S U T (hv:0<=v) (ht:0<=T)
    (cs:forall t,0<=t<=T -> ContinuousAt S t)
    (cu:forall t,0<=t<=T -> ContinuousAt U t)
    (os:forall t,0<t<T -> S t<>H t /\ Outward v H S t)
    (ou:forall t,0<t<T -> U t<>H t /\ Outward v H U t) :
    sqdist (S 0) (U 0)<=sqdist (S T) (U T).
Proof.
  assert (eq:forall t, sqdist (S t) (U t)=distSq (X S) (Y S) (X U) (Y U) t).
  { intro t. unfold sqdist, length2, distSq, norm2, X, Y. ring. }
  rewrite !eq. apply (separation _ (X H) (Y H) _ _ _ _ _ _ hv ht).
  - intros t hi. destruct (os t hi). now apply model_target.
  - intros t hi. destruct (ou t hi). now apply model_target.
  - intros t hi. destruct (cs t hi) as [sx sy], (cu t hi) as [ux uy].
    pose proof (continuity_pt_minus _ _ _ sx ux) as cx.
    pose proof (continuity_pt_minus _ _ _ sy uy) as cy.
    eapply continuity_pt_ext.
    2: exact (continuity_pt_plus _ _ _
      (continuity_pt_mult _ _ _ cx cx) (continuity_pt_mult _ _ _ cy cy)).
    intro u. unfold plus_fct,mult_fct,minus_fct,distSq,norm2. ring.
Qed.

Theorem radial_expands r x y (hr:0<=r) (hx:x<>origin) (hy:y<>origin) :
    sqdist x y <= sqdist (radial r x) (radial r y).
Proof.
  assert (law:forall P, P<>origin -> forall t,0<t<r ->
       waiting_target 1 P t<>origin /\ Outward 1 (fun _=>origin) (waiting_target 1 P) t).
  { intros P hp t ht. split.
    - apply radial_alive; [exact hp|lra].
    - apply waiting_outward; [exact hp|lra]. }
  pose proof (model_separation 1 (fun _=>origin) (waiting_target 1 x) (waiting_target 1 y)
   r (Rle_0_1) hr (fun t _=>waiting_cont _ _ t) (fun t _=>waiting_cont _ _ t)
   (law _ hx) (law _ hy)) as h.
  unfold waiting_target in h. rewrite !Rmult_1_l, !radial_zero in h. exact h.
Qed.

Corollary radial_injective r x y (hr:0<=r) (hx:x<>origin) (hy:y<>origin)
    (eq:radial r x=radial r y) : x=y.
Proof.
  pose proof (radial_expands _ _ _ hr hx hy) as h.
  rewrite eq in h. unfold sqdist,length2 in h. rewrite !Rminus_diag in h.
  destruct x as [a b], y as [c d]. cbn [fst snd] in h.
  pose proof (pow2_ge_0 (a-c)). pose proof (pow2_ge_0 (b-d)).
  f_equal; nra.
Qed.
