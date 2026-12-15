(** Pass from finitely many regular transverse projections at a
    large common range to disjoint positive radial graphs. The
    threshold depends only on the C^1 bound, the projection margin
    and the desired angular width. Higher derivatives need only be
    bounded for the individual curves after fixing the range. *)
From Coq Require Import Reals List Field Psatz.
From Snitch Require Export PolarSmooth RotateBearing RadialGlue.
From Snitch Require Import ArcGraph.
Local Open Scope R_scope.

Record FarArc := { ax:R->R; ay:R->R }.

Definition far_family (R0:R) (L:list FarArc) : Family :=
  fun z=>exists A, In A L /\ exists u,0<=u<=1 /\ z=(R0+ax A u,ay A u).

Definition good_arc j M gap A :=
  finite_norm j (ax A) /\ finite_norm j (ay A) /\
  forall u,0<=u<=1 ->
    Rabs (ax A u)<=M /\ Rabs (ay A u)<=M /\
    exists dx dy,derivable_pt_lim (ax A) u dx /\ derivable_pt_lim (ay A) u dy /\
      Rabs dx<=M /\ Rabs dy<=M /\ gap<=dy.

Definition arc_margin gap A B :=
  forall u v,0<=u<=1 -> 0<=v<=1 -> gap<=Rabs (ay A u-ay B v).

Fixpoint good_arcs j M gap (L:list FarArc) : Prop :=
  match L with
  | nil => True
  | A::tail => good_arc j M gap A /\
      (forall B,In B tail -> arc_margin gap A B) /\ good_arcs j M gap tail
  end.

Definition far_t R0 A x := bearing (R0+ax A x) (ay A x).
Definition far_u R0 D A x := /D * shifted_t (D/4) (far_t R0 A x).
Definition far_radius R0 A x := length (R0+ax A x) (ay A x).

Section FixedRange.
Variables M gap D R0 : R.
Hypotheses (hm:1<=M) (hg:0<gap) (hD:0<D<=1/2)
    (hR:2*M<=R0) (far:9*M^2/R0<=gap/2) (thin:M/R0<=D/4).

Lemma far_t_bound j A (h:good_arc j M gap A) x (hx:0<=x<=1) :
    Rabs (far_t R0 A x)<=D/4.
Proof.
  destruct (proj2 (proj2 h) x hx) as [xx [yy _]].
  exact (Rle_trans _ _ _ (proj1 (bearing_value _ _ _ _ hm hR xx yy)) thin).
Qed.

Lemma far_u_bound j A (h:good_arc j M gap A) x (hx:0<=x<=1) :
    0<=far_u R0 D A x<=1.
Proof.
  pose proof (shifted_t_range (D/4) _ ltac:(split;lra) (far_t_bound j A h x hx)) as hu.
  unfold far_u. assert (id:D*/D=1) by (field;lra).
  split; apply (Rmult_le_reg_l D);try lra; rewrite <-Rmult_assoc,id; lra.
Qed.

Lemma far_forward j A (h:good_arc j M gap A) x (hx:0<=x<=1) :
    1<=R0+ax A x.
Proof.
  pose proof (proj1 (proj2 (proj2 h) x hx)).
  pose proof (Rle_abs (-(ax A x))) as nx. rewrite Rabs_Ropp in nx. lra.
Qed.

Lemma far_radius_pos j A (h:good_arc j M gap A) x (hx:0<=x<=1) :
    0<far_radius R0 A x.
Proof.
  destruct (proj2 (proj2 h) x hx) as [xx [yy _]].
  destruct (bearing_denom _ _ _ _ hm hR xx yy) as [pos [lo _]].
  unfold far_radius. lra.
Qed.

Lemma far_identity j A (h:good_arc j M gap A) x (hx:0<=x<=1) :
    (R0+ax A x,ay A x) =
       similarity 1 (turn_cos (D/4)) (turn_sin (D/4))
         (stereo (D*far_u R0 D A x) (far_radius R0 A x)).
Proof.
  unfold far_u,far_radius. rewrite <-Rmult_assoc.
  replace (D*/D) with 1 by (field;lra). rewrite Rmult_1_l.
  rewrite <-turn_stereo by (try lra; exact (far_t_bound j A h x hx)).
  pose proof (far_forward j A h x hx). symmetry. apply bearing_stereo;lra.
Qed.

Lemma far_norms j A (h:good_arc j M gap A) :
    exists K, Small j K (far_u R0 D A) /\ Small j K (far_radius R0 A).
Proof.
  destruct (proj1 h) as [B x]. destruct (proj1 (proj2 h)) as [C y].
  set (E:=Rmax (Rabs R0+B) C).
  assert (xx:Small j E (fun u=>R0+ax A u)).
  { exact (small_increase _ _ _ _ (sm_sum j _ _ _ _ (small_constant j _ R0 (Rle_refl _)) x)
      (Rmax_l _ _)). }
  assert (yy:Small j E (ay A)) by exact (small_increase _ _ _ _ y (Rmax_r _ _)).
  destruct (polar_smooth _ _ _ _ 1 Rlt_0_1 xx yy (far_forward j A h))
      as [K [radius ang]].
  destruct (shifted_t_smooth j (D/4) K _ ltac:(lra) ang (far_t_bound j A h)) as [L s].
  pose proof (sm_scale j _ (/D) _ s) as scaled.
  exists (Rmax (Rabs (/D)*L) K).
  exact (conj (small_increase _ _ _ _ scaled (Rmax_l _ _))
              (small_increase _ _ _ _ radius (Rmax_r _ _))).
Qed.

Lemma far_u_derivative j A (h:good_arc j M gap A) x (hx:0<=x<=1) :
    exists v,derivable_pt_lim (far_u R0 D A) x v /\ gap/(8*R0*D)<=v.
Proof.
  destruct (proj2 (proj2 h) _ hx) as [xx [yy [dx [dy [fx [fy [bx [byy g]]]]]]]].
  destruct (bearing_estimates _ _ _ _ _ _ _ hm hR xx yy bx byy fx fy)
    as [_ [v [dv err]]].
  assert (pv:gap/2<=v).
  { pose proof (Rle_abs (-(v-dy))) as q. rewrite Rabs_Ropp in q. lra. }
  assert (dt:derivable_pt_lim (far_t R0 A) x (/(2*R0)*v)).
  { eapply (derivable_pt_lim_ext (fun y=> /(2*R0)*(2*R0*bearing (R0+ax A y) (ay A y)))).
    - intro y. unfold far_t. field;lra.
    - exact (derivable_pt_lim_scal _ _ _ _ dv). }
  destruct (shifted_t_deriv (D/4) _ _ _ ltac:(lra) (far_t_bound j A h x hx) dt)
    as [k [pk derivative]].
  exists (/D*(k*(/(2*R0)*v))). split; [exact (derivable_pt_lim_scal _ _ _ _ derivative)|].
  apply (Rmult_le_reg_r (8*R0*D)); [nra|].
  replace (gap/(8*R0*D)*(8*R0*D)) with gap by (field;lra).
  replace (/D*(k*(/(2*R0)*v))*(8*R0*D)) with (4*k*v) by (field;lra). nra.
Qed.

Lemma far_strict j A B (ha:good_arc j M gap A) (hb:good_arc j M gap B)
    x y (hx:0<=x<=1) (hy:0<=y<=1)
    (sep:gap<=ay B y-ay A x) : far_u R0 D A x<far_u R0 D B y.
Proof.
  destruct (proj2 (proj2 ha) x hx) as [ax0 [ay0 _]].
  destruct (proj2 (proj2 hb) y hy) as [bx0 [by0 _]].
  pose proof (bearing_gap _ _ _ _ _ _ _ hm hR hg far ax0 ay0 bx0 by0 sep) as bound.
  fold (far_t R0 A x) (far_t R0 B y) in bound.
  pose proof (shifted_t_gap (D/4) _ _ ltac:(lra) (far_t_bound j A ha x hx)
      (far_t_bound j B hb y hy) ltac:(lra)) as sep'.
  unfold far_u. apply Rmult_lt_compat_l; [apply Rinv_0_lt_compat|]; lra.
Qed.

Lemma far_distinct j A B (ha:good_arc j M gap A) (hb:good_arc j M gap B)
    (sep:arc_margin gap A B)
    x y (hx:0<=x<=1) (hy:0<=y<=1) : far_u R0 D A x<>far_u R0 D B y.
Proof.
  specialize (sep x y hx hy).
  destruct (Rle_dec (ay A x) (ay B y)).
  - rewrite Rabs_left1 in sep by lra.
    pose proof (far_strict j _ _ ha hb _ _ hx hy ltac:(lra)). lra.
  - rewrite Rabs_pos_eq in sep by lra.
    pose proof (far_strict j _ _ hb ha _ _ hy hx sep). lra.
Qed.

Definition graphs_far_arc (p:RadialPiece) A :=
  (forall x,0<=x<=1 -> rp_domain p (far_u R0 D A x) /\
       rp_radius p (far_u R0 D A x)=far_radius R0 A x) /\
  (forall t,rp_domain p t -> exists x,0<=x<=1 /\ far_u R0 D A x=t).

Lemma far_piece j A (h:good_arc (S j) M gap A) :
    exists p,rp_valid (S j) p /\ graphs_far_arc p A.
Proof.
  destruct (far_norms _ _ h) as [K [u r]].
  assert (pc:0<gap/(8*R0*D)) by (apply Rdiv_lt_0_compat;nra).
  destruct (arc_graph_full j _ _ _ _ u r pc (far_u_derivative _ _ h))
    as [rise [f [B [sm [onArc onto]]]]].
  exists {|rp_left:=far_u R0 D A 0;rp_right:=far_u R0 D A 1;rp_radius:=f|}.
  split.
  - unfold rp_valid,rp_domain. cbn [rp_left rp_right rp_radius].
    split; [exact (proj1 (far_u_bound _ _ h 0 ltac:(lra)))|].
    split; [lra|]. split; [exact (proj2 (far_u_bound _ _ h 1 ltac:(lra)))|].
    split; [now exists B|]. intros t ht.
    destruct (onto _ ht) as [x [hx [_ eq]]]. rewrite <-eq. exact (far_radius_pos _ _ h x hx).
  - split; [exact onArc|]. intros t ht.
    destruct (onto _ ht) as [x [hx [eq _]]]. now exists x.
Qed.
End FixedRange.

(** Keep both directions of the correspondence. Surjectivity onto
    each closed interval guarantees disjointness even at endpoints. *)
Lemma far_pieces j M gap D R0 (hm:1<=M) (hg:0<gap) (hD:0<D<=1/2)
    (hR:2*M<=R0) (far:9*M^2/R0<=gap/2) (thin:M/R0<=D/4)
    L (h:good_arcs (S j) M gap L) :
  exists P, radial_pieces (S j) P /\
    (forall A,In A L -> exists p,In p P /\ graphs_far_arc D R0 p A) /\
    (forall p,In p P -> exists A,In A L /\ good_arc (S j) M gap A /\ graphs_far_arc D R0 p A).
Proof.
  induction L as [|A L ih].
  - exists nil. split; [exact I|]. split; intros x f;contradiction.
  - destruct h as [ha [sep tail]].
    destruct (ih tail) as [P [valid [fwd rev]]].
    destruct (far_piece M gap D R0 hm hg hD hR far thin j A ha) as [p [vp arc]].
    exists (p::P). split.
    + split; [exact vp|]. split; [|exact valid].
      intros q hq t pt qt.
      destruct (rev q hq) as [B [hb [good other]]].
      destruct (proj2 arc _ pt) as [x [hx eq]].
      destruct (proj2 other _ qt) as [y [hy eq']].
      apply (far_distinct M gap D R0 hm hg hD hR far thin _ _ _ ha good
               (sep B hb) x y hx hy). now rewrite eq,eq'.
    + split.
      * intros B [<-|hb].
        -- exists p. split; [left;reflexivity|exact arc].
        -- destruct (fwd _ hb) as [q [hq g]]. exists q. split; [right;assumption|exact g].
      * intros q [<-|hq].
        -- exists A. split; [left;reflexivity|exact (conj ha arc)].
        -- destruct (rev _ hq) as [B [hb g]]. exists B. split; [right;assumption|exact g].
Qed.

Lemma good_arc_member j M gap L (h:good_arcs j M gap L) A (ha:In A L) :
    good_arc j M gap A.
Proof.
  induction L as [|C L ih]; [contradiction|].
  destruct h as [hc [_ tail]]. destruct ha as [<-|inL]; [exact hc|now apply ih].
Qed.

Theorem far_projection j M gap (hm:1<=M) (hg:0<gap) D (hD:0<D<=1/2) :
  exists threshold, forall R0,threshold<=R0 -> forall L,good_arcs (S j) M gap L ->
    exists c d P,c*c+d*d=1 /\ radial_pieces (S j) P /\
      forall z,far_family R0 L z -> exists w,z=similarity 1 c d w /\
        exists piece,In piece P /\ exists u,rp_domain piece u /\
          w=stereo (D*u) (rp_radius piece u).
Proof.
  destruct (bearing_distance M gap hm hg) as [T [_ large]].
  destruct (bearing_distance M (D/4) hm ltac:(lra)) as [U [_ narrow]].
  exists (Rmax T U). intros R0 hR L h.
  destruct (large _ (Rle_trans _ _ _ (Rmax_l T U) hR)) as [lo [far _]].
  destruct (narrow _ (Rle_trans _ _ _ (Rmax_r T U) hR)) as [_ [_ thin]].
  destruct (far_pieces _ _ _ _ _ hm hg hD lo far thin L h)
     as [P [valid [fwd _]]].
  exists (turn_cos (D/4)),(turn_sin (D/4)),P.
  split; [apply turn_unit|]. split; [exact valid|].
  intros z [A [ha [x [hx ->]]]].
  destruct (fwd A ha) as [p [hp arc]].
  destruct (proj1 arc x hx) as [dom eq].
  pose proof (good_arc_member _ _ _ _ h _ ha) as ga.
  exists (stereo (D*far_u R0 D A x) (far_radius R0 A x)).
  split; [exact (far_identity _ _ _ _ hm hD lo thin _ _ ga _ hx)|].
  exists p. split; [exact hp|]. exists (far_u R0 D A x). split; [exact dom|].
  now rewrite eq.
Qed.
