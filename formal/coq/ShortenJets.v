(** One approximation on the original curves suffices at every time.
    The input tangents and both components of the variational equation
    are multiplied by exp(-t), so their approximation error cannot grow
    when passing from the static data to the moving reference. *)
From Coq Require Import Reals List Psatz Field.
From Snitch Require Export ShortenCurve HamJetNear.
Local Open Scope R_scope.

Definition arc_jet (A:FarArc) x :=
  jdata (ax A x) (ay A x) (diff (ax A) x) (diff (ay A) x).

Definition shortening_field (A:FarArc) x :=
  jdata (short_value (ax A) x) (short_value (ay A) x)
        (short_slope (ax A) x) (short_slope (ay A) x).

Definition scale_jet (h:R) (z:JState) :=
  jdata (z JX) (z JY) (h*z JU) (h*z JV).

Definition reference A u (t:R) :=
  scale_jet (exp (-t)) (arc_jet A (exp (-t)*u)).

Definition reference_dt A u (t:R) :=
  scale_jet (exp (-t)) (shortening_field A (exp (-t)*u)).

Lemma arc_jet_exact A (sm:SmoothArc A) x (hx:0<=x<=1) :
    HasJet (ax A) (ay A) x (arc_jet A x).
Proof.
  destruct (smooth_arc_twice _ sm) as [dx dy].
  exact (conj eq_refl (conj eq_refl (conj (proj1 (dx x hx)) (proj1 (dy x hx))))).
Qed.

Lemma shortening_field_exact A (sm:SmoothArc A) x (hx:0<=x<=1) :
    HasJet (short_value (ax A)) (short_value (ay A)) x (shortening_field A x).
Proof.
  destruct (smooth_arc_twice _ sm) as [dx dy].
  exact (conj eq_refl (conj eq_refl (conj (short_value_D _ dx x hx)
                                         (short_value_D _ dy x hx)))).
Qed.

Lemma scale_has h u f g z (j:HasJet f g (h*u) z) :
    HasJet (fun x=>f (h*x)) (fun x=>g (h*x)) u (scale_jet h z).
Proof.
  destruct j as (jx & jy & dx & dy).
  pose proof (derivable_pt_lim_scal id h u 1 (derivable_pt_lim_id u)) as d.
  rewrite Rmult_1_r in d. split;[exact jx|]. split;[exact jy|].
  unfold scale_jet. cbn [jdata]. rewrite (Rmult_comm h (z JU)),(Rmult_comm h (z JV)).
  exact (conj (derivable_pt_lim_comp _ _ _ _ _ d dx)
              (derivable_pt_lim_comp _ _ _ _ _ d dy)).
Qed.

Lemma jet_values f g a z w (j:HasJet f g a z) (k:HasJet f g a w) i : z i=w i.
Proof.
  destruct j as (x & y & u & v), k as (X & Y & U & V).
  destruct i; [congruence|congruence|exact (uniqueness_limite _ _ _ _ u U)
             |exact (uniqueness_limite _ _ _ _ v V)].
Qed.

Lemma scale_near h z w e (ph:0<=h<=1) (d:state_near e z w) :
    state_near e (scale_jet h z) (scale_jet h w).
Proof.
  pose proof (Rabs_pos (z JU-w JU)). pose proof (Rabs_pos (z JV-w JV)).
  intros i. specialize (d i). destruct i;cbn [scale_jet jdata];try apply d;
    rewrite <-Rmult_minus_distr_l,Rabs_mult,(Rabs_right h) by lra;
    nra.
Qed.

Lemma reference_initial A u : reference A u 0=arc_jet A u.
Proof.
  unfold reference,scale_jet,arc_jet. cbn [jdata].
  now rewrite Ropp_0,exp_0,!Rmult_1_l.
Qed.

Lemma reference_exact A (sm:SmoothArc A) u t (hu:0<=u<=1) (ht:0<=t) :
    HasJet (ax (contract_arc t A)) (ay (contract_arc t A)) u (reference A u t).
Proof. exact (scale_has _ _ _ _ _ (arc_jet_exact _ sm _ (shorten_range t u ht hu))). Qed.

Lemma reference_derivative A (sm:SmoothArc A) u (hu:0<=u<=1) i t (ht:0<=t) :
    derivable_pt_lim (fun s=>reference A u s i) t (reference_dt A u t i).
Proof.
  destruct (smooth_arc_twice _ sm) as [dx dy].
  destruct (contract_time _ dx _ _ ht hu) as [x u'].
  destruct (contract_time _ dy _ _ ht hu) as [y v'].
  destruct i;[exact x|exact y|exact u'|exact v'].
Qed.

Lemma reference_box M A (box:coord_box M (ax A) /\ coord_box M (ay A))
    u (hu:0<=u<=1) t (ht:0<=t) : state_bound M (reference A u t).
Proof.
  pose proof (shorten_scale t ht).
  destruct (proj1 box _ (shorten_range t u ht hu)) as [x dx].
  destruct (proj2 box _ (shorten_range t u ht hu)) as [y dy].
  pose proof (Rabs_pos (diff (ax A) (exp (-t)*u))).
  pose proof (Rabs_pos (diff (ay A) (exp (-t)*u))).
  intro i. destruct i;cbn [reference scale_jet arc_jet jdata];try assumption;
    rewrite Rabs_mult,(Rabs_right (exp (-t))) by lra;nra.
Qed.

Lemma reference_defect A (sm:SmoothArc A) F G (act:ActsOnJets F G) r
    (fit:forall x,0<=x<=1 -> state_near r (shortening_field A x) (G (arc_jet A x)))
    u (hu:0<=u<=1) t (ht:0<=t) :
    state_near r (reference_dt A u t) (G (reference A u t)).
Proof.
  set (h:=exp (-t)). pose proof (shorten_scale t ht) as ph.
  pose proof (shorten_range t u ht hu) as hx.
  pose proof (arc_jet_exact A sm _ hx) as base.
  pose proof (act _ _ _ _ (scale_has h u _ _ _ base)) as j.
  pose proof (scale_has h u _ _ _ (act _ _ _ _ base)) as k.
  intro i. unfold reference. unfold h in j,k. rewrite (jet_values _ _ _ _ _ j k i).
  exact (scale_near h _ _ _ ltac:(unfold h;lra) (fit _ hx) i).
Qed.

(** The tolerance is quantified *after* the control constant. The
    polynomial may change with the desired accuracy, but its lifted
    field must have a common Lipschitz bound on the enlarged box.
    Only the action of the Hessian on the given tangent is prescribed. *)
Definition ShortenHamiltonians (L:list FarArc) :=
  forall M,1<=M -> exists K,1<=K /\ forall e,0<e ->
    exists (f:ScalarFamily) (F:Map2) (G:JState->JState),
      Poly f /\ HamField (f 0) F /\ ActsOnJets F G /\ JetControl G M K /\
      forall A,In A L -> forall x,0<=x<=1 ->
        state_near e (shortening_field A x) (G (arc_jet A x)).

Lemma split_shorten L (approx:ShortenHamiltonians L) M (pm:1<=M) :
    exists K,1<=K /\ forall e,0<e ->
    exists B G,ActsOnJets (split_velocity B 0) G /\ JetControl G M K /\
      forall A,In A L -> forall x,0<=x<=1 ->
        state_near e (shortening_field A x) (G (arc_jet A x)).
Proof.
  destruct (approx M pm) as (K & pk & choose).
  exists K. split;[exact pk|]. intros e pe.
  destruct (choose e pe) as (f & F & G & pf & field & act & ctrl & fit).
  destruct (polynomial_splitting f pf 0) as (c & B & _ & g & _).
  assert (eq:F=split_velocity B 0).
  { apply map_eq. intros x y. destruct (field x y) as [a b],(g x y) as [u v].
    pose proof (uniqueness_limite _ _ _ _ a u) as dy.
    pose proof (uniqueness_limite _ _ _ _ b v) as dx.
    rewrite (surjective_pairing (F x y)),(surjective_pairing (split_velocity B 0 x y)).
    f_equal; lra. }
  exists B,G. rewrite <-eq. tauto.
Qed.
