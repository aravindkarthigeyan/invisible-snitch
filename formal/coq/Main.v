(** Formal statement, verified reduction and the boundary of the proof.
    GeometryStep and AnalysisStep are named propositions. Both are
    explicit inputs to the reduction. Analysis.v proves AnalysisStep. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Model Speed Uniqueness Glue Similarity
  Sweep Bridge RationalArc Nonlinear Curved.
Open Scope R_scope.

(** Parametrize a compact interval [l,r] lying inside (0,1) so both
    endpoints have genuine smooth neighborhoods. For loops use a
    periodic extension near the seam. *)
Definition RegularParam (l r:R) (P:Path) :=
  (forall n, Corder n (X P) /\ Corder n (Y P)) /\
  (forall a, l<=a<=r -> exists u v, Velocity P a u v /\ 0<u*u+v*v).

Definition IsArc (l r:R) (P:Path) :=
  forall a b, l<=a<=r -> l<=b<=r -> P a = P b -> a=b.

Definition IsLoop (l r:R) (P:Path) :=
  (forall a b, l<=a<r -> l<=b<r -> P a = P b -> a=b) /\
  (forall a, 0<a -> a+(r-l)<1 -> P (a+(r-l))=P a).

Definition Component (C:Family) :=
  exists (P:Path) (l r:R),
  0<l /\ l<r /\ r<1 /\ RegularParam l r P /\
  (IsArc l r P \/ IsLoop l r P) /\
  (forall x, C x <-> exists a, l<=a<=r /\ x=P a).

Inductive FamilyOfCurves : Family -> Prop :=
| empty_curves : forall C:Family, (forall x, ~C x) -> FamilyOfCurves C
| add_curve : forall A B C:Family,
    Component A -> ~A origin -> FamilyOfCurves B ->
    (forall x, A x -> ~B x) ->
    (forall x, C x <-> A x \/ B x) -> FamilyOfCurves C.

(** Every derivative of order at most j has sup norm at most e.
    Derivatives are defined on an extension across the endpoints. *)
Fixpoint Small (j:nat) (e:R) (f:R->R) : Prop :=
  (forall x, 0<=x<=1 -> continuity_pt f x /\ Rabs (f x)<=e) /\
  match j with
  | O => True
  | S k => exists g, (forall x, 0<=x<=1 -> derivable_pt_lim f x (g x)) /\ Small k e g
  end.

Definition SmallGraph (p:nat) (e:R) (f0:R->R) :=
  f0 0=0 /\ Small (p+2)%nat e f0.

(** The actual target of the project. *)
Definition SmoothCurves : Prop :=
  forall (C:Family) (v:R), FamilyOfCurves C -> 0<v<1 -> Wins v C.

(** Open geometric obligation. Supply a finite physical prefix with the
    specified alternatives at its end, for any required precision. *)
Definition GeometryStep : Prop :=
  forall (p:nat) (C:Family), (2<=p)%nat -> FamilyOfCurves C ->
    forall e:R, 0<e -> exists f0 s c d,
      SmallGraph p e f0 /\ 0<s /\ c*c+d*d=1 /\
      Prepared (normalized p) C (Image s c d (Graph f0)).

(** Analytic obligation proved in Analysis.v. Construct regular graph and transport data
    from small initial data. The threshold is independent of the
    preparation and of the initial curve. *)
Definition AnalysisStep : Prop :=
  forall n:nat, (2<=S n)%nat -> exists e:R, 0<e /\ forall f0,
    SmallGraph (S n) e f0 ->
    exists m K f q r M, RegularGraph (INR (S n)) m K f0 f q r M /\
                       Transformed n f q r M.

Theorem smooth_curves_of_two_lemmas :
    GeometryStep -> AnalysisStep -> SmoothCurves.
Proof.
  intros geometric analytic C v hC hv.
  apply speed_reduction; [assumption|]. intros p hp.
  assert (hn:(2<=p)%nat).
  { destruct p as [|[|p]]; [simpl in hp; lra|simpl in hp; lra|lia]. }
  destruct p as [|n]; [lia|].
  destruct (analytic n hn) as [e [he solve]].
  destruct (geometric _ _ hn hC e he) as
      [f0 [s [c [d [hf [hs [hc pre]]]]]]].
  destruct (solve f0 hf) as [m [K [f [q [r [M [data tr]]]]]]].
  destruct (from_transport n m K f0 f q r M hp data tr) as [T [_ hw]].
  apply (splice _ _ _ pre).
  apply (similar_wins _ _ _ _ _ hs hc). exists T. exact hw.
Qed.

(** The formal domain is inhabited by the actual nonlinear examples.
    This proof also checks the regularity and exclusion of the origin. *)
Theorem example_is_smooth p (hp:(2<=p)%nat) : FamilyOfCurves (arcFamily p).
Proof.
  apply (add_curve (arcFamily p) (fun _=>False)).
  - exists (fun a=>(arcX p a, arcY p a)), (1/4), (1/2).
    split; [lra|]. split; [lra|]. split; [lra|]. split.
    + split; [exact (arc_smooth p hp)|].
      intros a ha. destruct (proj1 (arc_smooth p hp 1%nat)) as [_ [dx [hx _]]].
      destruct (arcY_D p a hp ltac:(lra)) as [hy hpos].
      exists (dx a), (dArcY p a). split; [|nra].
      split; [exact (hx a ltac:(lra))|exact hy].
    + split.
      * left. intros a b ha hb he. exact (arc_inj p a b hp ltac:(lra) ltac:(lra) he).
      * intro x. reflexivity.
  - intros [k [hk eq]]. pose proof (f_equal (@snd R R) eq) as hy.
    change (0 = side p k*k^(p-1)) in hy.
    pose proof (side_pos p k hp ltac:(lra)).
    pose proof (pow_lt k (p-1) ltac:(lra)). nra.
  - constructor. firstorder.
  - firstorder.
  - firstorder.
Qed.

(** A concrete positive theorem with no geometric or analytic premise.
    p may depend on v. This does not quantify over every initial curve. *)
Theorem nonlinear_example_for_every_speed v (hv:0<v<1) :
   exists p:nat, (2<=p)%nat /\ FamilyOfCurves (arcFamily p) /\
     0 < arc_area p (1/4) (1/3) (1/2) /\
     WinsWithin v (arcFamily p) (arcDeadline p / (v / normalized p)).
Proof.
  destruct (every_speed_has_an_arc v hv) as [p [hp [_ h]]].
  exists p. exact (conj hp (conj (example_is_smooth p hp)
                         (conj (all_p_area_pos p hp) h))).
Qed.

(** The existential ODE witness enforces the deadline on every
    possible target. No choice of an alternate solution can evade it. *)
Definition ForcedBy (v:R) (C:Family) (T:R) :=
  exists H:Path, Admissible H T /\
    forall x, C x -> forall U:Path, U 0=x ->
      (forall t, 0<=t<=T -> ContinuousAt U t) ->
      (forall t, 0<t<T -> Outward v H U t) ->
      ~ (forall t, 0<=t<=T -> U t <> H t).

Theorem witness_forces_contact v C T (hv:0<=v) (win:WinsWithin v C T) :
    ForcedBy v C T.
Proof.
  destruct win as [H [ha hc]]. exists H. split; [exact ha|].
  intros x hx U hu cu du miss. destruct (hc x hx) as [S [b [hb hit]]].
  exact (cannot_avoid_hit v H S U x T b hv ha hb hit hu
         (fun t ht=>cu t ltac:(lra)) (fun t ht=>du t ltac:(lra))
         (fun t ht=>miss t ltac:(lra))).
Qed.
