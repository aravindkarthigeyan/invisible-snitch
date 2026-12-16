(** Exact capture with one path for all points of a given graph.
    The threshold may depend on the speed, never on the graph. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export Analysis Model Curved Speed Boundary.
From Snitch Require Import Uniqueness Similarity.
Local Open Scope R_scope.

Theorem small_graph_sweep (p:nat) (hp:(2<=p)%nat) :
  exists e:R, 0<e /\ forall f0, SmallGraph p e f0 ->
    exists T, 0<T<=2*INR p /\ WinsWithin (normalized p) (Graph f0) T.
Proof.
  destruct p as [|n]; [lia|]. destruct (analysis_step n hp) as [e [he solve]].
  exists e. split; [exact he|]. intros f0 hf.
  destruct (solve f0 hf) as [m [K [f [q [r [M [data tr]]]]]]].
  refine (from_transport n m K f0 f q r M _ data tr).
  change (INR 1<INR (S n)). apply lt_INR; lia.
Qed.

(** Slowing both paths changes T to T*V/v. *)
Lemma scaled_deadline (p:nat) (v d T:R) C
    (hp:(2<=p)%nat) (hv:0<v<=normalized p)
    (ht:0<T<=INR p*d) (hw:WinsWithin (normalized p) C T) :
  exists t, 0<t<=d*(INR p-1)/v /\ WinsWithin v C t.
Proof.
  set (V:=normalized p). fold V in hv,hw.
  assert (ip:1<INR p) by (change (INR 1<INR p); apply lt_INR; lia).
  assert (vv:0<V) by lra.
  pose proof (retime_cancel V v vv) as cancel.
  assert (hk:0<v/V<=1) by (split; nra).
  pose proof (retime_win C _ _ _ hk hw) as win. rewrite cancel in win.
  exists (T/(v/V)). split; [|exact win].
  split; [apply Rdiv_lt_0_compat; lra|].
  apply (Rmult_le_reg_r (v/V)); [lra|].
  replace (T/(v/V)*(v/V)) with T by (field;lra).
  replace (d*(INR p-1)/v*(v/V)) with (INR p*d) by (unfold V, normalized; field;lra).
  exact (proj2 ht).
Qed.

Theorem every_speed_small_graph (v:R) (hv:0<v<1) :
  exists (p:nat) (e:R), (2<=p)%nat /\ INR p-1 < 1/(1-v)<=INR p /\
    0<e /\ forall f0, SmallGraph p e f0 ->
      exists t, 0<t<=2*(INR p-1)/v /\ WinsWithin v (Graph f0) t.
Proof.
  destruct (choose_integer_speed v hv) as [p [hp [ceil [hv' _]]]].
  destruct (small_graph_sweep p hp) as [e [he sweep]].
  exists p,e. split; [exact hp|]. split; [exact ceil|]. split; [exact he|].
  intros f0 hf. destruct (sweep f0 hf) as [T [ht win]].
  refine (scaled_deadline p v 2 T _ hp (conj (proj1 hv) hv') _ win). lra.
Qed.

(** For every label the same hunter works against all possible ODE
    solutions. We include a first-hit witness to avoid a vacuous claim. *)
Definition ExactBy (v:R) (C:Family) (T:R) :=
  exists H:Path, Admissible H T /\ forall x, C x ->
    exists S b, b<=T /\ FirstHit v H S x b /\
      (forall U c, c<=T -> FirstHit v H U x c -> c=b) /\
      (forall U:Path, U 0=x ->
        (forall t,0<=t<=b -> ContinuousAt U t) ->
        (forall t,0<t<b -> Outward v H U t) ->
        ~ (forall t,0<=t<=b -> U t<>H t)).

Theorem exact_by v C T (hv:0<=v) (win:WinsWithin v C T) : ExactBy v C T.
Proof.
  destruct win as [H [ha w]]. exists H. split; [assumption|].
  intros x hx. destruct (w x hx) as [S [b [hb hit]]]. exists S,b.
  split; [exact hb|]. split; [exact hit|]. split.
  - intros U c hc h. exact (unique_hit_time _ _ _ _ _ _ _ _ hv ha hc hb h hit).
  - intro U. exact (cannot_avoid_hit _ _ _ _ _ _ _ hv ha hb hit).
Qed.

Theorem every_speed_exact (v:R) (hv:0<v<1) :
  exists (p:nat) (e:R), (2<=p)%nat /\ INR p-1 < 1/(1-v)<=INR p /\
    0<e /\ forall f0, SmallGraph p e f0 ->
      exists t, 0<t<=2*(INR p-1)/v /\ ExactBy v (Graph f0) t.
Proof.
  destruct (every_speed_small_graph v hv) as [p [e [hp [ceil [he sweep]]]]].
  exists p,e. split; [exact hp|]. split; [exact ceil|]. split; [exact he|].
  intros f0 hf. destruct (sweep f0 hf) as [t [ht win]].
  exists t. split; [exact ht|]. apply exact_by; [lra|exact win].
Qed.

(** A scope check on GeometryStep. The forward construction in Capture.v
    uses the physical stages and does not require this equivalence. *)
Theorem geometric_boundary : GeometryStep <-> SmoothCurves.
Proof. split; [apply smooth_curves_of_geometry|apply geometry_of_smooth_curves]. Qed.
