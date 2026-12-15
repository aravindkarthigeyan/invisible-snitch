(** Joining the projection, interpolation and physical landing theorems.
    In particular, the threshold here needs no uniform bounds on the
    second or higher derivatives of the offsets. *)
From Coq Require Import Reals List Psatz Field.
From Snitch Require Export Landing FarArcs Consequences.
Local Open Scope R_scope.

Lemma unit_power p x (hx:0<=x<=1) : 0<=x^p<=1.
Proof.
  split; [apply pow_le;lra|].
  pose proof (pow_incr _ _ p hx). now rewrite pow1 in H.
Qed.

Lemma unit_power_onto p (hp:(0<p)%nat) u (hu:0<=u<=1) :
  exists x,0<=x<=1 /\ x^p=u.
Proof.
  assert (hc:continuity (fun x=>x^p-u)).
  { apply continuity_minus; [|apply continuity_const; intros a b;reflexivity].
    clear hp. induction p; [apply continuity_const; intros a b;reflexivity|].
    apply continuity_mult; [intros x;apply derivable_continuous_pt,derivable_pt_id|assumption]. }
  destruct (IVT_cor (fun x=>x^p-u) 0 1 hc ltac:(lra) ltac:(cbv beta; rewrite pow_i,pow1;[nra|lia]))
    as [x [hx eq]]. exists x. split; [exact hx|lra].
Qed.

Lemma finite_power j p : exists K,0<K /\ Small j K (fun x=>x^p).
Proof.
  induction p.
  - exists 1. split; [lra|]. apply (small_constant j 1 1). rewrite Rabs_R1. lra.
  - destruct IHp as [B [hb h]]. exists (2^j*1*B).
    split; [apply Rmult_lt_0_compat; [pose proof (pow_lt 2 j ltac:(lra));lra|lra]|].
    exact (sm_prod j 1 B id _ (sm_id j) h).
Qed.

Lemma narrow_pieces p (hp:(2<=p)%nat) e h
    (land:forall f B,Small (p+3) B f -> (forall x,0<=x<=1 -> 0<f x) ->
      PreparedGraph p e (cone p h f))
    (C:Family) c d P (hc:c*c+d*d=1) (ok:radial_pieces (p+3) P)
    (cover:forall z,C z -> exists w,z=similarity 1 c d w /\
       exists piece,In piece P /\ exists u,rp_domain piece u /\
       w=stereo (h^p*u) (rp_radius piece u)) : PreparedGraph p e C.
Proof.
  destruct (glue_radii _ _ ok) as [f [B [_ [hf [pos eq]]]]].
  destruct (finite_power (p+3) p) as [b [hb power]].
  destruct (sm_comp (p+3) _ hb) as [K [_ comp]].
  pose proof (land _ _ (comp B _ _ hf power (unit_power p))
      (fun x hx=>pos _ (unit_power p x hx))) as g.
  refine (prepared_graph_sub _ _ _ _ _ (prepared_graph_sim _ _ _ 1 c d ltac:(lra) hc g)).
  intros z hz. destruct (cover _ hz) as [w [-> [q [hq [u [hu ->]]]]]].
  destruct (unit_power_onto p ltac:(lia) _ (piece_range _ _ ok q hq u hu))
    as [x [hx powx]].
  eexists. split; [|reflexivity]. exists x. split; [exact hx|].
  rewrite Rpow_mult_distr,powx,(eq q hq u hu). reflexivity.
Qed.

Theorem far_landing p (hp:(2<=p)%nat) e (he:0<e) M gap (hm:1<=M) (hg:0<gap) :
  exists Rmin,forall R0,Rmin<=R0 -> forall L,good_arcs (p+3) M gap L ->
    PreparedGraph p e (far_family R0 L).
Proof.
  destruct (narrow_landing p hp e he) as [h [hh land]].
  assert (hd:0<h^p<=1/2).
  { split; [apply pow_lt;lra|]. destruct p; [lia|].
    change (h*h^p<=1/2). pose proof (unit_power p h ltac:(lra)). nra. }
  destruct (far_projection (p+2) M gap hm hg _ hd) as [Rmin proj].
  exists Rmin. intros R0 hR L arcs.
  replace (p+3)%nat with (S (p+2)) in arcs by lia.
  destruct (proj _ hR L arcs) as [c [d [P [unit [ok cover]]]]].
  replace (S (p+2)) with (p+3)%nat in ok by lia.
  exact (narrow_pieces p hp e h (fun f B=>land h f B ltac:(lra))
      _ _ _ _ unit ok cover).
Qed.

(** A sufficient earlier stopping point for the geometric construction.
    Only the two C^1 margins have to hold uniformly as range grows. *)
Definition FarPlacement : Prop :=
  forall (p:nat) (C:Family), (2<=p)%nat -> FamilyOfCurves C ->
    exists M gap,1<=M /\ 0<gap /\ forall Rmin,exists R0 L s c d,
      Rmin<=R0 /\ good_arcs (p+3) M gap L /\ 0<s /\ c*c+d*d=1 /\
      Prepared (normalized p) C (Image s c d (far_family R0 L)).

Theorem geometry_of_far_placement : FarPlacement -> GeometryStep.
Proof.
  intros place p C hp hc e he.
  destruct (place p C hp hc) as [M [gap [hm [hg find]]]].
  destruct (far_landing p hp e he M gap hm hg) as [Rmin land].
  destruct (find Rmin) as [R0 [L [s [c [d [hR [arcs [hs [unit pre]]]]]]]]].
  exact (prepared_graph_prefix p e _ _ pre
     (prepared_graph_sim _ _ _ _ _ _ hs unit (land R0 hR L arcs))).
Qed.

Theorem smooth_curves_of_far_placement : FarPlacement -> SmoothCurves.
Proof. intro h. exact (smooth_curves_of_geometry (geometry_of_far_placement h)). Qed.

(** No placement hypothesis in the remaining results. *)
Theorem preparation_suffices v (hv:0<v<1) :
  exists p e, (2<=p)%nat /\ INR p-1 < 1/(1-v)<=INR p /\ 0<e /\
     forall C,PreparedGraph p e C -> exists T,ExactBy v C T.
Proof.
  destruct (choose_integer_speed v hv) as [p [hp [ceil [low high]]]].
  destruct (small_graph_sweep p hp) as [e [he sweep]].
  exists p,e. split; [exact hp|]. split; [exact ceil|]. split; [exact he|].
  intros C [f [s [c [d [hf [hs [unit pre]]]]]]].
  destruct (sweep f hf) as [T [_ win]].
  assert (w:Wins (normalized p) C).
  { apply (splice _ _ _ pre), (similar_wins _ _ _ _ _ hs unit). now exists T. }
  destruct (slowdown C v _ (conj (proj1 hv) low) w) as [t ht].
  exists t. apply exact_by; [lra|exact ht].
Qed.

Theorem narrow_exact_capture v (hv:0<v<1) :
  exists p H,(2<=p)%nat /\ INR p-1 < 1/(1-v)<=INR p /\ 0<H /\
    forall h f,0<h<=H -> finite_norm (p+3) f ->
      (forall x,0<=x<=1 -> 0<f x) -> exists T,ExactBy v (cone p h f) T.
Proof.
  destruct (preparation_suffices v hv) as [p [e [hp [ceil [he cap]]]]].
  destruct (narrow_landing p hp e he) as [H [hh prep]].
  exists p,H. split; [exact hp|]. split; [exact ceil|]. split; [lra|].
  intros h f hsmall [B norm] pos. exact (cap _ (prep h f B hsmall norm pos)).
Qed.

Theorem far_exact_capture v (hv:0<v<1) M gap (hm:1<=M) (hg:0<gap) :
  exists p Rmin,(2<=p)%nat /\ INR p-1 < 1/(1-v)<=INR p /\
    forall R0,Rmin<=R0 -> forall L,good_arcs (p+3) M gap L ->
      exists T,ExactBy v (far_family R0 L) T.
Proof.
  destruct (preparation_suffices v hv) as [p [e [hp [ceil [he cap]]]]].
  destruct (far_landing p hp e he M gap hm hg) as [Rmin prep].
  exists p,Rmin. split; [exact hp|]. split; [exact ceil|].
  intros R0 hR L arcs. exact (cap _ (prep R0 hR L arcs)).
Qed.
