(** Use the ordinary physical image wherever the label survives.
    At an earlier transverse hit, use the signed limiting coordinate.
    No part of the struck label's physical path is extended past contact. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export ArcParameters.
Local Open Scope R_scope.

Definition arc_struck_dec p T z : {struck p T z} + {~struck p T z}.
Proof.
  unfold struck. destruct (Req_EM_T (snd z) 0);
    destruct (Rle_dec 0 (fst z));destruct (Rle_dec (fst z) ((1-normalized p)*T));
    [left|right|right|right|right|right|right|right]; tauto.
Defined.

Definition arc_output p T z : Point :=
    if arc_struck_dec p T z then (earlier_axial p T (fst z)-1,0)
    else endAfter p T z.

Lemma arc_output_live p T z (safe:~struck p T z) :
    arc_output p T z=endAfter p T z.
Proof. unfold arc_output. destruct arc_struck_dec;tauto. Qed.

Lemma arc_output_hit p T z (caught:struck p T z) :
    arc_output p T z=(earlier_axial p T (fst z)-1,0).
Proof. unfold arc_output. destruct arc_struck_dec;tauto. Qed.

Lemma arc_output_graph p (hp:(2<=p)%nat) T (A:Family) z (hz:A z)
    (early:struck p T z -> 0<fst z /\ cutTime p (fst z)<T) w :
    CompletedAt p T A z w <-> w=arc_output p T z.
Proof.
  split.
  - intros [_ [[safe eq]|(r & pos & -> & add)]].
    + rewrite arc_output_live by exact safe. exact eq.
    + assert (caught:struck p T (r,0)).
      { apply (proj2 (axial_time p hp T _ pos)).
        destruct add as [[lt _]|[eq _]];lra. }
      rewrite (arc_output_hit p T _ caught). cbn [fst].
      destruct add as [[_ eq]|[eq _]]; [exact eq|].
      specialize (early caught). cbn [fst] in early. lra.
  - intros ->. split; [exact hz|].
    destruct (arc_struck_dec p T z) as [caught|safe].
    + destruct (early caught) as [pos lt]. right. exists (fst z).
      split;[exact pos|]. split.
      * rewrite <- (proj1 caught). apply surjective_pairing.
      * left. split; [exact lt|exact (arc_output_hit _ _ _ caught)].
    + left. exact (conj safe (arc_output_live _ _ _ safe)).
Qed.

Lemma arc_output_local p (hp:(2<=p)%nat) T (ht:0<=T) P
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (safe:~struck p T (P a)) :
    exists d,0<d /\ forall n,path_extension n (fun t=>arc_output p T (P t)) a d.
Proof.
  destruct (ordinary_local _ hp _ ht P smooth a ha safe) as (d & pos & inside & ext).
  exists d. split; [exact pos|]. intro n.
  destruct (proj2 (ext n)) as (Q & x & y & e). exists Q. split; [exact x|].
  split; [exact y|]. intros t near. rewrite (e t near).
  symmetry. exact (arc_output_live p T _ (proj2 (inside _ near))).
Qed.

Section Fixed.
Variables p:nat.
Hypothesis hp:(2<=p)%nat.
Variable T:R.
Variable C:Family.
Hypothesis stage:CompletedStage p T C.
Variable A:Family.
Hypothesis sub:forall z,A z -> C z.
Variable P:Path.
Variables l r:R.
Hypothesis reg:RegularParam l r P.
Hypothesis arc:IsArc l r P.
Hypothesis trace:forall z,A z <-> exists t,l<=t<=r /\ z=P t.
Hypothesis hits:EarlierHits p T P l r.
Variable q:R->R.
Variables L U:R.
Hypothesis change:ArcPower p T P l r q L U.
Let B:=fun t=>P (q t).
Let Q:=fun t=>arc_output p T (B t).

Lemma arc_output_trace :
    forall z,completedFront p T A z <-> exists t,L<=t<=U /\ z=Q t.
Proof.
  intro z. split.
  - intros [w h]. destruct (proj1 (trace _) (proj1 h)) as (x & hx & eq).
    destruct (ap_cover _ _ _ _ _ _ _ _ change _ hx) as (t & ht & qt).
    exists t. split; [exact ht|]. unfold Q,B. rewrite qt,<-eq.
    refine (proj1 (arc_output_graph p hp T A w (proj1 h) _ z) h).
    rewrite eq. intros caught. destruct (hits x hx caught) as (_ & ph & lt & _).
    exact (conj ph lt).
  - intros (t & ht & ->). exists (B t).
    pose proof (ap_map _ _ _ _ _ _ _ _ change _ ht) as mapped.
    assert (mem:A (B t)) by (apply trace;now exists (q t)).
    refine (proj2 (arc_output_graph p hp T A _ mem _ (Q t)) eq_refl).
    intro caught. destruct (hits _ mapped caught) as (_ & ph & lt & _).
    exact (conj ph lt).
Qed.

Lemma arc_completed_member t (ht:L<=t<=U) :
    CompletedAt p T C (B t) (Q t).
Proof.
  pose proof (ap_map _ _ _ _ _ _ _ _ change t ht) as rng.
  assert (mem:C (B t)) by (apply sub,trace;now exists (q t)).
  refine (proj2 (arc_output_graph p hp T C _ mem _ (Q t)) eq_refl).
  intro caught. destruct (hits _ rng caught) as (_ & pos & late & _).
  exact (conj pos late).
Qed.

Lemma arc_output_chords x y (hx:L<=x<=U) (hy:L<=y<=U) :
    sqdist (B x) (B y)<=sqdist (Q x) (Q y).
Proof.
  exact (front_separated _ _ _ stage _ _ _ _ (arc_completed_member _ hx)
           (arc_completed_member _ hy)).
Qed.

Lemma arc_output_injection : IsArc L U Q.
Proof.
  intros x y hx hy same.
  pose proof (expansion_equal B Q _ _ (arc_output_chords _ _ hx hy) same) as orig.
  pose proof (ap_map _ _ _ _ _ _ _ _ change) as mapped.
  pose proof (arc _ _ (mapped x hx) (mapped y hy) orig) as eq.
  pose proof (ap_strict _ _ _ _ _ _ _ _ change) as up.
  destruct (Rtotal_order x y) as [lt|[e|gt]]; [specialize (up x y lt)| |specialize (up y x gt)]; lra.
Qed.

Lemma arc_output_velocity (sm:forall n,Corder n (X Q) /\ Corder n (Y Q))
    t (ht:L<=t<=U) (safe:~struck p T (B t)) :
    exists u v,Velocity Q t u v /\ 0<u*u+v*v.
Proof.
  destruct (ap_bounds _ _ _ _ _ _ _ _ change) as (pl & lu & pu).
  assert (h:0<t<1) by lra.
  destruct (ap_regular _ _ _ _ _ _ _ _ change t h safe) as (d & pos & der).
  destruct (proj2 reg _ (ap_map _ _ _ _ _ _ _ _ change t ht))
    as (u & v & [du dv] & speed).
  assert (vel:Velocity B t (u*d) (v*d)).
  { split; [exact (derivable_pt_lim_comp _ _ _ _ _ der du)|
            exact (derivable_pt_lim_comp _ _ _ _ _ der dv)]. }
  destruct (sm 1%nat) as [[_ [dx [xp _]]] [_ [dy [yp _]]]].
  assert (out:Velocity Q t (dx t) (dy t)) by exact (conj (xp _ h) (yp _ h)).
  exists (dx t),(dy t). split; [exact out|].
  refine (Rlt_le_trans _ _ _ _ (tangent_on_interval B Q L U t _ _ _ _
    lu ht vel out arc_output_chords)).
  replace (u*d*(u*d)+v*d*(v*d)) with ((u*u+v*v)*d^2) by ring.
  apply Rmult_lt_0_compat; [exact speed|nra].
Qed.

End Fixed.
