(** Isolating an embedded graph chart from the rest of a finite arc
    family. At a point of the same arc the distance vanishes, so add a
    continuous penalty supported inside the parameter window. *)
From Coq Require Import Reals List Psatz Classical_Prop.
From Snitch Require Export TensorHamiltonian.
From Snitch Require Import RadialGlue Model.
Local Open Scope R_scope.

Lemma isolate_arc B (smooth:SmoothArc B) x y l r (lr:l<=r)
    (inside:forall t,0<=t<=1 -> (ax B t,ay B t)=(x,y) -> l<t<r) :
    exists d,0<d /\ forall t,0<=t<=1 ->
      Rabs (ax B t-x)<d -> Rabs (ay B t-y)<d -> l<t<r.
Proof.
  set (f:=fun t=>Rabs (ax B t-x)+Rabs (ay B t-y)+Rmax 0 ((t-l)*(r-t))).
  assert (abs:continuity Rabs).
  { intros t e pe. exists e. split;[exact pe|]. intros v [_ hv].
    exact (Rle_lt_trans _ _ _ (Rabs_triang_inv2 _ _) hv). }
  assert (ct:forall t,0<=t<=1 -> continuity_pt f t).
  { intros t ht.
    destruct (smooth_arc_velocity B smooth t ht) as (u & v & dx & dy & _).
    assert (const:forall z,continuity_pt (fun _=>z) t)
       by (intro z;exact (cont_d _ _ _ (derivable_pt_lim_const z t))).
    pose proof (cont_d _ _ _ (derivable_pt_lim_id t)) as cid.
    exact (continuity_pt_plus _ _ _
      (continuity_pt_plus _ _ _
        (continuity_pt_comp _ Rabs _ (continuity_pt_minus _ _ _ (cont_d _ _ _ dx) (const x)) (abs _))
        (continuity_pt_comp _ Rabs _ (continuity_pt_minus _ _ _ (cont_d _ _ _ dy) (const y)) (abs _)))
      (continuity_pt_comp _ _ _ (continuity_pt_mult _ _ _
        (continuity_pt_minus _ _ _ cid (const l))
        (continuity_pt_minus _ _ _ (const r) cid)) (plus_part_cont _))). }
  assert (pos:forall t,0<=t<=1 -> 0<f t).
  { intros t ht. unfold f.
    pose proof (Rabs_pos (ax B t-x)). pose proof (Rabs_pos (ay B t-y)).
    pose proof (Rmax_l 0 ((t-l)*(r-t))). pose proof (Rmax_r 0 ((t-l)*(r-t))).
    destruct (Req_dec (ax B t-x) 0) as [hx|hx];
      [|pose proof (Rabs_pos_lt _ hx);lra].
    destruct (Req_dec (ay B t-y) 0) as [hy|hy];
      [|pose proof (Rabs_pos_lt _ hy);lra].
    specialize (inside t ht ltac:(f_equal;lra)). nra. }
  destruct (unit_positive_min f ct pos) as (d & pd & low).
  exists (d/2). split;[lra|].
  intros t ht hx hy. specialize (low _ ht). unfold f in low.
  assert (p:0<(t-l)*(r-t)) by (unfold Rmax in low;destruct Rle_dec;lra).
  split;nra.
Qed.

Lemma graph_isolation L (sm:SmoothList L) A (mem:In A L) a (ha:0<=a<=1)
    l r (bounds:l<a<r) :
    exists d,0<d /\ forall B,In B L -> forall t,0<=t<=1 ->
      Rabs (ax B t-ax A a)<d -> Rabs (ay B t-ay A a)<d -> B=A /\ l<t<r.
Proof.
  destruct sm as (_ & smooth & separate).
  assert (one:forall B,In B L -> exists d,0<d /\ forall t,0<=t<=1 ->
      Rabs (ax B t-ax A a)<d -> Rabs (ay B t-ay A a)<d -> B=A /\ l<t<r).
  { intros B hb. destruct (classic (B=A)) as [->|ne].
    - destruct (isolate_arc A (smooth A hb) (ax A a) (ay A a) l r ltac:(lra))
        as (d & pd & near).
      + intros t ht eq. now rewrite (smooth_arc_injective A (smooth A hb) t a ht ha eq).
      + exists d. split;[exact pd|]. intros t ht x y. split;[reflexivity|exact (near t ht x y)].
    - destruct (isolate_arc B (smooth B hb) (ax A a) (ay A a) 0 0 ltac:(lra))
        as (d & pd & near).
      + intros t ht eq. exfalso. exact (separate B A hb mem ne t a ht ha eq).
      + exists d. split;[exact pd|]. intros t ht x y. specialize (near t ht x y). exfalso;lra. }
  clear smooth separate mem.
  induction L as [|B L ih].
  - exists 1. split;[lra|]. intros C c. contradiction.
  - destruct (one B (or_introl eq_refl)) as (b & pb & head).
    destruct (ih (fun C hc=>one C (or_intror hc))) as (d & pd & tail).
    exists (Rmin b d). split;[apply Rmin_pos;assumption|].
    pose proof (Rmin_l b d). pose proof (Rmin_r b d). intros C [<-|hc] t ht x y.
    + apply head; lra.
    + apply tail;[exact hc|lra..].
Qed.
