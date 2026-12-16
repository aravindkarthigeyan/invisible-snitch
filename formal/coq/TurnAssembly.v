(** Lift the normalized motion to the actual start radius. The
    physical path and duration are chosen once for all input arcs.
    No uniform bound on their higher derivatives is required. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnScaled.
From Snitch Require Import RadialGlue.
Local Open Scope R_scope.

Section Scaled.
Context {p:nat} (W:StraightTurn p).
Variables r l:R.

Lemma turn_zoom_motion (pr:0<r) (pl:0<l) :
    exists J t,Admissible J t /\ (forall u,0<=u<=t -> ContinuousAt J u) /\
    forall x y,Rabs (lowX r l x y)<=tbox W -> Rabs (lowY r l x y)<=tbox W ->
      survives (normalized p) t J (r+x,l*y)
        (similarity (tn W) (ta W) (tb W)
          (th W*r/tn W+(tm W*l/tn W)*turnX W r l x y,turnY W r l x y)).
Proof.
  destruct (tmotion W) as (H & T & adm & cont & moves).
  assert (axis:1*1+0*0=1) by ring.
  exists (similar_path r 1 0 H),(r*T).
  split;[exact (similar_admissible _ _ _ pr axis _ _ adm)|]. split.
  - intros u hu. assert (r*(u/r)=u) by (field;lra).
    apply similar_continuity,cont;nra.
  - intros x y hx hy.
    pose proof (similar_survivor _ _ _ pr axis _ _ _ _ _ (moves _ _ hx hy)) as h.
    assert (start:similarity r 1 0 (1+lowX r l x y,lowY r l x y)=(r+x,l*y)).
    { unfold similarity,lowX,lowY. cbn [fst snd]. f_equal;field;lra. }
    rewrite start,similarity_compose in h.
    replace (r*1) with r in h by ring.
    replace (1*ta W-0*tb W) with (ta W) in h by ring.
    replace (0*ta W+1*tb W) with (tb W) in h by ring.
    set (A:=zoom (tA W) r l x y).
    set (U:=zoom (tU W) r l x y).
    replace (similarity (tn W) (ta W) (tb W)
        (th W*r/tn W+(tm W*l/tn W)*turnX W r l x y,turnY W r l x y))
      with (similarity r (ta W) (tb W) (A*tD W U,A*tE W U));[exact h|].
    unfold turnX,turnY,similarity. cbn [fst snd]. fold A U.
    pose proof (tm_pos W). pose proof (tn_pos W). f_equal;field;lra.
Qed.

Lemma turn_zoom_norm j A (fx:finite_norm j (ax A)) (fy:finite_norm j (ay A))
    (box:forall u,0<=u<=1 ->
      Rabs (lowX r l (ax A u) (ay A u))<=tbox W /\
      Rabs (lowY r l (ax A u) (ay A u))<=tbox W) :
    finite_norm j (ax (turn_arc W r l A)) /\ finite_norm j (ay (turn_arc W r l A)).
Proof.
  set (x:=fun u=>lowX r l (ax A u) (ay A u)).
  set (y:=fun u=>lowY r l (ax A u) (ay A u)).
  assert (nx:finite_norm j x) by (unfold x,lowX;apply fn_mul;[apply fn_constant|exact fx]).
  assert (ny:finite_norm j y) by (unfold y,lowY;apply fn_mul;[apply fn_constant|exact fy]).
  destruct (tnorm W j x y nx ny box) as [outx outy].
  unfold turn_arc,turnX,turnY. cbn [ax ay]. split.
  - apply fn_mul;[apply fn_constant|]. apply fn_diff;[exact outx|apply fn_constant].
  - apply fn_mul;[apply fn_constant|exact outy].
Qed.
End Scaled.

Theorem turn_assembly p (W:StraightTurn p) (h:TurnApprox W) : TurnLaw p W.
Proof.
  intros M pm e pe.
  destruct (h M pm e pe) as (d & pd & approx).
  destruct (zoom_box M _ (tbox_pos W)) as (c & pc & zoomed).
  exists (Rmin d c). split;[now apply Rmin_pos|].
  intros r l scales.
  specialize (approx r l (scales_mono _ _ _ _ scales (Rmin_l _ _))).
  destruct (turn_zoom_motion W r l (proj1 scales) (proj1 (proj2 scales)))
      as (H & t & adm & cont & moves).
  exists (turn_arc W r l),H,t. split;[exact adm|]. split;[exact cont|].
  intros A j _ fx fy sx sy.
  assert (box:forall u,0<=u<=1 ->
      Rabs (lowX r l (ax A u) (ay A u))<=tbox W /\
      Rabs (lowY r l (ax A u) (ay A u))<=tbox W).
  { intros u hu. apply (zoomed r l _ _ (scales_mono _ _ _ _ scales (Rmin_r _ _))).
    - exact (proj2 (proj1 sx u hu)).
    - exact (proj2 (proj1 sy u hu)). }
  split.
  - destruct (turn_zoom_norm W r l j A fx fy box) as [nx ny].
    exact (conj nx (conj ny (approx A sx sy))).
  - intros u hu. exact (moves _ _ (proj1 (box _ hu)) (proj2 (box _ hu))).
Qed.
