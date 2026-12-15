(** Logical strength of the geometric interface.
    Stage allows a prefix to catch every label. Consequently a winning
    path already prepares any output family, even the empty one. This
    direction is a scope check and supplies no geometric construction. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Model Uniqueness Glue Curved Main.
Local Open Scope R_scope.

Lemma extend_first_hit v H S x b T
    (hb:b<=T) (hit:FirstHit v H S x b) :
  FirstHit v (extendH T H) S x b.
Proof.
  destruct hit as [hs [h0 [hc [hn [hd he]]]]].
  split; [exact hs|]. split; [exact h0|]. split; [exact hc|].
  split.
  - intros t ht. rewrite extend_same by lra. apply hn. exact ht.
  - split.
    + intros t ht. apply (outward_local v H _ S _ 0 b t ht).
      * symmetry. apply extend_same. lra.
      * intros. reflexivity.
      * exact (hd t ht).
    + rewrite extend_same by lra. exact he.
Qed.

Theorem wins_prepare_any v C D (win:Wins v C) : Prepared v C D.
Proof.
  destruct win as [T [H [ha hw]]].
  pose proof (proj1 (proj2 ha)) as ht.
  exists (extendH T H), T. split.
  - split.
    + rewrite extend_same by lra. exact (proj1 ha).
    + split; [exact ht|]. intros s t _ _ _. exact (extend_sq T H ha t s).
  - split.
    + intros t _. exact (extend_cont T H ha t).
    + intros x hx. left. destruct (hw x hx) as [S [b [hb hit]]].
      exists S, b. split; [exact hb|]. exact (extend_first_hit v H S x b T hb hit).
Qed.

Lemma zero_small j e (he:0<e) : Small j e (fun _=>0).
Proof.
  induction j as [|j IH]; split.
  1,3: intros x _; split; [apply continuity_pt_const; intros u v; reflexivity |
      rewrite Rabs_R0; lra].
  - exact I.
  - exists (fun _=>0). split; [|exact IH].
    intros x _. exact (derivable_pt_lim_const 0 x).
Qed.

Theorem geometry_of_smooth_curves : SmoothCurves -> GeometryStep.
Proof.
  intros curves p C hp hc e he.
  exists (fun _=>0), 1, 1, 0.
  split; [split; [reflexivity|apply zero_small; assumption]|].
  split; [lra|]. split; [ring|].
  apply wins_prepare_any. apply curves; [exact hc | exact (normalized_range p hp)].
Qed.
