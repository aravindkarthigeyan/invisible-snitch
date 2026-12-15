(** Changing the reference direction preserves the hypotheses on the
    original curve family. The same argument allows a positive rescaling
    of space without changing the parameter interval of any component. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Model Main Similarity InverseSmooth.
Local Open Scope R_scope.

Section FamilyImage.
Variables s c d:R.
Hypotheses (hs:0<s) (rot:c*c+d*d=1).

Lemma transformed_param P l r (hp:RegularParam l r P) :
    RegularParam l r (fun t=>similarity s c d (P t)).
Proof.
  destruct hp as [smooth reg]. split.
  - intro n. destruct (smooth n) as [x y].
    split.
    + exact (corder_mult _ _ _ (corder_const n s)
        (corder_minus _ _ _ (corder_mult _ _ _ (corder_const n c) x)
                            (corder_mult _ _ _ (corder_const n d) y))).
    + exact (corder_mult _ _ _ (corder_const n s)
        (corder_plus _ _ _ (corder_mult _ _ _ (corder_const n d) x)
                           (corder_mult _ _ _ (corder_const n c) y))).
  - intros a ha. destruct (reg _ ha) as [u [v [[du dv] hv]]].
    exists (s*(c*u-d*v)),(s*(d*u+c*v)). split.
    + split.
      * exact (derivable_pt_lim_scal _ s _ _ (derivable_pt_lim_minus _ _ _ _ _
           (derivable_pt_lim_scal _ c _ _ du) (derivable_pt_lim_scal _ d _ _ dv))).
      * exact (derivable_pt_lim_scal _ s _ _ (derivable_pt_lim_plus _ _ _ _ _
           (derivable_pt_lim_scal _ d _ _ du) (derivable_pt_lim_scal _ c _ _ dv))).
    + replace (s*(c*u-d*v)*(s*(c*u-d*v))+s*(d*u+c*v)*(s*(d*u+c*v)))
        with (s*s*(c*c+d*d)*(u*u+v*v)) by ring.
      rewrite rot. apply Rmult_lt_0_compat; nra.
Qed.

Lemma transformed_component C (hc:Component C) : Component (Image s c d C).
Proof.
  destruct hc as [P [l [r [hl [lr [hr [param [inj cover]]]]]]]].
  exists (fun t=>similarity s c d (P t)),l,r.
  split; [exact hl|]. split; [exact lr|]. split; [exact hr|].
  split; [apply transformed_param; assumption|]. split.
  - destruct inj as [arc|[loop period]].
    + left. intros a b ha hb eq.
      exact (arc _ _ ha hb (similarity_injective s c d hs rot _ _ eq)).
    + right. split.
      * intros a b ha hb eq.
        exact (loop _ _ ha hb (similarity_injective s c d hs rot _ _ eq)).
      * intros a ha hb. rewrite (period a ha hb). reflexivity.
  - intro x. split.
    + intros [z [hz ->]]. destruct (proj1 (cover z) hz) as [a [ha ->]].
      exists a. split; [exact ha|reflexivity].
    + intros [a [ha ->]]. exists (P a). split; [apply cover|reflexivity].
      exists a. split; [exact ha|reflexivity].
Qed.

Theorem similarity_family C (hc:FamilyOfCurves C) :
    FamilyOfCurves (Image s c d C).
Proof.
  induction hc as [C empty|A B C ha nz hb ih disjoint union].
  - constructor. intros x [z [hz _]]. exact (empty z hz).
  - apply (add_curve (Image s c d A) (Image s c d B)).
    + exact (transformed_component A ha).
    + intros [x [hx eq]]. apply nz.
      assert (e:similarity s c d origin=origin)
        by (unfold similarity,origin;cbn;f_equal;ring).
      replace origin with x; [exact hx|].
      apply (similarity_injective s c d hs rot). now rewrite e.
    + exact ih.
    + intros p [x [hx ->]] [y [hy eq]].
      apply (similarity_injective s c d hs rot) in eq. subst y.
      exact (disjoint x hx hy).
    + intro p. split.
      * intros [x [hx eq]]. destruct (proj1 (union x) hx) as [h|h].
        -- left. now exists x.
        -- right. now exists x.
      * intros [[x [ha' eq]]|[x [hb' eq]]]; exists x;
          split; [apply union;now left|exact eq|apply union;now right|exact eq].
Qed.
End FamilyImage.

Theorem rotate_family c d (rot:c*c+d*d=1) C (hc:FamilyOfCurves C) :
    FamilyOfCurves (Image 1 c d C).
Proof. exact (similarity_family 1 c d Rlt_0_1 rot C hc). Qed.
