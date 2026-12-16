(** Rotation, separation and preservation of untouched loops. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export SurgeryPieces.
Local Open Scope R_scope.
Section Rotate.
Variables c d:R.
Hypothesis unit:c*c+d*d=1.
Local Notation F := (Image 1 c d).
Local Notation f := (similarity 1 c d).

Lemma rotate_split C A B (sp:SplitFamily C A B) : SplitFamily (F C) (F A) (F B).
Proof.
  destruct sp as [dis un]. split.
  - intros z [x [hx ->]] [y [hy eq]].
    pose proof (similarity_injective _ _ _ Rlt_0_1 unit _ _ eq). subst y. exact (dis _ hx hy).
  - intro z. unfold Image. split.
    + intros [x [mem ->]]. destruct (proj1 (un _) mem) as [a|b].
      * left. now exists x.
      * right. now exists x.
    + intros [[x [a ->]]|[x [b ->]]]; exists x;split;[apply un;auto|reflexivity|apply un;auto|reflexivity].
Qed.

Lemma rotate_avoids (A:Family) (nz:~A origin) : ~F A origin.
Proof.
  intros [x [mem eq]]. assert (same:f origin=origin) by (unfold similarity,origin;cbn;f_equal;ring).
  assert (x=origin) by (apply (similarity_injective _ _ _ Rlt_0_1 unit);now rewrite <-eq).
  now subst x.
Qed.

Lemma rotate_trace A P l r (h:forall x,A x <-> exists t,l<=t<=r /\ x=P t) :
    forall z,F A z <-> exists t,l<=t<=r /\ z=f (P t).
Proof.
  intro z. split.
  - intros [x [mem ->]]. destruct (proj1 (h _) mem) as [t [ht ->]]. now exists t.
  - intros [t [ht ->]]. exists (P t). split; [apply h;now exists t|reflexivity].
Qed.

Theorem rotate_decomposition n C D (dc:Decomposition n C D) :
    exists E,Decomposition n (F C) E /\ forall z,E z <-> F D z.
Proof.
  induction dc as [C empty|n A B C D P l r b reg arc tr no rest ih sep un|
    n A B C D P l r b reg loop tr no rest ih sep un].
  - exists (fun _=>False). split.
    + apply dc_empty. intros z [x [mem _]]. exact (empty x mem).
    + intro z. split;[contradiction|intros [x [bad _]];contradiction].
  - destruct ih as (E & dc & eq). exists E. split; [|exact eq].
    refine (attach_arc _ _ _ _ _ _ (rotate_avoids A no) (rotate_split _ _ _ (conj sep un)) dc).
    destruct b as (hl & lr & hr). exists (fun t=>f (P t)),l,r.
    split;[assumption|]. split;[assumption|]. split;[assumption|].
    split; [exact (transformed_param _ _ _ Rlt_0_1 unit _ _ _ reg)|]. split; [|now apply rotate_trace].
    intros x y hx hy same. apply (arc x y hx hy).
    exact (similarity_injective _ _ _ Rlt_0_1 unit _ _ same).
  - destruct ih as (E & dc & eq). exists (fun z=>F A z \/ E z). split.
    + refine (attach_loop _ _ _ _ _ _ (rotate_avoids A no) (rotate_split _ _ _ (conj sep un)) dc).
      destruct b as (hl & lr & hr). exists (fun t=>f (P t)),l,r.
      split;[assumption|]. split;[assumption|]. split;[assumption|].
      split; [exact (transformed_param _ _ _ Rlt_0_1 unit _ _ _ reg)|]. split; [|now apply rotate_trace].
      split.
      * intros x y hx hy same. apply (proj1 loop x y hx hy).
        exact (similarity_injective _ _ _ Rlt_0_1 unit _ _ same).
      * intros x hx hy. now rewrite (proj2 loop x hx hy).
    + intro z. rewrite eq. unfold Image. split.
      * intros [[x [a ->]]|[x [a ->]]];exists x;auto.
      * intros [x [[a|a] ->]];[left|right];now exists x.
Qed.
End Rotate.

Section Stage.
Variables (p:nat) (T:R) (E:Family).
Hypothesis st:CompletedStage p T E.

Lemma completed_lift (A:Family) (sub:forall x,A x -> E x) z q
    (h:CompletedAt p T A z q) : CompletedAt p T E z q.
Proof. exact (conj (sub _ (proj1 h)) (proj2 h)). Qed.

Lemma completed_avoids (A:Family) (sub:forall x,A x -> E x) :
    ~completedFront p T A origin.
Proof.
  intros [z h]. pose proof (front_range _ _ _ st origin
    (ex_intro _ z (completed_lift A sub _ _ h))) as bound.
  unfold origin,length,length2 in bound. cbn [fst snd] in bound.
  rewrite Rmult_0_l,Rplus_0_l,sqrt_0 in bound. lra.
Qed.

Lemma completed_split C A B (sub:forall z,C z -> E z) (sp:SplitFamily C A B) :
    SplitFamily (completedFront p T C) (completedFront p T A) (completedFront p T B).
Proof.
  destruct sp as [dis un]. split.
  - intros q [x ax] [y byy].
    assert (eq:x=y).
    { pose proof (front_separated _ _ _ st x y q q
        (completed_lift A (fun z h=>sub z (proj2 (un z) (or_introl h))) _ _ ax)
        (completed_lift B (fun z h=>sub z (proj2 (un z) (or_intror h))) _ _ byy)) as bd.
      destruct x as [a b],y as [c d]. unfold sqdist,length2 in bd. cbn [fst snd] in bd.
      rewrite !Rminus_diag in bd. pose proof (Rle_0_sqr (a-c)). pose proof (Rle_0_sqr (b-d)). unfold Rsqr in *. f_equal; nra. }
    subst y. exact (dis x (proj1 ax) (proj1 byy)).
  - intro z. split.
    + intros (x & hx & output). destruct (proj1 (un _) hx) as [h|h].
      * left. exists x. exact (conj h output).
      * right. exists x. exact (conj h output).
    + intros [(x & hx & output)|(x & hx & output)];exists x;split;
         [apply un;auto|assumption|apply un;auto|assumption].
Qed.
End Stage.
