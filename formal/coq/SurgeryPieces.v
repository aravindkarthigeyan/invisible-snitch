(** Preserve the distinction between loops and arcs when rotating
    a decomposition, moving an uncut loop or assembling the front. *)
From Coq Require Import Reals Psatz Field Classical_Prop.
From Snitch Require Export Reduction.
Local Open Scope R_scope.

Definition ArcTrace (A:Family) := exists (Q:Path) l r,
  0<l /\ l<r /\ r<1 /\ RegularParam l r Q /\ IsArc l r Q /\
  (forall z,A z <-> exists t,l<=t<=r /\ z=Q t).
Definition LoopTrace (A:Family) := exists (Q:Path) l r,
  0<l /\ l<r /\ r<1 /\ RegularParam l r Q /\ IsLoop l r Q /\
  (forall z,A z <-> exists t,l<=t<=r /\ z=Q t).

Definition SplitFamily (C A B:Family) :=
  (forall z,A z -> ~B z) /\ (forall z,C z <-> A z \/ B z).

Lemma split_swap C A B (sp:SplitFamily C A B) : SplitFamily C B A.
Proof. destruct sp as [h e]. split; [firstorder|intro z;rewrite e;tauto]. Qed.

Lemma traced_arc_component A (ha:ArcTrace A) : Component A.
Proof. destruct ha as (Q & l & r & h). exists Q,l,r. tauto. Qed.
Lemma traced_loop_component A (ha:LoopTrace A) : Component A.
Proof. destruct ha as (Q & l & r & h). exists Q,l,r. tauto. Qed.

Lemma attach_arc n C A B D (arc:ArcTrace A) (nz:~A origin) (sp:SplitFamily C A B)
    (tail:Decomposition n B D) : Decomposition n C D.
Proof.
  destruct arc as (P & l & r & hl & lr & hr & reg & arc & tr).
  exact (dc_arc n A B C D P l r ltac:(tauto) reg arc tr nz tail (proj1 sp) (proj2 sp)).
Qed.

Lemma attach_loop n C A B D (loop:LoopTrace A) (nz:~A origin) (sp:SplitFamily C A B)
    (tail:Decomposition n B D) : Decomposition (S n) C (fun z=>A z \/ D z).
Proof.
  destruct loop as (P & l & r & hl & lr & hr & reg & loop & tr).
  exact (dc_loop n A B C D P l r ltac:(tauto) reg loop tr nz tail (proj1 sp) (proj2 sp)).
Qed.
