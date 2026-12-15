(** A fixed point for a relation whose outputs are unique on the
    time interval. Its behavior outside that interval is unrestricted.
    Pointwise least upper bounds avoid a choice axiom for functions. *)
From Coq Require Import Reals Psatz FunctionalExtensionality.
From Snitch Require Export Complete.
Local Open Scope R_scope.

Lemma close_zero f g (h:Close 0 f g) x a (ha:window a) : f x a=g x a.
Proof.
  specialize (h x a ha).
  destruct (Req_dec (f x a) (g x a)) as [H|H]; [assumption|].
  pose proof (Rabs_pos_lt (f x a - g x a) ltac:(lra)). lra.
Qed.
Lemma close_self (f:Field) : Close 0 f f.
Proof. intros x a _. rewrite Rminus_diag,Rabs_R0. lra. Qed.

Lemma close_both m f g (hf:Reg m f) (hg:Reg m g) : Close (2*m) f g.
Proof.
  intros x a ha. pose proof (proj1 (proj2 hf) x a ha).
  pose proof (proj1 (proj2 hg) x a ha).
  unfold Rminus. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra.
Qed.

(** The numerical and regularity bounds describe the relevant ball. *)
Section Contract.
Variables (m:R) (P:Field->Field->Prop).
Hypothesis hm : 0<m<=1.
Hypothesis exists_step : forall f, Reg m f -> exists g, Reg m g /\ P f g.
Hypothesis contraction : forall f f' g g' e, Reg m f -> Reg m f' ->
    Reg m g -> Reg m g' -> P f g -> P f' g' -> 0<=e ->
    Close e f f' -> Close ((1/4)*e) g g'.

Definition values (f:Field) (x a y:R) :=
   exists g, Reg m g /\ P f g /\ y=g x (clip a).

Lemma values_lub f x a (hf:Reg m f) : { y | is_lub (values f x a) y }.
Proof.
  apply completeness.
  - exists m. intros y [g [hg [_ ->]]].
    eapply Rle_trans; [apply Rle_abs|].
    apply (proj1 (proj2 hg)), clip_in.
  - destruct (exists_step _ hf) as [g [hg p]].
    exists (g x (clip a)),g. auto.
Qed.

Definition advance_field (f:{f | Reg m f}) : Field :=
   fun x a => proj1_sig (values_lub _ x a (proj2_sig f)).

Lemma advance_eq f g (hg:Reg m g) (hP:P (proj1_sig f) g) :
   advance_field f = clipped g.
Proof.
  apply functional_extensionality. intro x. apply functional_extensionality. intro a.
  destruct (proj2_sig (values_lub _ x a (proj2_sig f))) as [u l].
  apply Rle_antisym.
  - apply l. intros y [g' [hr [hp ->]]].
    pose proof (contraction _ _ _ _ _ (proj2_sig f) (proj2_sig f) hr hg hp hP
         (Rle_refl 0) (close_self _)) as h.
    rewrite Rmult_0_r in h. right. apply (close_zero _ _ h). apply clip_in.
  - apply u. now exists g.
Qed.

Lemma advance_reg f : Reg m (advance_field f).
Proof.
  destruct (exists_step _ (proj2_sig f)) as [g [hg p]].
  rewrite (advance_eq _ _ hg p). now apply reg_clip.
Qed.

Definition next_ball (f:{f | Reg m f}) : {f | Reg m f} :=
   exist _ (advance_field f) (advance_reg f).

Lemma advance_est f f' e (he:0<=e)
    (h:Close e (proj1_sig f) (proj1_sig f')) :
    Close ((1/4)*e) (advance_field f) (advance_field f').
Proof.
  destruct (exists_step _ (proj2_sig f)) as [g [hg p]].
  destruct (exists_step _ (proj2_sig f')) as [g' [hg' p']].
  rewrite (advance_eq _ _ hg p),(advance_eq _ _ hg' p').
  intros x a _. exact (contraction _ _ _ _ _ (proj2_sig f) (proj2_sig f')
      hg hg' p p' he h x _ (clip_in a)).
Qed.

Theorem field_fixed_point (start:Field) (hstart:Reg m start) :
   exists f g, Reg m f /\ Reg m g /\ P f g /\ Close 0 f g.
Proof.
  set (s:=fun n=>Nat.iter n next_ball (exist _ start hstart)).
  set (F:=fun n=>proj1_sig (s n)).
  assert (reg:forall n, Reg m (F n)) by (intro n; exact (proj2_sig (s n))).
  assert (step:forall n, Close (2*(1/4)^n) (F (S n)) (F n)).
  { intro n. induction n as [|n ih].
    - intros x a ha. pose proof (close_both _ _ _ (reg 1%nat) (reg O) x a ha).
      simpl pow. lra.
    - replace (2*(1/4)^S n) with ((1/4)*(2*(1/4)^n)) by (simpl; ring).
      exact (advance_est (s (S n)) (s n) (2*(1/4)^n) ltac:(apply Rmult_le_pos; [lra|apply pow_le; lra]) ih). }
  destruct (reg_limit m F hm reg step) as [f [hr cv]].
  destruct (exists_step f hr) as [g [hg hp]].
  exists f,g. split; [exact hr|]. split; [exact hg|]. split; [exact hp|].
  intros x a ha. apply Rnot_lt_le. intro hbad.
  set (e:=Rabs (f x a-g x a)/2).
  destruct (cv e ltac:(unfold e; lra)) as [N hn].
  assert (cn:Close e (F N) f).
  { intros y b hb. specialize (hn N (Nat.le_refl N) y b).
    unfold clipped in hn. rewrite (clip_eq b hb) in hn. exact hn. }
  pose proof (advance_est (s N) (exist _ f hr) e ltac:(unfold e; lra) cn x a ha) as hc.
  rewrite (advance_eq (exist _ f hr) g hg hp) in hc.
  change (Rabs (F (S N) x a-g x (clip a)) <= 1/4*e) in hc.
  specialize (hn (S N) ltac:(lia) x a).
  unfold clipped in hn. rewrite (clip_eq a ha) in hn,hc.
  pose proof (tri (f x a) (F (S N) x a) (g x a)).
  rewrite Rabs_minus_sym in hn. unfold e in *. lra.
Qed.
End Contract.
