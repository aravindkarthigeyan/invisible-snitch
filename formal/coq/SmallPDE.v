(** Nonlinear transport on the small ball. Only values enter the contraction. *)
From Coq Require Import Reals Psatz FunctionalExtensionality.
From Snitch Require Export Fixed Evolution TimeExtension.
Local Open Scope R_scope.
Definition Estimates (K m:R) (U G:Field->Field) :=
  forall f g e, Reg m f -> Reg m g -> 0<=e -> Close e f g ->
   Reg (K*m*m) (U f) /\ Reg (K*m*m*m) (G f) /\
   Close (K*m*e) (U f) (U g) /\ Close (K*m*m*e) (G f) (G g).

Definition Frozen (i:R->R) (U G:Field->Field) (f g:Field) :=
  (forall x, g x 0=i x) /\ (forall x a, 0<a<3/2 ->
    derivable_pt_lim (g x) a (G f x a - U f x a*Dx g x a)).

Section Nonlinear.
Variables (m:R) (i:R->R) (U G:Field->Field) (K:R).
Hypotheses (hm:0<m<=1) (hsmall:K*m*m<=1/100) (hc:Estimates K m U G).

Lemma nonlinear_step f g s t e (hf:Reg m f) (hg:Reg m g) (hs:Reg m s) (ht:Reg m t)
    (fs:Frozen i U G f s) (gt:Frozen i U G g t) (he:0<=e) (hfg:Close e f g) :
    Close ((1/4)*e) s t.
Proof.
  destruct (hc f g e hf hg he hfg) as [hu [_ [cu cG]]].
  destruct fs as [si ds]. destruct gt as [ti dt].
  pose proof (frozen_stable _ _ _ _ _ _ _ _ _ _ hm
    (reg_mono _ _ _ hu hsmall) cu cG hs ht si ti ds dt) as h.
  intros x a ha. specialize (h x a ha).
  pose proof (Rmult_le_compat_r _ _ _ he hsmall). nra.
Qed.

(** Uniqueness of the nonlinear solution inside the controlled ball,
    ignoring values outside the physical time window. *)
Theorem pde_unique f g (hf:Reg m f) (hg:Reg m g)
    (ff:Frozen i U G f f) (gg:Frozen i U G g g) x a (ha:window a) :
    f x a=g x a.
Proof.
  assert (h:forall n:nat, Close ((1/4)^n*(2*m)) f g).
  { intro n. induction n as [|n ih].
    - simpl pow. rewrite Rmult_1_l. exact (close_both _ _ _ hf hg).
    - simpl pow. rewrite Rmult_assoc.
      apply (nonlinear_step _ _ _ _ _ hf hg hf hg ff gg); [|exact ih].
      apply Rmult_le_pos; [apply pow_le; lra|lra]. }
  apply (close_zero f g); [|exact ha].
  intros y b hb. destruct (Rle_dec (Rabs(f y b-g y b)) 0) as [l|l]; [assumption|].
  assert (hp:0<Rabs(f y b-g y b)/(2*m)) by (apply Rdiv_lt_0_compat; lra).
  destruct (pow_lt_1_zero (1/4) ltac:(rewrite Rabs_right; lra) _ hp) as [N hn].
  specialize (hn N (le_n N)). rewrite Rabs_right in hn by (apply Rle_ge, pow_le; lra).
  specialize (h N y b hb). apply Rmult_lt_compat_r with (r:=2*m) in hn; [|lra].
  replace (Rabs(f y b-g y b)/(2*m)*(2*m)) with (Rabs(f y b-g y b)) in hn by (field;lra).
  lra.
Qed.

Theorem pde_solution (hi:Reg (m/100) (initField i)) :
  exists h, Reg m h /\ GT h /\ (forall x,h x 0=i x) /\
    (forall x a,window a -> Dt h x a=G h x a-U h x a*Dx h x a).
Proof.
  assert (step:forall f,Reg m f->exists g,Reg m g /\ Frozen i U G f g).
  { intros f hf. destruct (hc f f 0 hf hf (Rle_refl 0) (close_self f)) as [hu [hg _]].
    apply frozen_exists; [exact hm|exact hi|exact (reg_mono _ _ _ hu hsmall)|].
    apply (reg_mono _ _ _ hg). pose proof (Rmult_le_compat_r _ _ _ (Rlt_le _ _ (proj1 hm)) hsmall).
    lra. }
  destruct (field_fixed_point m (Frozen i U G) hm step nonlinear_step (initField i)
    (reg_mono _ m _ hi ltac:(lra))) as [f [g [hf [hg [[gi dg] eq]]]]].
  destruct (hc f f 0 hf hf (Rle_refl 0) (close_self f)) as [hu [hG _]].
  assert (cj:JC (fun x a=>G f x a-U f x a*Dx g x a)).
  { apply jc_sub; [exact (proj1 (proj1 hG))|].
    apply jc_mul; [exact (proj1 (proj1 hu))|exact (proj2 (proj2 (proj1 hg)))]. }
  destruct (time_extend g _ m hg cj dg) as [h [hh [ht wh]]].
  exists h. split; [exact hh|]. split; [exact ht|]. split.
  - intro x. rewrite (proj1 (wh x 0 ltac:(unfold window; lra))). apply gi.
  - assert (fh:Close 0 f h).
    { intros x a ha. rewrite (proj1 (wh x a ha)). exact (eq x a ha). }
    destruct (hc f h 0 hf hh (Rle_refl 0) fh) as [_ [_ [cu cG]]].
    rewrite Rmult_0_r in cu,cG. intros x a ha.
    rewrite (proj2 (wh x a ha)), (close_zero _ _ cu x a ha), (close_zero _ _ cG x a ha).
    assert (ed:Dx h x a=Dx g x a).
    { unfold Dx. f_equal. apply functional_extensionality. intro y. exact (proj1 (wh y a ha)). }
    now rewrite ed.
Qed.
End Nonlinear.
