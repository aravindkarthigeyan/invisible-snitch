(** Non-vacuity of the two one-sided limits at a transverse crossing.
    Either orientation of the parametrization is allowed. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import SignedChart.
Local Open Scope R_scope.

Lemma unit_sign_abs s (hs:s*s=1) : Rabs s=1.
Proof.
  destruct (Rle_dec s 0) as [le|gt].
  - rewrite Rabs_left1 by lra. nra.
  - rewrite Rabs_pos_eq by lra. nra.
Qed.

Lemma positive_side_sign s y (hs:s*s=1) (h:0<s*y) :
    y<>0 /\ signY y=s.
Proof.
  split; [intro e; rewrite e in h; lra|].
  unfold signY. destruct Rlt_dec; nra.
Qed.

Theorem transverse_sides_near (y:R->R) t dy (hd:derivable_pt_lim y t dy)
    (ny:dy<>0) (yz:y t=0) (s:R) (hs:s*s=1) delta (pd:0<delta) :
    exists u:nat->R, Un_cv u t /\
       forall n, Rabs (u n-t)<delta /\ y (u n)<>0 /\ signY (y (u n))=s.
Proof.
  pose proof (Rabs_pos_lt dy ny) as pdy.
  destruct (hd (Rabs dy) pdy) as [[radius pr] d]. cbn in d.
  set (r:=Rmin delta radius/2).
  assert (small:0<r /\ r<delta /\ r<radius).
  { unfold r,Rmin. destruct Rle_dec; repeat split; lra. }
  set (a:=s*signY dy).
  assert (aa:a*a=1).
  { unfold a. replace (s*signY dy*(s*signY dy)) with (s*s*(signY dy*signY dy)) by ring.
    rewrite hs,signY_sq. ring. }
  set (h:=fun n:nat=>a*(r*(1/2)^n)).
  assert (size:forall n,Rabs (h n)=r*(1/2)^n).
  { intro n. unfold h. rewrite Rabs_mult,(unit_sign_abs a aa),Rmult_1_l.
    apply Rabs_pos_eq. apply Rmult_le_pos; [lra|apply pow_le; lra]. }
  exists (fun n=>t+h n). split.
  - intros e pe.
    destruct (pow_lt_1_zero (1/2) ltac:(rewrite Rabs_pos_eq;lra) (e/r)
      ltac:(apply Rdiv_lt_0_compat;lra)) as [N hn].
    exists N. intros n nh. specialize (hn n nh).
    unfold Rdist. replace (t+h n-t) with (h n) by ring.
    rewrite size. rewrite Rabs_pos_eq in hn by (apply pow_le; lra).
    assert (r*(e/r)=e) by (field;lra). nra.
  - intro n.
    pose proof (pow_lt (1/2) n ltac:(lra)) as p.
    pose proof (pow_incr (1/2) 1 n ltac:(lra)) as u.
    rewrite pow1 in u.
    assert (bh:0<Rabs (h n)<=r) by (rewrite size; split;nra).
    split; [replace (t+h n-t) with (h n) by ring;lra|].
    assert (nn:h n<>0) by (intro e;rewrite e,Rabs_R0 in bh;lra).
    specialize (d (h n) nn ltac:(lra)). rewrite yz,Rminus_0_r in d.
    apply Rabs_def2 in d.
    assert (pos:0<signY dy*(y (t+h n)/h n)).
    { unfold signY. destruct Rlt_dec.
      - rewrite Rabs_left in d by lra. lra.
      - rewrite Rabs_pos_eq in d by lra. lra. }
    apply positive_side_sign; [exact hs|].
    assert (e:s*y (t+h n)=(r*(1/2)^n)*(signY dy*(y (t+h n)/h n))).
    { replace (s*y (t+h n)) with (s*(h n)*(y (t+h n)/h n)) by (field;exact nn).
      replace (s*h n) with (r*(1/2)^n*signY dy).
      - ring.
      - unfold h,a. replace (s*(s*signY dy*(r*(1/2)^n))) with
           (s*s*(r*(1/2)^n*signY dy)) by ring. rewrite hs. ring. }
    rewrite e. apply Rmult_lt_0_compat; [nra|exact pos].
Qed.

Theorem transverse_sides (y:R->R) t dy (hd:derivable_pt_lim y t dy)
    (ny:dy<>0) (yz:y t=0) (s:R) (hs:s*s=1) :
    exists u:nat->R, Un_cv u t /\ forall n, y (u n)<>0 /\ signY (y (u n))=s.
Proof.
  destruct (transverse_sides_near y t dy hd ny yz s hs 1 Rlt_0_1)
    as [u [hu h]]. exists u. split; [exact hu|]. intro n. exact (proj2 (h n)).
Qed.
