(** Three explicit points witnessing noncollinearity for every p >= 2. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import RationalArc.
Local Open Scope R_scope.

(** Write k = 1/u. Normalizing by the positive ordinate Y gives
      2 X = Y R,     C = Y (R + (2p - 2) W)
    where R = u^p - 1/u^p and W = (1-1/u) u^p. *)
Definition red (a:R) := a - 1/a.
Definition weight (p:nat) (u:R) := (1-1/u)*u^p.
Definition coeff (p:nat) := 2*INR p*(1-((INR p-1)/INR p)^2).

Lemma red_coords p u (hp : (2 <= p)%nat) (hu : 1 < u) :
  let x := arcX p (1/u) in let y := arcY p (1/u) in
  0 < y /\ 2*x = y*red (u^p) /\
  coeff p = y*(red (u^p)+(2*INR p-2)*weight p u).
Proof.
  cbv zeta. pose proof (lt_1_INR p hp) as H.
  assert (hk : 0 < 1/u < 1).
  { split; [apply Rdiv_lt_0_compat; lra|].
    apply Rmult_lt_reg_r with u; [lra|]. replace (1/u*u) with 1 by (field; lra). lra. }
  assert (P : u^(p-1) <> 0) by (apply Rgt_not_eq; apply pow_lt; lra).
  assert (Pow : u^p = u * u^(p-1)).
  { replace p with (S (p-1)) at 1 by lia. reflexivity. }
  assert (Small : (1/u)^(p-1) = / u^(p-1)).
  { rewrite <- pow_inv. replace (1/u) with (/u) by (unfold Rdiv; ring). reflexivity. }
  assert (Big : (1/u)^(2*p-1) = /u * /u^(p-1) * /u^(p-1)).
  { replace (2*p-1)%nat with ((1+(p-1))+(p-1))%nat by lia.
    rewrite !pow_add, Small, pow_1. unfold Rdiv. ring. }
  assert (R : red (u^p) + (2*INR p-2)*weight p u =
      ((shape p (1/u) - shape p 1) * (2*INR p)) * u^(p-1)).
  { unfold red, weight, shape. rewrite Pow, Big, pow1. field; repeat split; lra. }
  split.
  - unfold arcY. apply Rmult_lt_0_compat; [now apply side_pos|apply pow_lt; lra].
  - split.
    + unfold arcX, arcY, red. rewrite Pow, Small, Big.
      field; repeat split; lra.
    + rewrite R. unfold coeff, arcY, side. rewrite Small.
      pose proof (shape_gap p _ hp hk). field; repeat split; lra.
Qed.

Lemma ordered_powers p (hp : (2 <= p)%nat) :
  0 < 2^p /\ 2^p < 3^p /\ 3^p < 4^p.
Proof.
  assert (A : forall x y : R, 0 < x < y -> x^p < y^p).
  { intros x y H. rewrite <- !Rpower_pow by lra. apply Rlt_Rpower_l; [apply lt_0_INR; lia|exact H]. }
  repeat split; [apply pow_lt|apply A|apply A]; lra.
Qed.

Lemma powers_ratio p (hp : (3 <= p)%nat) : 3*2^p < 3^p.
Proof.
  induction hp as [|p h i].
  - cbn. lra.
  - cbn [pow]. pose proof (pow_lt 3 p ltac:(lra)). nra.
Qed.

Lemma red_diff x y (hy : 0 < y) (hxy : y < x) :
  red x-red y = (x-y)*(1+/(x*y)).
Proof. unfold red. field; split; lra. Qed.

Lemma determinant_pos a b c (hc : 0 < c) (b3 : 3*c < b) (ba : b < a) :
  0 < (red b-red c)*(3/4*a - 2/3*b) - (red a-red b)*(2/3*b - 1/2*c).
Proof.
  assert (bc : c < b) by lra. assert (hb : 0 < b) by lra.
  rewrite (red_diff b c hc bc), (red_diff a b hb ba).
  assert (D : (a-b)*(2/3*b-1/2*c) < (b-c)*(3/4*a-2/3*b)).
  { pose proof (Rmult_lt_compat_l a _ _ ltac:(lra) b3).
    assert (0 < b*c) by (apply Rmult_lt_0_compat; lra). nra. }
  assert (I : / (a*b) < / (b*c)).
  { apply Rinv_lt_contravar.
    - repeat apply Rmult_lt_0_compat; lra.
    - nra. }
  assert (L : 0 < (a-b)*(2/3*b-1/2*c)) by (apply Rmult_lt_0_compat; lra).
  assert (P : 0 < 1+/(a*b)).
  { pose proof (Rinv_0_lt_compat (a*b) ltac:(nra)). lra. }
  pose proof (Rmult_lt_compat_l _ _ _ P D).
  pose proof (Rmult_lt_compat_r _ _ _ (Rlt_trans _ _ _ L D) I).
  nra.
Qed.

(** Multiply each row by the positive Y coordinate when converting the
    normalized area calculation back to physical coordinates. *)
Lemma area_identity (xa ya xb yb xc yc ra rb rc wa wb wc C D:R)
   (Xa : 2*xa = ya*ra) (Xb : 2*xb = yb*rb) (Xc : 2*xc = yc*rc)
   (Ca : C = ya*(ra+D*wa)) (Cb : C = yb*(rb+D*wb)) (Cc : C = yc*(rc+D*wc)) :
  2*C*((xb-xa)*(yc-ya)-(yb-ya)*(xc-xa))
    = ya*yb*yc*D*((rb-rc)*(wa-wb)-(ra-rb)*(wb-wc)).
Proof.
  transitivity
    (C*((2*xb)*yc-(2*xc)*yb) + C*((2*xc)*ya-(2*xa)*yc)
         + C*((2*xa)*yb-(2*xb)*ya)).
  - ring.
  - rewrite Xa, Xb, Xc. rewrite Ca at 1. rewrite Cb at 1. rewrite Cc. ring.
Qed.

Theorem all_p_area_pos p (hp : (2 <= p)%nat) :
   0 < arc_area p (1/4) (1/3) (1/2).
Proof.
  destruct (Nat.eq_dec p 2) as [E|N].
  - subst p. rewrite p2_area. lra.
  - destruct (red_coords p 4 hp ltac:(lra)) as [ya [Xa Ca]].
    destruct (red_coords p 3 hp ltac:(lra)) as [yb [Xb Cb]].
    destruct (red_coords p 2 hp ltac:(lra)) as [yc [Xc Cc]].
    pose proof (lt_1_INR p hp).
    assert (L : 0 < 2*coeff p).
    { unfold coeff. apply Rmult_lt_0_compat; [lra|].
      apply Rmult_lt_0_compat; [lra|exact (numerator_pos p hp)]. }
    apply Rmult_lt_reg_l with (2*coeff p); [exact L|].
    rewrite Rmult_0_r. unfold arc_area.
    rewrite (area_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ Xa Xb Xc Ca Cb Cc).
    apply Rmult_lt_0_compat.
    + apply Rmult_lt_0_compat; [|lra]. apply Rmult_lt_0_compat; [|exact yc].
      exact (Rmult_lt_0_compat _ _ ya yb).
    + unfold weight. replace (1-1/4) with (3/4) by lra.
      replace (1-1/3) with (2/3) by lra. replace (1-1/2) with (1/2) by lra.
      destruct (ordered_powers p hp) as [c [_ ba]].
      exact (determinant_pos _ _ _ c (powers_ratio p ltac:(lia)) ba).
Qed.

Theorem all_p_noncollinear p (hp : (2 <= p)%nat) :
  exists k l m, 1/4 <= k < l /\ l < m <= 1/2 /\ arc_area p k l m <> 0.
Proof.
  exists (1/4), (1/3), (1/2).
  pose proof (all_p_area_pos p hp). repeat split; lra.
Qed.
