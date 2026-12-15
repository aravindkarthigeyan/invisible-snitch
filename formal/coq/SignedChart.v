(** Signed landing coordinates for a straight run. Off the axis both
    components can be recovered from A and k, with one transverse sign.
    The reconstruction uses the pth powers of positive quantities. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import ChartMotion ChartInverse Curved Model.
Local Open Scope R_scope.

Definition signY (y:R) := if Rlt_dec y 0 then -1 else 1.
Definition scaleY (p:nat) (x y:R) :=
  Rpower (Rabs y) (1/INR p) * Rpower (length x y+x) (normalized p).
Definition straightB (p:nat) (x y:R) := x+normalized p*length x y.

Lemma signY_sq y : signY y * signY y = 1.
Proof. unfold signY. destruct Rlt_dec; ring. Qed.

Lemma signY_abs y : signY y * Rabs y = y.
Proof.
  unfold signY. destruct Rlt_dec.
  - rewrite Rabs_left by lra. ring.
  - rewrite Rabs_right by lra. ring.
Qed.

Lemma chart_B p (hp:(2<=p)%nat) s k (hs:0<s) (hk:0<k) :
    straightB p (cx p s k) (cy p s k) = s*F p k.
Proof.
  unfold straightB. rewrite chart_length by assumption.
  pose proof (lt_1_INR p hp). unfold normalized, cx, F. field. lra.
Qed.

Lemma off_axis_length x y (hy:y<>0) :
    0<length x y+x /\ (length x y+x)*(length x y-x)=y*y.
Proof.
  unfold length, length2. pose proof (sqrt_def (x*x+y*y) ltac:(nra)).
  pose proof (sqrt_pos (x*x+y*y)). split; nra.
Qed.

Lemma scaleY_pos p x y : 0<scaleY p x y.
Proof. unfold scaleY, Rpower. apply Rmult_lt_0_compat; apply exp_pos. Qed.

Lemma scaleY_power p (hp:(2<=p)%nat) x y (hy:y<>0) :
    (scaleY p x y)^p = Rabs y * (length x y+x)^(p-1).
Proof.
  pose proof (lt_1_INR p hp). pose proof (proj1 (off_axis_length x y hy)).
  pose proof (Rabs_pos_lt y hy). unfold scaleY. rewrite Rpow_mult_distr.
  rewrite <- (Rpower_pow p (Rpower (Rabs y) (1/INR p)) ltac:(apply exp_pos)),
    <- (Rpower_pow p (Rpower (length x y+x) (normalized p)) ltac:(apply exp_pos)), !Rpower_mult.
  replace (1/INR p * INR p) with 1 by (field;lra).
  replace (normalized p * INR p) with (INR (p-1)) by
      (unfold normalized; rewrite minus_INR by lia; replace (INR 1) with 1 by reflexivity; field; lra).
  rewrite Rpower_1,Rpower_pow by assumption. reflexivity.
Qed.

Lemma landing_k_power p (hp:(2<=p)%nat) x y (hy:y<>0) :
    (length x y+x)*(scaleY p x y/(length x y+x))^p=Rabs y.
Proof.
  pose proof (proj1 (off_axis_length x y hy)) as hr.
  unfold Rdiv. rewrite Rpow_mult_distr, pow_inv by lra.
  rewrite (scaleY_power p hp x y hy).
  set (r:=length x y+x).
  replace (r^p) with (r*r^(p-1)) by
    (replace p with (S (p-1)) at 2 by lia; reflexivity).
  field. pose proof (pow_lt r (p-1) hr). unfold r in *. split; lra.
Qed.

Lemma initial_chart p (hp:(2<=p)%nat) x y (hy:y<>0) :
  0<scaleY p x y /\
  exists k:R, 0<k /\ cx p (scaleY p x y) k=x /\
    signY y * cy p (scaleY p x y) k=y /\
    scaleY p x y * F p k = straightB p x y.
Proof.
  pose proof (scaleY_pos p x y) as hs. split; [exact hs|].
  destruct (off_axis_length x y hy) as [hr hr2].
  pose proof (landing_k_power p hp x y hy) as h.
  set (s:=scaleY p x y) in *.
  set (r:=length x y+x) in *.
  set (k:=s/r) in *.
  assert (hk:0<k) by (unfold k;apply Rdiv_lt_0_compat; assumption).
  assert (e:r*k=s) by (unfold k;field;lra).
  assert (ey:cy p s k=Rabs y).
  { unfold cy. rewrite <- e, Rmult_assoc.
    replace (k*k^(p-1)) with (k^p) by
      (replace p with (S (p-1)) at 1 by lia; reflexivity).
    exact h. }
  assert (ex:cx p s k=x).
  { assert (e2:s*k^(2*p-1)=length x y-x).
    { apply (Rmult_eq_reg_l r); [|lra]. rewrite hr2.
      replace (r*(s*k^(2*p-1))) with (r*r*(k*k^(2*p-1))) by (rewrite <- e;ring).
      replace (k*k^(2*p-1)) with (k^(p+p)) by
         (replace (p+p)%nat with (S (2*p-1)) by lia; reflexivity).
      rewrite pow_add.
      replace (r*r*(k^p*k^p)) with (r*k^p*(r*k^p)) by ring.
      rewrite h. symmetry. exact (Rsqr_abs y). }
    unfold cx. replace (s*(1/k-k^(2*p-1))/2) with
      ((r-s*k^(2*p-1))/2) by (rewrite <- e;field;lra).
    rewrite e2. unfold r. field. }
  exists k. split; [exact hk|]. split; [exact ex|]. split.
  - rewrite ey. apply signY_abs.
  - rewrite <- (chart_B p hp s k hs hk), ex, ey.
    unfold straightB, length, length2. pose proof (Rsqr_abs y) as abs2. unfold Rsqr in abs2. rewrite <- abs2. reflexivity.
Qed.
