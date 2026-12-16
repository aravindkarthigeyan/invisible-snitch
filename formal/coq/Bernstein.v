(** Uniform polynomial approximation on an arbitrary real interval
    [-M,M]. Evaluate a Bernstein polynomial by recursive interpolation,
    without binomial coefficients. The estimate for a quadratic envelope
    includes the exact variance n p (1-p) of the sampling index. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export DensityDef.
Local Open Scope R_scope.

Fixpoint bernstein (n:nat) (p a:R) (f:R->R) :=
  match n with
  | O => f a
  | S k => (1-p)*bernstein k p a f+p*bernstein k p (a+1) f
  end.

Lemma bernstein_poly n (p:R->R) (P:Poly (fun _ x _=>p x)) a f :
    Poly (fun _ x _=>bernstein n (p x) a f).
Proof.
  revert a. induction n; intro a.
  - exact (pk (f a)).
  - cbn [bernstein]. apply padd;apply pmul;try apply IHn;[apply pminus;[apply pk|]|];exact P.
Qed.

Lemma bernstein_envelope n p a f c E D z
    (hp:0<=p<=1)
    (bound:forall t,a<=t<=a+INR n -> Rabs (f t-c)<=E+D*(t-z)^2) :
    Rabs (bernstein n p a f-c)<=E+D*((a+INR n*p-z)^2+INR n*p*(1-p)).
Proof.
  revert a bound. induction n as [|n ih];intros a bound.
  - change (INR O) with 0 in *. cbn [bernstein]. specialize (bound a ltac:(lra)). lra.
  - rewrite S_INR in bound|-*. cbn [bernstein].
    pose proof (ih a (fun t ht=>bound t ltac:(lra))) as left.
    pose proof (ih (a+1) (fun t ht=>bound t ltac:(lra))) as right.
    replace ((1-p)*bernstein n p a f+p*bernstein n p (a+1) f-c)
      with ((1-p)*(bernstein n p a f-c)+p*(bernstein n p (a+1) f-c)) by ring.
    eapply Rle_trans;[apply Rabs_triang|].
    rewrite !Rabs_mult,(Rabs_right (1-p)),(Rabs_right p) by lra.
    eapply Rle_trans;[exact (Rplus_le_compat _ _ _ _
      (Rmult_le_compat_l (1-p) _ _ ltac:(lra) left)
      (Rmult_le_compat_l p _ _ ltac:(lra) right))|].
    right; ring.
Qed.

Lemma continuous_quadratic M B f
    (hf:forall x,Rabs x<=M -> continuity_pt f x /\ Rabs (f x)<=B)
    e (pe:0<e) :
    exists C,0<C /\ forall x y,Rabs x<=M -> Rabs y<=M ->
      Rabs (f x-f y)<=e+C*(x-y)^2.
Proof.
  assert (cont:forall x,-M<=x<=M -> continuity_pt f x)
    by (intros x hx;exact (proj1 (hf x (Rabs_le _ _ hx)))).
  destruct (Heine f _ (compact_P3 (-M) M) cont (mkposreal e pe)) as [[d pd] uniform].
  cbn in uniform.
  set (C:=(1+2*Rabs B)/d^2).
  pose proof (Rabs_pos B) as pb.
  assert (pc:0<C) by (apply Rdiv_lt_0_compat;nra).
  exists C. split;[exact pc|]. intros x y hx hy.
  destruct (Rlt_dec (Rabs (x-y)) d) as [close|far].
  - assert (range:forall z,Rabs z<=M -> -M<=z<=M).
    { intros z hz. pose proof (Rle_abs z). pose proof (Rle_abs (-z)).
      rewrite Rabs_Ropp in H0. lra. }
    pose proof (uniform x y (range _ hx) (range _ hy) close).
    assert (pos:0<=C*(x-y)^2) by (apply Rmult_le_pos;[lra|apply pow2_ge_0]). lra.
  - replace (f x-f y) with (f x + -f y) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_Ropp.
    pose proof (proj2 (hf _ hx)). pose proof (proj2 (hf _ hy)).
    assert (dist:d^2<=(x-y)^2).
    { pose proof (Rsqr_abs (x-y)). unfold Rsqr in H1. nra. }
    pose proof (Rmult_le_compat_l C _ _ (Rlt_le _ _ pc) dist) as est.
    replace (C*d^2) with (1+2*Rabs B) in est by (unfold C;field;lra).
    pose proof (Rle_abs B). lra.
Qed.

Theorem bernstein_approximation M B f (pm:0<M)
    (hf:forall x,Rabs x<=M -> continuity_pt f x /\ Rabs (f x)<=B)
    e (pe:0<e) :
    exists g,Poly (fun _ x _=>g x) /\
      forall x,Rabs x<=M -> Rabs (f x-g x)<=e.
Proof.
  destruct (continuous_quadratic M B f hf (e/2) ltac:(lra)) as (C & pc & bound).
  set (A:=C*(2*M)^2).
  assert (pa:0<A) by (apply Rmult_lt_0_compat;[exact pc|apply pow_lt;lra]).
  destruct (archimed_cor1 (e/2/A) ltac:(apply Rdiv_lt_0_compat;lra)) as (n & small & pn).
  set (N:=INR n) in *.
  assert (pN:0<N) by (apply lt_0_INR;exact pn).
  assert (size:A*/N<=e/2).
  { pose proof (Rmult_lt_compat_l A _ _ pa small) as less.
    replace (A*(e/2/A)) with (e/2) in less by (field;lra). lra. }
  set (p:=fun x=>(x+M)/(2*M)).
  set (q:=2*M/N). set (v:=fun t=>q*t-M).
  assert (pq:0<q) by (apply Rdiv_lt_0_compat;lra).
  assert (qn:q*N=2*M) by (unfold q;field;lra).
  assert (poly:Poly (fun _ x _=>p x)).
  { unfold p,Rdiv. apply pmul;[apply padd;[apply px|apply pk]|apply pk]. }
  exists (fun x=>bernstein n (p x) 0 (fun t=>f (v t))). split.
  - apply bernstein_poly;exact poly.
  - intros x hx.
    assert (hp:0<=p x<=1).
    { assert (eq:p x*(2*M)=x+M) by (unfold p;field;lra).
      pose proof (Rle_abs x). pose proof (Rle_abs (-x)). rewrite Rabs_Ropp in H0. nra. }
    assert (ex:q*(N*p x)=x+M) by (unfold q,p;field;lra).
    assert (test:forall t,0<=t<=0+N ->
       Rabs (f (v t)-f x)<=e/2+C*q^2*(t-N*p x)^2).
    { intros t ht.
      assert (range:Rabs (v t)<=M) by (apply Rabs_le;unfold v;split;nra).
      specialize (bound (v t) x range hx).
      replace (v t-x) with (q*(t-N*p x)) in bound by (unfold v;nra).
      rewrite Rpow_mult_distr in bound. lra. }
    pose proof (bernstein_envelope n (p x) 0 (fun t=>f (v t)) (f x)
      (e/2) (C*q^2) (N*p x) hp test) as approx.
    fold N in approx. rewrite Rplus_0_l,Rminus_diag in approx.
    rewrite Rabs_minus_sym. eapply Rle_trans;[exact approx|].
    replace (C*q^2*(0^2+N*p x*(1-p x))) with ((A*/N)*(p x*(1-p x)))
      by (unfold A,q;field;lra).
    assert (pos:0<=A*/N) by (apply Rmult_le_pos;[lra|apply Rlt_le,Rinv_0_lt_compat;lra]).
    pose proof (Rmult_le_compat_l _ _ _ pos (Rle_trans _ _ _ 
      (Rmult_le_compat_l (p x) (1-p x) 1 ltac:(lra) ltac:(lra)) ltac:(rewrite Rmult_1_r;exact (proj2 hp)))).
    lra.
Qed.
