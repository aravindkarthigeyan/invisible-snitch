(** Identify the negative-b chart (1) with the output of the actual
    straight-run solution (2). Off the axis the algebra in fact holds
    for any b and any positive solution K of the chart equation. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export BackDef.
Local Open Scope R_scope.

Lemma positive_root_cancel n x (hn:0<INR n) (hx:0<x) :
    Rpower (x^n) (1/INR n)=x.
Proof.
  rewrite <- Rpower_pow by exact hx. rewrite Rpower_mult.
  replace (INR n*(1/INR n)) with 1 by (field;lra).
  exact (Rpower_1 _ hx).
Qed.

(** With n=2p-1 write A=q^n. The unsigned G is then q^p. *)
Lemma back_scale p (hp:(2<=p)%nat) x y (hy:y<>0) :
    exists q, 0<q /\ q^(2*p-1)=scaleY p x y /\
                       backG p x y=signY y*q^p.
Proof.
  set (n:=(2*p-1)%nat).
  assert (hn:0<INR n) by (apply lt_0_INR;unfold n;lia).
  pose proof (scaleY_pos p x y) as hs.
  pose proof (Rabs_pos_lt y hy) as ha.
  pose proof (proj1 (off_axis_length x y hy)) as hb.
  set (q:=Rpower (scaleY p x y) (1/INR n)).
  assert (hq:0<q) by apply exp_pos.
  assert (eq:q^n=scaleY p x y).
  { rewrite <- (Rpower_pow n q hq). unfold q. rewrite Rpower_mult.
    replace (1/INR n * INR n) with 1 by (field;lra). apply Rpower_1;exact hs. }
  set (g:=Rpower (Rabs y) (1/INR n)*Rpower (length x y+x) (INR (p-1)/INR n)).
  assert (hg:0<g) by (unfold g;apply Rmult_lt_0_compat;apply exp_pos).
  assert (eg:g^n=(q^p)^n).
  { rewrite <- pow_mult, Nat.mul_comm, pow_mult, eq, (scaleY_power p hp x y hy).
    unfold g. rewrite Rpow_mult_distr.
    rewrite <- (Rpower_pow n (Rpower (Rabs y) (1/INR n)) ltac:(apply exp_pos)),
       <- (Rpower_pow n (Rpower (length x y+x) (INR (p-1)/INR n)) ltac:(apply exp_pos)),
       !Rpower_mult.
    replace (1/INR n * INR n) with 1 by (field;lra).
    replace (INR (p-1)/INR n * INR n) with (INR (p-1)) by (field;lra).
    now rewrite Rpower_1, Rpower_pow by assumption. }
  assert (ge:g=q^p).
  { rewrite <- (positive_root_cancel n g hn hg), eg.
    apply positive_root_cancel; [assumption|apply pow_lt;assumption]. }
  exists q. split; [exact hq|]. split; [exact eq|].
  unfold backG. rewrite Rmult_assoc. now rewrite <-ge.
Qed.

Lemma back_scales p (hp:(2<=p)%nat) q A s G
    (ha:q^(2*p-1)=A) (hs:s*s=1) (hg:G=s*q^p) :
    G^2=A*q /\ s*A=G*q^(p-1).
Proof.
  rewrite hg,<-ha. split.
  - replace ((s*q^p)^2) with (s*s*(q^p*q^p)) by ring. rewrite hs, Rmult_1_l.
    rewrite <- pow_add. replace (p+p)%nat with (S (2*p-1)) by lia.
    cbn [pow]. ring.
  - rewrite Rmult_assoc, <-pow_add.
    replace (p+(p-1))%nat with (2*p-1)%nat by lia. reflexivity.
Qed.

Lemma back_ratio_power K q n :
    (K/q)^n = K^n / q^n.
Proof. unfold Rdiv. rewrite Rpow_mult_distr, pow_inv. reflexivity. Qed.

Lemma back_transform p (hp:(2<=p)%nat) b K q A G
    (hq:0<q) (ha:q^(2*p-1)=A) (h1:G^2=A*q) (hk:0<K)
    (he:(1-normalized p)*K^(2*p-1+1)+2*b*K=(1+normalized p)*G^2) :
    Finv p (b/A)=K/q.
Proof.
  assert (ap:0<A) by (rewrite <-ha;apply pow_lt;exact hq).
  pose proof (F_p_lower p hp).
  assert (eq:(1-normalized p)*K^(2*p-1+1)+2*(A*F p (K/q))*K=(1+normalized p)*G^2).
  { unfold normalized,F. rewrite h1,back_ratio_power,ha,pow_add.
    replace (K^1) with K by ring. field;lra. }
  assert (fb:b/A=F p (K/q)).
  { assert (eb:b=A*F p (K/q)) by (apply (Rmult_eq_reg_r K);lra).
    rewrite eb. field;lra. }
  rewrite fb. apply Finv_left; [exact hp|apply Rdiv_lt_0_compat;assumption].
Qed.

Lemma back_offset p (hp:(2<=p)%nat) b K q A s G
    (hq:0<q) (ha:q^(2*p-1)=A) (hs:s*s=1) (hg:G=s*q^p) (hk:0<K)
    (he:(1-normalized p)*K^(2*p-1+1)+2*b*K=(1+normalized p)*G^2) :
    chart_offset p s A b=backPoint p G K.
Proof.
  assert (ap:0<A) by (rewrite <-ha;apply pow_lt;exact hq).
  destruct (back_scales p hp q A s G ha hs hg) as [h1 h2].
  unfold chart_offset,backPoint,cx,cy.
  rewrite (back_transform p hp b K q A G hq ha h1 hk he).
  f_equal.
  - rewrite back_ratio_power,ha,h1. field;lra.
  - rewrite <-Rmult_assoc,h2,back_ratio_power. field.
    now apply pow_nonzero; lra.
Qed.

Theorem back_chart p (hp:(2<=p)%nat) x y T K (hy:y<>0) (hk:0<K)
    (he:(1-normalized p)*K^(2*p-1+1)+2*remainingB p x y T*K=
        (1+normalized p)*(backG p x y)^2) :
    runEnd p T (x,y)=backPoint p (backG p x y) K.
Proof.
  unfold runEnd. cbn [fst snd]. destruct (Req_EM_T y 0); [contradiction|].
  destruct (back_scale p hp x y hy) as [q [hq [ha hg]]].
  exact (back_offset p hp _ _ _ _ _ _ hq ha (signY_sq y) hg hk he).
Qed.
