(** Quantitative control at the endpoint of the last straight run.
    Write f-1=x*w. By waiting we can make f-1 and w both O(h^2)
    even when no uniform bound was available before the wait. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export StereoDef JetBounds.
Local Open Scope R_scope.

Lemma sm_plus_one j a f (hf:Small j a (fun x=>f x-1)) :
    Small j (a+1) f.
Proof.
  pose proof (sm_sum j a 1 _ _ hf (small_constant j 1 1 ltac:(rewrite Rabs_R1;lra))) as sm.
  cbn beta in sm.
  replace (fun x=> f x - 1 + 1) with f in sm by
    (apply functional_extensionality;intro x;ring). exact sm.
Qed.

Lemma stereo_pow_bound h p (hh:0<h<=1) (hp:(2<=p)%nat) :
    h^(2*p)<=h^2.
Proof.
  replace (2*p)%nat with (2+(2*p-2))%nat by lia.
  rewrite pow_add.
  assert (h1:forall k:nat,h^k<=1) by (induction k; simpl; nra).
  specialize (h1 (2*p-2)%nat). nra.
Qed.

Lemma sm_scaled_power j p h (hp:(2<=p)%nat) (hh:0<h<=1) :
    Small j ((INR j+1)^(2*p)*h^2) (fun x=>(h*x)^(2*p)).
Proof.
  assert (c:Small j (h^2) (fun _=>h^(2*p))).
  { apply small_constant. rewrite Rabs_right by (apply Rle_ge,pow_le;lra).
    now apply stereo_pow_bound. }
  pose proof (sm_weight j (2*p) (h^2) _ ltac:(nra) c) as hpow.
  replace (fun x=>(h*x)^(2*p)) with (fun x=>x^(2*p)*h^(2*p))
    by (apply functional_extensionality;intro x;rewrite Rpow_mult_distr;ring).
  exact hpow.
Qed.

Lemma sm_amp p (hp:(2<=p)%nat) j :
  exists K:R,0<K /\ forall h f, 0<h<=1 -> Small j (h^2) (fun x=>f x-1) ->
    Small j (K*h^2) (fun x=>amp p h f x-1).
Proof.
  set (P:=(INR j+1)^(2*p)).
  assert (pn:0<P) by (apply pow_lt;pose proof (pos_INR j);lra).
  destruct (sm_recip j (1+P) 1 ltac:(lra) Rlt_0_1) as [D [hd rec]].
  exists (2^j*(1+P)*D). split; [repeat apply Rmult_lt_0_compat; try apply pow_lt; lra|].
  intros h f hh hf.
  set (q:=fun x:R=>(h*x)^(2*p)).
  assert (hq:Small j (P*h^2) q) by (apply sm_scaled_power;assumption).
  assert (pos:forall x,1<=1+q x).
  { intro x. unfold q. rewrite Nat.mul_comm,pow_mult.
    pose proof (pow2_ge_0 ((h*x)^p)). lra. }
  assert (sm:Small j D (fun x=> /(1+q x))).
  { apply rec; [|intros;apply pos].
    apply (sm_sum j 1 P (fun _=>1) q).
    - apply small_constant. rewrite Rabs_R1. lra.
    - apply (small_increase _ _ _ _ hq). assert (h^2<=1) by nra. nra. }
  pose proof (sm_prod _ _ _ _ _ (sm_diff _ _ _ _ _ hf hq) sm) as out.
  replace (fun x=>amp p h f x-1) with
      (fun x=>(f x-1-q x)* /(1+q x)).
  - replace (2^j*(1+P)*D*h^2) with (2^j*(h^2+P*h^2)*D) by ring. exact out.
  - apply functional_extensionality. intro x. unfold amp. fold (q x).
    specialize (pos x). field;lra.
Qed.

Lemma sm_radius p (hp:(2<=p)%nat) j h f (hh:0<h<=1/2)
    (hf:Small j (h^2) (fun x=>f x-1)) :
    Small j 2 f /\ (forall x,0<=x<=1 -> 1/2<=f x) /\
    Small j 4 (fun x=>(1-normalized p)*f x+(1+normalized p)).
Proof.
  assert (s:Small j 2 f) by (apply (small_increase _ _ _ _ (sm_plus_one j _ f hf));nra).
  split; [exact s|]. split.
  - intros x hx. pose proof (proj2 (sm_head _ _ _ hf x hx)).
    pose proof (Rle_abs (-(f x-1))) as hneg. rewrite Rabs_Ropp in hneg. nra.
  - pose proof (normalized_range p hp) as hv.
    pose proof (sm_scale _ _ (1-normalized p) _ s) as sc.
    assert (k:Small j 2 (fun _=>1+normalized p)) by
      (apply small_constant; apply Rabs_le; lra).
    apply (small_increase _ _ _ _ (sm_sum _ _ _ _ _ sc k)).
    rewrite Rabs_right by lra. lra.
Qed.

Lemma sm_ratio p (hp:(2<=p)%nat) j :
   exists K:R,0<K /\ forall h f w, 0<h<=1/2 ->
    Small j (h^2) (fun x=>f x-1) -> Small j (h^2) w ->
    Small j (K*h) (ratio p h f w).
Proof.
  destruct (sm_recip j 2 (1/2) ltac:(lra) ltac:(lra)) as [D [hd rec]].
  set (P:=(INR j+1)^(2*p-1)).
  assert (pn:0<P) by (apply pow_lt;pose proof (pos_INR j);lra).
  exists (2^j*(2+P*4)*D/2). split.
  - apply Rdiv_lt_0_compat; [repeat apply Rmult_lt_0_compat;try apply pow_lt;lra|lra].
  - intros h f w hh hf hw.
    destruct (sm_radius p hp j h f hh hf) as [sf [pf rest]].
    pose proof (rec f sf pf) as invf.
    pose proof (sm_weight j (2*p-1) 4 _ ltac:(lra) rest) as br.
    assert (b:Small j (h^2*(P*4))
      (fun x=>h^(2*p)*x^(2*p-1)*((1-normalized p)*f x+(1+normalized p)))).
    { replace (fun x=>h^(2*p)*x^(2*p-1)*((1-normalized p)*f x+(1+normalized p)))
        with (fun x=>h^(2*p)*(x^(2*p-1)*((1-normalized p)*f x+(1+normalized p))))
        by (apply functional_extensionality;intro x;ring).
      apply (small_increase _ _ _ _ (sm_scale _ _ (h^(2*p)) _ br)). fold P.
      apply Rmult_le_compat_r; [lra|]. rewrite Rabs_right by (apply Rle_ge,pow_le;lra).
      apply stereo_pow_bound; [lra|exact hp]. }
    assert (a:Small j (2*h^2) (fun x=>(1+normalized p)*w x)).
    { apply (small_increase _ _ _ _ (sm_scale _ _ (1+normalized p) _ hw)).
      apply Rmult_le_compat_r; [nra|]. pose proof (normalized_range p hp).
      apply Rabs_le; lra. }
    pose proof (sm_scale _ _ (/(2*h)) _ (sm_prod _ _ _ _ _ (sm_diff _ _ _ _ _ a b) invf)) as H.
    cbn beta in H. rewrite Rabs_right in H by (left;apply Rinv_0_lt_compat;lra).
    replace (/ (2*h)*(2^j*(2*h^2+h^2*(P*4))*D)) with (2^j*(2+P*4)*D/2*h)
      in H by (field;lra).
    unfold ratio. eapply eq_ind_r; [exact H|].
    apply functional_extensionality. intro x. unfold Rdiv. rewrite Rinv_mult. ring.
Qed.

Theorem landing_bounds p (hp:(2<=p)%nat) j delta (hd:0<delta) :
  exists H,0<H<=1/2 /\ forall h f w,0<h<=H ->
    Small j (h^2) (fun x=>f x-1) -> Small j (h^2) w ->
    Small j delta (fun x=>amp p h f x-1) /\ Small j delta (ratio p h f w).
Proof.
  destruct (sm_ratio p hp j) as [R [hr r]].
  destruct (sm_amp p hp j) as [A [ha a]].
  set (H:=Rmin (1/2) (delta/(A+R))).
  assert (hh:0<H<=1/2 /\ H<=delta/(A+R)).
  { assert (0<delta/(A+R)) by (apply Rdiv_lt_0_compat;lra).
    unfold H,Rmin. destruct Rle_dec;split;[split| |split|];lra. }
  exists H. split; [exact (proj1 hh)|]. intros h f w h0 hf hw.
  assert (t:h*(A+R)<=delta).
  { replace delta with (delta/(A+R)*(A+R)) at 1 by (field;lra).
    apply Rmult_le_compat_r; lra. }
  split.
  - apply (small_increase _ _ _ _ (a h f ltac:(lra) hf)).
    assert (h^2<=h) by nra. nra.
  - apply (small_increase _ _ _ _ (r h f w ltac:(lra) hf hw)). nra.
Qed.
