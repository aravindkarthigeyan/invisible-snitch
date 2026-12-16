(** Stability under small errors in both the target dynamics and the
    implemented step. The tolerance depends on the target Lipschitz
    bound and duration, independently of any splitting constants. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export HamIteration.
Local Open Scope R_scope.

Lemma time_mesh T b (pt:0<T) (pb:0<b) :
    exists h n,0<h<=b /\ (0<n)%nat /\ INR n*h=T.
Proof.
  destruct (archimed_cor1 (b/T) ltac:(apply Rdiv_lt_0_compat;assumption)) as (n & h & pn).
  pose proof (lt_0_INR _ pn) as pi. exists (T/INR n),n. split.
  - split;[apply Rdiv_lt_0_compat;assumption|].
    pose proof (Rmult_lt_compat_l _ _ _ pt h). replace (T*(b/T)) with b in H by (field;lra).
    unfold Rdiv; lra.
  - split;[exact pn|]. field;lra.
Qed.

Lemma uniform_tolerance K T e (pk:1<=K) (pt:0<T) (pe:0<e) :
    exists r,0<r<=1 /\ (exp (K*T)-1)*(3*r)<=1 /\ (exp (K*T)-1)*(3*r)<=e.
Proof.
  set (a:=exp (K*T)-1).
  assert (pa:0<a) by (unfold a; pose proof (exp_ineq1 (K*T) ltac:(nra));nra).
  set (r:=Rmin 1 (Rmin 1 e/(3*a))).
  assert (pr:0<r) by
    (apply Rmin_pos;[lra|apply Rdiv_lt_0_compat;[apply Rmin_pos|];lra]).
  assert (b:a*(3*r)<=Rmin 1 e).
  { replace (a*(3*r)) with ((3*a)*r) by ring.
    eapply Rle_trans;[apply Rmult_le_compat_l;[lra|apply Rmin_r]|].
    right;field;lra. }
  exists r. split; [split;[exact pr|apply Rmin_l]|].
  split; eapply Rle_trans; [exact b|apply Rmin_l|exact b|apply Rmin_r].
Qed.

Theorem integrate_stability {I:Type}
    (F G:R->R->(I->R)->I->R) (Z D:R->I->R) M K T r
    (ctrl:step_control F T (M+1) K) (pk:1<=K) (pr:0<=r<=1)
    (box:forall t,0<=t<=T -> state_bound M (Z t))
    (der:forall i t,0<=t<=T -> derivable_pt_lim (fun s=>Z s i) t (D t i))
    (ref:forall t,0<=t<=T -> state_near r (D t) (F t 0 (Z t)))
    h n (ph:0<h<=1) (fine:(K+1)*h<=r) (endpt:INR n*h<=T)
    (size:(exp (K*T)-1)*(3*r)<=1)
    (impl:forall t z,0<=t<=T -> state_bound (M+1) z ->
      state_near r (G t h z) (F t h z)) :
    state_near ((exp (K*(INR n*h))-1)*(3*r))
      (integrate_steps G h n (Z 0)) (Z (INR n*h)).
Proof.
  induction n as [|n ih].
  - intro i. change (INR O) with 0. rewrite Rmult_0_l,Rmult_0_r,exp_0.
    cbn [integrate_steps]. rewrite !Rminus_diag,Rabs_R0. lra.
  - rewrite S_INR in endpt|-*.
    replace ((INR n+1)*h) with (INR n*h+h) by ring.
    set (t:=INR n*h).
    assert (pt:0<=t) by (apply Rmult_le_pos;[apply pos_INR|lra]).
    assert (ptt:t+h<=T) by (unfold t;lra).
    assert (p:1<=exp (K*t)).
    { rewrite <-exp_0. destruct (Req_dec (K*t) 0) as [->|ne];[lra|].
      left;apply exp_increasing;nra. }
    assert (bd:0<=(exp (K*t)-1)*(3*r)<=1).
    { split;[nra|]. eapply Rle_trans;[|exact size].
      apply Rmult_le_compat_r;[lra|].
      pose proof (exp_increasing (K*t) (K*T) ltac:(nra)). lra. }
    set (w:=integrate_steps G h n (Z 0)).
    assert (close:state_near ((exp (K*t)-1)*(3*r)) w (Z t))
      by (apply ih;unfold t in *;lra).
    assert (bw:state_bound (M+1) w).
    { intro i. specialize (close i). specialize (box t ltac:(lra) i).
      replace (w i) with ((w i-Z t i)+Z t i) by ring.
      eapply Rle_trans;[apply Rabs_triang|]. lra. }
    intro i.
    pose proof (integrate_one F Z D M K T r ctrl pk pr box der ref t h _ w pt ph ptt bd close i) as step.
    pose proof (impl t w ltac:(lra) bw i) as pert.
    change (Rabs (w i+h*G t h w i-Z (t+h) i)<=(exp (K*(t+h))-1)*(3*r)).
    replace (w i+h*G t h w i-Z (t+h) i) with
      ((w i+h*F t h w i-Z (t+h) i)+h*(G t h w i-F t h w i)) by ring.
    eapply Rle_trans;[apply Rabs_triang|].
    rewrite Rabs_mult,(Rabs_right h) by lra.
    rewrite (Rmult_plus_distr_l K t h),exp_plus.
    pose proof (exp_ineq1 (K*h) ltac:(nra)) as ex.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (exp_pos (K*t))) (Rlt_le _ _ ex)) as aux.
    pose proof (Rmult_le_compat_r (3*r) _ _ ltac:(lra) aux).
    pose proof (Rmult_le_compat_l (K*h) _ _ ltac:(nra) fine).
    assert (hr:0<=h*((K-1)*r)) by (repeat apply Rmult_le_pos;lra).
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (proj1 ph)) pert). lra.
Qed.
