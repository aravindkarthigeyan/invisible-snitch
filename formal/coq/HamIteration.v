(** Finite-time control of a splitting scheme, including simultaneous
    tracking of positions and tangent vectors. Coordinates of the state
    may be indexed by any type. A small uniform defect of the reference
    velocity is allowed. The induction controls exit from the larger box. *)
From Coq Require Import Reals Psatz Field.
Local Open Scope R_scope.

Section Error.
Context {I:Type}.
Definition state_bound (M:R) (z:I->R) := forall i,Rabs (z i)<=M.
Definition state_near (r:R) (z w:I->R) := forall i,Rabs (z i-w i)<=r.

Definition step_control (F:R->R->(I->R)->I->R) T M K :=
  (forall t h z,0<=t<=T -> Rabs h<=1 -> state_bound M z -> state_bound K (F t h z)) /\
  (forall t s h k z w d,0<=t<=T -> 0<=s<=T -> Rabs h<=1 -> Rabs k<=1 ->
    state_bound M z -> state_bound M w -> Rabs (t-s)<=d -> Rabs (h-k)<=d ->
    state_near d z w -> state_near (K*d) (F t h z) (F s k w)).

Fixpoint integrate_steps (F:R->R->(I->R)->I->R) (h:R) (n:nat) (z:I->R) :=
  match n with
  | O => z
  | S m => let w:=integrate_steps F h m z in fun i=>w i+h*F (INR m*h) h w i
  end.

Variables (F:R->R->(I->R)->I->R) (Z D:R->I->R) (M K T r:R).
Hypotheses (ctrl:step_control F T (M+1) K) (pk:1<=K) (pr:0<=r<=1)
   (box:forall t,0<=t<=T -> state_bound M (Z t))
   (der:forall i t,0<=t<=T -> derivable_pt_lim (fun s=>Z s i) t (D t i))
   (ref:forall t,0<=t<=T -> state_near r (D t) (F t 0 (Z t))).

Lemma reference_move t s (pt:0<=t) (le:t<=s) (st:s<=T) :
    state_near ((K+1)*(s-t)) (Z s) (Z t).
Proof.
  intro i. destruct le as [lt|<-].
  - destruct (MVT_cor2 (fun a=>Z a i) (fun a=>D a i) t s lt
           (fun a ha=>der i a ltac:(lra))) as (u & eq & hu).
    pose proof (ref u ltac:(lra) i) as dif.
    assert (bd:state_bound (M+1) (Z u)) by
      (intro j; specialize (box u ltac:(lra) j);lra).
    pose proof (proj1 ctrl u 0 (Z u) ltac:(lra) ltac:(rewrite Rabs_R0;lra) bd i) as val.
    rewrite eq,Rabs_mult. rewrite (Rabs_right (s-t)) by lra.
    apply Rmult_le_compat_r;[lra|].
    replace (D u i) with ((D u i-F u 0 (Z u) i)+F u 0 (Z u) i) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. lra.
  - rewrite !Rminus_diag,Rabs_R0. lra.
Qed.

Lemma integrate_one t h b w (pt:0<=t) (ph:0<h<=1) (st:t+h<=T)
    (small:0<=b<=1) (close:state_near b w (Z t)) :
    state_near ((1+K*h)*b+h*(r+K*(K+1)*h))
       (fun i=>w i+h*F t h w i) (Z (t+h)).
Proof.
  intro i.
  destruct (MVT_cor2 (fun a=>Z a i) (fun a=>D a i) t (t+h) ltac:(lra)
           (fun a ha=>der i a ltac:(lra))) as (u & eq & hu).
  assert (bw:state_bound (M+1) w).
  { intro j. specialize (close j). specialize (box t ltac:(lra) j).
    replace (w j) with ((w j-Z t j)+Z t j) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. lra. }
  assert (bu:state_bound (M+1) (Z u)) by
    (intro j;specialize (box u ltac:(lra) j);lra).
  assert (near:state_near (b+(K+1)*h) w (Z u)).
  { intro j. pose proof (reference_move t u pt ltac:(lra) ltac:(lra) j) as dif.
    specialize (close j).
    replace (w j-Z u j) with ((w j-Z t j)+ -(Z u j-Z t j)) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_Ropp. nra. }
  pose proof (proj2 ctrl t u h 0 w (Z u) (b+(K+1)*h) ltac:(lra) ltac:(lra)
    ltac:(rewrite Rabs_right;lra) ltac:(rewrite Rabs_R0;lra)
    bw bu ltac:(apply Rabs_le;split;nra) ltac:(rewrite Rminus_0_r,Rabs_right;nra) near i) as dist.
  pose proof (ref u ltac:(lra) i) as dif.
  specialize (close i).
  replace (w i+h*F t h w i-Z (t+h) i) with
    ((w i-Z t i)+h*((F t h w i-F u 0 (Z u) i)+ -(D u i-F u 0 (Z u) i))) by nra.
  eapply Rle_trans;[apply Rabs_triang|].
  rewrite Rabs_mult,(Rabs_right h) by lra.
  pose proof (Rabs_triang (F t h w i-F u 0 (Z u) i) (-(D u i-F u 0 (Z u) i))) as tri.
  rewrite Rabs_Ropp in tri. nra.
Qed.

Definition step_error h t := (exp (K*t)-1)*(r+(K+1)*h).

Theorem integrate_error h n (ph:0<h<=1) (endpt:INR n*h<=T)
    (size:step_error h T<=1) :
    state_near (step_error h (INR n*h))
      (integrate_steps F h n (Z 0)) (Z (INR n*h)).
Proof.
  induction n as [|n ih].
  - intro i. unfold step_error. change (INR O) with 0.
    rewrite Rmult_0_l,Rmult_0_r,exp_0. cbn [integrate_steps].
    rewrite !Rminus_diag,Rabs_R0. lra.
  - rewrite S_INR in endpt|-*.
    replace ((INR n+1)*h) with (INR n*h+h) by ring.
    assert (pt:0<=INR n*h) by (apply Rmult_le_pos;[apply pos_INR|lra]).
    assert (pos:0<=r+(K+1)*h) by nra.
    assert (p:1<=exp (K*(INR n*h))).
    { rewrite <-exp_0. destruct (Req_dec (K*(INR n*h)) 0) as [->|ne];[lra|].
      left;apply exp_increasing;nra. }
    assert (bd:0<=step_error h (INR n*h)<=1).
    { unfold step_error in *. split;[nra|]. eapply Rle_trans;[|exact size].
      apply Rmult_le_compat_r;[exact pos|].
      pose proof (exp_increasing (K*(INR n*h)) (K*T) ltac:(nra)). lra. }
    intro i. eapply Rle_trans; [exact (integrate_one _ _ _ _ pt ph ltac:(lra)
                  bd (ih ltac:(lra)) i)|].
    unfold step_error. rewrite (Rmult_plus_distr_l K (INR n*h) h),exp_plus.
    pose proof (exp_ineq1 (K*h) ltac:(nra)) as ex.
    pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ (exp_pos (K*(INR n*h)))) (Rlt_le _ _ ex)) as aux.
    pose proof (Rmult_le_compat_r _ _ _ pos aux). assert (hr:0<=h*((K-1)*r)) by (repeat apply Rmult_le_pos;lra). lra.
Qed.
End Error.
