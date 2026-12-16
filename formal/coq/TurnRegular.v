(** Finite derivative bounds of the normalized turn on a compact
    parameter interval, including both endpoints. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnOutput.
From Snitch Require Import ProfileLaunch RadialGlue ArcGraph Initial.
Local Open Scope R_scope.

Lemma tr_fn_sqrt j f (hf:finite_norm j f)
    (pos:forall u,0<=u<=1 -> 0<f u) :
    finite_norm j (fun u=>sqrt (f u)).
Proof.
  induction j.
  - destruct hf as [K hf]. apply compact_small_zero. intros u hu.
    exact (continuity_pt_comp _ _ _ (proj1 (sm_head _ _ _ hf u hu))
      (continuity_pt_sqrt _ (Rlt_le _ _ (pos u hu)))).
  - destruct hf as [K hf]. destruct (proj2 hf) as [d [der sm]].
    apply (launch_fn_step _ _ (fun u=> / (2*sqrt (f u))*d u)).
    + intros u hu. exact (derivable_pt_lim_comp _ _ _ _ _ (der u hu)
        (derivable_pt_lim_sqrt _ (pos u hu))).
    + apply fn_mul;[|exists K;exact sm]. apply fn_inv.
      * apply fn_mul;[apply fn_constant|apply IHj]. exists K. now apply sm_drop.
      * intros u hu. apply Rmult_lt_0_compat;[lra|apply sqrt_lt_R0,pos;assumption].
Qed.

Lemma tr_fn_Finv p (hp:(2<=p)%nat) j f (hf:finite_norm j f) :
    finite_norm j (fun u=>Finv p (f u)).
Proof.
  induction j.
  - destruct hf as [K hf]. apply compact_small_zero. intros u hu.
    exact (continuity_pt_comp _ _ _ (proj1 (sm_head _ _ _ hf u hu)) (Finv_cont p hp _)).
  - destruct hf as [K hf]. destruct (proj2 hf) as [d [der sm]].
    apply (launch_fn_step _ _ (fun u=> -1/(-DF p (Finv p (f u)))*d u)).
    + intros u hu. rewrite Rdiv_opp_r. replace (- (-1/DF p (Finv p (f u))))
        with (1/DF p (Finv p (f u))) by (unfold Rdiv;ring).
      exact (derivable_pt_lim_comp _ _ _ _ _ (der u hu) (Finv_deriv p hp _)).
    + apply fn_mul;[|exists K;exact sm]. apply launch_fn_div;[apply fn_constant| |].
      * specialize (IHj (ex_intro _ K (sm_drop _ _ _ hf))).
        apply launch_fn_opp. unfold DF. apply fn_mul;[apply fn_constant|].
        apply fn_sum;[|now apply launch_fn_pow].
        apply launch_fn_div;[apply fn_constant|now apply fn_mul|].
        intros u hu. apply Rmult_lt_0_compat;apply Finv_pos,hp.
      * intros u hu. pose proof (DF_negative p hp _ (Finv_pos p hp (f u))). lra.
Qed.

Lemma tr_fn_project p (hp:(2<=p)%nat) C S j f (hf:finite_norm j f) :
    finite_norm j (fun u=>trProject p C S (f u)).
Proof.
  pose proof (tr_fn_Finv _ hp _ _ hf) as norm.
  unfold trProject,cx,cy.
  apply fn_sum; apply fn_mul;try apply fn_constant.
  - apply launch_fn_div;[|apply fn_constant|intros;lra].
    apply fn_mul;[apply fn_constant|]. apply fn_diff;[|now apply launch_fn_pow].
    apply launch_fn_div;[apply fn_constant|exact norm|intros;apply Finv_pos,hp].
  - apply fn_mul;[apply fn_constant|now apply launch_fn_pow].
Qed.

Lemma tr_fn_output p (hp:(2<=p)%nat) c s T (inp:TurnInput p c s T)
    C S j x y (hx:finite_norm j x) (hy:finite_norm j y)
    (box:forall t,0<=t<=1 -> Rabs (x t)<=s/4 /\ Rabs (y t)<=s/4) :
    let v:=normalized p in
    finite_norm j (fun t=>trA v c s (x t) (y t)*
      trProject p C S (trU v c s T (x t) (y t))).
Proof.
  intro v.
  assert (nz:forall t,0<=t<=1 -> 0<1+x t /\ 0<trR (x t) (y t) /\
      0<trY c s (x t) (y t) /\ 0<trR (x t) (y t)+trX c s (x t) (y t)).
  { intros t ht. destruct (box t ht). now apply (tr_box _ hp _ _ _ inp). }
  assert (a:finite_norm j (fun u=>1+x u)) by (apply fn_sum;[apply fn_constant|exact hx]).
  assert (fx:finite_norm j (fun u=>trX c s (x u) (y u))).
  { unfold trX. apply fn_diff;apply fn_mul;try apply fn_constant;assumption. }
  assert (fy:finite_norm j (fun u=>trY c s (x u) (y u))).
  { unfold trY. apply fn_sum;apply fn_mul;try apply fn_constant;assumption. }
  assert (fr:finite_norm j (fun u=>trR (x u) (y u))).
  { unfold trR,length,length2. apply tr_fn_sqrt.
    - apply fn_sum;apply fn_mul;assumption.
    - intros u hu. pose proof (proj1 (nz _ hu));nra. }
  assert (fa:finite_norm j (fun u=>trA v c s (x u) (y u))).
  { unfold trA. apply fn_mul.
    - apply launch_fn_real;[exact fy|]. intros t ht. exact (proj1 (proj2 (proj2 (nz _ ht)))).
    - apply launch_fn_real;[now apply fn_sum|]. intros t ht.
      exact (proj2 (proj2 (proj2 (nz _ ht)))). }
  apply fn_mul;[exact fa|]. apply tr_fn_project;[exact hp|].
  unfold trU. apply launch_fn_div;[|exact fa|intros;apply trA_pos].
  unfold trB. apply fn_diff;[|apply fn_constant].
  apply fn_sum;[exact fx|apply fn_mul;[apply fn_constant|exact fr]].
Qed.
