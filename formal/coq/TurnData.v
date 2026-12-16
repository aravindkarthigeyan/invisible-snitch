(** A normalized turn described by two scalar invariants. The
    transverse derivative of the second invariant has no constant
    or linear transverse term. Both gains are strictly positive,
    but may differ. *)
From Coq Require Import Reals.
From Snitch Require Export WordMotion Joint.
Local Open Scope R_scope.

Record StraightTurn (p:nat) : Type := {
  ta : R;
  tb : R;
  th : R;
  tm : R;
  tn : R;
  tbox : R;
  tA : R->R->R;
  tU : R->R->R;
  tAx : R->R->R;
  tAy : R->R->R;
  tUx : R->R->R;
  tUyx : R->R->R;
  tUyy : R->R->R;
  tD : R->R;
  tE : R->R;
  tdD : R->R;
  tdE : R->R;
  tunit : ta*ta+tb*tb=1;
  th_pos : 0<th;
  tm_pos : 0<tm;
  tn_pos : 0<tn;
  tbox_pos : 0<tbox;
  tcenter : tA 0 0*tD (tU 0 0)=th;
  tzero : tE (tU 0 0)=0;
  tgain_m : tAy 0 0*tD (tU 0 0)=tm;
  tgain_n : tA 0 0*tdE (tU 0 0)*tUx 0 0= -tn;
  tA_cont : joint_cont tA 0 0;
  tU_cont : joint_cont tU 0 0;
  tAx_cont : joint_cont tAx 0 0;
  tAy_cont : joint_cont tAy 0 0;
  tUx_cont : joint_cont tUx 0 0;
  tUyx_cont : joint_cont tUyx 0 0;
  tUyy_cont : joint_cont tUyy 0 0;
  tD_cont : continuity tD;
  tE_cont : continuity tE;
  tdD_cont : continuity tdD;
  tdE_cont : continuity tdE;
  tD_der : forall u,derivable_pt_lim tD u (tdD u);
  tE_der : forall u,derivable_pt_lim tE u (tdE u);
  tA_der : forall x y t dx dy,
      Rabs (x t)<=tbox -> Rabs (y t)<=tbox ->
      derivable_pt_lim x t dx -> derivable_pt_lim y t dy ->
      derivable_pt_lim (fun u=>tA (x u) (y u)) t
        (tAx (x t) (y t)*dx+tAy (x t) (y t)*dy);
  tU_der : forall x y t dx dy,
      Rabs (x t)<=tbox -> Rabs (y t)<=tbox ->
      derivable_pt_lim x t dx -> derivable_pt_lim y t dy ->
      derivable_pt_lim (fun u=>tU (x u) (y u)) t
        (tUx (x t) (y t)*dx+
         (x t*tUyx (x t) (y t)+(y t)^2*tUyy (x t) (y t))*dy);
  tnorm : forall j x y,finite_norm j x -> finite_norm j y ->
      (forall t,0<=t<=1 -> Rabs (x t)<=tbox /\ Rabs (y t)<=tbox) ->
      finite_norm j (fun t=>tA (x t) (y t)*tD (tU (x t) (y t))) /\
      finite_norm j (fun t=>tA (x t) (y t)*tE (tU (x t) (y t)));
  tmotion : exists H T,Admissible H T /\
      (forall t,0<=t<=T -> ContinuousAt H t) /\
      forall x y,Rabs x<=tbox -> Rabs y<=tbox ->
        survives (normalized p) T H (1+x,y)
          (similarity 1 ta tb (tA x y*tD (tU x y),tA x y*tE (tU x y)))
}.
Arguments ta {p} _.
Arguments tb {p} _.
Arguments th {p} _.
Arguments tm {p} _.
Arguments tn {p} _.
Arguments tbox {p} _.
Arguments tA {p} _.
Arguments tU {p} _.
Arguments tAx {p} _.
Arguments tAy {p} _.
Arguments tUx {p} _.
Arguments tUyx {p} _.
Arguments tUyy {p} _.
Arguments tD {p} _.
Arguments tE {p} _.
Arguments tdD {p} _.
Arguments tdE {p} _.
Arguments tunit {p} _.
Arguments th_pos {p} _.
Arguments tm_pos {p} _.
Arguments tn_pos {p} _.
Arguments tbox_pos {p} _.
Arguments tcenter {p} _.
Arguments tzero {p} _.
Arguments tgain_m {p} _.
Arguments tgain_n {p} _.
Arguments tA_cont {p} _.
Arguments tU_cont {p} _.
Arguments tAx_cont {p} _.
Arguments tAy_cont {p} _.
Arguments tUx_cont {p} _.
Arguments tUyx_cont {p} _.
Arguments tUyy_cont {p} _.
Arguments tD_cont {p} _.
Arguments tE_cont {p} _.
Arguments tdD_cont {p} _.
Arguments tdE_cont {p} _.
Arguments tD_der {p} _.
Arguments tE_der {p} _.
Arguments tA_der {p} _.
Arguments tU_der {p} _.
Arguments tnorm {p} _.
Arguments tmotion {p} _.
