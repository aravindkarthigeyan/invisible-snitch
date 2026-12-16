(** A constructive turn for every normalized speed. Rotate the
    pursuer's straight path, so its direction in the input frame is
    (c,-s). The output frame follows the final central bearing. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnRegular WordComposition.
Local Open Scope R_scope.

Lemma tr_endpoint p (hp:(2<=p)%nat) c s T (inp:TurnInput p c s T)
    C S (axis:C*C+S*S=1) x y (pos:0<trY c s x y) :
    let v:=normalized p in let A:=trA v c s x y in let U:=trU v c s T x y in
    runEnd p T (trX c s x y,trY c s x y)=
      similarity 1 C S (A*trProject p C S U,A*trProject p (-S) C U).
Proof.
  intros v A U.
  assert (e:1/INR p=1-v).
  { unfold v,normalized. pose proof (lt_1_INR p hp). field;lra. }
  assert (scale:scaleY p (trX c s x y) (trY c s x y)=A).
  { unfold scaleY. rewrite Rabs_right by lra.
    rewrite tr_len by exact (ti_unit _ _ _ _ inp). now rewrite e. }
  assert (remain:remainingB p (trX c s x y) (trY c s x y) T=trB v c s T x y).
  { unfold remainingB,straightB. rewrite tr_len by exact (ti_unit _ _ _ _ inp).
    reflexivity. }
  unfold runEnd. cbn [fst snd]. destruct (Req_EM_T (trY c s x y) 0);[lra|].
  rewrite scale,remain. unfold chart_offset,signY. destruct Rlt_dec;[lra|].
  change ((cx p A (Finv p U),1*cy p A (Finv p U))=
    similarity 1 C S (A*trProject p C S U,A*trProject p (-S) C U)).
  unfold trProject,similarity. cbn [fst snd].
  transitivity ((C*C+S*S)*cx p A (Finv p U),(C*C+S*S)*cy p A (Finv p U)).
  - rewrite axis,!Rmult_1_l. reflexivity.
  - unfold cx,cy. f_equal;unfold Rdiv;ring.
Qed.

Lemma tr_motion p (hp:(2<=p)%nat) c s T (inp:TurnInput p c s T)
    C S (axis:C*C+S*S=1) :
    let v:=normalized p in
    exists H u,Admissible H u /\
      (forall t,0<=t<=u -> ContinuousAt H t) /\
      forall x y,Rabs x<=s/4 -> Rabs y<=s/4 ->
        let A:=trA v c s x y in let U:=trU v c s T x y in
        survives v u H (1+x,y)
          (similarity 1 (c*C-(-s)*S) ((-s)*C+c*S)
             (A*trProject p C S U,A*trProject p (-S) C U)).
Proof.
  intro v. pose proof (ti_unit _ _ _ _ inp) as unit.
  assert (rot:c*c+(-s)*(-s)=1) by nra.
  assert (ht:0<=T) by
    (pose proof (ti_c _ _ _ _ inp);pose proof (ti_T _ _ _ _ inp);nra).
  exists (similar_path 1 c (-s) straight),(1*T).
  split;[exact (similar_admissible _ _ _ Rlt_0_1 rot _ _ (straight_admissible _ ht))|].
  split;[intros t _;apply similar_continuity,straight_cont|].
  intros x y hx hy A U.
  destruct (tr_box _ hp _ _ _ inp _ _ hx hy) as (_ & _ & py & _).
  assert (alive:~struck p T (trX c s x y,trY c s x y)).
  { intros [eq _]. cbn [snd] in eq. lra. }
  pose proof (similar_survivor _ _ _ Rlt_0_1 rot _ _ _ _ _
    (straight_survivor p hp T ht _ alive)) as h.
  rewrite (tr_endpoint p hp _ _ _ inp _ _ axis x y py),similarity_compose,
    (Rmult_1_l 1) in h.
  assert (init:similarity 1 c (-s) (trX c s x y,trY c s x y)=(1+x,y)).
  { transitivity ((c*c+s*s)*(1+x),(c*c+s*s)*y).
    - unfold similarity,trX,trY. cbn [fst snd]. f_equal;ring.
    - rewrite unit,!Rmult_1_l. reflexivity. }
  rewrite init in h. exact h.
Qed.

Definition turn_from_input p (hp:(2<=p)%nat) c s T (inp:TurnInput p c s T) :
    StraightTurn p.
Proof.
  set (v:=normalized p).
  set (u:=trU v c s T 0 0).
  set (C:=trC p u). set (S:=trS p u).
  destruct (tr_output p hp u) as (axis & pos & zero & slope).
  fold C S in axis,pos,zero,slope.
  pose proof (ti_s _ _ _ _ inp) as ps.
  destruct (tr_box p hp c s T inp 0 0 ltac:(rewrite Rabs_R0;lra)
      ltac:(rewrite Rabs_R0;lra)) as (_ & _ & py & pd).
  destruct (tr_jc_fields v c s T py pd) as (ca & cu & cax & cay & cux & cyx & cyy).
  destruct (tr_gains p hp c s T inp) as [ay ux]. fold v in ay,ux.
  refine {| ta:=c*C-(-s)*S; tb:=(-s)*C+c*S;
    th:=trA v c s 0 0*trProject p C S u;
    tm:=trAy v c s 0 0*trProject p C S u;
    tn:= -(trA v c s 0 0*trDerivative p (-S) C u*trUx v c s T 0 0);
    tbox:=s/4;
    tA:=trA v c s; tU:=trU v c s T;
    tAx:=trAx v c s; tAy:=trAy v c s; tUx:=trUx v c s T;
    tUyx:=trUyx v c s; tUyy:=trUyy v c s T;
    tD:=trProject p C S; tE:=trProject p (-S) C;
    tdD:=trDerivative p C S; tdE:=trDerivative p (-S) C;
    tcenter:=eq_refl; tzero:=zero; tgain_m:=eq_refl;
    tA_cont:=ca; tU_cont:=cu; tAx_cont:=cax; tAy_cont:=cay;
    tUx_cont:=cux; tUyx_cont:=cyx; tUyy_cont:=cyy;
    tD_cont:=trProject_cont _ hp _ _; tE_cont:=trProject_cont _ hp _ _;
    tdD_cont:=trDerivative_cont _ hp _ _; tdE_cont:=trDerivative_cont _ hp _ _;
    tD_der:=trProject_der _ hp _ _; tE_der:=trProject_der _ hp _ _;
    tA_der:=trA_der _ hp _ _ _ inp; tU_der:=trU_der _ hp _ _ _ inp;
    tmotion:=tr_motion _ hp _ _ _ inp _ _ axis |}.
  - apply unit_rotation_compose;[pose proof (ti_unit _ _ _ _ inp);nra|exact axis].
  - apply Rmult_lt_0_compat;[apply trA_pos|exact pos].
  - now apply Rmult_lt_0_compat.
  - rewrite Ropp_mult_distr_l,Ropp_mult_distr_r.
    apply Rmult_lt_0_compat;[apply Rmult_lt_0_compat;[apply trA_pos|lra]|exact ux].
  - lra.
  - rewrite Ropp_involutive. reflexivity.
  - intros j x y hx hy box. split;exact (tr_fn_output _ hp _ _ _ inp _ _ _ _ _ hx hy box).
Defined.

(** One explicit choice; no shooting argument is necessary. *)
Definition straight_turn p (hp:(2<=p)%nat) : StraightTurn p.
Proof.
  set (c:=(1+normalized p)/2). set (s:=sqrt (1-c*c)).
  pose proof (normalized_range _ hp) as hv.
  assert (pc:normalized p<c<1) by (unfold c;lra).
  assert (pd:0<1-c*c) by nra.
  apply (turn_from_input p hp c s (1/(c-normalized p))).
  constructor.
  - unfold s. rewrite sqrt_def;lra.
  - lra.
  - apply sqrt_lt_R0,pd.
  - field;lra.
Defined.
