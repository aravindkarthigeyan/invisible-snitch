(** The output direction is the bearing of the central label at the
    end of the run. The signed angular speed of the inverse chart
    proves strict negativity of the transverse response to U. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnFields.
From Snitch Require Import Bearing.
Local Open Scope R_scope.

Definition trProject p C S u :=
  C*cx p 1 (Finv p u)+S*cy p 1 (Finv p u).
Definition trDC (p:nat) k := 1*(-1/(k*k)-INR (2*p-1)*k^(2*p-2))/2.
Definition trDS (p:nat) k := 1*(INR (p-1)*k^(p-2)).
Definition trDerivative p C S u :=
  (C*trDC p (Finv p u)+S*trDS p (Finv p u))*(1/DF p (Finv p u)).

Lemma trProject_der p (hp:(2<=p)%nat) C S u :
    derivable_pt_lim (trProject p C S) u (trDerivative p C S u).
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_scal _ C _ _ (cx_derivative p 1 _ (Finv_pos p hp u)))
    (derivable_pt_lim_scal _ S _ _ (cy_derivative p 1 (Finv p u)))) as der.
  exact (derivable_pt_lim_comp (Finv p) (fun k=>C*cx p 1 k+S*cy p 1 k) _ _ _
    (Finv_deriv p hp u) der).
Qed.

Lemma trProject_cont p (hp:(2<=p)%nat) C S : continuity (trProject p C S).
Proof. intro u. exact (cont_d _ _ _ (trProject_der p hp C S u)). Qed.

Lemma trDerivative_cont p (hp:(2<=p)%nat) C S : continuity (trDerivative p C S).
Proof.
  intro u. unfold trDerivative. apply continuity_pt_mult;[|exact (Finv_deriv_cont p hp u)].
  apply (continuity_pt_comp (Finv p) (fun k=>C*trDC p k+S*trDS p k)).
  - exact (Finv_cont p hp u).
  - unfold trDC,trDS. pose proof (Finv_pos p hp u). reg;nra.
Qed.

Lemma tr_wronskian p (hp:(2<=p)%nat) k (pk:0<k) :
    0<cx p 1 k*trDS p k-cy p 1 k*trDC p k.
Proof.
  assert (dy:k*trDS p k=(INR p-1)*cy p 1 k).
  { unfold trDS,cy. rewrite minus_INR by lia.
    rewrite (proj2 (proj2 (contact_powers p k hp))).
    change (INR 1) with 1. ring. }
  assert (dx:k*trDC p k=(-1/k-(2*INR p-1)*k^(2*p-1))/2).
  { unfold trDC. rewrite minus_INR by lia. rewrite mult_INR.
    rewrite (proj1 (contact_powers p k hp)).
    change (INR 2) with (1+1). change (INR 1) with 1. field;lra. }
  apply Rmult_lt_reg_l with k;[exact pk|]. rewrite Rmult_0_r.
  replace (k*(cx p 1 k*trDS p k-cy p 1 k*trDC p k))
    with (cx p 1 k*(k*trDS p k)-cy p 1 k*(k*trDC p k)) by ring.
  rewrite dy,dx.
  replace (cx p 1 k*((INR p-1)*cy p 1 k)-
      cy p 1 k*((-1/k-(2*INR p-1)*k^(2*p-1))/2))
    with (cy p 1 k*INR p*((1/k+k^(2*p-1))/2)) by (unfold cx;field;lra).
  apply Rmult_lt_0_compat.
  - apply Rmult_lt_0_compat.
    + unfold cy. rewrite Rmult_1_l. apply pow_lt;assumption.
    + apply lt_0_INR;lia.
  - apply Rdiv_lt_0_compat;[|lra]. apply Rplus_lt_0_compat.
    + apply Rdiv_lt_0_compat;lra.
    + apply pow_lt;assumption.
Qed.

Definition trNorm p u := length (cx p 1 (Finv p u)) (cy p 1 (Finv p u)).
Definition trC p u := cx p 1 (Finv p u)/trNorm p u.
Definition trS p u := cy p 1 (Finv p u)/trNorm p u.

Lemma tr_output p (hp:(2<=p)%nat) u :
    let C:=trC p u in let S:=trS p u in
    C*C+S*S=1 /\ 0<trProject p C S u /\
    trProject p (-S) C u=0 /\ trDerivative p (-S) C u<0.
Proof.
  intros C S. set (k:=Finv p u).
  pose proof (Finv_pos _ hp u) as pk. fold k in pk.
  set (X:=cx p 1 k). set (Y:=cy p 1 k). set (L:=length X Y).
  assert (py:0<Y) by (unfold Y,cy;rewrite Rmult_1_l;now apply pow_lt).
  destruct (bearing_length X Y) as [pl sq]. fold L in pl,sq.
  assert (pos:0<L) by nra.
  unfold trC,trNorm in C. fold k X Y L in C. unfold trS,trNorm in S. fold k X Y L in S.
  unfold trProject,trDerivative. fold k X Y.
  split.
  - unfold C,S. field_simplify_eq; nra.
  - split.
    + replace (C*X+S*Y) with L by (unfold C,S;field_simplify_eq;nra).
      exact pos.
    + split.
      * unfold C,S. field;lra.
      * assert (pd:0< -S*trDC p k+C*trDS p k).
        { replace (-S*trDC p k+C*trDS p k) with
            ((X*trDS p k-Y*trDC p k)/L) by (unfold C,S;field;lra).
          apply Rdiv_lt_0_compat;[exact (tr_wronskian p hp k pk)|exact pos]. }
        pose proof (DF_negative p hp k pk) as neg.
        assert (nd:0<1/(-DF p k)) by (apply Rdiv_lt_0_compat;lra).
        rewrite Rdiv_opp_r in nd. nra.
Qed.
