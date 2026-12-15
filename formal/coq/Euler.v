(** Euler derivative algebra on the two open sides of the anchor.
    Write A=(x-a)d/dx. An Euler jet J has components A^i f. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Transform.
Open Scope R_scope.

Definition ejet (lo hi a:R) (k:nat) (J:nat->R->R) : Prop :=
  forall i x, (i<k)%nat -> off_diagonal lo hi a x ->
    derivable_pt_lim (J i) x (J (S i) x / (x-a)).

Definition shiftJ (J:nat->R->R) (i:nat) : R->R := J (S i).

(** P_k(A) = A(A+1)...(A+k-1), and P_k(A+1). *)
Fixpoint polyE (k:nat) (J:nat->R->R) (x:R) : R :=
  match k with
  | O => J O x
  | S j => polyE j (shiftJ J) x + INR j * polyE j J x
  end.

Fixpoint raisedE (k:nat) (J:nat->R->R) (x:R) : R :=
  match k with
  | O => J O x
  | S j => raisedE j (shiftJ J) x + INR (S j) * raisedE j J x
  end.

(** Leibniz recursion gives P_k(A)(B Q) and the commutator
    [P_k(A), B] Q. In the latter every term contains a positive-order
    derivative of B and the Q order is strictly less than k. *)
Fixpoint prodE (k:nat) (B Q:nat->R->R) (x:R) : R :=
  match k with
  | O => B O x * Q O x
  | S j => prodE j B (shiftJ Q) x + INR j * prodE j B Q x +
           prodE j (shiftJ B) Q x
  end.

Fixpoint commE (k:nat) (B Q:nat->R->R) (x:R) : R :=
  match k with
  | O => 0
  | S j => commE j B (shiftJ Q) x + INR j * commE j B Q x +
           prodE j (shiftJ B) Q x
  end.

Definition srcE (n:nat) (a:R) (B Q M:nat->R->R) (x:R) :=
  INR n * ((commE (S n) B Q x - INR (S n)*B O x*polyE (S n) M x)
           / (INR (fact (S n))*(x-a))).

Lemma polyE_succ n J x :
   polyE (S n) J x = raisedE n (shiftJ J) x.
Proof.
  revert J. induction n as [|n IH]; intros J.
  - cbn [polyE raisedE shiftJ INR]. ring.
  - change (polyE (S n) (shiftJ J) x + INR (S n)*polyE (S n) J x = raisedE (S n) (shiftJ J) x).
    rewrite !IH. reflexivity.
Qed.
