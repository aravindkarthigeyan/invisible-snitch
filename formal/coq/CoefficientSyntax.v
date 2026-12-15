(** Formal Euler derivatives of the transport coefficient B.
    The first derivative contains M * A M, so every positive Euler
    derivative is still quadratic. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export EulerTower.
Local Open Scope R_scope.

Definition jetData := nat -> R -> R.

Inductive eTerm :=
| eC (c:R)
| eV
| eB
| eM (i:nat)
| ePlus (u v:eTerm)
| eTimes (u v:eTerm).

Fixpoint evalE (a:R) (M:jetData) (t:eTerm) (x:R) : R :=
  match t with
  | eC c => c
  | eV => 1/(1+M O x*M O x)
  | eB => 1-sqrt(1+M O a*M O a)/sqrt(1+M O x*M O x)
  | eM i => M i x
  | ePlus u v => evalE a M u x + evalE a M v x
  | eTimes u v => evalE a M u x * evalE a M v x
  end.

(** With A=(x-a)d/dx, write V=1/(1+M^2).
    A V = -2 V^2 M (A M) and A B = (1-B) V M (A M). *)
Fixpoint derivE (t:eTerm) : eTerm :=
  match t with
  | eC _ => eC 0
  | eM i => eM (S i)
  | eV => eTimes (eTimes (eTimes (eC (-2)) (eTimes eV eV)) (eM O)) (eM 1)
  | eB => eTimes (eTimes (eTimes (ePlus (eC 1) (eTimes (eC (-1)) eB))
                                  eV) (eM O)) (eM 1)
  | ePlus u v => ePlus (derivE u) (derivE v)
  | eTimes u v => ePlus (eTimes (derivE u) v) (eTimes u (derivE v))
  end.

Fixpoint Bterm (i:nat) :=
  match i with O => eB | S j => derivE (Bterm j) end.

Definition Bjet (a:R) (M:jetData) (i:nat) : R -> R := evalE a M (Bterm i).

Lemma Bjet_base a M x :
  Bjet a M O x = 1-sqrt(1+M O a*M O a)/sqrt(1+M O x*M O x).
Proof. reflexivity. Qed.

Definition coefU (n:nat) (C:nat->Field) (x a:R) :=
  -INR n * Bjet a (towerArray C O a) O x.

Definition coefG (n:nat) (C:nat->Field) (x a:R) :=
  srcE n a (Bjet a (towerArray C O a))
    (fun i y=>towerJ C 1 i y a - towerJ C O i y a)
    (towerArray C O a) x.
