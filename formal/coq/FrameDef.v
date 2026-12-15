(** Offset field in the auxiliary clock of curves.tex, equation (3).
    r is the center distance, x and y are offsets in the rotating basis. *)
From Coq Require Import Reals.
Local Open Scope R_scope.

Definition frameD (r x y:R) := sqrt ((1+x/r)^2 + (y/r)^2).
Definition frameX (beta r x y:R) :=
    beta*y - y^2/(r*frameD r x y*(frameD r x y+1+x/r)).
Definition frameY (beta r x y:R) := -beta*x + y/frameD r x y.
