(** Relative terminal coordinate after a straight run. B may be
    negative. A and the inverse coordinate k are positive off the axis. *)
From Coq Require Import Reals.
From Snitch Require Import GlobalInverse ChartMotion Model.
Local Open Scope R_scope.

Definition chart_offset p s A B : Point :=
  (cx p A (Finv p (B/A)), s*cy p A (Finv p (B/A))).
