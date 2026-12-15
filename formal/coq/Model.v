From Coq Require Import Reals Psatz.
Open Scope R_scope.
Definition Point := (R * R)%type.
Definition Path := R -> Point.
Definition Family := Point -> Prop.
Definition X (F : Path) (t : R) := fst (F t).
Definition Y (F : Path) (t : R) := snd (F t).
Definition origin : Point := (0,0).
Definition length2 (x y : R) := x*x+y*y.
Definition length (x y : R) := sqrt (length2 x y).
Definition sqdist (A B : Point) := length2 (fst A-fst B) (snd A-snd B).
Definition ContinuousAt (F : Path) (t : R) :=
  continuity_pt (X F) t /\ continuity_pt (Y F) t.
Definition Velocity (F : Path) (t dx dy : R) :=
  derivable_pt_lim (X F) t dx /\ derivable_pt_lim (Y F) t dy.
Definition Admissible (H : Path) (T : R) :=
  H 0 = origin /\ 0 <= T /\
  forall s t, 0 <= s -> s <= t -> t <= T -> sqdist (H t) (H s) <= (t-s)^2.
Definition Outward (v : R) (H S : Path) (t : R) :=
  let x := X S t - X H t in let y := Y S t - Y H t in
  Velocity S t (v*x/length x y) (v*y/length x y).
Definition FirstHit (v : R) (H S : Path) (x : Point) (b : R) :=
  S 0 = x /\ 0 <= b /\
  (forall t, 0 <= t <= b -> ContinuousAt S t) /\
  (forall t, 0 <= t < b -> S t <> H t) /\
  (forall t, 0 < t < b -> Outward v H S t) /\
  S b = H b.
Definition WinsWithin (v : R) (C : Family) (T : R) :=
  exists H : Path, Admissible H T /\
    forall x, C x -> exists (S : Path) (b : R), b <= T /\ FirstHit v H S x b.
Definition Wins (v : R) (C : Family) := exists T : R, WinsWithin v C T.
Definition Graph (f : R -> R) : Family :=
  fun x => exists z, 0 <= z <= 1 /\ x = (z,f z).
Lemma cont_d (f:R -> R) (t d:R) :
  derivable_pt_lim f t d -> continuity_pt f t.
Proof. intros h. apply derivable_continuous_pt. now exists d. Qed.
Lemma origin_hit (v : R) (H : Path) (h : H 0 = origin) :
  FirstHit v H (fun _ => origin) origin 0.
Proof.
  unfold FirstHit. split; [reflexivity|]. split; [lra|].
  split.
  - intros s _. split; apply continuity_pt_const; intros u w; reflexivity.
  - split; [intros; lra|]. split; [intros; lra|]. symmetry; exact h.
Qed.
