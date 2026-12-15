(** Instantiate the Euler calculus and the nonlinear estimates with
    iterated averages. No control of a spatial derivative of h_a is used. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export Mixed Means EulerTransport Coefficients SmallPDE.
Local Open Scope R_scope.

Definition stack (p:nat) (h:Field) (j:nat) := avgs j (p-j) h.
Lemma stack_end p h : stack p h p = h.
Proof. unfold stack. rewrite Nat.sub_diag. reflexivity. Qed.
Lemma stack_start p h : stack p h O = avgs O p h.
Proof. unfold stack. rewrite Nat.sub_0_r. reflexivity. Qed.
Lemma stack_step p h j (hj:(j<p)%nat) :
    stack p h j = avg j (stack p h (S j)).
Proof.
  unfold stack. replace (p-j)%nat with (S (p-S j)) by lia. reflexivity.
Qed.
Lemma stack_diag p h (hh:JC h) j a : stack p h j a a = h a a.
Proof. apply avgs_diag; exact hh. Qed.
Lemma stack_tower p h (hh:GX h) : Tower p (stack p h).
Proof.
  split.
  - intros j _. apply avgs_gx, hh.
  - intros j hj x a. rewrite (stack_step p h j hj).
    apply avg_euler. apply avgs_gx, hh.
Qed.
Lemma stack_continuous_tower p h (hh:JC h) : TowerEq p (stack p h).
Proof.
  intros j hj x a hx. rewrite (stack_step p h j hj).
  apply avg_euler_cont; [apply avgs_joint, hh|exact hx].
Qed.

Definition speed_map (n:nat) (h:Field) := coefU n (stack (S n) h).
Definition source_map (n:nat) (h:Field) := coefG n (stack (S n) h).

Theorem stack_bounds (n:nat) :
    exists K, 1<=K /\ forall m, 0<m<=1 -> Estimates K m (speed_map n) (source_map n).
Proof.
  destruct (Coefficients.coefficient_bounds n) as [K [hK hb]].
  exists K. split; [exact hK|]. intros m hm f g e hf hg he hc.
  pose proof (proj1 (proj1 hf)) as jf. pose proof (proj1 (proj1 hg)) as jg.
  apply (hb _ _ m e hm he). intros j hj.
  split; [now apply avgs_reg|]. split; [now apply avgs_reg|].
  split; [now apply avgs_close|].
  split; intro a; rewrite !stack_diag by assumption; reflexivity.
Qed.

(** Recover the mixed transform at every anchor. The residual constant
    -p*h(a,a) is killed by the weighted derivative. *)
Lemma stack_mixed n h (hx:GX h) (ht:GT h) (r:Field)
    (hr:forall x a, r x a= INR (S n)*stack (S n) h O a a -
        stack (S n) h O x a + (x-a)*Dt (stack (S n) h O) x a)
    a :
   weighted_transform 0 2 a n
    (fun x=>r x a-INR n*stack (S n) h O x a-INR (S n)*stack (S n) h 1%nat a a)
    (slice (Dt (stack (S n) h (S n))) a).
Proof.
  apply (mixed_from_tower _ _ _ _ _ (stack_continuous_tower (S n) (Dt h) (proj2 ht))
    _ _ (-INR (S n)*h a a)).
  - intros x _. rewrite hr, !stack_diag by exact (proj1 hx).
    rewrite !stack_start, (mixed_zero _ _ hx ht), S_INR. ring.
  - intros x _. rewrite !stack_end. reflexivity.
Qed.

Theorem stack_recovery n h (hx:GX h) (ht:GT h) f r m K f0
    (data:RegularGraph (INR (S n)) m K f0 f (stack (S n) h 1%nat) r (stack (S n) h O))
    (hr:forall x a,r x a=INR (S n)*stack (S n) h O a a -
      stack (S n) h O x a + (x-a)*Dt (stack (S n) h O) x a)
    (hd:forall a,window a -> derivable_pt_lim (diag f) a (INR(S n)*stack (S n) h 1%nat a a))
    (hc:forall a,window a -> continuous_on_box 0 2 (slice r a))
    (hpde:forall x a,window a -> Dt h x a=source_map n h x a-speed_map n h x a*Dx h x a) :
    Transformed n f (stack (S n) h 1%nat) r (stack (S n) h O).
Proof.
  apply (transformed_from_tower n (stack (S n) h) f r (stack_tower _ _ hx)).
  - rewrite stack_end. exact ht.
  - intros a _. rewrite !stack_diag by exact (proj1 hx). reflexivity.
  - exact hd.
  - exact hc.
  - intros x a hxa ha. apply (secants _ _ _ _ _ _ _ _ data); [unfold off_diagonal in hxa;lra|exact ha].
  - intros a _. apply stack_mixed; assumption.
  - intros x a _ ha. rewrite stack_end, (hpde x a ha). unfold source_map,speed_map. ring.
Qed.
