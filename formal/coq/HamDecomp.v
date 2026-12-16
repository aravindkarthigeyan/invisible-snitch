(** Exact finite decomposition of bivariate polynomial Hamiltonians
    (curves.tex, pp. 6--7). Unit forward differences replace the
    Vandermonde argument. No limiting step is needed in this file. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Export Shear.
Local Open Scope R_scope.

Definition HamTerm := (R*R*nat)%type.
Fixpoint ham_sum (L:list HamTerm) (x y:R) :=
  match L with
  | nil => 0
  | (c,h,j)::K => ham c h j x y + ham_sum K x y
  end.

Definition Splits (H:R->R->R) :=
  exists c L,forall x y,H x y=c+ham_sum L x y.

Lemma ham_join L M x y :
   ham_sum (L++M) x y=ham_sum L x y+ham_sum M x y.
Proof.
  induction L as [|[[c h] j] L ih];cbn [app ham_sum].
  - ring.
  - rewrite ih. ring.
Qed.

Definition term_scale (a:R) (t:HamTerm) : HamTerm :=
  let '(c,h,j):=t in (a*c,h,j).

Lemma ham_scale a L x y :
   ham_sum (map (term_scale a) L) x y=a*ham_sum L x y.
Proof.
  induction L as [|[[c h] j] L ih];cbn [map term_scale ham_sum].
  - ring.
  - rewrite ih. unfold ham. ring.
Qed.

Lemma splits_equiv H K (hs:Splits H) (eq:forall x y,H x y=K x y) :
    Splits K.
Proof.
  destruct hs as (c & L & all). exists c,L. intros x y. rewrite <-eq. apply all.
Qed.

Lemma splits_add H K (hs:Splits H) (ks:Splits K) :
    Splits (fun x y=> H x y+K x y).
Proof.
  destruct hs as (c & L & all), ks as (d & M & eq).
  exists (c+d),(L++M). intros x y. rewrite ham_join,all,eq. ring.
Qed.

Lemma splits_scale a H (hs:Splits H) :
    Splits (fun x y=>a*H x y).
Proof.
  destruct hs as (c & L & all).
  exists (a*c),(map (term_scale a) L). intros x y. rewrite ham_scale,all. ring.
Qed.

Lemma splits_sub H K (hs:Splits H) (ks:Splits K) :
    Splits (fun x y=> H x y-K x y).
Proof.
  refine (splits_equiv _ _ (splits_add H _ hs (splits_scale (-1) K ks)) _).
  intros x y. ring.
Qed.

(** If a polynomial family takes values in a vector subspace for
    every positive parameter, then its value at zero belongs to the
    subspace too. Here the subspace consists of finite ridge sums. *)
Definition fd (f:ScalarFamily) : ScalarFamily :=
  fun t x y=>f (t+1) x y-f t x y.

Fixpoint fd_degree (n:nat) (f:ScalarFamily) : Prop :=
  match n with
  | O => forall t x y,f (t+1) x y=f t x y
  | S k => fd_degree k (fd f)
  end.

Lemma fd_equiv n f g (d:fd_degree n f)
    (eq:forall t x y,f t x y=g t x y) : fd_degree n g.
Proof.
  revert f g d eq. induction n;intros f g d eq.
  - intros t x y. rewrite <-!eq. apply d.
  - cbn [fd_degree] in *. refine (IHn _ _ d _).
    intros t x y. unfold fd. rewrite !eq. reflexivity.
Qed.

Lemma fd_const n f (eq:forall t x y,f (t+1) x y=f t x y) :
    fd_degree n f.
Proof.
  revert f eq. induction n;intros f eq;[exact eq|].
  cbn [fd_degree]. apply IHn. intros t x y. unfold fd.
  rewrite eq with (t:=t+1), eq with (t:=t). ring.
Qed.

Lemma fd_weaken n f (d:fd_degree n f) : fd_degree (S n) f.
Proof.
  revert f d. induction n;intros f d;[apply fd_const;exact d|].
  exact (IHn _ d).
Qed.

Lemma fd_add n f g (d:fd_degree n f) (e:fd_degree n g) :
    fd_degree n (fun t x y=>f t x y+g t x y).
Proof.
  revert f g d e. induction n;intros f g d e.
  - intros t x y. cbn [fd_degree] in d,e. now rewrite d,e.
  - cbn [fd_degree] in *. refine (fd_equiv _ _ _ (IHn _ _ d e) _).
    intros t x y. unfold fd. ring.
Qed.

Lemma fd_scale n (a:R->R->R) f (d:fd_degree n f) :
    fd_degree n (fun t x y=>a x y*f t x y).
Proof.
  revert f d. induction n;intros f d.
  - intros t x y. cbn [fd_degree] in d. now rewrite d.
  - cbn [fd_degree] in *. refine (fd_equiv _ _ _ (IHn _ d) _).
    intros t x y. unfold fd. ring.
Qed.

Lemma fd_times n f (d:fd_degree n f) :
    fd_degree (S n) (fun t x y=>t*f t x y).
Proof.
  revert f d. induction n;intros f d.
  - cbn [fd_degree] in d. intros t x y. unfold fd.
    rewrite d with (t:=t+1), d with (t:=t). ring.
  - change (fd_degree (S n) (fd (fun t x y=>t*f t x y))).
    pose proof (IHn (fd f) d) as step.
    pose proof (fd_add _ _ _ (fd_add _ _ _ step (fd_weaken n (fd f) d)) d) as sum.
    refine (fd_equiv _ _ _ sum _). intros t x y. unfold fd. ring.
Qed.

Lemma fd_power n (u v:R->R->R) :
    fd_degree n (fun t x y=>(u x y+t*v x y)^n).
Proof.
  induction n; [apply fd_const;reflexivity|].
  pose proof (fd_add _ _ _ (fd_weaken _ _ (fd_scale _ u _ IHn))
                 (fd_scale _ v _ (fd_times _ _ IHn))) as sum.
  refine (fd_equiv _ _ _ sum _). intros t x y. cbn [pow]. ring.
Qed.

Lemma fd_divided n (u v:R->R->R) :
    fd_degree n (fun t x y=>divided (S n) (t*v x y) (u x y)).
Proof.
  induction n;[apply fd_const;reflexivity|].
  exact (fd_add _ _ _ (fd_power _ u v) (fd_weaken _ _ (fd_scale _ u _ IHn))).
Qed.

Lemma splits_at_zero n f (d:fd_degree n f)
    (split:forall t,0<t -> Splits (f t)) : Splits (f 0).
Proof.
  revert f d split. induction n;intros f d split.
  - refine (splits_equiv _ _ (split (0+1) ltac:(lra)) (d 0)).
  - assert (step:Splits (fd f 0)).
    { apply IHn;[exact d|]. intros t ht.
      unfold fd. apply splits_sub;apply split;lra. }
    refine (splits_equiv _ _ (splits_sub _ _ (split (0+1) ltac:(lra)) step) _).
    intros x y. unfold fd. ring.
Qed.

(** Extract one power of y at a time. For t>0 a divided difference
    is a linear combination of two known powers, and the value at
    t=0 is supplied exactly by finite extrapolation. *)
Lemma splits_mixed i j h :
    Splits (fun x y=>y^i*(x+h*y)^j).
Proof.
  revert j h. induction i as [|i ih];intros j h.
  - destruct j as [|j].
    + exists 1,nil. intros x y. cbn [pow ham_sum]. ring.
    + exists 0,((1,h,j)::nil). intros x y. cbn [ham_sum]. unfold ham. ring.
  - set (f:=fun t x y=> y^(S i)*divided (S j) (t*y) (x+h*y)).
    assert (deg:fd_degree j f).
    { exact (fd_scale j (fun x y=>y^(S i)) _
          (fd_divided j (fun x y=>x+h*y) (fun _ y=>y))). }
    assert (forw:forall t,0<t -> Splits (f t)).
    { intros t pt.
      refine (splits_equiv _ _ (splits_scale (/t) _
        (splits_sub _ _ (ih (S j) (h+t)) (ih (S j) h))) _).
      intros x y. unfold f.
      apply (Rmult_eq_reg_l t); [|lra].
      replace (x+(h+t)*y) with (x+h*y+t*y) by ring.
      replace (t * (y^(S i)*divided (S j) (t*y) (x+h*y)))
        with (y^i*((t*y)*divided (S j) (t*y) (x+h*y))) by (cbn [pow];ring).
      rewrite divided_mul. field;lra. }
    refine (splits_equiv _ _ (splits_scale (/INR (S j)) _
      (splits_at_zero j f deg forw)) _).
    intros x y. unfold f. rewrite Rmult_0_l,divided_limit.
    field. apply not_0_INR. lia.
Qed.

Lemma splits_monomial i j : Splits (fun x y=>y^i*x^j).
Proof.
  refine (splits_equiv _ _ (splits_mixed i j 0) _).
  intros x y. rewrite Rmult_0_l,Rplus_0_r. reflexivity.
Qed.

Lemma splits_poly_times f (pf:Poly f) e (g:R->R->R)
    (base:forall i j,Splits (fun x y=>y^i*x^j*g x y)) :
    Splits (fun x y=>f e x y*g x y).
Proof.
  revert g base. induction pf as [k| | | |f a ih|f u a ih b jh|f u a ih b jh];intros g base.
  - refine (splits_equiv _ _ (splits_scale k _ (base O O)) _). intros x y;ring.
  - refine (splits_equiv _ _ (splits_scale e _ (base O O)) _). intros x y;ring.
  - refine (splits_equiv _ _ (base O (S O)) _). intros x y;ring.
  - refine (splits_equiv _ _ (base (S O) O) _). intros x y;ring.
  - refine (splits_equiv _ _ (splits_scale (-1) _ (ih _ base)) _).
    intros x y;ring.
  - refine (splits_equiv _ _ (splits_add _ _ (ih _ base) (jh _ base)) _).
    intros x y;ring.
  - assert (aux:forall i j,Splits (fun x y=>y^i*x^j*(u e x y*g x y))).
    { intros i j.
      assert (term:forall s t,Splits (fun x y=>y^s*x^t*(y^i*x^j*g x y))).
      { intros s t. refine (splits_equiv _ _ (base (s+i)%nat (t+j)%nat) _).
        intros x y. rewrite !pow_add. ring. }
      refine (splits_equiv _ _ (jh _ term) _). intros x y;ring. }
    refine (splits_equiv _ _ (ih _ aux) _). intros x y;ring.
Qed.

Theorem polynomial_hamiltonian f (pf:Poly f) e :
    exists c L, forall x y, f e x y=c+ham_sum L x y.
Proof.
  assert (unit:forall i j,Splits (fun x y=>y^i*x^j*1)).
  { intros i j. refine (splits_equiv _ _ (splits_monomial i j) _).
    intros x y;ring. }
  refine (splits_equiv _ _ (splits_poly_times f pf e (fun _ _=>1) unit) _).
  intros x y;ring.
Qed.
