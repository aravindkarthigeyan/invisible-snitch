(** A smooth signed extension of the landing scale through a terminal
    transverse hit, curves.tex lines 147--159. The physical formula
    applies on the positive side of the new parameter only. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Curved SignedChart InverseSmooth Bearing TransverseSides.
Local Open Scope R_scope.

Lemma corder_rpower n c f (hf:Corder n f)
    (hp:forall t,0<t<1 -> 0<f t) :
    Corder n (fun t=>Rpower (f t) c).
Proof.
  revert c. induction n; intro c.
  - split; [|exact I]. intros t ht.
    exact (continuity_pt_comp f (fun x=>Rpower x c) t (corder_cont _ _ hf _ ht)
       (cont_d _ _ _ (derivable_pt_lim_power _ c (hp _ ht)))).
  - specialize (IHn (corder_drop _ _ hf)).
    split; [exact (corder_cont _ _ (IHn c))|].
    destruct hf as [_ [u [du hu]]].
    exists (fun t=>c*Rpower (f t) (c-1)*u t). split.
    + intros t ht. exact (derivable_pt_lim_comp _ _ _ _ _
        (du t ht) (derivable_pt_lim_power _ c (hp _ ht))).
    + exact (corder_mult _ _ _
        (corder_mult _ _ _ (corder_const n c) (IHn (c-1))) hu).
Qed.

Lemma corder_length n X Y (hx:Corder n X) (hy:Corder n Y)
    (px:forall t,0<t<1 -> 0<X t) :
    Corder n (fun t=>length (X t) (Y t)).
Proof. exact (proj1 (bearing_smooth _ _ _ hx hy px)). Qed.

Lemma powered_side_root p (hp:(2<=p)%nat) s e u
    (hs:s*s=1) (he:0<e) (hu:0<u) :
    Rpower (Rabs (s*e*u^p)) (1/INR p) = u*Rpower e (1/INR p) /\
    signY (s*e*u^p)=s.
Proof.
  pose proof (pow_lt u p hu) as pu.
  split.
  - rewrite !Rabs_mult, (unit_sign_abs s hs), Rmult_1_l.
    rewrite (Rabs_pos_eq e), (Rabs_pos_eq (u^p)) by lra.
    rewrite <- Rpower_mult_distr by lra.
    rewrite <- (Rpower_pow p u hu), Rpower_mult.
    replace (INR p * (1/INR p)) with 1 by (pose proof (lt_1_INR p hp);field;lra).
    rewrite Rpower_1 by exact hu. ring.
  - refine (proj2 (positive_side_sign _ _ hs _)).
    replace (s*(s*e*u^p)) with (s*s*(e*u^p)) by ring. rewrite hs. nra.
Qed.

Theorem stop_scale p (hp:(2<=p)%nat) s e (hs:s*s=1) (he:0<e) X Y
    (hx:forall n,Corder n X) (hy:forall n,Corder n Y)
    (px:forall t,0<t<1 -> 0<X t)
    (form:forall t,1/2<t<1 -> Y t=s*e*(t-1/2)^p) :
    exists a A:R->R, (forall n,Corder n a) /\
      (forall t,0<t<1 -> 0<a t) /\
      (forall t,A t=(t-1/2)*a t) /\ (forall n,Corder n A) /\
      A (1/2)=0 /\ derivable_pt_lim A (1/2) (a (1/2)) /\
      (forall t,1/2<t<1 -> A t=scaleY p (X t) (Y t) /\ signY (Y t)=s).
Proof.
  set (r:=fun t=>length (X t) (Y t)+X t).
  assert (pos:forall t,0<t<1 -> 0<r t).
  { intros t ht. unfold r,length. pose proof (sqrt_pos (length2 (X t) (Y t))).
    specialize (px t ht). lra. }
  assert (cr:forall n,Corder n r).
  { intro n. exact (corder_plus _ _ _ (corder_length _ _ _ (hx n) (hy n) px) (hx n)). }
  set (a:=fun t=>Rpower e (1/INR p)*Rpower (r t) (normalized p)).
  assert (ca:forall n,Corder n a).
  { intro n. exact (corder_mult _ _ _ (corder_const n _)
       (corder_rpower n (normalized p) r (cr n) pos)). }
  set (A:=fun t=>(t-1/2)*a t).
  exists a,A. split; [exact ca|]. split.
  - intros t _. unfold a,Rpower. apply Rmult_lt_0_compat;apply exp_pos.
  - split; [intro t;reflexivity|]. split.
    + intro n. exact (corder_mult _ _ _
        (corder_minus n _ _ (rational_smooth n _ rat_id) (corder_const n (1/2))) (ca n)).
    + split; [unfold A;ring|]. split.
      * destruct (ca 1%nat) as [_ [da [d _]]].
        pose proof (derivable_pt_lim_mult _ _ _ _ _
          (derivable_pt_lim_minus _ _ _ _ _ (derivable_pt_lim_id (1/2))
             (derivable_pt_lim_const (1/2) (1/2))) (d (1/2) ltac:(lra))) as h.
        unfold minus_fct, id, fct_cte in h.
        replace ((1-0)*a (1/2)+(1/2-1/2)*da (1/2)) with (a (1/2)) in h by ring.
        exact h.
      * intros t ht.
        destruct (powered_side_root p hp s e (t-1/2) hs he ltac:(lra)) as [root sg].
        split.
        -- unfold A,a,r,scaleY. rewrite (form t ht),root. ring.
        -- now rewrite (form t ht).
Qed.
