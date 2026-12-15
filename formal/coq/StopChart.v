(** At the stopped crossing, division by the local parameter removes
    the apparent singularity. The scale and the quotient are constructed
    on an open interval containing the new endpoint. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export StopScale DivideInterior FirstCut SmoothWait.
From Snitch Require Import InverseSmooth Geometry.
Local Open Scope R_scope.

Lemma stop_B p (hp:(2<=p)%nat) x y (hx:forall n,Corder n x) (hy:forall n,Corder n y)
    (px:forall t,0<t<1 -> 0<x t) (yz:y (1/2)=0)
    (dx:derivable_pt_lim x (1/2) 0) (dy:derivable_pt_lim y (1/2) 0) :
  exists g:R->R,(forall n,Corder n g) /\ g (1/2)=0 /\
    forall t,0<t<1 ->
      remainingB p (x t) (y t) (cutTime p (x (1/2)))=(t-1/2)*g t.
Proof.
  set (b:=fun t=>straightB p (x t) (y t)).
  assert (hb:forall n,Corder n b).
  { intro n. unfold b,straightB. apply corder_plus; [apply hx|].
    apply corder_mult; [apply corder_const|apply corder_length;auto]. }
  assert (id:forall t,range (x t) (y t)=length (x t) (y t))
    by (intro t;unfold range,length,norm2,length2;f_equal;ring).
  assert (pos:0<x (1/2)) by (apply px;lra).
  assert (at0:range (x (1/2)) (y (1/2))=x (1/2)).
  { unfold range,norm2. rewrite yz. replace (0^2) with 0 by ring.
    rewrite Rplus_0_r,sqrt_pow2; lra. }
  assert (dn:derivable_pt_lim (fun t=>length (x t) (y t)) (1/2) 0).
  { eapply (derivable_pt_lim_ext (fun t=>range (x t) (y t))); [exact id|].
    pose proof (range_D x y (1/2) 0 0 ltac:(rewrite at0;lra) dx dy) as h.
    rewrite !Rmult_0_r,Rplus_0_l in h. unfold Rdiv in h. rewrite Rmult_0_l in h. exact h. }
  assert (db:derivable_pt_lim b (1/2) 0).
  { pose proof (derivable_pt_lim_mult _ _ _ _ _
      (derivable_pt_lim_const (normalized p) (1/2)) dn) as h.
    pose proof (derivable_pt_lim_plus _ _ _ _ _ dx h) as d.
    rewrite !Rmult_0_l,!Rmult_0_r,!Rplus_0_l in d. exact d. }
  destruct (divide_interior_zero b (1/2) hb ltac:(lra) db)
    as [g [cg [eq zero]]].
  exists g. split; [exact cg|]. split; [exact zero|].
  intros t ht. rewrite <- (eq _ ht). unfold b. rewrite cut_time_shift by exact hp.
  unfold straightB. rewrite <-id,<-id,at0. ring.
Qed.

Definition SmoothEnd p s (P Q:Path) :=
    Q (1/2)=cut_end (normalized p) s /\
    (forall n,Corder n (X Q) /\ Corder n (Y Q)) /\
    (exists dx dy,Velocity Q (1/2) dx dy /\ 0<dx*dx+dy*dy) /\
    forall t,1/2<t<1 -> Y P t<>0 /\
      Q t=endAfter p (cutTime p (X P (1/2))) (P t).

Theorem stop_chart p (hp:(2<=p)%nat) s e (hs:s*s=1) (he:0<e)
    (P:Path) (hx:forall n,Corder n (X P)) (hy:forall n,Corder n (Y P))
    (px:forall t,0<t<1 -> 0<X P t) (yz:Y P (1/2)=0)
    (dx:derivable_pt_lim (X P) (1/2) 0) (dy:derivable_pt_lim (Y P) (1/2) 0)
    (form:forall t,1/2<t<1 -> Y P t=s*e*(t-1/2)^p) :
  exists Q,SmoothEnd p s P Q.
Proof.
  destruct (stop_scale p hp s e hs he _ _ hx hy px form)
    as [a [A [ca [pa [eA [cA [zA [dA phys]]]]]]]].
  destruct (stop_B p hp _ _ hx hy px yz dx dy) as [g [cg [zg eq]]].
  set (u:=fun t=>g t/a t).
  assert (cu:forall n,Corder n u).
  { intro n. apply corder_div; [apply cg|apply ca|].
    intros t ht. specialize (pa t ht). lra. }
  assert (zu:u (1/2)=0) by (unfold u; rewrite zg;unfold Rdiv;ring).
  exists (waiting_chart p s A u).
  split; [unfold waiting_chart; rewrite zA,zu; exact (wait_land_end p hp s hs)|].
  split; [intro n; apply waiting_chart_smooth;auto|]. split.
  - exact (proj2 (proj2 (waiting_chart_regular p hp s hs A u (cA 1%nat)
      (cu 1%nat) (1/2) ltac:(lra) zA (a (1/2)) (pa (1/2) ltac:(lra)) dA))).
  - intros t ht. assert (nz:Y P t<>0).
    { rewrite (form t ht). pose proof (pow_lt (t-1/2) p ltac:(lra)).
      apply Rmult_integral_contrapositive. split; nra. }
    split; [exact nz|]. destruct (phys t ht) as [scale sign].
    unfold endAfter,runEnd,waiting_chart. change (fst (P t)) with (X P t).
    change (snd (P t)) with (Y P t).
    destruct (Req_EM_T (Y P t) 0);[contradiction|].
    rewrite sign,<-scale,wait_land_physical by
      (try assumption;rewrite scale;apply scaleY_pos).
    rewrite eq,eA by lra. unfold u. f_equal. field.
    specialize (pa t ltac:(lra)). split;lra.
Qed.
