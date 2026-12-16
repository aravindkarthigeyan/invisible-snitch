(** A splitting step for any polynomial Hamiltonian. Its displacement
    divided by the step size extends polynomially to zero, with value
    equal to the Hamiltonian vector field. Thus the step agrees with
    the Euler update to order two uniformly in spatial C^1 on boxes. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Export HamDecomp.
Local Open Scope R_scope.

Definition euler_map (t:R) (F:Map2) : Map2 :=
  fun x y=>(x+t*fst (F x y),y+t*snd (F x y)).

Fixpoint split_velocity (L:list HamTerm) (t:R) : Map2 :=
  match L with
  | nil => fun x y=>(0,0)
  | (c,h,j)::K => fun x y=>
      let u:=split_velocity K t x y in
      let d:=slope c h j (x+t*fst u) (y+t*snd u) in
      (fst u+h*d,snd u-d)
  end.

Definition split_map L t := euler_map t (split_velocity L t).

Lemma split_map_flow L t : SplitFlow (split_map L t).
Proof.
  induction L as [|[[c h] j] K ih].
  - assert (id:split_map nil t=flow 0 0 O t).
    { apply map_eq. intros x y. unfold split_map,euler_map,flow,slope.
      cbn [split_velocity fst snd]. f_equal;ring. }
    rewrite id. apply one_term.
  - assert (eq:split_map ((c,h,j)::K) t=after (flow c h j t) (split_map K t)).
    { apply map_eq. intros x y. unfold split_map,euler_map,after,flow.
      cbn [split_velocity fst snd]. f_equal;ring. }
    exact (eq_ind_r SplitFlow (split_step _ _ (one_term _ _ _ _) ih) eq).
Qed.

Lemma split_velocity_poly L : PolyFamily (split_velocity L).
Proof.
  induction L as [|[[c h] j] K [u v]].
  - split;exact (pk 0).
  - set (U:=fun t x y=>fst (split_velocity K t x y)) in *.
    set (V:=fun t x y=>snd (split_velocity K t x y)) in *.
    assert (d:Poly (fun t x y=>slope c h j (x+t*U t x y) (y+t*V t x y))).
    { unfold slope. apply pmul;[apply pk|]. apply ppow. apply padd.
      - apply padd;[apply px|]. apply pmul;[apply pe|exact u].
      - apply pmul;[apply pk|]. apply padd;[apply py|]. apply pmul;[apply pe|exact v]. }
    split;cbn [split_velocity fst snd].
    + apply padd;[exact u|]. apply pmul;[apply pk|exact d].
    + apply pminus;assumption.
Qed.

Lemma split_field L x y :
    let u:=split_velocity L 0 x y in
    partials (ham_sum L) x y (-snd u) (fst u).
Proof.
  induction L as [|[[c h] j] K ih].
  - cbn [split_velocity fst snd]. rewrite Ropp_0.
    split;apply derivable_pt_lim_const.
  - cbn [split_velocity fst snd]. rewrite !Rmult_0_l,!Rplus_0_r.
    destruct (ham_partials c h j x y) as [a b].
    destruct ih as [u v].
    replace (- (snd (split_velocity K 0 x y)-slope c h j x y)) with
      (slope c h j x y+ -snd (split_velocity K 0 x y)) by ring.
    rewrite (Rplus_comm (fst (split_velocity K 0 x y))).
    exact (conj (derivable_pt_lim_plus _ _ _ _ _ a u)
                (derivable_pt_lim_plus _ _ _ _ _ b v)).
Qed.

Definition HamField (H:R->R->R) (F:Map2) :=
    forall x y, partials H x y (-snd (F x y)) (fst (F x y)).

Lemma split_field_agree (H:R->R->R) c L
    (eq:forall x y,H x y=c+ham_sum L x y) :
    HamField H (split_velocity L 0).
Proof.
  intros x y. destruct (split_field L x y) as [u v].
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const c x) u) as dx.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const c y) v) as dy.
  rewrite Rplus_0_l in dx,dy.
  split.
  - eapply derivable_pt_lim_ext;[|exact dx]. intro z. symmetry. apply eq.
  - eapply derivable_pt_lim_ext;[|exact dy]. intro z. symmetry. apply eq.
Qed.

Lemma close1_update r M f g t (a:R->R->R) (pa:Poly (fun _ x y=>a x y))
    (near:close1 r M f g) :
    close1 (Rabs t*r) M (fun x y=>a x y+t*f x y) (fun x y=>a x y+t*g x y).
Proof.
  destruct (poly_diff _ pa) as (ax & ay & _ & _ & der).
  intros x y hx hy. destruct (der 0 x y) as [A B].
  destruct (near x y hx hy) as (elem & dx & dy & ux & uy & [F G] & [U V] & X & Y).
  assert (aux:forall b p q,within r p q -> within (Rabs t*r) (b+t*p) (b+t*q)).
  { intros b p q bound. unfold within in *.
    replace (b+t*p-(b+t*q)) with (t*(p-q)) by ring.
    rewrite Rabs_mult. apply Rmult_le_compat_l;[apply Rabs_pos|exact bound]. }
  split;[apply aux;exact elem|].
  exists (ax 0 x y+t*dx),(ay 0 x y+t*dy),(ax 0 x y+t*ux),(ay 0 x y+t*uy).
  split.
  - exact (conj (derivable_pt_lim_plus _ _ _ _ _ A (derivable_pt_lim_scal _ _ _ _ F))
      (derivable_pt_lim_plus _ _ _ _ _ B (derivable_pt_lim_scal _ _ _ _ G))).
  - split.
    + exact (conj (derivable_pt_lim_plus _ _ _ _ _ A (derivable_pt_lim_scal _ _ _ _ U))
        (derivable_pt_lim_plus _ _ _ _ _ B (derivable_pt_lim_scal _ _ _ _ V))).
    + split;apply aux;assumption.
Qed.

Lemma split_step_bound L M (hM:0<=M) :
    exists C,0<=C /\ forall t,Rabs t<=1 ->
      near (t^2*C) M (split_map L t) (euler_map t (split_velocity L 0)).
Proof.
  destruct (split_velocity_poly L) as [u v].
  destruct (uniform_poly_C1 _ _ u hM) as (a & pa & A).
  destruct (uniform_poly_C1 _ _ v hM) as (b & pb & B).
  exists (a+b). split;[lra|]. intros t ht.
  replace (t^2*(a+b)) with (Rabs t*(Rabs t*(a+b))).
  2:{ rewrite <-Rmult_assoc,<-Rabs_mult,Rabs_right by nra. ring. }
  split.
  - refine (close1_update _ _ _ _ t (fun x _=>x) px _).
    eapply close1_widen;[exact (A t ht)|]. apply Rmult_le_compat_l;[apply Rabs_pos|lra].
  - refine (close1_update _ _ _ _ t (fun _ y=>y) py _).
    eapply close1_widen;[exact (B t ht)|]. apply Rmult_le_compat_l;[apply Rabs_pos|lra].
Qed.

Theorem polynomial_splitting f (pf:Poly f) e :
    exists c L,(forall x y,f e x y=c+ham_sum L x y) /\
      HamField (f e) (split_velocity L 0) /\
      (forall t,SplitFlow (split_map L t)) /\
      forall M,0<=M -> exists C,0<=C /\ forall t,Rabs t<=1 ->
        near (t^2*C) M (split_map L t) (euler_map t (split_velocity L 0)).
Proof.
  destruct (polynomial_hamiltonian f pf e) as (c & L & eq).
  exists c,L. split; [assumption|].
  split; [exact (split_field_agree _ _ _ eq)|].
  split; [apply split_map_flow|apply split_step_bound].
Qed.
