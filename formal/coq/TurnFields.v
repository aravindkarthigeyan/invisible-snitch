(** A single straight run can replace the rotating turn. Normalize
    the initial radius to one. In the axes of the straight run the
    center starts at (c,s). Write (x,y) for radial and transverse
    offsets and set T=1/(c-v), where c>v. The key identity is

      dU/dy = (1-v^2) (T v y^2/(r+1+x) - x r) / (Y r A),

    with U the argument of Finv. In particular dU/dy and d^2U/dy^2
    vanish at the center without evaluating any integral. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export TurnData.
From Snitch Require Import Bearing.
Local Open Scope R_scope.

Record TurnInput (p:nat) (c s T:R) : Prop := {
  ti_unit : c*c+s*s=1;
  ti_c : normalized p<c;
  ti_s : 0<s;
  ti_T : T*(c-normalized p)=1
}.

Definition trX c s x y := c*(1+x)-s*y.
Definition trY c s x y := s*(1+x)+c*y.
Definition trR x y := length (1+x) y.
Definition trA v c s x y :=
  Rpower (trY c s x y) (1-v)*Rpower (trR x y+trX c s x y) v.
Definition trB v c s T x y :=
  trX c s x y+v*trR x y-(1-v^2)*T.
Definition trU v c s T x y := trB v c s T x y/trA v c s x y.
Definition trAx v c s x y :=
  trA v c s x y*(s*trR x y+v*y)/(trY c s x y*trR x y).
Definition trAy v c s x y :=
  trA v c s x y*(c*trR x y-v*(1+x))/(trY c s x y*trR x y).
Definition trDen v c s x y := trY c s x y*trR x y*trA v c s x y.
Definition trUx v c s T x y :=
  (1-v^2)*(y*trR x y+T*(s*trR x y+v*y))/trDen v c s x y.
Definition trUyx v c s x y :=
  (1-v^2)*(-trR x y)/trDen v c s x y.
Definition trUyy v c s T x y :=
  (1-v^2)*(T*v)/(trR x y+(1+x))/trDen v c s x y.

Lemma trA_pos v c s x y : 0<trA v c s x y.
Proof. unfold trA,Rpower. apply Rmult_lt_0_compat;apply exp_pos. Qed.

Lemma trR_unit : trR 0 0=1.
Proof. unfold trR. destruct (bearing_length (1+0) 0);nra. Qed.

Lemma tr_len c s (unit:c*c+s*s=1) x y :
    length (trX c s x y) (trY c s x y)=trR x y.
Proof.
  unfold trR,length,length2,trX,trY.
  replace ((c*(1+x)-s*y)*(c*(1+x)-s*y)+(s*(1+x)+c*y)*(s*(1+x)+c*y))
    with ((c*c+s*s)*((1+x)*(1+x)+y*y)) by ring.
  now rewrite unit,Rmult_1_l.
Qed.

Lemma tr_box p (hp:(2<=p)%nat) c s T (inp:TurnInput p c s T)
    x y (hx:Rabs x<=s/4) (hy:Rabs y<=s/4) :
    0<1+x /\ 0<trR x y /\ 0<trY c s x y /\ 0<trR x y+trX c s x y.
Proof.
  destruct inp as [unit pc ps _]. pose proof (normalized_range _ hp).
  pose proof (Rle_abs x). pose proof (Rle_abs y).
  pose proof (Rle_abs (-x)) as ax. pose proof (Rle_abs (-y)) as ay.
  rewrite Rabs_Ropp in ax,ay.
  assert (bd:0<c<=1 /\ s<=1) by nra.
  assert (py:0<trY c s x y) by (unfold trY;nra).
  pose proof (proj1 (off_axis_length (trX c s x y) (trY c s x y) ltac:(lra))) as d.
  rewrite tr_len in d by assumption.
  split;[lra|]. split; [unfold trR;destruct (bearing_length (1+x) y);nra|auto].
Qed.

Lemma trA_calc v c s a y r Y D A f g
    (unit:c*c+s*s=1) (sq:r*r=a*a+y*y)
    (pr:0<r) (py:0<Y) (pd:0<D)
    (ey:Y=s*a+c*y) (ed:D=r+(c*a-s*y)) :
  A*((1-v)*(s*f+c*g)/Y+v*((a*f+y*g)/r+(c*f-s*g))/D)=
  A*(s*r+v*y)/(Y*r)*f + A*(c*r-v*a)/(Y*r)*g.
Proof.
  field_simplify_eq;try lra.
  rewrite ey,ed.
  apply Rminus_diag_uniq.
  transitivity (A*v*((s*f+c*g)*(a*a+y*y-r*r)+r*(y*f-a*g)*(c*c+s*s-1))).
  - ring.
  - rewrite unit,sq. ring.
Qed.

Lemma trU_calc v c s T x y r Y B A f g
    (unit:c*c+s*s=1) (time:T*(c-v)=1)
    (sq:r*r=(1+x)*(1+x)+y*y)
    (pr:0<r) (py:0<Y) (pa:0<A) (pos:0<1+x)
    (ey:Y=s*(1+x)+c*y)
    (eb:B=c*(1+x)-s*y+v*r-(1-v^2)*T) :
  (((c*f-s*g)+v*((1+x)*f+y*g)/r)*A-
   (A*(s*r+v*y)/(Y*r)*f + A*(c*r-v*(1+x))/(Y*r)*g)*B)/(A*A)=
  (1-v^2)*(y*r+T*(s*r+v*y))/(Y*r*A)*f+
  (x*((1-v^2)*(-r)/(Y*r*A))+y^2*((1-v^2)*(T*v)/(r+(1+x))/(Y*r*A)))*g.
Proof.
  assert (res:T*(c*r-v*(1+x))-(1+x)*r=T*v*y^2/(r+(1+x))-x*r).
  { apply (Rmult_eq_reg_r (r+(1+x)));[|lra].
    replace ((T*v*y^2/(r+(1+x))-x*r)*(r+(1+x)))
      with (T*v*y^2-x*r*(r+(1+x))) by (field;lra).
    apply Rminus_diag_uniq.
    transitivity ((T*(c-v)-1)*r*(r+(1+x)) + T*v*(r*r-((1+x)*(1+x)+y*y))).
    - ring.
    - rewrite time,sq. ring. }
  transitivity ((1-v^2)*(y*r+T*(s*r+v*y))/(Y*r*A)*f+
    (1-v^2)*(T*(c*r-v*(1+x))-(1+x)*r)/(Y*r*A)*g).
  - field_simplify_eq;try lra.
    rewrite ey,eb. apply Rminus_diag_uniq.
    transitivity (A*((s*f+c*g)*v*((1+x)*(1+x)+y*y-r*r)+
      r*(y*f-(1+x)*g)*(c*c+s*s-1))).
    + ring.
    + rewrite unit,sq. ring.
  - rewrite res. field;lra.
Qed.

Lemma tr_power_der f t df a (hf:derivable_pt_lim f t df) (pos:0<f t) :
    derivable_pt_lim (fun u=>Rpower (f u) a) t (Rpower (f t) a*(a*df/f t)).
Proof.
  assert (eq:Rpower (f t) a=f t*Rpower (f t) (a-1)).
  { replace (f t) with (Rpower (f t) 1) at 2 by (apply Rpower_1;assumption).
    rewrite <-Rpower_plus. replace (1+(a-1)) with a by ring. reflexivity. }
  rewrite eq. replace (f t*Rpower (f t) (a-1)*(a*df/f t))
    with (a*Rpower (f t) (a-1)*df) by (field;lra).
  exact (derivable_pt_lim_comp _ _ _ _ _ hf (derivable_pt_lim_power _ a pos)).
Qed.

Lemma trR_der x y t f g (pr:0<trR (x t) (y t))
    (hx:derivable_pt_lim x t f) (hy:derivable_pt_lim y t g) :
    derivable_pt_lim (fun u=>trR (x u) (y u)) t
      (((1+x t)*f+y t*g)/trR (x t) (y t)).
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const 1 t) hx) as hd.
  rewrite Rplus_0_l in hd.
  set (a:=fun u=>1+x u) in *.
  assert (pos:0<length2 (a t) (y t)).
  { pose proof (proj2 (bearing_length (a t) (y t))).
    change (0<length (a t) (y t)) in pr. unfold length2;nra. }
  pose proof (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_mult _ _ _ _ _ hd hd) (derivable_pt_lim_mult _ _ _ _ _ hy hy)) as sum.
  change (derivable_pt_lim (fun u=>length2 (a u) (y u)) t
      (f*a t+a t*f+(g*y t+y t*g))) in sum.
  pose proof (derivable_pt_lim_comp _ _ _ _ _ sum (derivable_pt_lim_sqrt _ pos)) as ds.
  change (derivable_pt_lim (fun u=>trR (x u) (y u)) t
     (/ (2*trR (x t) (y t))*(f*a t+a t*f+(g*y t+y t*g)))) in ds.
  replace (((1+x t)*f+y t*g)/trR (x t) (y t)) with
    (/ (2*trR (x t) (y t))*(f*a t+a t*f+(g*y t+y t*g))) by (unfold a;field;lra).
  exact ds.
Qed.

Section TurnJacobian.
Variables p:nat.
Hypothesis hp:(2<=p)%nat.
Variables c s T:R.
Hypothesis inp:TurnInput p c s T.
Let v:=normalized p.
Variables x y:R->R.
Variables t f g:R.
Hypothesis hx:Rabs (x t)<=s/4.
Hypothesis hy:Rabs (y t)<=s/4.
Hypothesis dx:derivable_pt_lim x t f.
Hypothesis dy:derivable_pt_lim y t g.

Lemma trX_der :
    derivable_pt_lim (fun u=>trX c s (x u) (y u)) t (c*f-s*g).
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const 1 t) dx) as da.
  rewrite Rplus_0_l in da.
  exact (derivable_pt_lim_minus _ _ _ _ _
    (derivable_pt_lim_scal _ c _ _ da) (derivable_pt_lim_scal _ s _ _ dy)).
Qed.

Lemma trY_der :
    derivable_pt_lim (fun u=>trY c s (x u) (y u)) t (s*f+c*g).
Proof.
  pose proof (derivable_pt_lim_plus _ _ _ _ _ (derivable_pt_lim_const 1 t) dx) as da.
  rewrite Rplus_0_l in da.
  exact (derivable_pt_lim_plus _ _ _ _ _
    (derivable_pt_lim_scal _ s _ _ da) (derivable_pt_lim_scal _ c _ _ dy)).
Qed.

Lemma trA_der :
    derivable_pt_lim (fun u=>trA v c s (x u) (y u)) t
      (trAx v c s (x t) (y t)*f+trAy v c s (x t) (y t)*g).
Proof.
  destruct (tr_box _ hp _ _ _ inp _ _ hx hy) as (pa & pr & py & pd).
  pose proof (trR_der _ _ _ _ _ pr dx dy) as dr.
  pose proof (tr_power_der _ _ _ (1-v) trY_der py) as d1.
  pose proof (tr_power_der _ _ _ v
    (derivable_pt_lim_plus _ _ _ _ _ dr trX_der) pd) as d2.
  unfold trAx,trAy.
  rewrite <-(trA_calc v c s (1+x t) (y t) _ _ _ _ _ _ (ti_unit _ _ _ _ inp)
    (proj2 (bearing_length (1+x t) (y t))) pr py pd eq_refl eq_refl).
  pose proof (derivable_pt_lim_mult _ _ _ _ _ d1 d2) as dd.
  unfold trA. unfold plus_fct in dd.
  match type of dd with
  | derivable_pt_lim _ _ ?d => replace d with
    (Rpower (trY c s (x t) (y t)) (1-v)*Rpower (trR (x t) (y t)+trX c s (x t) (y t)) v*
    ((1-v)*(s*f+c*g)/trY c s (x t) (y t)+
    v*(((1+x t)*f+y t*g)/trR (x t) (y t)+(c*f-s*g))/
      (trR (x t) (y t)+trX c s (x t) (y t)))) in dd by ring
  end.
  exact dd.
Qed.

Lemma trU_der :
    derivable_pt_lim (fun u=>trU v c s T (x u) (y u)) t
      (trUx v c s T (x t) (y t)*f+
        (x t*trUyx v c s (x t) (y t)+(y t)^2*trUyy v c s T (x t) (y t))*g).
Proof.
  destruct (tr_box _ hp _ _ _ inp _ _ hx hy) as (pa & pr & py & pd).
  pose proof (trR_der _ _ _ _ _ pr dx dy) as dr.
  assert (db:derivable_pt_lim (fun u=>trB v c s T (x u) (y u)) t
       ((c*f-s*g)+v*((1+x t)*f+y t*g)/trR (x t) (y t))).
  { pose proof (derivable_pt_lim_minus _ _ _ _ _
      (derivable_pt_lim_plus _ _ _ _ _ trX_der (derivable_pt_lim_scal _ v _ _ dr))
      (derivable_pt_lim_const ((1-v^2)*T) t)) as d.
    rewrite Rminus_0_r in d. unfold Rdiv in d |- *. rewrite Rmult_assoc. exact d. }
  pose proof (trA_pos v c s (x t) (y t)) as pos.
  unfold trUx,trUyx,trUyy,trDen.
  rewrite <-(trU_calc v c s T (x t) (y t) _ _ (trB v c s T (x t) (y t)) _ _ _
    (ti_unit _ _ _ _ inp) (ti_T _ _ _ _ inp) (proj2 (bearing_length (1+x t) (y t)))
    pr py pos pa eq_refl eq_refl).
  exact (derivable_pt_lim_div _ _ _ _ _ db trA_der (Rgt_not_eq _ _ pos)).
Qed.
End TurnJacobian.

Lemma tr_jc_div f g (hf:joint_cont f 0 0) (hg:joint_cont g 0 0)
    (pos:0<g 0 0) : joint_cont (fun x y=>f x y/g x y) 0 0.
Proof.
  apply (jc_at_mul f (fun x y=>/g x y));[exact hf|].
  apply (jc_at_comp g Rinv);[exact hg|].
  exact (continuity_pt_inv id _ (cont_d _ _ _ (derivable_pt_lim_id _)) (Rgt_not_eq _ _ pos)).
Qed.

Lemma tr_jc_R : JC trR.
Proof.
  unfold trR,length,length2. apply jc_sqrt.
  - repeat first [apply jc_add|apply jc_mul|apply jc_const|apply jc_x|apply jc_a].
  - intros. apply Rplus_le_le_0_compat;apply Rle_0_sqr.
Qed.

Lemma tr_jc_X c s : JC (trX c s).
Proof.
  unfold trX. apply jc_sub;repeat first [apply jc_add|apply jc_mul|apply jc_const|apply jc_x|apply jc_a].
Qed.

Lemma tr_jc_Y c s : JC (trY c s).
Proof.
  unfold trY. repeat first [apply jc_add|apply jc_mul|apply jc_const|apply jc_x|apply jc_a].
Qed.

Lemma tr_jc_A v c s (py:0<trY c s 0 0) (pd:0<trR 0 0+trX c s 0 0) :
    joint_cont (trA v c s) 0 0.
Proof.
  unfold trA. apply jc_at_mul.
  - apply (jc_at_comp (trY c s) (fun x=>Rpower x (1-v)));[apply tr_jc_Y|].
    exact (cont_d _ _ _ (derivable_pt_lim_power _ _ py)).
  - apply (jc_at_comp (fun x y=>trR x y+trX c s x y) (fun x=>Rpower x v)).
    + apply jc_at_add;[apply tr_jc_R|apply tr_jc_X].
    + exact (cont_d _ _ _ (derivable_pt_lim_power _ _ pd)).
Qed.

Lemma tr_jc_fields v c s T (py:0<trY c s 0 0) (pd:0<trR 0 0+trX c s 0 0) :
    joint_cont (trA v c s) 0 0 /\
    joint_cont (trU v c s T) 0 0 /\
    joint_cont (trAx v c s) 0 0 /\
    joint_cont (trAy v c s) 0 0 /\
    joint_cont (trUx v c s T) 0 0 /\
    joint_cont (trUyx v c s) 0 0 /\
    joint_cont (trUyy v c s T) 0 0.
Proof.
  pose proof (tr_jc_A v c s py pd) as ca.
  pose proof (trA_pos v c s 0 0) as pa.
  assert (pr:0<trR 0 0) by (rewrite trR_unit;lra).
  assert (den:0<trY c s 0 0*trR 0 0) by now apply Rmult_lt_0_compat.
  assert (cd:joint_cont (trDen v c s) 0 0).
  { unfold trDen. apply jc_at_mul;[apply jc_at_mul;[apply tr_jc_Y|apply tr_jc_R]|exact ca]. }
  assert (pos:0<trDen v c s 0 0) by now apply Rmult_lt_0_compat.
  split;[exact ca|]. split.
  - unfold trU. apply tr_jc_div;[|exact ca|exact pa].
    unfold trB. apply jc_sub;[apply jc_add;[apply tr_jc_X|apply jc_scale,tr_jc_R]|apply jc_const].
  - split.
    + unfold trAx. apply tr_jc_div;[apply jc_at_mul;[exact ca|]| |exact den].
      * apply jc_add;apply jc_scale;[apply tr_jc_R|apply jc_a].
      * apply jc_mul;[apply tr_jc_Y|apply tr_jc_R].
    + split.
      * unfold trAy. apply tr_jc_div;[apply jc_at_mul;[exact ca|]| |exact den].
        -- apply jc_sub;apply jc_scale;[apply tr_jc_R|apply jc_add;[apply jc_const|apply jc_x]].
        -- apply jc_mul;[apply tr_jc_Y|apply tr_jc_R].
      * split.
        -- unfold trUx. apply tr_jc_div;[|exact cd|exact pos].
           apply jc_scale,jc_add.
           ++ apply jc_mul;[apply jc_a|apply tr_jc_R].
           ++ apply jc_scale,jc_add;apply jc_scale;[apply tr_jc_R|apply jc_a].
        -- split.
           ++ unfold trUyx. apply tr_jc_div;[|exact cd|exact pos].
              apply jc_scale,jc_opp,tr_jc_R.
           ++ unfold trUyy. apply tr_jc_div;[|exact cd|exact pos].
              apply tr_jc_div;[apply jc_const| |lra].
              apply jc_add;[apply tr_jc_R|apply jc_add;[apply jc_const|apply jc_x]].
Qed.

Lemma tr_gains p (hp:(2<=p)%nat) c s T (inp:TurnInput p c s T) :
    0<trAy (normalized p) c s 0 0 /\ 0<trUx (normalized p) c s T 0 0.
Proof.
  pose proof (normalized_range p hp) as hv.
  destruct inp as [unit pc ps time].
  assert (pt:0<T) by nra.
  assert (py:0<trY c s 0 0) by (unfold trY;lra).
  pose proof (trA_pos (normalized p) c s 0 0) as pa.
  unfold trAy,trUx,trDen. rewrite trR_unit. split.
  - apply Rdiv_lt_0_compat;[apply Rmult_lt_0_compat|];lra.
  - apply Rdiv_lt_0_compat;apply Rmult_lt_0_compat;nra.
Qed.
