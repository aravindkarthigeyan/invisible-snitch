(** Simultaneous shortening of a smooth list. The reference position is
    gamma(exp(-t) u). The reference tangent is its derivative in u.
    Both time derivatives need the second derivative of gamma, including
    at u=0,1, where the open neighborhood in SmoothArc matters. *)
From Coq Require Import Reals List Psatz Field.
From Snitch Require Export ProfileList AnalysisBase.
Local Open Scope R_scope.

Definition twice_on_unit (f:R->R) := forall x,0<=x<=1 ->
    derivable_pt_lim f x (diff f x) /\
    derivable_pt_lim (diff f) x (diff (diff f) x).

Lemma affine_twice l r (hl:0<l) (lr:l<r) (hr:r<1) f (smooth:Corder 2 f) :
    twice_on_unit (fun t=>f (l+(r-l)*t)).
Proof.
  destruct (proj2 smooth) as (g & dg & reg).
  destruct (proj2 reg) as (h & dh & _).
  set (a:=fun t=>l+(r-l)*t).
  set (b:=-l/(r-l)). set (c:=(1-l)/(r-l)).
  assert (ab:a b=0) by (unfold a,b;field;lra).
  assert (ac:a c=1) by (unfold a,c;field;lra).
  assert (inside:forall t,b<t<c -> 0<a t<1).
  { intros t ht. unfold a in *. split;nra. }
  assert (dg':forall t,b<t<c -> derivable_pt_lim (fun x=>f (a x)) t (g (a t)*(r-l)))
    by (intros t ht;exact (derivable_pt_lim_comp _ _ _ _ _ (unit_affine_deriv l r t)
                         (dg _ (inside t ht)))).
  change (twice_on_unit (fun t=>f (a t))).
  intros x hx. assert (pt:b<x<c) by (unfold a in *;split;nra).
  assert (d:derivable_pt_lim (diff (fun t=>f (a t))) x ((h (a x)*(r-l))*(r-l))).
  { apply (derivable_pt_lim_locally_ext (fun t=>g (a t)*(r-l)) _ _ _ _ _ pt).
    - intros t ht. symmetry. exact (diff_eq _ _ _ (dg' t ht)).
    - pose proof (derivable_pt_lim_mult _ _ _ _ _
        (derivable_pt_lim_comp _ _ _ _ _ (unit_affine_deriv l r x) (dh _ (inside x pt)))
        (derivable_pt_lim_const (r-l) x)) as D.
      rewrite Rmult_0_r,Rplus_0_r in D. exact D. }
  split.
  - rewrite (diff_eq _ _ _ (dg' x pt)). exact (dg' x pt).
  - rewrite (diff_eq _ _ _ d). exact d.
Qed.

Lemma smooth_arc_twice A (sm:SmoothArc A) :
    twice_on_unit (ax A) /\ twice_on_unit (ay A).
Proof.
  destruct sm as (P & l & r & hl & lr & hr & reg & _ & ->).
  destruct (proj1 reg 2%nat) as [x y].
  exact (conj (affine_twice _ _ hl lr hr _ x) (affine_twice _ _ hl lr hr _ y)).
Qed.

Definition coord_box M (f:R->R) :=
  forall x,0<=x<=1 -> Rabs (f x)<=M /\ Rabs (diff f x)<=M.

Lemma coord_box_norm M f (bound:Small 1 M f) : coord_box M f.
Proof.
  destruct bound as (bd & g & dg & bound).
  intros x hx. rewrite (diff_eq _ _ _ (dg x hx)).
  exact (conj (proj2 (bd x hx)) (proj2 (proj1 bound x hx))).
Qed.

Lemma smooth_list_box L (sm:SmoothList L) :
    exists M,1<=M /\ forall A,In A L -> coord_box M (ax A) /\ coord_box M (ay A).
Proof.
  destruct (smooth_list_frames 1 L sm) as [_ [data _]]. clear sm.
  induction L as [|A L ih].
  - exists 1. split;[lra|intros B mem;contradiction].
  - destruct (data A (or_introl eq_refl)) as ((m & xm) & (n & yn) & _).
    destruct (ih (fun B mem=>data B (or_intror mem))) as (k & hk & bound).
    set (M:=Rmax k (Rmax m n)).
    assert (big:k<=M /\ m<=M /\ n<=M) by (unfold M,Rmax;repeat destruct Rle_dec;lra).
    exists M. split;[lra|]. intros B [<-|mem].
    + split;apply coord_box_norm;[eapply small_increase;[exact xm|lra]|
                                 eapply small_increase;[exact yn|lra]].
    + destruct (bound B mem) as [x y].
      split;intros t ht;specialize (x t ht);specialize (y t ht);lra.
Qed.

Definition contract_arc (t:R) (A:FarArc) : FarArc :=
  {|ax:=fun u=>ax A (exp (-t)*u); ay:=fun u=>ay A (exp (-t)*u)|}.

Definition short_value (f:R->R) (x:R) := -x*diff f x.
Definition short_slope (f:R->R) (x:R) := -(diff f x+x*diff (diff f) x).

Lemma short_value_D f (twice:twice_on_unit f) x (hx:0<=x<=1) :
    derivable_pt_lim (short_value f) x (short_slope f x).
Proof.
  pose proof (derivable_pt_lim_mult _ _ _ _ _
        (derivable_pt_lim_opp id x 1 (derivable_pt_lim_id x))
        (proj2 (twice x hx))) as h.
  unfold short_slope. replace (- (diff f x+x*diff (diff f) x)) with
    ((-1)*diff f x+ -x*diff (diff f) x) by ring. exact h.
Qed.

Lemma shorten_scale t (ht:0<=t) : 0<exp (-t)<=1.
Proof.
  split;[apply exp_pos|].
  destruct (Req_dec t 0) as [->|ne].
  - rewrite Ropp_0,exp_0. lra.
  - rewrite <-exp_0. left. apply exp_increasing. lra.
Qed.

Lemma shorten_range t u (ht:0<=t) (hu:0<=u<=1) : 0<=exp (-t)*u<=1.
Proof. pose proof (shorten_scale t ht). split;nra. Qed.

Lemma contract_derivative f (twice:twice_on_unit f) t u (ht:0<=t) (hu:0<=u<=1) :
    derivable_pt_lim (fun x=>f (exp (-t)*x)) u (exp (-t)*diff f (exp (-t)*u)).
Proof.
  rewrite Rmult_comm. pose proof (derivable_pt_lim_scal id (exp (-t)) u 1
    (derivable_pt_lim_id u)) as d. rewrite Rmult_1_r in d.
  exact (derivable_pt_lim_comp _ _ _ _ _ d (proj1 (twice _ (shorten_range t u ht hu)))).
Qed.

Lemma contract_time f (twice:twice_on_unit f) t u (ht:0<=t) (hu:0<=u<=1) :
    derivable_pt_lim (fun s=>f (exp (-s)*u)) t (short_value f (exp (-t)*u)) /\
    derivable_pt_lim (fun s=>exp (-s)*diff f (exp (-s)*u)) t
      (exp (-t)*short_slope f (exp (-t)*u)).
Proof.
  destruct (twice _ (shorten_range t u ht hu)) as [df ddf].
  assert (dt:derivable_pt_lim (fun s=>exp (-s)) t (-exp (-t))).
  { replace (-exp (-t)) with (exp (-t)* -1) by ring.
    exact (derivable_pt_lim_comp _ _ _ _ _ (derivable_pt_lim_opp _ _ _ (derivable_pt_lim_id t))
      (derivable_pt_lim_exp (-t))). }
  pose proof (derivable_pt_lim_mult _ _ _ _ _ dt (derivable_pt_lim_const u t)) as da.
  rewrite Rmult_0_r,Rplus_0_r in da.
  split.
  - unfold short_value. replace (- (exp (-t)*u)*diff f (exp (-t)*u)) with
      (diff f (exp (-t)*u)*(-exp (-t)*u)) by ring.
    exact (derivable_pt_lim_comp _ _ _ _ _ da df).
  - unfold short_slope. replace (exp (-t)* - (diff f (exp (-t)*u)+
        exp (-t)*u*diff (diff f) (exp (-t)*u))) with
      (-exp (-t)*diff f (exp (-t)*u)+exp (-t)*
        (diff (diff f) (exp (-t)*u)*(-exp (-t)*u))) by ring.
    exact (derivable_pt_lim_mult _ _ _ _ _ dt (derivable_pt_lim_comp _ _ _ _ _ da ddf)).
Qed.
