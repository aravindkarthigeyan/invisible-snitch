(** An explicit lift of the rotated gradient of f(x)g(y). Only the
    first three derivatives of each factor enter the uniform estimates. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export TensorBox.
Local Open Scope R_scope.

Definition tensor_field (f g:R->R) : Map2 :=
  fun x y=>(f x*diff g y,-(diff f x*g y)).

Definition tensor_jets (f g:R->R) (z:JState) : JState :=
  let x:=z JX in let y:=z JY in let u:=z JU in let v:=z JV in
  jdata (f x*diff g y) (-(diff f x*g y))
    (diff f x*u*diff g y+f x*(diff (diff g) y*v))
    (-(diff (diff f) x*u*g y+diff f x*(diff g y*v))).

Definition tensor_smooth (f:R->R) :=
  forall x,derivable_pt_lim f x (diff f x) /\
      derivable_pt_lim (diff f) x (diff (diff f) x).

Lemma tensor_poly_smooth f (p:Poly (fun _ x _=>f x)) : tensor_smooth f.
Proof.
  intro x. exact (conj (poly_univariate_D _ p x) (poly_univariate_D _ (poly_dx _ p) x)).
Qed.

Lemma tensor_wide_smooth f (w:wide_order 3 f) : tensor_smooth f.
Proof.
  destruct (proj2 w) as (g & d & s),(proj2 s) as (h & dg & _).
  assert (eq:diff f=g) by (apply functional_extensionality;intro;apply diff_eq,d).
  intro x. rewrite eq,(diff_eq _ _ _ (dg x)). exact (conj (d x) (dg x)).
Qed.

Lemma tensor_lift f g (sf:tensor_smooth f) (sg:tensor_smooth g) :
    HamField (fun x y=>f x*g y) (tensor_field f g) /\
    ActsOnJets (tensor_field f g) (tensor_jets f g).
Proof.
  split.
  - intros x y. unfold tensor_field. cbn [fst snd]. rewrite Ropp_involutive.
    split.
    + pose proof (derivable_pt_lim_mult _ _ _ _ _ (proj1 (sf x))
        (derivable_pt_lim_const (g y) x)) as dx.
      rewrite Rmult_0_r,Rplus_0_r in dx. exact dx.
    + exact (derivable_pt_lim_scal _ _ _ _ (proj1 (sg y))).
  - intros a b t z (eq & ey & da & db). unfold tensor_field,tensor_jets.
    cbn [fst snd jdata]. rewrite <-eq,<-ey.
    split;[reflexivity|]. split;[reflexivity|]. split.
    + exact (derivable_pt_lim_mult _ _ _ _ _
        (derivable_pt_lim_comp _ _ _ _ _ da (proj1 (sf (a t))))
        (derivable_pt_lim_comp _ _ _ _ _ db (proj2 (sg (b t))))).
    + exact (derivable_pt_lim_opp _ _ _ (derivable_pt_lim_mult _ _ _ _ _
        (derivable_pt_lim_comp _ _ _ _ _ da (proj2 (sf (a t))))
        (derivable_pt_lim_comp _ _ _ _ _ db (proj1 (sg (b t)))))).
Qed.

Definition add_field (F G:Map2) : Map2 :=
  fun x y=>(fst (F x y)+fst (G x y),snd (F x y)+snd (G x y)).
Definition add_jet (U V:JState->JState) (z:JState) : JState := fun i=>U z i+V z i.

Lemma add_field_lift A B F G U V (f:HamField A F) (g:HamField B G)
    (u:ActsOnJets F U) (v:ActsOnJets G V) :
    HamField (fun x y=>A x y+B x y) (add_field F G) /\
    ActsOnJets (add_field F G) (add_jet U V).
Proof.
  split.
  - intros x y. destruct (f x y) as [p q],(g x y) as [r s].
    unfold add_field. cbn [fst snd].
    replace (- (snd (F x y)+snd (G x y))) with (-snd (F x y)+ -snd (G x y)) by ring.
    exact (conj (derivable_pt_lim_plus _ _ _ _ _ p r) (derivable_pt_lim_plus _ _ _ _ _ q s)).
  - intros a b t z h. destruct (u _ _ _ _ h) as (x & y & dx & dy).
    destruct (v _ _ _ _ h) as (X & Y & dX & dY).
    unfold add_field,add_jet. cbn [fst snd]. split;[now rewrite x,X|].
    split;[now rewrite y,Y|].
    exact (conj (derivable_pt_lim_plus _ _ _ _ _ dx dX) (derivable_pt_lim_plus _ _ _ _ _ dy dY)).
Qed.

Definition tensor_constant P := 1+2*P*P+(2*(2*P*P)*P+2*P*(2*P*P)).

Lemma tensor_estimate M P e f g a b (h:1<=P) (pm:M<=P) (pe:0<e)
    (f0:scalar_pair M P e (fun z=>f (z JX)) (fun z=>a (z JX)))
    (f1:scalar_pair M P e (fun z=>diff f (z JX)) (fun z=>diff a (z JX)))
    (f2:scalar_pair M P e (fun z=>diff (diff f) (z JX)) (fun z=>diff (diff a) (z JX)))
    (g0:scalar_pair M P e (fun z=>g (z JY)) (fun z=>b (z JY)))
    (g1:scalar_pair M P e (fun z=>diff g (z JY)) (fun z=>diff b (z JY)))
    (g2:scalar_pair M P e (fun z=>diff (diff g) (z JY)) (fun z=>diff (diff b) (z JY))) i :
    scalar_pair M (tensor_constant P) e
        (fun z=>tensor_jets f g z i) (fun z=>tensor_jets a b z i).
Proof.
  pose proof (scalar_coord M P e pm h pe JU) as u.
  pose proof (scalar_coord M P e pm h pe JV) as v.
  pose proof (Rmult_le_pos _ _ (Rle_0_sqr P) (Rlt_le 0 P ltac:(lra))) as cube.
  unfold Rsqr in cube. unfold tensor_constant.
  destruct i.
  - refine (scalar_widen _ _ _ _ _ _ (scalar_mult _ _ _ _ _ _ _ _ f0 g1) _ pe). nra.
  - refine (scalar_widen _ _ _ _ _ _ (scalar_opp _ _ _ _ _
        (scalar_mult _ _ _ _ _ _ _ _ f1 g0)) _ pe). nra.
  - refine (scalar_widen _ _ _ _ _ _ (scalar_plus _ _ _ _ _ _ _ _
      (scalar_mult _ _ _ _ _ _ _ _ (scalar_mult _ _ _ _ _ _ _ _ f1 u) g1)
      (scalar_mult _ _ _ _ _ _ _ _ f0 (scalar_mult _ _ _ _ _ _ _ _ g2 v))) _ pe).
    nra.
  - refine (scalar_widen _ _ _ _ _ _ (scalar_opp _ _ _ _ _
      (scalar_plus _ _ _ _ _ _ _ _
      (scalar_mult _ _ _ _ _ _ _ _ (scalar_mult _ _ _ _ _ _ _ _ f2 u) g0)
      (scalar_mult _ _ _ _ _ _ _ _ f1 (scalar_mult _ _ _ _ _ _ _ _ g1 v)))) _ pe).
    nra.
Qed.
