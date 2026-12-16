(** Polynomial approximation of a finite separated Hamiltonian, its
    gradient and the action of its Hessian, with a common bound for
    the lifted vector fields on a prescribed compact box. *)
From Coq Require Import Reals List Psatz Field.
From Snitch Require Export TensorLift Density.
From Snitch Require Import RegularMotion.
Local Open Scope R_scope.

Lemma tensor_approx M (pm:1<=M) H (th:Tensor H) :
  exists F U K,HamField H F /\ ActsOnJets F U /\ 1<=K /\
    forall e,0<e<=1 ->
      exists (P:ScalarFamily) G V,Poly P /\ HamField (P 0) G /\ ActsOnJets G V /\
        forall i,scalar_pair M K e (fun z=>U z i) (fun z=>V z i).
Proof.
  induction th as [f g sf sg|A B ha (F & U & K & f & act & pk & first)
                              hb (G & V & L & g & act' & pl & second)].
  - destruct (wide_dbox 3 M ltac:(lra) f sf) as (B & pb & fb).
    destruct (wide_dbox 3 M ltac:(lra) g sg) as (C & pc & gc).
    set (D:=M+B+C+1). assert (pd:1<=D) by (unfold D;lra).
    destruct (tensor_lift f g (tensor_wide_smooth _ sf) (tensor_wide_smooth _ sg))
      as [ham jet].
    exists (tensor_field f g),(tensor_jets f g),(tensor_constant D).
    split;[exact ham|]. split;[exact jet|]. split.
    { unfold tensor_constant.
      assert (cube:0<=D*D*D) by (repeat apply Rmult_le_pos;lra).
      nra. }
    intros e [pe le].
    destruct (dbox_approx 3 M B f ltac:(lra) fb e pe) as (a & pa & ba & ca).
    destruct (dbox_approx 3 M C g ltac:(lra) gc e pe) as (b & pg & bb & cb).
    destruct (tensor_lift a b (tensor_poly_smooth _ pa) (tensor_poly_smooth _ pg))
      as [poly jet'].
    exists (fun _ x y=>a x*b y),(tensor_field a b),(tensor_jets a b).
    split.
    + apply pmul;[exact pa|]. exact (poly_subst _ pg _ _ _ Shear.pe Shear.py Shear.py).
    + split;[exact poly|]. split;[exact jet'|].
      assert (pb':B+e<=D) by (unfold D;lra).
      assert (pc':C+e<=D) by (unfold D;lra).
      assert (dm:M<=D) by (unfold D;lra).
      pose proof (proj2 (proj2 fb)) as f1. pose proof (proj2 (proj2 ba)) as a1.
      pose proof (proj2 (proj2 gc)) as g1. pose proof (proj2 (proj2 bb)) as b1.
      exact (tensor_estimate M D e f g a b pd dm pe
        (scalar_univ _ _ _ _ _ _ _ pd pe pb' fb ba ca JX)
        (scalar_univ _ _ _ _ _ _ 1%nat pd pe pb' f1 a1 (proj2 ca) JX)
        (scalar_univ _ _ _ _ _ _ 0%nat pd pe pb' (proj2 (proj2 f1)) (proj2 (proj2 a1))
          (proj2 (proj2 ca)) JX)
        (scalar_univ _ _ _ _ _ _ _ pd pe pc' gc bb cb JY)
        (scalar_univ _ _ _ _ _ _ 1%nat pd pe pc' g1 b1 (proj2 cb) JY)
        (scalar_univ _ _ _ _ _ _ 0%nat pd pe pc' (proj2 (proj2 g1)) (proj2 (proj2 b1))
          (proj2 (proj2 cb)) JY)).
  - destruct (add_field_lift _ _ _ _ _ _ f g act act') as [ham jets].
    exists (add_field F G),(add_jet U V),(K+L).
    split;[exact ham|]. split;[exact jets|]. split;[lra|]. intros e he.
    destruct (first _ he) as (P & R0 & X & pp & p & x & sx).
    destruct (second _ he) as (Q & S0 & Y & pq & q & y & sy).
    destruct (add_field_lift _ _ _ _ _ _ p q x y) as [poly lift].
    exists (fun t x y=>P t x y+Q t x y),(add_field R0 S0),(add_jet X Y).
    split;[exact (padd _ _ pp pq)|]. split;[exact poly|]. split;[exact lift|].
    intro i. exact (scalar_plus _ _ _ _ _ _ _ _ (sx i) (sy i)).
Qed.

(** Equality on the closed interval suffices even at endpoints. Take
    the chord comparison of the difference curve with the constant one. *)
Lemma unit_same_derivative f g (eq:forall x,0<=x<=1 -> f x=g x)
    a u v (ha:0<=a<=1) (du:derivable_pt_lim f a u) (dv:derivable_pt_lim g a v) :
    u=v.
Proof.
  set (P:=fun x=>(f x-g x,0)). set (Q:=fun _:R=>(0,0)).
  assert (p:Velocity P a (u-v) 0) by
    (exact (conj (derivable_pt_lim_minus _ _ _ _ _ du dv) (derivable_pt_lim_const 0 a))).
  assert (q:Velocity Q a 0 0) by (split;apply derivable_pt_lim_const).
  assert (same:forall x,0<=x<=1 -> P x=Q x).
  { intros x hx. unfold P,Q. now rewrite (eq x hx),Rminus_diag. }
  assert (bd:(u-v)*(u-v)+0*0<=0*0+0*0).
  { apply (tangent_on_interval P Q 0 1 a _ _ _ _ Rlt_0_1 ha p q).
    intros x y hx hy. rewrite (same _ hx),(same _ hy). apply Rle_refl. }
  nra.
Qed.

Lemma extension_jet H F U (ham:HamField H F) (jet:ActsOnJets F U)
    A (sm:SmoothArc A)
    (matchH:forall u,0<=u<=1 ->
      partials H (ax A u) (ay A u) (-short_value (ay A) u) (short_value (ax A) u))
    x (hx:0<=x<=1) i :
    shortening_field A x i=U (arc_jet A x) i.
Proof.
  set (f:=fun x=>fst (F (ax A x) (ay A x))).
  set (g:=fun x=>snd (F (ax A x) (ay A x))).
  assert (agree:forall u,0<=u<=1 ->
      short_value (ax A) u=f u /\ short_value (ay A) u=g u).
  { intros u hu. destruct (matchH u hu) as [a b].
    destruct (ham (ax A u) (ay A u)) as [dx dy].
    split;[exact (uniqueness_limite _ _ _ _ b dy)|].
    pose proof (uniqueness_limite _ _ _ _ a dx). unfold g. lra. }
  destruct (shortening_field_exact _ sm x hx) as (a & b & da & db).
  destruct (jet _ _ _ _ (arc_jet_exact _ sm x hx)) as (s & t & ds & dt).
  destruct i.
  - rewrite <-a,<-s. exact (proj1 (agree x hx)).
  - rewrite <-b,<-t. exact (proj2 (agree x hx)).
  - exact (unit_same_derivative _ f (fun u hu=>proj1 (agree u hu)) _ _ _ hx da ds).
  - exact (unit_same_derivative _ g (fun u hu=>proj2 (agree u hu)) _ _ _ hx db dt).
Qed.

Theorem extension_polynomials L (sm:SmoothList L) (extension:ShortenExtension L) :
    ShortenHamiltonians L.
Proof.
  destruct extension as (H & th & matchH).
  destruct (smooth_list_box _ sm) as (D & pd & box).
  intros M pm. set (N:=D+M+1).
  assert (pn:1<=N) by (unfold N;lra).
  destruct (tensor_approx N pn H th) as (F & U & K & ham & jet & pk & approx).
  exists K. split;[exact pk|]. intros e pe.
  set (r:=Rmin 1 (e/K)).
  assert (pr:0<r<=1) by (split;[apply Rmin_pos;[lra|apply Rdiv_lt_0_compat;lra]|apply Rmin_l]).
  assert (fine:K*r<=e).
  { eapply Rle_trans;[apply Rmult_le_compat_l;[lra|apply Rmin_r]|]. right;field;lra. }
  destruct (approx r pr) as (P & G & V & poly & field & act & close).
  exists P,G,V. split;[exact poly|]. split;[exact field|]. split;[exact act|].
  assert (bd:forall z:JState,state_bound (M+1) z -> state_bound N z)
    by (intros z b i;specialize (b i);unfold N;lra).
  split.
  - split.
    + intros z hz i. exact (proj1 (proj2 (proj1 (proj2 (close i)) z (bd z hz)))).
    + intros z w d hz hw near i. exact (proj2 (proj2 (close i)) z w d (bd _ hz) (bd _ hw) near).
  - intros A mem x hx i.
    rewrite (extension_jet _ _ _ ham jet A (proj1 (proj2 sm) _ mem) (matchH _ mem) x hx i).
    pose proof (reference_box _ _ (box _ mem) x hx 0 ltac:(lra)) as initial.
    rewrite reference_initial in initial.
    assert (bound:state_bound N (arc_jet A x))
      by (intro j;specialize (initial j);unfold N;lra).
    exact (Rle_trans _ _ _ (proj2 (proj2 (proj1 (proj2 (close i)) _ bound))) fine).
Qed.
