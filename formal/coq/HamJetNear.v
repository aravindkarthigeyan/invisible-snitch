(** A uniform C^1 approximation controls the action on every bounded
    first jet, including jets at stationary points of the input path. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export HamJet.
Local Open Scope R_scope.

Definition jline (x u t:R) := x+t*u.

Lemma line_input (z:JState) :
  HasJet (jline (z JX) (z JU)) (jline (z JY) (z JV)) 0 z.
Proof.
  unfold HasJet. split;[unfold jline;ring|].
  split;[unfold jline;ring|]. split;apply affine_velocity.
Qed.

Lemma acts_unique F U V (a:ActsOnJets F U) (b:ActsOnJets F V) z i :
     U z i=V z i.
Proof.
  destruct (a _ _ _ z (line_input z)) as (x & y & u & v).
  destruct (b _ _ _ z (line_input z)) as (X & Y & P & Q).
  destruct i;[congruence|congruence|exact (uniqueness_limite _ _ _ _ u P)
            |exact (uniqueness_limite _ _ _ _ v Q)].
Qed.

Lemma poly_line f (pf:Poly f) e x y u v :
    exists dx dy, partials (f e) x y dx dy /\
      derivable_pt_lim (fun t=>f e (jline x u t) (jline y v t)) 0 (dx*u+dy*v).
Proof.
  induction pf as [c| | | |f A [a [b [[dx dy] d]]]|f g A [a [b [[dx dy] d]]] B [c [k [[ex ey] q]]]|
    f g A [a [b [[dx dy] d]]] B [c [k [[ex ey] q]]]].
  - exists 0,0. replace (0*u+0*v) with 0 by ring.
    split;[split|];apply derivable_pt_lim_const.
  - exists 0,0. replace (0*u+0*v) with 0 by ring.
    split;[split|];apply derivable_pt_lim_const.
  - exists 1,0. replace (1*u+0*v) with u by ring.
    split;[split;[apply derivable_pt_lim_id|apply derivable_pt_lim_const]|apply affine_velocity].
  - exists 0,1. replace (0*u+1*v) with v by ring.
    split;[split;[apply derivable_pt_lim_const|apply derivable_pt_lim_id]|apply affine_velocity].
  - exists (-a),(-b). split.
    + exact (conj (derivable_pt_lim_opp _ _ _ dx) (derivable_pt_lim_opp _ _ _ dy)).
    + replace (-a*u+ -b*v) with (-(a*u+b*v)) by ring.
      exact (derivable_pt_lim_opp _ _ _ d).
  - exists (a+c),(b+k). split.
    + exact (conj (derivable_pt_lim_plus _ _ _ _ _ dx ex) (derivable_pt_lim_plus _ _ _ _ _ dy ey)).
    + replace ((a+c)*u+(b+k)*v) with ((a*u+b*v)+(c*u+k*v)) by ring.
      exact (derivable_pt_lim_plus _ _ _ _ _ d q).
  - exists (a*g e x y+f e x y*c),(b*g e x y+f e x y*k). split.
    + exact (conj (derivable_pt_lim_mult _ _ _ _ _ dx ex) (derivable_pt_lim_mult _ _ _ _ _ dy ey)).
    + replace ((a*g e x y+f e x y*c)*u+(b*g e x y+f e x y*k)*v)
        with ((a*u+b*v)*g e x y+f e x y*(c*u+k*v)) by ring.
      pose proof (derivable_pt_lim_mult _ _ _ _ _ d q) as lim.
      cbn beta in lim. unfold jline in lim. rewrite !Rmult_0_l,!Rplus_0_r in lim. exact lim.
Qed.

Lemma jet_scalar_near r M f g (pf:Poly (fun _ x y=>f x y)) (pg:Poly (fun _ x y=>g x y))
    (pr:0<=r) (pm:0<=M) (n:close1 r M f g) z (bz:state_bound M z) a b
    (da:derivable_pt_lim (fun t=>f (jline (z JX) (z JU) t) (jline (z JY) (z JV) t)) 0 a)
    (db:derivable_pt_lim (fun t=>g (jline (z JX) (z JU) t) (jline (z JY) (z JV) t)) 0 b) :
    Rabs (a-b)<=(1+2*M)*r.
Proof.
  destruct (poly_line _ pf 0 (z JX) (z JY) (z JU) (z JV)) as (p & q & [P Q] & df).
  destruct (poly_line _ pg 0 (z JX) (z JY) (z JU) (z JV)) as (u & v & [U V] & dg).
  destruct (n _ _ (bz JX) (bz JY)) as (_ & dx & dy & ex & ey & [A B] & [X Y] & m & k).
  rewrite (uniqueness_limite _ _ _ _ da df),(uniqueness_limite _ _ _ _ db dg),
    (uniqueness_limite _ _ _ _ P A),(uniqueness_limite _ _ _ _ Q B),
    (uniqueness_limite _ _ _ _ U X),(uniqueness_limite _ _ _ _ V Y).
  replace (dx*z JU+dy*z JV-(ex*z JU+ey*z JV))
    with ((dx-ex)*z JU+(dy-ey)*z JV) by ring.
  eapply Rle_trans;[apply Rabs_triang|]. rewrite !Rabs_mult.
  eapply Rle_trans with (r*M+r*M);[|nra].
  apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;try apply bz;assumption.
Qed.

Theorem jet_near r M F G U V (pf:PolyMap F) (pg:PolyMap G) (pr:0<=r) (pm:0<=M)
    (a:ActsOnJets F U) (b:ActsOnJets G V) (n:near r M F G) z (bz:state_bound M z) :
    state_near ((1+2*M)*r) (U z) (V z).
Proof.
  destruct (a _ _ _ z (line_input z)) as (x & y & u & v).
  destruct (b _ _ _ z (line_input z)) as (X & Y & P & Q).
  intros i. destruct i.
  - rewrite <-x,<-X. unfold jline. rewrite !Rmult_0_l,!Rplus_0_r.
    eapply Rle_trans; [exact (proj1 (proj1 n _ _ (bz JX) (bz JY)))|nra].
  - rewrite <-y,<-Y. unfold jline. rewrite !Rmult_0_l,!Rplus_0_r.
    eapply Rle_trans; [exact (proj1 (proj2 n _ _ (bz JX) (bz JY)))|nra].
  - exact (jet_scalar_near _ _ _ _ (proj1 pf) (proj1 pg) pr pm (proj1 n) _ bz _ _ u P).
  - exact (jet_scalar_near _ _ _ _ (proj2 pf) (proj2 pg) pr pm (proj2 n) _ bz _ _ v Q).
Qed.
