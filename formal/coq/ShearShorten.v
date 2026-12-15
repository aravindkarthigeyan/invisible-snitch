(** Combine the generic choice of direction with a short initial
    subarc of every curve. This certifies the ideal target and its
    tolerance under perturbation. It does not assume that shortening
    can be achieved by deleting labels in the physical pursuit. *)
From Coq Require Import Reals Psatz List.
From Snitch Require Export GenericAxis Shorten.
Local Open Scope R_scope.

Section Project.
Variables (j:nat) (hj:(1<=j)%nat) (L:list FarArc) (nd:NoDup L).
Hypothesis reg:forall A,In A L -> finite_norm j (ax A) /\ finite_norm j (ay A) /\
      exists dx dy,derivable_pt_lim (ax A) 0 dx /\
      derivable_pt_lim (ay A) 0 dy /\ 0<dx*dx+dy*dy.
Hypothesis sep:forall A B,In A L -> In B L -> A<>B -> (ax A 0,ay A 0)<>(ax B 0,ay B 0).

Theorem shear_shorten :
   exists k eta:R,0<eta /\ forall t:R,0<t<=eta -> exists M gap,
   1<=M /\ 0<gap /\ good_arcs j M gap (map (short_arc t) (map (shear_arc k) L)).
Proof.
  destruct (shear_projected_list j L nd reg sep) as [k [n [trans diff]]].
  destruct (shorten_arcs j hj _ n trans diff) as [eta [pos good]].
  exists k,eta. split; assumption.
Qed.

(** Some finite time T gives strictly separated projections, with a
    positive tolerance fixed before the physical approximation. *)
Theorem shear_shorten_stable :
    exists k T M gap e:R,0<T /\ 1<=M /\ 0<gap /\ 0<e /\
      let P:=map (short_arc (exp (-T))) (map (shear_arc k) L) in
      good_arcs j M gap P /\
      forall B,Forall2 (arc_close j e) P B -> good_arcs j (M+1) (gap/2) B.
Proof.
  destruct shear_shorten as [k [eta [pos good]]].
  set (h:=Rmin eta (1/2)).
  assert (ph:0<h /\ h<=eta /\ h<1) by (unfold h,Rmin;destruct Rle_dec; repeat split; lra).
  set (T:=-ln h).
  assert (ht:exp (-T)=h) by (unfold T;rewrite Ropp_involutive;apply exp_ln;lra).
  assert (pt:0<T) by (assert (-T<0) by (apply exp_lt_inv;rewrite ht, exp_0;lra);lra).
  destruct (good h ltac:(lra)) as [M [gap [m [g exact_arc]]]].
  exists k,T,M,gap,(arc_tolerance gap). rewrite ht. cbv zeta.
  split; [exact pt|]. split; [exact m|]. split; [exact g|].
  split; [exact (arc_tolerance_pos _ g)|]. split; [exact exact_arc|].
  intros B rel. exact (good_arcs_stable _ _ _ _ _ g exact_arc rel).
Qed.

End Project.
