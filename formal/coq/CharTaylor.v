(** A second-order remainder along two characteristics, obtained
    with only C^{1,1} bounds. The gradient transported by the linear
    equation really differentiates the Eulerian field. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Flow.
From Snitch Require Export CharVal.
Open Scope R_scope.

Definition remainder_path (X Y D Z W:R->R) :=
  fun a => W a-Y a - D a*(Z a-X a).

Definition remainder_rhs (u G:Field) (X D Z:R->R) :=
  fun a => (G (Z a) a-G (X a) a-Dx G (X a) a*(Z a-X a))
   - D a * (u (Z a) a-u (X a) a-Dx u (X a) a*(Z a-X a)).

Section Remainder.
Variable m:R.
Variable i:R->R.
Variables u G:Field.
Hypothesis small:SmallData m i u G.
Variables X Y D Z W E:R->R.
Hypothesis hx:EvolTrack m i u G X Y D.
Hypothesis hz:EvolTrack m i u G Z W E.

Lemma remainder_diff :
    path_deriv (remainder_path X Y D Z W) (remainder_rhs u G X D Z).
Proof.
  destruct hx as [dx sy dy sd dd db]. destruct hz as [dz sw dw se de eb].
  intros a ha. specialize (dx a ha). specialize (dy a ha). specialize (dd a ha).
  specialize (dz a ha). specialize (dw a ha).
  pose proof (derivable_pt_lim_minus _ _ _ _ _
       (derivable_pt_lim_minus _ _ _ _ _ dw dy)
       (derivable_pt_lim_mult _ _ _ _ _ dd
          (derivable_pt_lim_minus _ _ _ _ _ dz dx))) as h.
  unfold ev_rate, minus_fct in h.
  unfold remainder_rhs.
  replace (G (Z a) a-G (X a) a-Dx G (X a) a*(Z a-X a)
      - D a * (u (Z a) a-u (X a) a-Dx u (X a) a*(Z a-X a)))
    with (G (Z a) a-G (X a) a-
       ((Dx G (X a) a-Dx u (X a) a*D a)*(Z a-X a)
        + D a*(u (Z a) a-u (X a) a))) by ring.
  exact h.
Qed.

Lemma remainder_rhs_bound b (hb:window b) :
    Rabs (remainder_rhs u G X D Z b) <= m/50*Rabs (Z b-X b)^2.
Proof.
  destruct small as [hm hi hu hg]. destruct hx as [_ _ _ _ _ db].
  specialize (db b hb).
  pose proof (ev_reg_taylor _ (m/100) ltac:(lra) hg (X b) (Z b) b hb) as tg.
  pose proof (ev_reg_taylor _ (1/100) ltac:(lra) hu (X b) (Z b) b hb) as tu.
  unfold remainder_rhs. eapply Rle_trans; [apply ev_minus_abs|].
  rewrite Rabs_mult.
  replace (m/50*Rabs (Z b-X b)^2)
    with (m/100*Rabs (Z b-X b)^2 + m*(1/100*Rabs (Z b-X b)^2)) by field.
  apply Rplus_le_compat; [exact tg|]. apply Rmult_le_compat;
    try apply Rabs_pos; assumption.
Qed.

Lemma remainder_bound a (ha:window a) :
  Rabs (W a-Y a - D a*(Z a-X a)) <= m/4 * Rabs (Z a-X a)^2.
Proof.
  pose proof remainder_diff as d.
  pose proof remainder_rhs_bound as one.
  destruct small as [hm hi hu hg]. destruct hx as [dx sy dy sd dd db].
  destruct hz as [dz sw dw se de eb].
  assert (sq : forall b, window b -> Rabs (Z b-X b)^2 <= 4*Rabs (Z a-X a)^2).
  { intros b hb. pose proof (ev_path_close u hu X Z dx dz a b ha hb) as le.
    pose proof (Rabs_pos (Z b-X b)).
    pose proof (Rabs_pos (Z a-X a)).
    nra. }
  assert (rhsBound : forall b, window b ->
               Rabs (remainder_rhs u G X D Z b)<=m/50*(4*Rabs (Z a-X a)^2)).
  { intros b hb. eapply Rle_trans; [apply one,hb|].
    apply Rmult_le_compat_l; [lra|apply sq,hb]. }
  assert (initBound : Rabs (remainder_path X Y D Z W 0) <=
             m/100*(4*Rabs (Z a-X a)^2)).
  { unfold remainder_path. rewrite sw,sy,sd.
    eapply Rle_trans; [exact (ev_reg_taylor _ (m/100) ltac:(lra) hi
        (X 0) (Z 0) 0 ev_at0)|].
    apply Rmult_le_compat_l; [lra|apply sq,ev_at0]. }
  pose proof (path_control _ _ _ d rhsBound 0 a ev_at0 ha) as v.
  change (Rabs (remainder_path X Y D Z W a) <= m/4 * Rabs (Z a-X a)^2).
  assert (0<=m*Rabs(Z a-X a)^2) by (apply Rmult_le_pos; nra).
  lra.
Qed.
End Remainder.

Lemma gradient_close m i u G (small:SmallData m i u G)
    X Y D Z W E (hx:EvolTrack m i u G X Y D) (hz:EvolTrack m i u G Z W E)
    a (ha:window a) (ne:Z a <> X a) :
    Rabs (E a-D a) <= m*Rabs (Z a-X a).
Proof.
  pose proof (remainder_bound m i u G small X Y D Z W E hx hz a ha) as h1.
  pose proof (remainder_bound m i u G small Z W E X Y D hz hx a ha) as h2.
  rewrite (Rabs_minus_sym (X a) (Z a)) in h2.
  apply Rmult_le_reg_r with (r:=Rabs (Z a-X a)); [apply Rabs_pos_lt;lra|].
  rewrite <- Rabs_mult.
  replace ((E a-D a)*(Z a-X a))
    with ((W a-Y a-D a*(Z a-X a))+(Y a-W a-E a*(X a-Z a))) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  pose proof (ev_size _ _ _ _ small) as hm.
  assert (0<=m*Rabs(Z a-X a)^2) by (apply Rmult_le_pos; nra).
  nra.
Qed.
