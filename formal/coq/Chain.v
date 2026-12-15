(** Partial derivatives along a moving graph.
    The time derivative is required only at the base point. The spatial
    derivative is jointly continuous there. The proof is by a difference
    quotient and a spatial mean value theorem at the new time. *)
From Coq Require Import Reals Psatz Field.
Open Scope R_scope.

Definition joint_cont (q : R -> R -> R) (x t : R) : Prop :=
  forall eps : R, 0 < eps ->
    exists delta : R, 0 < delta /\
      forall y s : R, Rabs (y-x) < delta -> Rabs (s-t) < delta ->
        Rabs (q y s - q x t) < eps.

Definition graph_secant (f q : R -> R -> R) x y t :=
  if Req_dec_T x y then q x t else (f y t - f x t)/(y-x).

Lemma graph_secant_eq (f q : R -> R -> R) x y t :
  graph_secant f q x y t * (y-x) = f y t - f x t.
Proof.
  unfold graph_secant. destruct (Req_dec_T x y) as [->|H].
  - ring.
  - field. lra.
Qed.

Lemma graph_secant_mvt (f q : R -> R -> R) x y t
    (hx : forall u : R, derivable_pt_lim (fun s => f s t) u (q u t)) :
  exists c : R, Rabs (c-x) <= Rabs (y-x) /\
                graph_secant f q x y t = q c t.
Proof.
  unfold graph_secant. destruct (Req_dec_T x y) as [->|Hne].
  - exists y. split; [lra|reflexivity].
  - destruct (Rdichotomy x y Hne) as [Hxy|Hyx].
    + destruct (MVT_cor2 (fun u => f u t) (fun u => q u t) x y Hxy
        (fun u _ => hx u)) as [c [Heq Hc]].
      exists c. split.
      * rewrite !Rabs_pos_eq by lra. lra.
      * rewrite Heq. field. lra.
    + destruct (MVT_cor2 (fun u => f u t) (fun u => q u t) y x Hyx
        (fun u _ => hx u)) as [c [Heq Hc]].
      exists c. split.
      * rewrite !Rabs_left1 by lra. lra.
      * replace (f y t - f x t) with (q c t * (y-x)) by nra.
        field. lra.
Qed.

Lemma graph_secant_limit (f q : R -> R -> R) (z : R -> R) (a : R)
    (hz : continuity_pt z a)
    (hx : forall x t : R, derivable_pt_lim (fun s => f s t) x (q x t))
    (hqc : joint_cont q (z a) a) :
  limit1_in (fun t => graph_secant f q (z a) (z t) t)
            (D_x no_cond a) (q (z a) a) a.
Proof.
  intros eps Hep.
  destruct (hqc eps Hep) as [d [Hd Hq]].
  destruct (hz d Hd) as [b [Hb Hz]].
  exists (Rmin b d). split; [apply Rmin_pos; assumption |].
  intros t [Hne Ht].
  pose proof (Rmin_l b d). pose proof (Rmin_r b d).
  change (Rabs (t-a) < Rmin b d) in Ht.
  assert (Htb : Rabs (t-a)<b) by lra. specialize (Hz t (conj Hne Htb)).
  change (Rabs (z t-z a) < d) in Hz.
  change (Rabs (graph_secant f q (z a) (z t) t - q (z a) a) < eps).
  destruct (graph_secant_mvt f q (z a) (z t) t (fun x => hx x t))
    as [c [Hc Heq]].
  rewrite Heq. apply Hq; lra.
Qed.

Theorem graph_chain (f q r : R -> R -> R) (z : R -> R) (a d : R)
    (hz : derivable_pt_lim z a d)
    (hx : forall x t : R, derivable_pt_lim (fun s => f s t) x (q x t))
    (ht : derivable_pt_lim (fun s => f (z a) s) a (r (z a) a))
    (hqc : joint_cont q (z a) a) :
  derivable_pt_lim (fun t => f (z t) t) a (r (z a) a + q (z a) a*d).
Proof.
  assert (Hc : continuity_pt z a).
  { apply derivable_continuous_pt. exists d. exact hz. }
  pose proof (graph_secant_limit f q z a Hc hx hqc) as Hs.
  pose proof (proj2 (derivable_pt_lim_D_in z (fun _ => d) a) hz) as Hd.
  pose proof (proj2 (derivable_pt_lim_D_in (fun t => f (z a) t)
    (fun _ => r (z a) a) a) ht) as Hr.
  apply (proj1 (derivable_pt_lim_D_in (fun t => f (z t) t)
                  (fun _ => r (z a) a + q (z a) a*d) a)).
  unfold D_in in *.
  eapply limit1_ext.
  2: exact (limit_plus _ _ _ _ _ _ Hr (limit_mul _ _ _ _ _ _ Hs Hd)).
  intros t _. unfold Rdiv.
  pose proof (graph_secant_eq f q (z a) (z t) t) as Hsec.
  rewrite <- Rmult_assoc, Hsec. ring.
Qed.
