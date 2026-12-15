(** From all characteristic values to a global spatial field. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Flow.
From Snitch Require Export CharTaylor.
Open Scope R_scope.

Definition EvPoint m i u G x a y :=
    exists X Y D, EvolTrack m i u G X Y D /\ X a=x /\ Y a=y.
Definition EvRep m i u G (f:Field) :=
    forall x a, EvPoint m i u G x (clip a) (f x a).

Section Construct.
Variable m:R.
Variable i:R->R.
Variables u G:Field.
Hypothesis small:SmallData m i u G.

Lemma ev_value x a (ha:window a) : {y | EvPoint m i u G x a y}.
Proof.
  apply ev_singleton.
  - destruct (ev_path_through u (ev_drift _ _ _ _ small) x a ha) as [X [hx eq]].
    destruct (ev_track_exists m i u G small X hx) as [Y [D h]].
    exists (Y a), X,Y,D. auto.
  - intros y z [X [Y [D [hx [eq <-]]]]] [Z [W [E [hz [eq' <-]]]]].
    pose proof (remainder_bound _ _ _ _ small _ _ _ _ _ _ hx hz a ha) as est.
    rewrite eq,eq' in est. replace (x-x) with 0 in est by ring.
    rewrite Rabs_R0, Rmult_0_r, Rminus_0_r in est.
    replace (m/4*0^2) with 0 in est by ring.
    apply ev_abs_zero in est. lra.
Qed.

Lemma ev_field_exists : exists f, EvRep m i u G f.
Proof.
  exists (fun x a => proj1_sig (ev_value x (clip a) (clip_in a))).
  intros x a. exact (proj2_sig (ev_value x (clip a) (clip_in a))).
Qed.

Variable f:Field.
Hypothesis rep:EvRep m i u G f.

Lemma ev_at x a (ha:window a) :
    exists X Y D, EvolTrack m i u G X Y D /\ X a=x /\ Y a=f x a.
Proof.
  pose proof (rep x a) as h. rewrite (clip_eq _ ha) in h. exact h.
Qed.

Lemma ev_at_init : forall x, f x 0=i x.
Proof.
  intro x. destruct (ev_at x 0 ev_at0) as [X [Y [D [[_ y0 _ _ _ _] [hx hy]]]]].
  congruence.
Qed.

Lemma ev_taylor_track X Y D (tr:EvolTrack m i u G X Y D)
    a t (ha:window a) (ta:clip t=a) (y:R) :
    Rabs (f y t - Y a - D a*(y-X a)) <= m/4*Rabs (y-X a)^2.
Proof.
  pose proof (rep y t) as rr. rewrite ta in rr.
  destruct rr as [Z [W [E [hz [hit val]]]]].
  pose proof (remainder_bound _ _ _ _ small _ _ _ _ _ _ tr hz a ha) as rem.
  now rewrite hit,val in rem.
Qed.

Lemma ev_carry X Y D (tr:EvolTrack m i u G X Y D)
    a t (ha:window a) (ta:clip t=a) : f (X a) t=Y a.
Proof.
  pose proof (ev_taylor_track X Y D tr a t ha ta (X a)) as h.
  replace (X a-X a) with 0 in h by ring.
  rewrite Rabs_R0, Rmult_0_r, Rminus_0_r in h.
  replace (m/4*0^2) with 0 in h by ring. apply ev_abs_zero in h. lra.
Qed.

Lemma ev_spatial X Y D (tr:EvolTrack m i u G X Y D)
    a t (ha:window a) (ta:clip t=a) :
    derivable_pt_lim (fun x=>f x t) (X a) (D a).
Proof.
  pose proof (ev_size _ _ _ _ small).
  apply (ev_taylor_diff _ _ _ (m/4) ltac:(lra)).
  intro y. rewrite (ev_carry X Y D tr a t ha ta).
  exact (ev_taylor_track X Y D tr a t ha ta y).
Qed.

Lemma ev_dx X Y D (tr:EvolTrack m i u G X Y D)
    a t (ha:window a) (ta:clip t=a) : Dx f (X a) t=D a.
Proof.
  exact (diff_eq _ _ _ (ev_spatial X Y D tr a t ha ta)).
Qed.

Lemma ev_hasX : HasX f (Dx f).
Proof.
  intros x t. destruct (rep x t) as [X [Y [D [tr [<- _]]]]].
  rewrite (ev_dx X Y D tr _ t (clip_in t) eq_refl).
  exact (ev_spatial X Y D tr _ t (clip_in t) eq_refl).
Qed.

Lemma ev_f_bound : Sup m f.
Proof.
  intros x a ha. destruct (ev_at x a ha) as [X [Y [D [tr [_ <-]]]]].
  exact (ev_track_val _ _ _ _ small _ _ _ tr a ha).
Qed.

Lemma ev_dx_bound x t : Rabs (Dx f x t) <= m.
Proof.
  destruct (rep x t) as [X [Y [D [tr [<- _]]]]].
  rewrite (ev_dx X Y D tr _ t (clip_in t) eq_refl).
  exact (DB _ _ _ _ _ _ _ tr _ (clip_in t)).
Qed.

Lemma ev_f_lip x y t : Rabs (f y t - f x t) <= m*Rabs (y-x).
Proof.
  apply (ev_spatial_lip (fun z=>f z t) (fun z=>Dx f z t) m
            (fun z => ev_hasX z t) (fun z=>ev_dx_bound z t)).
Qed.

Lemma ev_dx_lip x y t : Rabs (Dx f y t - Dx f x t) <= m*Rabs (y-x).
Proof.
  destruct (Req_dec y x) as [->|ne].
  - replace (Dx f x t-Dx f x t) with 0 by ring. replace (x-x) with 0 by ring.
    rewrite Rabs_R0. lra.
  - destruct (rep x t) as [X [Y [D [tr [<- _]]]]].
    destruct (rep y t) as [Z [W [E [tr' [<- _]]]]].
    rewrite (ev_dx X Y D tr _ t (clip_in t) eq_refl).
    rewrite (ev_dx Z W E tr' _ t (clip_in t) eq_refl).
    exact (gradient_close _ _ _ _ small _ _ _ _ _ _ tr tr' _ (clip_in t) ne).
Qed.

Lemma ev_Y_speed X Y D (tr:EvolTrack m i u G X Y D) a b
    (ha:window a) (hb:window b) : Rabs (Y b-Y a) <= Rabs (b-a).
Proof.
  destruct tr as [dx y0 dy d0 dd db]. destruct small as [hm hi hu hg].
  rewrite <- (Rmult_1_l (Rabs (b-a))).
  apply (path_lip Y _ _ dy); [|assumption|assumption].
  intros t ht. pose proof (proj1 (proj2 hg) (X t) t ht). lra.
Qed.

Lemma ev_D_speed X Y D (tr:EvolTrack m i u G X Y D) a b
    (ha:window a) (hb:window b) : Rabs (D b-D a) <= Rabs (b-a).
Proof.
  destruct tr as [dx y0 dy d0 dd db]. destruct small as [hm hi hu hg].
  rewrite <- (Rmult_1_l (Rabs (b-a))).
  apply (path_lip D _ _ dd); [|assumption|assumption].
  intros t ht. unfold ev_rate. eapply Rle_trans; [apply ev_minus_abs|].
  rewrite Rabs_mult. specialize (db t ht).
  pose proof (proj1 (proj2 (proj2 hg)) (X t) t ht).
  pose proof (proj1 (proj2 (proj2 hu)) (X t) t ht).
  pose proof (Rabs_pos (D t)). nra.
Qed.

Lemma ev_cont_field (g:Field)
    (L:forall x y t, Rabs (g y t-g x t)<=m*Rabs (y-x))
    (motion:forall X Y D, EvolTrack m i u G X Y D ->
        forall a b, Rabs (g (X (clip b)) b - g (X (clip a)) a)<=Rabs (clip b-clip a)) :
    JC g.
Proof.
  intros x a e ep. exists (e/4). split; [lra|].
  intros y b hy hb. destruct (rep x a) as [X [Y [D [tr [<- _]]]]].
  pose proof (ev_size _ _ _ _ small) as hm.
  pose proof (ev_path_speed u (ev_drift _ _ _ _ small) X
    (XT _ _ _ _ _ _ _ tr) _ _ (clip_in a) (clip_in b)) as hp.
  pose proof (ev_clip_lip b a).
  pose proof (motion X Y D tr a b) as move.
  pose proof (ev_diff_abs y (X (clip a)) (X (clip b))) as gap.
  rewrite (Rabs_minus_sym (X (clip a)) (X (clip b))) in gap.
  pose proof (L (X (clip b)) y b) as bound.
  pose proof (Rabs_pos (y-X (clip b))).
  pose proof (ev_diff_abs (g y b) (g (X (clip b)) b) (g (X (clip a)) a)).
  nra.
Qed.

Lemma ev_reg : Reg m f.
Proof.
  unfold Reg. split.
  - unfold GX. split.
    + apply (ev_cont_field f ev_f_lip).
      intros X Y D tr a b.
      rewrite (ev_carry X Y D tr _ b (clip_in b) eq_refl),
              (ev_carry X Y D tr _ a (clip_in a) eq_refl).
      exact (ev_Y_speed X Y D tr _ _ (clip_in a) (clip_in b)).
    + split; [exact ev_hasX|].
      apply (ev_cont_field (Dx f) ev_dx_lip).
      intros X Y D tr a b.
      rewrite (ev_dx X Y D tr _ b (clip_in b) eq_refl),
              (ev_dx X Y D tr _ a (clip_in a) eq_refl).
      exact (ev_D_speed X Y D tr _ _ (clip_in a) (clip_in b)).
  - split; [exact ev_f_bound|]. split.
    + intros x a _. apply ev_dx_bound.
    + intros x y a _. apply ev_dx_lip.
Qed.
End Construct.
