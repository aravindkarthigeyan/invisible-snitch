(** Value and gradient along a characteristic. Solve the scalar linear
    gradient equation after clipping its last argument, then prove the
    clipping is inactive. This avoids second spatial derivatives of the
    vector field and of the iterate. *)
From Coq Require Import Reals Psatz.
From Snitch Require Import Flow.
From Snitch Require Export CharPaths.
Open Scope R_scope.

Record SmallData (m:R) (i:R->R) (u G:Field) : Prop := {
  ev_size : 0<m<=1 ;
  ev_init : Reg (m/100) (initField i) ;
  ev_drift : Reg (1/100) u ;
  ev_source : Reg (m/100) G
}.

Definition ev_rate (u G:Field) (X D:R->R) :=
  fun a => Dx G (X a) a - Dx u (X a) a * D a.

Record EvolTrack (m:R) (i:R->R) (u G:Field) (X Y D:R->R) : Prop := {
   XT : char_path u X ;
   Y0 : Y 0=i (X 0) ;
   YT : path_deriv Y (fun a=>G (X a) a) ;
   D0 : D 0=Dx (initField i) (X 0) 0 ;
   DT : path_deriv D (ev_rate u G X D) ;
   DB : forall t, window t -> Rabs (D t)<=m
}.

Definition sat (m v:R) := Rmax (-m) (Rmin v m).
Lemma sat_bound m (mp:0<=m) v : Rabs (sat m v) <= m.
Proof. apply Rabs_le. unfold sat,Rmax,Rmin. repeat destruct Rle_dec; lra. Qed.
Lemma sat_lip m (mp:0<=m) v w : Rabs (sat m v-sat m w) <= Rabs (v-w).
Proof.
  pose proof (Rle_abs (v-w)). pose proof (Rle_abs (-(v-w))) as h.
  rewrite Rabs_Ropp in h. apply Rabs_le. unfold sat,Rmax,Rmin.
  repeat destruct Rle_dec; lra.
Qed.
Lemma sat_fix m v (small:Rabs v<=m) : sat m v=v.
Proof.
  pose proof (ev_abs_sandwich _ _ small).
  unfold sat,Rmax,Rmin. repeat destruct Rle_dec; lra.
Qed.

Definition ev_drift_d (m:R) (u G:Field) (X:R->R) (d a:R) :=
   Dx G (X (clip a)) a - Dx u (X (clip a)) a * sat m d.

Section Values.
Variable m:R.
Variable i:R->R.
Variables u G:Field.
Hypothesis data:SmallData m i u G.

Lemma ev_drift_d_small X v a (ha:window a) :
   Rabs (ev_drift_d m u G X v a)<=m/50.
Proof.
  destruct data as [hm hi hu hg].
  unfold ev_drift_d. eapply Rle_trans; [apply ev_minus_abs|].
  rewrite Rabs_mult.
  replace (m/50) with (m/100+1/100*m) by lra.
  apply Rplus_le_compat; [exact (proj1 (proj2 (proj2 hg)) _ _ ha)|].
  apply Rmult_le_compat; try apply Rabs_pos.
  - exact (proj1 (proj2 (proj2 hu)) _ _ ha).
  - apply sat_bound. lra.
Qed.

Lemma ev_drift_d_lip X v w a (ha:window a) :
   Rabs (ev_drift_d m u G X v a-ev_drift_d m u G X w a)<=1/100 * Rabs (v-w).
Proof.
  destruct data as [hm hi hu hg]. unfold ev_drift_d.
  replace (Dx G (X (clip a)) a - Dx u (X (clip a)) a * sat m v -
    (Dx G (X (clip a)) a - Dx u (X (clip a)) a * sat m w))
    with (Dx u (X (clip a)) a * (sat m w - sat m v)) by ring.
  rewrite Rabs_mult, (Rabs_minus_sym (sat m w)).
  apply Rmult_le_compat; try apply Rabs_pos.
  - exact (proj1 (proj2 (proj2 hu)) _ _ ha).
  - apply sat_lip. lra.
Qed.

Lemma ev_drift_d_cont X (hX:char_path u X) f a (hc:continuity_pt f a) :
   continuity_pt (fun t => ev_drift_d m u G X (f t) t) a.
Proof.
  destruct data as [hm hi hu hg].
  assert (cx:continuity_pt (fun t=>X (clip t)) a).
  { apply (continuity_pt_comp clip X).
    - apply ev_clip_cont.
    - exact (ev_path_cont X _ hX (clip a) (clip_in a)). }
  pose proof (ev_jc_path _ (proj2 (proj2 (proj1 hu))) _ _ cx) as cu.
  pose proof (ev_jc_path _ (proj2 (proj2 (proj1 hg))) _ _ cx) as cg.
  pose proof (continuity_pt_comp f (sat m) a hc (ev_clamp_cont m ltac:(lra) _)) as cs.
  exact (continuity_pt_minus _ _ _ cg (continuity_pt_mult _ _ _ cu cs)).
Qed.

Lemma ev_drift_d_inactive X D
  (init:D 0=Dx (initField i) (X 0) 0)
  (d:path_deriv D (fun a=>ev_drift_d m u G X (D a) a)) :
  forall a, window a -> Rabs (D a)<=m.
Proof.
  intros a ha.
  pose proof (path_control D _ (m/50) d (fun t ht=>ev_drift_d_small X (D t) t ht)
    0 a ev_at0 ha) as h.
  rewrite init in h.
  destruct data as [hm hi hu hg].
  pose proof (proj1 (proj2 (proj2 hi)) (X 0) 0 ev_at0). lra.
Qed.

Lemma ev_track_exists X (hx:char_path u X) :
    exists Y D, EvolTrack m i u G X Y D.
Proof.
  pose proof (ev_size _ _ _ _ data) as hm.
  assert (cont:forall a, 0<=a<=3/2 -> continuity_pt (fun b=>G (X b) b) a).
  { intros a ha. apply ev_jc_path.
    - exact (proj1 (proj1 (ev_source _ _ _ _ data))).
    - exact (ev_path_cont X _ hx a ha). }
  destruct (@RiemannInt_P30 (fun b=>G (X b) b) 0 (3/2) span_end cont)
    as [y [der _]].
  destruct (flow_exists (ev_drift_d m u G X) (1/100) ltac:(lra)
      (ev_drift_d_cont X hx) (ev_drift_d_lip X)
      (fun v a ha=>Rle_trans _ _ (1/4) (ev_drift_d_small X v a ha) ltac:(lra))
      (Dx (initField i) (X 0) 0)) as [D [start dD]].
  exists (fun t=> y t - (y 0-i (X 0))), D.
  constructor; [assumption|ring| |assumption| |].
  - intros t ht. destruct (der t ht) as [pr eq].
    pose proof (derive_pt_eq_1 _ _ _ pr (eq_sym eq)) as dy.
    pose proof (derivable_pt_lim_minus _ _ _ _ _ dy
        (derivable_pt_lim_const (y 0-i (X 0)) t)) as out.
    rewrite Rminus_0_r in out. exact out.
  - intros t ht.
    pose proof (ev_drift_d_inactive X D start dD t ht) as bound.
    specialize (dD t ht). unfold ev_drift_d in dD.
    rewrite (clip_eq t ht), (sat_fix m (D t) bound) in dD. exact dD.
  - exact (ev_drift_d_inactive X D start dD).
Qed.

Lemma ev_track_val X Y D (tr:EvolTrack m i u G X Y D)
    a (ha:window a) : Rabs (Y a)<=m.
Proof.
  destruct tr as [hx y0 dy d0 dd db]. destruct data as [hm hi hu hg].
  pose proof (path_control Y _ (m/100) dy
     (fun t ht=>proj1 (proj2 hg) (X t) t ht) 0 a ev_at0 ha) as h.
  rewrite y0 in h.
  pose proof (proj1 (proj2 hi) (X 0) 0 ev_at0) as start.
  unfold initField in start. lra.
Qed.
End Values.
