(** Existence and stability of a characteristic through any space-time
    point. Completeness of R selects unique real values. No selection
    principle for families of functions is needed. *)
From Coq Require Import Reals Ranalysis5 Psatz.
From Snitch Require Import Flow.
From Snitch Require Export CharEst AnalysisBase.
Open Scope R_scope.

Lemma ev_at0 : window 0.
Proof. unfold window; lra. Qed.

Lemma ev_singleton (S:R->Prop)
    (e:exists x, S x) (u:forall x y, S x -> S y -> x=y) :
    {x:R | S x}.
Proof.
  assert (up : forall y, S y -> is_upper_bound S y).
  { intros y hy x hx. right. apply u; auto. }
  assert (b : bound S) by (destruct e as [x h]; exists x; auto).
  destruct (completeness S b e) as [L [top least]].
  exists L. destruct e as [x hx].
  assert (x=L) by (apply Rle_antisym; [auto|apply least; auto]).
  now subst.
Qed.

Lemma ev_clip_lip a b : Rabs (clip a-clip b)<=Rabs (a-b).
Proof.
  pose proof (Rle_abs (a-b)).
  pose proof (Rle_abs (-(a-b))) as h. rewrite Rabs_Ropp in h.
  unfold clip,Rmax,Rmin. apply Rabs_le. repeat destruct Rle_dec; lra.
Qed.

Lemma ev_clip_cont a : continuity_pt clip a.
Proof.
  intros e ep. exists e. split; [exact ep|].
  intros b [_ hb]. exact (Rle_lt_trans _ _ _ (ev_clip_lip b a) hb).
Qed.

Lemma ev_clamp_cont (m:R) (mp:0<=m) a :
    continuity_pt (fun x=>Rmax (-m) (Rmin x m)) a.
Proof.
  intros e ep. exists e. split; [exact ep|].
  intros b [_ hb]. change (Rabs (b-a)<e) in hb.
  change (Rabs (Rmax (-m) (Rmin b m) - Rmax (-m) (Rmin a m)) < e).
  apply Rabs_def2 in hb. unfold Rmax,Rmin.
  repeat destruct Rle_dec; apply Rabs_def1; lra.
Qed.

Lemma ev_jc_path (f:Field) (J:JC f) (X:R->R) (a:R)
    (H:continuity_pt X a) : continuity_pt (fun b=>f (X b) b) a.
Proof.
  intros e ep. destruct (J (X a) a e ep) as [r [rp close]].
  destruct (H r rp) as [d [dp cond]].
  exists (Rmin d r). split; [apply Rmin_pos; assumption|].
  intros b [ne hb]. change (Rabs (b-a)<Rmin d r) in hb.
  apply close.
  - apply cond. split; [exact ne|].
    exact (Rlt_le_trans _ _ _ hb (Rmin_l d r)).
  - exact (Rlt_le_trans _ _ _ hb (Rmin_r d r)).
Qed.

Lemma ev_path_cont f d (D:path_deriv f d) a (ha:window a) : continuity_pt f a.
Proof. apply derivable_continuous_pt. exists (d a). apply D; assumption. Qed.

Lemma ev_reg_lip f r (rf:Reg r f) : Lip r f.
Proof.
  destruct rf as [[_ [d _]] [_ [b _]]].
  intros x y a ha.
  exact (ev_spatial_lip (fun s=>f s a) (fun s=>Dx f s a) r
            (fun s=>d s a) (fun s=>b s a ha) y x).
Qed.

Lemma ev_reg_taylor f r (rp:0<=r) (rf:Reg r f) x y a (ha:window a) :
    Rabs (f y a-f x a-Dx f x a*(y-x)) <= r * Rabs (y-x)^2.
Proof.
  destruct rf as [[_ [d _]] [_ [_ l]]].
  exact (ev_taylor (fun s=>f s a) (fun s=>Dx f s a) r
            (fun s=>d s a) (fun x y=>l y x a ha) rp x y).
Qed.

Section Paths.
Variable u:Field.
Hypothesis hu:Reg (1/100) u.

Lemma ev_path_start x : exists X, X 0=x /\ char_path u X.
Proof.
  apply (flow_exists u (1/100)); [lra| | |].
  - intros. apply ev_jc_path; [exact (proj1 (proj1 hu))|assumption].
  - exact (ev_reg_lip _ _ hu).
  - intros y t ht. pose proof (proj1 (proj2 hu) y t ht). lra.
Qed.

Lemma ev_path_speed X (hX:char_path u X) a b (ha:window a) (hb:window b) :
    Rabs (X b-X a) <= 1/100 * Rabs (b-a).
Proof.
  apply (path_lip X _ _ hX); [|exact ha|exact hb].
  intros t ht. exact (proj1 (proj2 hu) _ t ht).
Qed.

Lemma ev_path_close X Y (hX:char_path u X) (hY:char_path u Y)
    a b (ha:window a) (hb:window b) :
    Rabs (Y b-X b) <= 2*Rabs (Y a-X a).
Proof.
  pose proof (path_minus Y _ X _ hY hX) as D.
  replace (2*Rabs (Y a-X a)) with (2*Rabs (Y a-X a)+3*0) by ring.
  apply (path_absorb _ _ 0 (1/50) D); [lra| | |exact ha|exact hb].
  - intros t ht. eapply Rle_trans; [apply ev_minus_abs|].
    pose proof (proj1 (proj2 hu) (Y t) t ht).
    pose proof (proj1 (proj2 hu) (X t) t ht). lra.
  - intros t ht. pose proof (ev_reg_lip _ _ hu (Y t) (X t) t ht).
    pose proof (Rabs_pos (Y t-X t)). lra.
Qed.

Definition orbital (x t y:R) :=
    exists X, X 0=x /\ char_path u X /\ X t=y.

Lemma ev_orbit x t (ht:window t) : {y:R|orbital x t y}.
Proof.
  apply ev_singleton.
  - destruct (ev_path_start x) as [X [init hX]].
    exists (X t),X. auto.
  - intros y z [X [init [hX <-]]] [Y [start [hY <-]]].
    pose proof (ev_path_close X Y hX hY 0 t ev_at0 ht) as h.
    rewrite start,init in h. replace (x-x) with 0 in h by ring.
    rewrite Rabs_R0,Rmult_0_r in h. apply ev_abs_zero in h. lra.
Qed.

Lemma ev_path_through x t (ht:window t) :
    exists X, char_path u X /\ X t=x.
Proof.
  pose (map := fun y => proj1_sig (ev_orbit y t ht)).
  assert (spec : forall y, orbital y t (map y)).
  { intro y. exact (proj2_sig (ev_orbit y t ht)). }
  assert (shift : forall y, Rabs (map y-y)<=1).
  { intro y. destruct (spec y) as [X [start [hX hit]]].
    pose proof (ev_path_speed X hX 0 t ev_at0 ht) as h.
    rewrite start,hit in h. unfold window in ht. rewrite (Rabs_pos_eq (t-0)) in h by lra. lra. }
  assert (cont : forall y, continuity_pt map y).
  { intros y e ep. exists (e/2). split; [lra|].
    intros z [_ sz]. change (Rabs (z-y)<e/2) in sz.
    change (Rabs (map z-map y)<e).
    destruct (spec y) as [X [start [hX hit]]].
    destruct (spec z) as [Y [init [hY endpt]]].
    pose proof (ev_path_close X Y hX hY 0 t ev_at0 ht) as h.
    rewrite start,init,hit,endpt in h. lra. }
  assert (reach : map (x-1)<=x<=map (x+1)).
  { pose proof (ev_abs_sandwich _ _ (shift (x-1))).
    pose proof (ev_abs_sandwich _ _ (shift (x+1))). lra. }
  destruct (f_interv_is_interv map (x-1) (x+1) x ltac:(lra) reach
             (fun y _=>cont y)) as [y [_ hit]].
  destruct (spec y) as [X [_ [hX endpt]]]. exists X. split; [exact hX|congruence].
Qed.

End Paths.
