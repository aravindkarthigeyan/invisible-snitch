(** Quantitative smoothness of radius and the tangent of the half-angle.
    With a uniform positive lower bound on the forward coordinate,
    a common bound for both derivative towers depends only on that
    lower bound, the derivative order and the Cartesian bound. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export JetBounds Bearing StereoDef.
Local Open Scope R_scope.

Lemma stereo_inverse x y (hx:0<x) : stereo (bearing x y) (length x y)=(x,y).
Proof. exact (bearing_stereo x y hx). Qed.

Lemma sm_sqrt_head j B c K f (hc:0<c) (hk:sqrt B<=K)
    (hf:Small j B f) (low:forall x,0<=x<=1 -> c<=f x) x (hx:0<=x<=1) :
    continuity_pt (fun y=>sqrt (f y)) x /\ Rabs (sqrt (f x))<=K.
Proof.
  destruct (sm_head _ _ _ hf x hx) as [cf bf]. specialize (low x hx).
  split.
  - exact (continuity_pt_comp _ _ _ cf (continuity_pt_sqrt (f x) ltac:(lra))).
  - rewrite Rabs_pos_eq by apply sqrt_pos.
    exact (Rle_trans _ _ _ (sqrt_le_1_alt _ _ (Rle_trans _ _ _ (Rle_abs _) bf)) hk).
Qed.

Theorem sm_sqrt j B c (hb:0<B) (hc:0<c) :
    exists K, 0<K /\ forall f, Small j B f ->
        (forall x,0<=x<=1 -> c<=f x) -> Small j K (fun x=>sqrt (f x)).
Proof.
  pose proof (sqrt_lt_R0 _ hb) as pb.
  induction j.
  - exists (sqrt B). split; [exact pb|]. intros f hf low. split.
    + exact (sm_sqrt_head _ _ _ _ _ hc (Rle_refl _) hf low).
    + exact I.
  - destruct IHj as [k [pk ih]].
    pose proof (sqrt_lt_R0 _ hc) as pc.
    destruct (sm_recip j (2*k) (2*sqrt c) ltac:(lra) ltac:(lra)) as [L [_ inv]].
    exists (Rmax (sqrt B) (2^j*L*B)).
    split; [exact (Rlt_le_trans _ _ _ pb (Rmax_l _ _))|].
    intros f hf low. split.
    + exact (sm_sqrt_head _ _ _ _ _ hc (Rmax_l _ _) hf low).
    + destruct (proj2 hf) as [df [hd hdf]].
      exists (fun x=> / (2*sqrt (f x)) * df x). split.
      * intros x hx. specialize (low x hx).
        exact (derivable_pt_lim_comp _ _ _ _ _ (hd x hx) (derivable_pt_lim_sqrt (f x) ltac:(lra))).
      * pose proof (sm_scale j k 2 _ (ih _ (sm_drop _ _ _ hf) low)) as twice.
        rewrite Rabs_right in twice by lra.
        assert (rl:forall x, 0<=x<=1 -> 2*sqrt c<=2*sqrt (f x)).
        { intros x hx. pose proof (sqrt_le_1_alt _ _ (low x hx)). lra. }
        exact (small_increase _ _ _ _ (sm_prod j _ _ _ _ (inv _ twice rl) hdf) (Rmax_r _ _)).
Qed.

Theorem polar_bounds j B c (hb:0<B) (hc:0<c) :
    exists K, 0<K /\ forall X Y, Small j B X -> Small j B Y ->
    (forall u,0<=u<=1 -> c<=X u) ->
    Small j K (fun u=>length (X u) (Y u)) /\
    Small j K (fun u=>bearing (X u) (Y u)).
Proof.
  assert (sq:0<2^j*B*B).
  { apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; [apply pow_lt;lra|exact hb]|exact hb]. }
  destruct (sm_sqrt j (2^j*B*B+2^j*B*B) (c*c) ltac:(lra) ltac:(nra)) as [N [pn root]].
  destruct (sm_recip j (N+B) c ltac:(lra) hc) as [D [_ inv]].
  exists (Rmax N (2^j*B*D)). split; [exact (Rlt_le_trans _ _ _ pn (Rmax_l _ _))|].
  intros X Y hx hy hp.
  assert (hn:Small j N (fun u=>length (X u) (Y u))).
  { refine (root _ (sm_sum _ _ _ _ _ (sm_prod j _ _ _ _ hx hx) (sm_prod j _ _ _ _ hy hy)) _).
    intros u hu. specialize (hp u hu). nra. }
  split; [exact (small_increase _ _ _ _ hn (Rmax_l _ _))|].
  assert (hd:forall u,0<=u<=1 -> c<=length (X u) (Y u)+X u).
  { intros u hu. specialize (hp u hu).
    pose proof (proj1 (bearing_length (X u) (Y u))). lra. }
  pose proof (inv _ (sm_sum j _ _ _ _ hn hx) hd) as h.
  exact (small_increase _ _ _ _ (sm_prod j _ _ _ _ hy h) (Rmax_r _ _)).
Qed.

Theorem polar_smooth j X Y B c (hc:0<c) (hx:Small j B X) (hy:Small j B Y)
    (hp:forall u,0<=u<=1 -> c<=X u) :
    exists K, Small j K (fun u=>length (X u) (Y u)) /\
              Small j K (fun u=>bearing (X u) (Y u)).
Proof.
  assert (hb:0<B).
  { pose proof (proj2 (sm_head _ _ _ hx 0 ltac:(lra))).
    pose proof (Rle_abs (X 0)). specialize (hp 0 ltac:(lra)). lra. }
  destruct (polar_bounds j B c hb hc) as [K [_ bounds]].
  exists K. exact (bounds X Y hx hy hp).
Qed.
