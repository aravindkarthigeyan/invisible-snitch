(** From the material equations to one admissible path and genuine
    first hits. No clock, inverse or impact times are assumed. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Import Model Label Metric Slopes Clock.
Open Scope R_scope.

Definition window (a:R) := 0 <= a <= 3/2.
Definition rate (p d:R) := p*sqrt (1+d*d).
Definition drift (p M d:R) := -(p-1)*(1-sqrt (1+d*d)/sqrt (1+M*M)).
Definition rhs (p M q d:R) :=
   (p-1)*M + (p-1)*(1-sqrt (1+d*d)/sqrt (1+M*M))*(q-M).

Lemma integrate_rate (p:R) (d:R->R)
  (hc:forall a, window a -> continuity_pt d a) :
  exists t:R->R, t 0=0 /\ forall a, window a -> derivable_pt_lim t a (rate p (d a)).
Proof.
  set (F:=fun x => rate p (d x)).
  assert (hF : forall x, 0<=x<=3/2 -> continuity_pt F x).
  { intros x hx. pose proof (hc x hx) as hd.
    apply (continuity_pt_scal (fun y => sqrt (1+d y*d y)) p).
    apply (continuity_pt_comp (fun y => 1+d y*d y) sqrt).
    - apply (continuity_pt_plus (fun _=>1) (fun y=>d y*d y)).
      + apply continuity_pt_const; intros u v; reflexivity.
      + exact (continuity_pt_mult _ _ _ hd hd).
    - apply continuity_pt_sqrt. nra. }
  destruct (@RiemannInt_P30 F 0 (3/2) ltac:(lra) hF) as [r [hr _]].
  exists (fun x=> r x-r 0). split; [ring|].
  intros a ha. destruct (hr a ha) as [pr he].
  pose proof (derive_pt_eq_1 r a (F a) pr (eq_sym he)) as hd.
  replace (rate p (d a)) with (F a-0) by (unfold F; ring).
  exact (derivable_pt_lim_minus _ _ _ _ _ hd (derivable_pt_lim_const (r 0) a)).
Qed.

(** Curves evaluated in the sweep parameter a. *)
Definition hunter (p:R) (g:R->R) : Path := fun a => (p*a,g a).
Definition target (p:R) (z y:R->R) : Path := fun a => (z a+(p-1)*a,y a).
Definition reparam (F:Path) (k:R->R) : Path := fun t => F (k t).

Lemma scaled_id (p a:R) : derivable_pt_lim (fun u=>p*u) a p.
Proof.
  pose proof (derivable_pt_lim_scal _ p _ _ (derivable_pt_lim_id a)) as h.
  rewrite Rmult_1_r in h. exact h.
Qed.

Lemma reparam_velocity F k t r u v
    (hk:derivable_pt_lim k t (1/r)) (h:Velocity F (k t) u v) :
    Velocity (reparam F k) t (u/r) (v/r).
Proof.
  destruct h as [hx hy].
  replace (u/r) with (u*(1/r)) by (unfold Rdiv; ring).
  replace (v/r) with (v*(1/r)) by (unfold Rdiv; ring).
  split; [exact (derivable_pt_lim_comp _ _ _ _ _ hk hx)
         |exact (derivable_pt_lim_comp _ _ _ _ _ hk hy)].
Qed.

Lemma reparam_continuous F k t (hk:continuity_pt k t) (h:ContinuousAt F (k t)) :
    ContinuousAt (reparam F k) t.
Proof.
  destruct h as [hx hy]. split;
   [exact (continuity_pt_comp _ _ _ hk hx)|exact (continuity_pt_comp _ _ _ hk hy)].
Qed.

Record TimeChange (p:R) (d t k:R->R) : Prop := {
  time_zero : t 0 = 0;
  time_left : forall a, window a -> k (t a) = a;
  time_right : forall u, 0 <= u <= t (3/2) ->
       window (k u) /\ t (k u) = u /\ continuity_pt k u;
  time_diff : forall u, 0 < u < t (3/2) ->
       derivable_pt_lim k u (1 / rate p (d (k u)));
  time_order : forall a b, 0 <= a -> a < b -> b <= 3/2 -> t a < t b;
  time_bound : 0 < t (3/2) <= 2*p
}.

Lemma build_time (p m:R) (d:R->R)
  (hp:1<p) (hm:0<=m<=1/2) (hs:(p-1)*m^2<=1/2)
  (hc:forall a, window a -> continuity_pt d a)
  (hd:forall a, window a -> Rabs (d a) <= m) :
  exists t k, TimeChange p d t k.
Proof.
  destruct (integrate_rate p d hc) as [t [h0 ht]].
  assert (Hb:forall a, 0<=a<=3/2 -> p<=rate p (d a)<=4*p/3).
  { intros a ha. exact (proj2 (slope_bound _ _ _ _ hp hm hs (hd a ha) (hd a ha))). }
  destruct (inverse_clock t (fun a=>rate p (d a)) _ hp h0 ht Hb)
    as [k [hl [hr [hD [hi he]]]]].
  exists t,k. constructor; assumption.
Qed.

Lemma hunter_admissible p g d t k (hp: 1<p)
  (h0:g 0 = 0)
  (hg:forall a, window a -> derivable_pt_lim g a (p*d a))
  (hclock: TimeChange p d t k) :
  Admissible (reparam (hunter p g) k) (t (3/2)).
Proof.
  destruct hclock as [ht0 hl hr hD hi he].
  apply speed_to_chord.
  - specialize (hl 0 ltac:(unfold window; lra)). rewrite ht0 in hl.
    unfold reparam, hunter, origin. rewrite hl, h0, Rmult_0_r. reflexivity.
  - lra.
  - intros a ha. destruct (hr a ha) as [hw [_ hk]].
    apply reparam_continuous; [exact hk|]. split.
    + exact (cont_d _ _ _ (scaled_id p (k a))).
    + exact (cont_d _ _ _ (hg _ hw)).
  - intros a ha. destruct (hr a ltac:(lra)) as [hw _].
    exists (p/rate p (d (k a))), ((p*d (k a))/rate p (d (k a))).
    split.
    + apply reparam_velocity; [apply hD; assumption|].
      exact (conj (scaled_id p (k a)) (hg _ hw)).
    + right. exact (sweep_speed _ _ hp).
Qed.

Lemma times_before p d t k (hclock: TimeChange p d t k)
    b u (hb:0<b<=4/3) (hu:0<=u<t b) : 0<=k u<b.
Proof.
  destruct hclock as [ht0 hl hr hD hi he].
  pose proof (hi b (3/2) ltac:(lra) ltac:(lra) ltac:(lra)).
  destruct (hr u ltac:(lra)) as [hw [h _]]. unfold window in hw.
  destruct (Rtotal_order (k u) b) as [lt|[eq|gt]]; try lra.
  - rewrite eq in h. lra.
  - pose proof (hi b (k u) ltac:(lra) gt ltac:(lra)). lra.
Qed.

(** Only the analytic extension of z and y is used after contact. *)
Record Material (p:R) (g d z y:R->R) : Prop := {
  label_reg : forall a, window a -> continuity_pt z a /\ continuity_pt y a;
  label_drift : forall a, 0<a<3/2 -> exists u, derivable_pt_lim z a u /\ Rabs u <= 1/4;
  label_diag : forall a, window a -> z a=a -> y a=g a;
  label_pde : forall a, 0<a<3/2 -> a<z a -> exists M q,
    y a-g a=(z a-a)*M /\
    derivable_pt_lim z a (drift p M (d a)) /\
    derivable_pt_lim y a (rhs p M q (d a)+q*drift p M (d a))
}.

Lemma physical_law p g d z y k u
  (hp : 1<p) (mat:Material p g d z y)
  (hk:derivable_pt_lim k u (1/rate p (d (k u))))
  (ha:0<k u<3/2) (hz:k u<z (k u)) :
  Outward ((p-1)/p) (reparam (hunter p g) k) (reparam (target p z y) k) u.
Proof.
  destruct mat as [_ _ _ hm]. destruct (hm _ ha hz) as [M [q [hd [h1 h2]]]].
  pose proof (derivable_pt_lim_plus _ _ _ _ _ h1 (scaled_id (p-1) (k u))) as h.
  pose proof (reparam_velocity (target p z y) k u _ _ _ hk (conj h h2)) as hvel.
  pose proof (sweep_motion p M q (d (k u)) (z (k u)-k u) hp ltac:(lra)) as eqs.
  cbv zeta in eqs. destruct eqs as [e1 e2].
  unfold Outward, X, Y, reparam, target, hunter. cbn [fst snd].
  replace (z (k u)+(p-1)*k u-p*k u) with (z (k u)-k u) by ring.
  rewrite hd. unfold length, length2. rewrite <-e1, <-e2. exact hvel.
Qed.

Theorem material_first_hit p g d t k z y
  (hp:1<p) (hclock:TimeChange p d t k)
  (mat:Material p g d z y) (hz: 0 < z 0 <= 1) :
  exists b, b <= t (3/2) /\
    FirstHit ((p-1)/p) (reparam (hunter p g) k) (reparam (target p z y) k) (z 0,y 0) b.
Proof.
  pose proof hclock as [ht0 hl hr hD hi he].
  pose proof mat as [hreg hdz hdiag hpde].
  destruct (label_contact z (z 0) eq_refl hz (fun a ha => proj1 (hreg a ha)) hdz)
    as [b [hb [hzb hbefore]]].
  pose proof (hi b (3/2) ltac:(lra) ltac:(lra) ltac:(lra)) as hm.
  pose proof (hi 0 b ltac:(lra) ltac:(lra) ltac:(lra)) as hm0.
  pose proof (hl 0 ltac:(unfold window; lra)) as hk0. rewrite ht0 in hk0.
  exists (t b). split; [lra|]. unfold FirstHit. split.
  - unfold reparam,target. rewrite hk0, Rmult_0_r, Rplus_0_r. reflexivity.
  - split; [lra|]. split.
    + intros u hu. destruct (hr u ltac:(lra)) as [hw [_ hk]].
      apply reparam_continuous; [exact hk|]. destruct (hreg _ hw) as [hc hy].
      split; [|exact hy].
      exact (continuity_pt_plus _ _ _ hc (cont_d _ _ _ (scaled_id (p-1) (k u)))).
    + split.
      * intros u hu heq. apply (f_equal (@fst R R)) in heq.
        unfold reparam,hunter,target in heq. cbn [fst] in heq.
        pose proof (hbefore _ (times_before p d t k hclock b u hb hu)). nra.
      * split.
        -- intros u hu. pose proof (times_before p d t k hclock b u hb ltac:(lra)) as hku.
           apply (physical_law p g d z y k u hp mat (hD u ltac:(lra))).
           ++ destruct (hr u ltac:(lra)) as [_ [heq _]].
              destruct (proj1 hku) as [lt|eq]; [lra|].
              replace (k u) with 0 in heq by lra. lra.
           ++ exact (hbefore _ hku).
        -- unfold reparam,target,hunter. rewrite (hl b ltac:(unfold window; lra)).
           rewrite (hdiag b ltac:(unfold window; lra) hzb), hzb. f_equal. ring.
Qed.

Theorem sweep_from_material (p m:R) (g d f0:R->R)
  (hp:1<p) (hm:0<=m<=1/2) (hs:(p-1)*m^2<=1/2)
  (hc:forall a, window a -> continuity_pt d a)
  (hd:forall a, window a -> Rabs (d a)<=m)
  (hg:forall a, window a -> derivable_pt_lim g a (p*d a))
  (h0:g 0=0) (hf:f0 0=0)
  (hl:forall x:R, 0<x<=1 -> exists z y:R->R, z 0=x /\ y 0=f0 x /\ Material p g d z y) :
  exists T, 0 < T <= 2*p /\ WinsWithin ((p-1)/p) (Graph f0) T.
Proof.
  destruct (build_time p m d hp hm hs hc hd) as [t [k hclock]].
  pose proof (hunter_admissible _ _ _ _ _ hp h0 hg hclock) as had.
  exists (t (3/2)). split; [apply (time_bound _ _ _ _ hclock)|].
  exists (reparam (hunter p g) k). split; [exact had|].
  intros x [z0 [[hz0 hz1] ->]]. destruct hz0 as [hpos|he].
  - destruct (hl z0 (conj hpos hz1)) as [z [y [hz [hy mat]]]].
    destruct (material_first_hit _ _ _ _ _ _ _ hp hclock mat ltac:(lra)) as [b [hb hit]].
    rewrite hz,hy in hit. exists (reparam (target p z y) k),b. auto.
  - subst z0. rewrite hf. exists (fun _ => origin),0.
    split; [apply (proj1 (proj2 had))|apply origin_hit; exact (proj1 had)].
Qed.
