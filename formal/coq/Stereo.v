(** Exact end of the unit-radius landing run. In the half-angle
    tangent t=(h*x)^p the sole singular factor x in the ratio B/A
    cancels using f(x)-1=x*w(x). *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export StereoDef StraightRun Similarity.
Local Open Scope R_scope.

Lemma stereo_y_pos t r (ht:0<t) (hr:0<r) :
    0<snd (stereo t r).
Proof.
  unfold stereo. cbn [snd]. apply Rdiv_lt_0_compat; nra.
Qed.

Lemma stereo_square u p : u^p*u^p = u^(2*p).
Proof. rewrite <- pow_add. f_equal. lia. Qed.

Lemma stereo_scale p (hp:(2<=p)%nat) u r (hu:0<u) (hr:0<r) :
   scaleY p (fst (stereo (u^p) r)) (snd (stereo (u^p) r)) =
      u*(2*r/(1+u^(2*p))).
Proof.
  set (X:=fst (stereo (u^p) r)).
  set (Y:=snd (stereo (u^p) r)).
  pose proof (stereo_y_pos _ _ (pow_lt u p hu) hr) as hy. fold Y in hy.
  set (L:=2*r/(1+u^(2*p))).
  assert (hl:0<L) by (unfold L;rewrite <-stereo_square; apply Rdiv_lt_0_compat;nra).
  assert (ex:length X Y + X=L).
  { unfold X,Y. rewrite (stereo_length _ _ hr).
    unfold L,stereo. cbn [fst]. rewrite <-stereo_square. field; nra. }
  assert (ey:Y=u^p*L).
  { unfold Y,L,stereo. cbn [snd]. rewrite <-stereo_square. field; nra. }
  assert (e:(scaleY p X Y)^p=(u*L)^p).
  { rewrite scaleY_power by (try exact hp;lra).
    rewrite Rabs_right by lra. rewrite ex,ey,Rpow_mult_distr,Rmult_assoc.
    replace (L*L^(p-1)) with (L^p) by
      (replace p with (S (p-1)) at 1 by lia; reflexivity). reflexivity. }
  assert (hl':0<u*L) by nra.
  pose proof (scaleY_pos p X Y) as hs. apply (f_equal ln) in e.
  rewrite !ln_pow in e by assumption.
  pose proof (F_p_lower _ hp).
  assert (el:ln (scaleY p X Y)=ln (u*L)) by nra.
  apply (f_equal exp) in el. now rewrite !exp_ln in el by assumption.
Qed.

Lemma stereo_B p (hp:(2<=p)%nat) t r (hr:0<r) :
    remainingB p (fst (stereo t r)) (snd (stereo t r)) (INR p) =
    ((1+normalized p)*(r-1) - t*t*((1-normalized p)*r+(1+normalized p))) /
       (1+t*t).
Proof.
  unfold remainingB,straightB. rewrite (stereo_length _ _ hr).
  assert (e:(1-(normalized p)^2)*INR p=1+normalized p).
  { pose proof (F_p_lower _ hp). unfold normalized. field;lra. }
  rewrite e. unfold stereo. cbn [fst]. field;nra.
Qed.

Lemma stereo_ratio p (hp:(2<=p)%nat) h (hh:0<h) f w x (hx:0<x)
    (hf:0<f x) (hw:f x-1=x*w x) :
   let z:=stereo ((h*x)^p) (f x) in
   remainingB p (fst z) (snd z) (INR p) / scaleY p (fst z) (snd z) =
      ratio p h f w x.
Proof.
  cbv zeta.
  assert (hu:0<h*x) by nra.
  rewrite (stereo_scale p hp _ _ hu hf),(stereo_B p hp _ _ hf),hw,stereo_square.
  assert (e:(h*x)^(2*p) = h^(2*p)*x^(2*p-1)*x).
  { rewrite Rpow_mult_distr.
    replace (x^(2*p)) with (x*x^(2*p-1)) by
       (replace (2*p)%nat with (S (2*p-1)) at 2 by lia;reflexivity).
    ring. }
  pose proof (pow_lt _ (2*p) hu) as hpow.
  unfold ratio. rewrite e in hpow |- *. field;nra.
Qed.

Lemma stereo_end p (hp:(2<=p)%nat) h (hh:0<h) f w x (hx:0<x)
    (hf:0<f x) (hw:f x-1=x*w x) :
  runEnd p (INR p) (stereo ((h*x)^p) (f x)) =
  similarity (2*h) 1 0
    (cx p (x*amp p h f x) (Finv p (ratio p h f w x)),
     cy p (x*amp p h f x) (Finv p (ratio p h f w x))).
Proof.
  assert (hu:0<h*x) by nra.
  pose proof (stereo_y_pos _ _ (pow_lt _ p hu) hf) as hy.
  unfold runEnd. cbv zeta. destruct Req_EM_T; [lra|].
  unfold chart_offset, signY. destruct Rlt_dec; [lra|].
  rewrite (stereo_ratio _ hp _ hh _ _ _ hx hf hw), (stereo_scale _ hp _ _ hu hf).
  unfold similarity. cbn [fst snd]. unfold cx,cy,amp.
  f_equal; unfold Rdiv;ring.
Qed.

(** The first label is precisely axial and is caught at time p. *)
Lemma stereo_first p (hp:(2<=p)%nat) h r (hr:r=1) :
    struck p (INR p) (stereo ((h*0)^p) r).
Proof.
  rewrite hr,Rmult_0_r,pow_i by lia. unfold struck,stereo. cbn [fst snd].
  replace ((1-normalized p)*INR p) with 1 by
    (pose proof (F_p_lower _ hp);unfold normalized;field;lra).
  split; [field|]. split; lra.
Qed.

Theorem stereo_run p (hp:(2<=p)%nat) h (hh:0<h) f w
    (hf:forall x,0<=x<=1 ->0<f x) (hw:forall x,0<=x<=1 -> f x-1=x*w x) :
  forall z, afterRun p (INR p) (cone p h f) z ->
    exists x,0<x<=1 /\
      z=similarity (2*h) 1 0
          (cx p (x*amp p h f x) (Finv p (ratio p h f w x)),
           cy p (x*amp p h f x) (Finv p (ratio p h f w x))).
Proof.
  intros z [u [[x [hx ->]] [hs ->]]].
  pose proof (hw x hx) as he.
  assert (hpos:0<x).
  { destruct (proj1 hx) as [hpos|hx0]; [exact hpos|].
    subst x. exfalso. apply hs,stereo_first; [exact hp|nra]. }
  exists x. split; [lra|].
  apply stereo_end; [exact hp|exact hh|exact hpos|apply hf;exact hx|exact he].
Qed.

(** Conversely every positive parameter is realized by a survivor.
    No compactification point is included in the exact output. *)
Theorem stereo_run_iff p (hp:(2<=p)%nat) h (hh:0<h) f w
    (hf:forall x,0<=x<=1 ->0<f x) (hw:forall x,0<=x<=1 -> f x-1=x*w x) z :
    afterRun p (INR p) (cone p h f) z <->
    exists x,0<x<=1 /\
      z=similarity (2*h) 1 0
          (cx p (x*amp p h f x) (Finv p (ratio p h f w x)),
           cy p (x*amp p h f x) (Finv p (ratio p h f w x))).
Proof.
  split; [exact (stereo_run p hp h hh f w hf hw z)|].
  intros [x [hx ->]].
  assert (hx':0<=x<=1) by lra.
  exists (stereo ((h*x)^p) (f x)). split; [now exists x|]. split.
  - intros [hy _]. pose proof (stereo_y_pos _ _ (pow_lt (h*x) p ltac:(nra)) (hf x hx')).
    lra.
  - symmetry. exact (stereo_end _ hp _ hh _ _ _ (proj1 hx) (hf x hx') (hw x hx')).
Qed.
