(** The final geometric operation in curves.tex, pages 8-9.
    With h the pth root of the largest half-angle tangent, a single
    wait and straight approach suffice. The necessary width is chosen
    before the radius function and its derivative bounds. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export Stereo LandingBounds LandingChart
  GraphInverse DivideZero SimilarStage.
Local Open Scope R_scope.

Definition PreparedGraph (p:nat) (e:R) (C:Family) :=
  exists f0 s c d, SmallGraph p e f0 /\ 0<s /\ c*c+d*d=1 /\
    Prepared (normalized p) C (Image s c d (Graph f0)).

Lemma flatten_stereo t r w (hr:0<r) :
  radial w (stereo t r)=stereo t (r+w).
Proof.
  unfold radial. rewrite stereo_length by exact hr. unfold stereo. cbn [fst snd].
  f_equal; field;nra.
Qed.

Lemma wait_cone p (hp:(2<=p)%nat) j B h (hh:0<h) f
    (hf:Small j B f) (pos:forall x,0<=x<=1 -> 0<f x) :
  exists s r,0<s /\ r 0=1 /\ (forall x,0<=x<=1 -> 0<r x) /\
     Small j (h^2) (fun x=>r x-1) /\
     Prepared (normalized p) (cone p h f) (Image s 1 0 (cone p h r)).
Proof.
  pose proof (normalized_range p hp) as hv.
  pose proof (pos 0 ltac:(lra)) as h0.
  pose proof (proj2 (sm_head j B f hf 0 ltac:(lra))) as u. pose proof (Rle_abs (f 0)).
  set (w:=2*B/(h^2)).
  assert (hw:0<w) by (apply Rdiv_lt_0_compat;nra).
  exists (f 0+w),(waitedRadius f w).
  split; [lra|]. split; [unfold waitedRadius;field;lra|]. split.
  - intros x hx. unfold waitedRadius. specialize (pos _ hx). apply Rdiv_lt_0_compat; lra.
  - split.
    + apply (waited_radius_estimate j B (h^2) f w);try assumption;try nra.
      unfold w. right. field;lra.
    + exists (fun _=>origin),(w/normalized p).
      apply (stage_mono _ _ _ _ _ _ _ (wait_increment (normalized p) w (cone p h f)
        (proj1 hv) (Rlt_le _ _ hw))); [auto|].
      intros z [q [[x [hx ->]] [_ ->]]].
      exists (stereo ((h*x)^p) (waitedRadius f w x)).
      split; [exists x;auto|]. rewrite flatten_stereo by (apply pos;assumption).
      unfold similarity,stereo,waitedRadius. cbn [fst snd]. f_equal;field;nra.
Qed.

Lemma prepared_graph_sub p e (C D:Family) (sub:forall x,C x -> D x)
    (out:PreparedGraph p e D) : PreparedGraph p e C.
Proof.
  destruct out as [f [s [c [d [hf [hs [hr [P [T st]]]]]]]]].
  exists f,s,c,d. split; [exact hf|]. split; [exact hs|]. split; [exact hr|].
  exists P,T. exact (stage_mono _ _ _ _ _ _ _ st sub (fun _ h=>h)).
Qed.

Lemma prepared_graph_sim p e C u a b (hu:0<u) (hab:a*a+b*b=1)
    (out:PreparedGraph p e C) : PreparedGraph p e (Image u a b C).
Proof.
  destruct out as [f [s [c [d [hf [hs [hr [P [T st]]]]]]]]].
  exists f,(u*s),(a*c-b*d),(a*d+b*c). split; [exact hf|].
  split; [apply Rmult_lt_0_compat; assumption|]. split.
  - transitivity ((a*a+b*b)*(c*c+d*d)); [ring|rewrite hab,hr;ring].
  - exists (similar_path u a b P),(u*T).
    apply (stage_mono _ _ _ _ _ _ _ (similar_stage _ _ _ hu hab _ _ _ _ _ st)); [auto|].
    intros z [w [[x [hx ->]] ->]]. exists x. split; [exact hx|].
    unfold similarity. cbn [fst snd]. f_equal; ring.
Qed.

Lemma prepared_graph_prefix p e C D
    (pre:Prepared (normalized p) C D) (out:PreparedGraph p e D) : PreparedGraph p e C.
Proof.
  destruct out as [f [s [c [d [hf [hs [hr st]]]]]]].
  exists f,s,c,d. split; [exact hf|]. split; [exact hs|]. split; [exact hr|].
  exact (prepared_trans _ _ _ _ pre st).
Qed.

Lemma normalized_landing p (hp:(2<=p)%nat) e (he:0<e) :
  exists H,0<H<=1/2 /\ forall h r,0<h<=H ->
    r 0=1 -> (forall x,0<=x<=1 -> 0<r x) ->
    Small (S (S (S p))) (h^2) (fun x=>r x-1) -> PreparedGraph p e (cone p h r).
Proof.
  destruct (straighten (S p) e he) as [eps [ep inv]].
  destruct (landing_chart p hp (S (S p)) eps ep)
    as [delta [s [c [d [hd [hs [rot chart]]]]]]].
  destruct (landing_bounds p hp (S (S p)) delta hd) as [H [hH hb]].
  exists H. split; [exact hH|]. intros h r hh h0 pos hr.
  destruct (divide_zero_bound _ _ _ hr) as [w [hw eq]].
  rewrite h0 in eq. assert (fac:forall x,0<=x<=1 -> r x-1=x*w x).
  { intros x hx. specialize (eq _ hx). lra. }
  destruct (hb _ _ _ hh (sm_drop _ _ _ hr) hw) as [ha hrat].
  destruct (chart _ _ ha hrat) as [X [Y [x0 [y0 [hx [hy ec]]]]]].
  destruct (inv _ _ x0 y0 hx hy) as [u [f [hu [f0 [sf repr]]]]].
  exists f,(2*h*s*u),c,d. split.
  - split; [exact f0|]. replace (p+2)%nat with (S (S p)) by lia. exact sf.
  - split; [repeat apply Rmult_lt_0_compat;lra|]. split; [exact rot|].
    exists straight,(INR p).
    apply (stage_mono _ _ _ _ _ _ _ (straight_stage p hp (INR p) (pos_INR _) (cone p h r)));
        [auto|].
    intros z hz.
    destruct (stereo_run _ hp h (proj1 hh) r w pos fac _ hz) as [x [hxx ->]].
    rewrite ec. destruct (repr x ltac:(lra)) as [y [cy [xx yy]]].
    exists (y,f y). split; [now exists y|].
    rewrite xx,yy. unfold similarity. cbn [fst snd]. f_equal;ring.
Qed.

Theorem narrow_landing p (hp:(2<=p)%nat) e (he:0<e) :
  exists H,0<H<=1/2 /\ forall h f B,0<h<=H ->
    Small (p+3) B f -> (forall x,0<=x<=1 -> 0<f x) ->
    PreparedGraph p e (cone p h f).
Proof.
  destruct (normalized_landing _ hp e he) as [H [bd norm]].
  exists H. split; [exact bd|]. intros h f B hh hf pos.
  destruct (wait_cone _ hp _ _ _ (proj1 hh) f hf pos)
    as [s [r [hs [r0 [pr [sr prep]]]]]].
  apply (prepared_graph_prefix _ _ _ _ prep).
  apply prepared_graph_sim; [exact hs|ring|]. apply norm; try assumption.
  replace (S (S (S p))) with (p+3)%nat by lia. exact sr.
Qed.
