(** The final signed landing chart, curves.tex (2), positive side.
    Normalize once using the direction and length at k = Finv p 0.
    These constants work for every nearby pair of input functions. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Import Model Similarity ChartMotion GlobalInverse
  JetBounds LandingRate.
Local Open Scope R_scope.

Definition landU p (a r:R) := cx p a (Finv p r).
Definition landV p (a r:R) := cy p a (Finv p r).
Definition landX p s c d a r :=
  /s * (c*landU p a r + d*landV p a r).
Definition landY p s c d a r :=
  /s * (c*landV p a r - d*landU p a r).

Lemma landing_rates p (hp:(2<=p)%nat) j :
    LandingRate j (landU p) /\ LandingRate j (landV p).
Proof.
  pose proof (lr_Finv p j hp) as hf. split.
  - pose proof (lr_sub _ _ _ (lr_invFinv p j hp hf)
       (lr_pow _ _ (2*p-1)%nat hf)) as inner.
    replace (landU p) with (fun a r=> /2*(a*(/ Finv p r - Finv p r^(2*p-1)))).
    + exact (lr_scale _ (/2) _ (lr_mul _ _ _ (lr_a j) inner)).
    + apply functional_extensionality. intro a.
      apply functional_extensionality. intro r. unfold landU,cx,Rdiv. ring.
  - exact (lr_mul _ _ _ (lr_a j) (lr_pow _ _ (p-1)%nat hf)).
Qed.

Lemma landing_rotated_rates p (hp:(2<=p)%nat) j s c d :
    LandingRate j (landX p s c d) /\ LandingRate j (landY p s c d).
Proof.
  destruct (landing_rates p hp j) as [u v].
  split.
  - exact (lr_scale _ (/s) _ (lr_add _ _ _ (lr_scale _ c _ u) (lr_scale _ d _ v))).
  - exact (lr_scale _ (/s) _ (lr_sub _ _ _ (lr_scale _ c _ v) (lr_scale _ d _ u))).
Qed.

Lemma landing_similarity p s c d (hs:0<s) (hc:c*c+d*d=1) x a r :
    (cx p (x*a) (Finv p r),cy p (x*a) (Finv p r))=
    similarity s c d (x*landX p s c d a r,x*landY p s c d a r).
Proof.
  unfold similarity, landX, landY. cbn [fst snd].
  replace (cx p (x*a) (Finv p r)) with (x*landU p a r)
    by (unfold landU,cx,Rdiv;ring).
  replace (cy p (x*a) (Finv p r)) with (x*landV p a r)
    by (unfold landV,cy;ring).
  f_equal.
  - transitivity (x*landU p a r*(c*c+d*d)); [rewrite hc;ring|field;lra].
  - transitivity (x*landV p a r*(c*c+d*d)); [rewrite hc;ring|field;lra].
Qed.

Lemma landing_axes p (hp:(2<=p)%nat) :
    exists s c d:R, 0<s /\ c*c+d*d=1 /\
      landX p s c d 1 0=1 /\ landY p s c d 1 0=0.
Proof.
  set (u:=landU p 1 0). set (v:=landV p 1 0).
  set (s:=length u v).
  assert (hv:0<v).
  { unfold v,landV,cy. rewrite Rmult_1_l. apply pow_lt, Finv_pos. exact hp. }
  assert (hs:0<s) by (unfold s,length,length2;apply sqrt_lt_R0;nra).
  assert (sq:s*s=u*u+v*v) by (apply sqrt_def;nra).
  exists s,(u/s),(v/s). split; [exact hs|].
  assert (one:(u*u+v*v)/(s*s)=1) by (rewrite <-sq;field;lra).
  unfold landX,landY. fold u v. repeat split.
  - transitivity ((u*u+v*v)/(s*s)); [field;lra|exact one].
  - transitivity ((u*u+v*v)/(s*s)); [field;lra|exact one].
  - field;lra.
Qed.

Lemma landing_scale j f (h:LandingRate j f) :
    exists K:R,0<K /\ forall t,0<t<=1 -> forall a r:R->R,
     Small j t (fun x=>a x-1) -> Small j t r ->
     Small j (K*t) (fun x=>x*f (a x) (r x)-x*f 1 0).
Proof.
  destruct h as [K [hk b]]. pose proof (pos_INR j).
  exists ((INR j+1)*K). split; [nra|]. intros t ht a r ha hr.
  specialize (b t ht a r ha hr). rewrite Rmult_assoc.
  replace (fun x=>x*f (a x) (r x)-x*f 1 0)
    with (fun x=>x*(f (a x) (r x)-f 1 0))
    by (apply functional_extensionality; intro x; ring).
  apply sm_times_x; [nra|exact b].
Qed.

Theorem landing_chart p (hp:(2<=p)%nat) (j:nat) e (he:0<e) :
    exists delta s c d:R, 0<delta /\ 0<s /\ c*c+d*d=1 /\
    forall a r:R->R, Small j delta (fun x=>a x-1) -> Small j delta r ->
      exists X Y:R->R, X 0=0 /\ Y 0=0 /\
        Small j e (fun x=>X x-x) /\ Small j e Y /\
        forall x:R,(cx p (x*a x) (Finv p (r x)),cy p (x*a x) (Finv p (r x)))=
          similarity s c d (X x,Y x).
Proof.
  destruct (landing_axes p hp) as [s [c [d [hs [hc [x0 y0]]]]]].
  destruct (landing_rotated_rates p hp j s c d) as [rx ry].
  destruct (landing_scale _ _ rx) as [K [hk bx]].
  destruct (landing_scale _ _ ry) as [L [hl bY]].
  set (delta:=Rmin 1 (e/(K+L))).
  assert (hi:0<e/(K+L)) by (apply Rdiv_lt_0_compat;lra).
  assert (hd:0<delta<=1 /\ delta<=e/(K+L)) by
    (unfold delta,Rmin;destruct Rle_dec;repeat split;lra).
  assert (hn:(K+L)*delta<=e).
  { pose proof (Rmult_le_compat_l (K+L) _ _ ltac:(lra) (proj2 hd)) as h.
    replace ((K+L)*(e/(K+L))) with e in h by (field;lra). exact h. }
  exists delta,s,c,d. split; [lra|]. split; [exact hs|]. split; [exact hc|].
  intros a r ha hr.
  specialize (bx delta (proj1 hd) a r ha hr).
  specialize (bY delta (proj1 hd) a r ha hr).
  rewrite x0 in bx. rewrite y0 in bY.
  exists (fun x=>x*landX p s c d (a x) (r x)),(fun x=>x*landY p s c d (a x) (r x)).
  split; [ring|]. split; [ring|]. split.
  - replace (fun x=>x*landX p s c d (a x) (r x)-x) with
      (fun x=>x*landX p s c d (a x) (r x)-x*1)
      by (apply functional_extensionality; intro x; ring).
    apply (small_increase _ _ _ _ bx). nra.
  - split.
    + replace (fun x=>x*landY p s c d (a x) (r x)) with
        (fun x=>x*landY p s c d (a x) (r x)-x*0)
        by (apply functional_extensionality;intro x;ring).
      apply (small_increase _ _ _ _ bY). nra.
    + intro x. exact (landing_similarity p s c d hs hc x (a x) (r x)).
Qed.
