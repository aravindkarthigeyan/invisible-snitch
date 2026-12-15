(** Smoothness of the contact chart along an arbitrary smooth parameter.
    Corder uses derivatives on (0,1), so neither the image of the input
    nor the image of the inverse is restricted to that interval. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export RationalArc GlobalInverse ChartMotion.
Local Open Scope R_scope.

Lemma corder_cont n f (hf:Corder n f) t (ht:0<t<1) : continuity_pt f t.
Proof. destruct n; exact (proj1 hf t ht). Qed.

Lemma corder_drop n f (hf:Corder (S n) f) : Corder n f.
Proof.
  revert f hf. induction n; intros f [hc [g [dg hg]]].
  - exact (conj hc I).
  - split; [exact hc|]. exists g. exact (conj dg (IHn g hg)).
Qed.

Lemma corder_const n c : Corder n (fun _=>c).
Proof. apply rational_smooth, rat_const. Qed.

Lemma corder_plus n f g (hf:Corder n f) (hg:Corder n g) :
    Corder n (fun t=>f t+g t).
Proof.
  revert f g hf hg. induction n; intros f g hf hg; split.
  1,3: intros t ht; exact (continuity_pt_plus _ _ _
    (corder_cont _ _ hf _ ht) (corder_cont _ _ hg _ ht)).
  - exact I.
  - destruct hf as [_ [u [du hu]]], hg as [_ [v [dv hv]]].
    exists (fun t=>u t+v t). split; [|exact (IHn _ _ hu hv)].
    intros t ht. exact (derivable_pt_lim_plus _ _ _ _ _ (du t ht) (dv t ht)).
Qed.

Lemma corder_minus n f g (hf:Corder n f) (hg:Corder n g) :
    Corder n (fun t=>f t-g t).
Proof.
  revert f g hf hg. induction n; intros f g hf hg; split.
  1,3: intros t ht; exact (continuity_pt_minus _ _ _
    (corder_cont _ _ hf _ ht) (corder_cont _ _ hg _ ht)).
  - exact I.
  - destruct hf as [_ [u [du hu]]], hg as [_ [v [dv hv]]].
    exists (fun t=>u t-v t). split; [|exact (IHn _ _ hu hv)].
    intros t ht. exact (derivable_pt_lim_minus _ _ _ _ _ (du t ht) (dv t ht)).
Qed.

Lemma corder_mult n f g (hf:Corder n f) (hg:Corder n g) :
    Corder n (fun t=>f t*g t).
Proof.
  revert f g hf hg. induction n; intros f g hf hg; split.
  1,3: intros t ht; exact (continuity_pt_mult _ _ _
    (corder_cont _ _ hf _ ht) (corder_cont _ _ hg _ ht)).
  - exact I.
  - pose proof (corder_drop _ _ hf) as hf'. pose proof (corder_drop _ _ hg) as hg'.
    destruct hf as [_ [u [du hu]]], hg as [_ [v [dv hv]]].
    exists (fun t=>u t*g t+f t*v t). split.
    + intros t ht. exact (derivable_pt_lim_mult _ _ _ _ _ (du t ht) (dv t ht)).
    + apply corder_plus; now apply IHn.
Qed.

Lemma corder_div n f g (hf:Corder n f) (hg:Corder n g)
    (nz:forall t,0<t<1 -> g t<>0) : Corder n (fun t=>f t/g t).
Proof.
  revert f g hf hg nz. induction n; intros f g hf hg nz; split.
  1,3: intros t ht; exact (continuity_pt_div _ _ _
    (corder_cont _ _ hf _ ht) (corder_cont _ _ hg _ ht) (nz t ht)).
  - exact I.
  - pose proof (corder_drop _ _ hf) as hf'. pose proof (corder_drop _ _ hg) as hg'.
    destruct hf as [_ [u [du hu]]], hg as [_ [v [dv hv]]].
    exists (fun t=>(u t*g t-v t*f t)/(g t*g t)). split.
    + intros t ht. exact (derivable_pt_lim_div _ _ _ _ _ (du t ht) (dv t ht) (nz t ht)).
    + apply IHn.
      * apply corder_minus; now apply corder_mult.
      * now apply corder_mult.
      * intros t ht. apply Rmult_integral_contrapositive_currified; now apply nz.
Qed.

Lemma corder_pow n k f (hf:Corder n f) : Corder n (fun t=>f t^k).
Proof.
  induction k; [exact (corder_const n 1)|].
  exact (corder_mult _ _ _ hf IHk).
Qed.

Lemma DF_comp_smooth p n k (hk:Corder n k) (pos:forall t,0<t<1 -> 0<k t) :
    Corder n (fun t=>DF p (k t)).
Proof.
  unfold DF. apply corder_mult; [apply corder_const|].
  apply corder_plus; [|now apply corder_pow].
  apply corder_div; [apply corder_const|now apply corder_mult|].
  intros t ht. pose proof (pos t ht). nra.
Qed.

(** Bootstrap smoothness via the rational derivative of the inverse.
    This works through b=0 and at any finite negative argument. *)
Theorem Finv_comp_smooth p (hp:(2<=p)%nat) n f (hf:Corder n f) :
    Corder n (fun t=>Finv p (f t)).
Proof.
  revert f hf. induction n; intros f hf; split.
  1,3: intros t ht; exact (continuity_pt_comp f (Finv p) t
    (corder_cont _ _ hf _ ht) (Finv_cont p hp _)).
  - exact I.
  - pose proof (IHn _ (corder_drop _ _ hf)) as hk.
    destruct hf as [_ [u [du hu]]].
    exists (fun t=>1/DF p (Finv p (f t))*u t). split.
    + intros t ht. exact (derivable_pt_lim_comp _ _ _ _ _ (du t ht) (Finv_deriv p hp _)).
    + apply corder_mult; [|exact hu]. apply corder_div.
      * apply corder_const.
      * apply DF_comp_smooth; [exact hk|intros; now apply Finv_pos].
      * intros t _. pose proof (DF_negative p hp _ (Finv_pos p hp (f t))). lra.
Qed.

Theorem chart_smooth p n a k (ha:Corder n a) (hk:Corder n k)
    (pos:forall t,0<t<1 -> 0<k t) :
  Corder n (fun t=>cx p (a t) (k t)) /\
  Corder n (fun t=>cy p (a t) (k t)).
Proof.
  unfold cx,cy. split.
  - apply corder_div; [|apply corder_const|intros;lra].
    apply corder_mult; [exact ha|]. apply corder_minus; [|now apply corder_pow].
    apply corder_div; [apply corder_const|exact hk|].
    intros t ht. pose proof (pos t ht). lra.
  - apply corder_mult; [exact ha|now apply corder_pow].
Qed.

(** A is the scale and r is an already extended b/A. No positivity
    assumption on A is needed here. This permits A to vanish at the
    contact label. Establishing the extension of r is a separate step. *)
Theorem landing_smooth p (hp:(2<=p)%nat) n A r (ha:Corder n A) (hr:Corder n r) :
  Corder n (fun t=>cx p (A t) (Finv p (r t))) /\
  Corder n (fun t=>cy p (A t) (Finv p (r t))).
Proof.
  apply chart_smooth; [exact ha|now apply Finv_comp_smooth|].
  intros. now apply Finv_pos.
Qed.
