(** An application with one range threshold for all frequencies.
    The coordinate, its derivative and the vertical margin have uniform
    bounds, while higher derivatives can grow without bound. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Import FarLanding Initial InverseSmooth.
Local Open Scope R_scope.

Lemma sin_frequency k x :
    derivable_pt_lim (fun u=>sin (k*u)) x (k*cos (k*x)).
Proof.
  pose proof (derivable_pt_lim_scal id k x 1 (derivable_pt_lim_id x)) as d.
  rewrite Rmult_1_r in d. rewrite Rmult_comm.
  exact (derivable_pt_lim_comp (fun u=>k*u) sin x k _ d (derivable_pt_lim_sin (k*x))).
Qed.

Lemma cos_frequency k x :
    derivable_pt_lim (fun u=>cos (k*u)) x ((-k)*sin (k*x)).
Proof.
  pose proof (derivable_pt_lim_scal id k x 1 (derivable_pt_lim_id x)) as d.
  rewrite Rmult_1_r in d. replace (-k*sin (k*x)) with (-sin (k*x)*k) by ring.
  exact (derivable_pt_lim_comp (fun u=>k*u) cos x k _ d (derivable_pt_lim_cos (k*x))).
Qed.

Lemma frequency_smooth k (hk:1<=k) j :
  Small j (k^j) (fun u=>sin (k*u)) /\ Small j (k^j) (fun u=>cos (k*u)).
Proof.
  assert (bound:forall n,1<=k^n).
  { intro n. pose proof (pow_incr 1 k n ltac:(lra)). now rewrite pow1 in H. }
  induction j;split;split.
  all: try solve [intros x hx; split;
    [first [exact (cont_d _ _ _ (sin_frequency k x))|exact (cont_d _ _ _ (cos_frequency k x))]|
     eapply Rle_trans; [apply Rabs_le;first [apply SIN_bound|apply COS_bound]|apply bound]]].
  - exact I.
  - exact I.
  - exists (fun x=>k*cos (k*x)). split;[intros x _;apply sin_frequency|].
    pose proof (sm_scale _ _ k _ (proj2 IHj)) as h. rewrite Rabs_right in h by lra. exact h.
  - exists (fun x=> -k*sin (k*x)). split;[intros x _;apply cos_frequency|].
    pose proof (sm_scale _ _ (-k) _ (proj1 IHj)) as h. rewrite Rabs_Ropp,Rabs_right in h by lra.
    exact h.
Qed.

Definition oscillation k := {| ax:=fun t=> /k*sin(k*t); ay:=id |}.

Lemma oscillation_good j k (hk:1<=k) :
    good_arcs j 1 1 (oscillation k::nil).
Proof.
  split; [|split;[intros A no;contradiction|exact I]].
  split; [eexists;exact (sm_scale _ _ (/k) _ (proj1 (frequency_smooth k hk j)))|].
  split; [exists 1;exact (sm_id j)|].
  intros t ht. unfold oscillation. cbn [ax ay]. split.
  - rewrite Rabs_mult,Rabs_inv,Rabs_right by lra.
    apply Rle_trans with (/k*1).
    + apply Rmult_le_compat_l;[left;apply Rinv_0_lt_compat;lra|apply Rabs_le,SIN_bound].
    + apply Rmult_le_reg_l with k;[lra|]. rewrite <-Rmult_assoc,Rinv_r; lra.
  - split;[unfold id;rewrite Rabs_right;lra|].
    exists (cos (k*t)),1. split.
    + pose proof (derivable_pt_lim_scal _ (/k) _ _ (sin_frequency k t)) as d.
      rewrite <-Rmult_assoc,Rinv_l,Rmult_1_l in d by lra. exact d.
    + split;[apply derivable_pt_lim_id|]. split;[apply Rabs_le,COS_bound|].
      rewrite Rabs_R1. split;lra.
Qed.

Theorem oscillation_capture v (hv:0<v<1) :
  exists Rmin,forall R0 k,Rmin<=R0 -> 1<=k ->
    exists T,ExactBy v (far_family R0 (oscillation k::nil)) T.
Proof.
  destruct (far_exact_capture v hv 1 1 ltac:(lra) ltac:(lra))
    as (p & Rmin & _ & _ & cap).
  exists Rmin. intros R0 k far hk.
  exact (cap R0 far _ (oscillation_good (p+3) k hk)).
Qed.

Lemma corder_sincos j f (hf:Corder j f) :
  Corder j (fun t=>sin (f t)) /\ Corder j (fun t=>cos (f t)).
Proof.
  assert (c:forall t,0<t<1 -> continuity_pt (fun u=>sin (f u)) t /\
       continuity_pt (fun u=>cos (f u)) t).
  { intros t ht. split.
    - exact (continuity_pt_comp _ _ _ (corder_cont _ _ hf _ ht)
        (cont_d _ _ _ (derivable_pt_lim_sin (f t)))).
    - exact (continuity_pt_comp _ _ _ (corder_cont _ _ hf _ ht)
        (cont_d _ _ _ (derivable_pt_lim_cos (f t)))). }
  induction j.
  - split;split; [intros t ht;apply c;assumption|exact I|
      intros t ht; apply c;assumption|exact I].
  - destruct (IHj (corder_drop _ _ hf)) as [sine cosine].
    destruct (proj2 hf) as [d [der cd]]. split.
    + split;[intros t ht; apply c;assumption|].
      exists (fun t=>cos (f t)*d t). split; [|apply corder_mult;assumption].
      intros t ht. exact (derivable_pt_lim_comp _ _ _ _ _ (der t ht)
        (derivable_pt_lim_sin (f t))).
    + split;[intros t ht; apply c;assumption|].
      exists (fun t=>(0-sin (f t))*d t). split.
      * intros t ht. rewrite Rminus_0_l.
        exact (derivable_pt_lim_comp _ _ _ _ _ (der t ht) (derivable_pt_lim_cos (f t))).
      * apply corder_mult; [apply corder_minus; [apply corder_const|exact sine]|exact cd].
Qed.

Theorem oscillation_family R0 k (hr:0<R0) (hk:1<=k) :
    FamilyOfCurves (far_family R0 (oscillation k::nil)).
Proof.
  set (u:=fun t=>2*t-1/2).
  set (P:=fun t=>(R0+/k*sin(k*u t),u t)).
  assert (smooth:forall n,Corder n (X P) /\ Corder n (Y P)).
  { intro n. assert (cu:Corder n u).
    { unfold u. apply corder_minus; [apply corder_mult|apply corder_const].
      - apply corder_const.
      - exact (rational_smooth _ _ rat_id). }
    split;[|exact cu].
    change (Corder n (fun t=>R0+/k*sin(k*u t))).
    apply corder_plus;[apply corder_const|]. apply corder_mult;[apply corder_const|].
    apply corder_sincos,corder_mult;[apply corder_const|exact cu]. }
  set (C:=far_family R0 (oscillation k::nil)).
  assert (trace:forall z,C z <-> exists t,1/4<=t<=3/4 /\ z=P t).
  { intro z. split.
    - intros [A [[eq|none] [x [hx ->]]]]; [subst A|contradiction].
      exists ((x+1/2)/2). split; [lra|]. unfold P.
      replace (u ((x+1/2)/2)) with x by (unfold u;field). reflexivity.
    - intros [t [ht ->]]. exists (oscillation k). split; [now left|].
      exists (u t). split; [unfold u;lra|reflexivity]. }
  apply (add_curve C (fun _=>False)).
  - exists P,(1/4),(3/4). split; [lra|]. split;[lra|]. split;[lra|]. split.
    + split; [exact smooth|]. intros t ht.
      destruct (proj2 (proj1 (smooth 1%nat))) as [dx [der _]].
      exists (dx t),2. split; [|nra]. split; [apply der;lra|].
      pose proof (derivable_pt_lim_minus _ _ _ _ _
        (derivable_pt_lim_scal id 2 t 1 (derivable_pt_lim_id t))
        (derivable_pt_lim_const (1/2) t)) as d.
      rewrite Rminus_0_r,Rmult_1_r in d. exact d.
    + split;[|exact trace]. left. intros a b ha hb eq.
      pose proof (f_equal (@snd R R) eq) as val. change (u a=u b) in val. unfold u in val. lra.
  - intro h. destruct (proj1 (trace origin) h) as (t & _ & eq).
    assert (z:u t=0) by exact (f_equal (@snd R R) (eq_sym eq)).
    pose proof (f_equal (@fst R R) eq) as x. change (0=R0+/k*sin(k*u t)) in x.
    rewrite z,Rmult_0_r,sin_0,Rmult_0_r in x. lra.
  - apply empty_curves. tauto.
  - tauto.
  - tauto.
Qed.

Definition wave R0 k : Family :=
  fun z=>exists t,0<=t<=1 /\ z=(R0+/k*sin(k*t),t).

Theorem uniform_oscillations v (hv:0<v<1) :
    exists Rmin,0<Rmin /\ forall R0 k,Rmin<=R0 -> 1<=k ->
        FamilyOfCurves (wave R0 k) /\ exists T,ExactBy v (wave R0 k) T.
Proof.
  destruct (oscillation_capture _ hv) as [b capture].
  exists (Rmax 1 b). split;[pose proof (Rmax_l 1 b);lra|].
  intros R0 k hr hk. pose proof (Rmax_r 1 b). pose proof (Rmax_l 1 b).
  assert (same:forall z,wave R0 k z <-> far_family R0 (oscillation k::nil) z).
  { intro z. split.
    - intro mem. exists (oscillation k). split;[now left|exact mem].
    - intros [A [[<-|none] h]];[exact h|contradiction]. }
  split.
  - destruct (oscillation_family R0 k ltac:(lra) hk)
      as [C no|A B C comp nz tail dis un].
    + apply empty_curves. intros z mem. exact (no z (proj1 (same z) mem)).
    + apply (add_curve A B);try assumption. intro z. rewrite same. apply un.
  - destruct (capture R0 k ltac:(lra) hk) as [T [P [adm hit]]].
    exists T,P. split;[exact adm|]. intros z mem. apply hit,same,mem.
Qed.

Theorem large_second_derivative k (hk:PI/2<=k) :
    exists d:R->R, (forall t,derivable_pt_lim (ax (oscillation k)) t (d t)) /\
      exists t,0<t<=1 /\ derivable_pt_lim d t (-k).
Proof.
  pose proof PI2_RGT_0. exists (fun t=>cos (k*t)). split.
  - intro t. pose proof (derivable_pt_lim_scal _ (/k) _ _ (sin_frequency k t)) as der.
    rewrite <-Rmult_assoc,Rinv_l,Rmult_1_l in der by lra. exact der.
  - exists (PI/2/k).
    assert (e:k*(PI/2/k)=PI/2) by (field;lra).
    split;[split;nra|]. pose proof (cos_frequency k (PI/2/k)) as der.
    rewrite e,sin_PI2,Rmult_1_r in der. exact der.
Qed.
