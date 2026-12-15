(** Elementary rules for joint continuity of fields on the full plane. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export AnalysisBase.
Local Open Scope R_scope.

Lemma jc_const c : JC (fun _ _ => c).
Proof.
  intros x a e he. exists 1. split; [lra|].
  intros. rewrite Rminus_diag_eq, Rabs_R0; lra.
Qed.
Lemma jc_x : JC (fun x _ => x).
Proof. intros x a e he. exists e. split; auto. Qed.
Lemma jc_a : JC (fun _ a => a).
Proof. intros x a e he. exists e. split; auto. Qed.

Lemma jc_at_comp f (h:R->R) x a
    (hf:joint_cont f x a) (hh:continuity_pt h (f x a)) :
    joint_cont (fun y b => h (f y b)) x a.
Proof.
  intros e he. destruct (hh e he) as [d [hd hd']].
  destruct (hf d hd) as [r [hr hr']]. exists r. split; [exact hr|].
  intros y b hy hb. destruct (Req_dec (f x a) (f y b)) as [E|E].
  - rewrite E, Rminus_diag_eq, Rabs_R0; lra.
  - apply hd'. split; [split; [exact I|exact E]|]. exact (hr' y b hy hb).
Qed.

Lemma jc_comp f (h:R->R) (hf:JC f) (hh:forall x a, continuity_pt h (f x a)) :
    JC (fun x a=>h (f x a)).
Proof. intros x a. apply jc_at_comp; auto. Qed.

Lemma jc_at_add f g x a (hf:joint_cont f x a) (hg:joint_cont g x a) :
    joint_cont (fun y b=>f y b+g y b) x a.
Proof.
  intros e he. destruct (hf (e/2) ltac:(lra)) as [r [hr hr']].
  destruct (hg (e/2) ltac:(lra)) as [s [hs hs']].
  exists (Rmin r s). split; [apply Rmin_pos; auto|].
  intros y b hy hb. pose proof (Rmin_l r s). pose proof (Rmin_r r s).
  specialize (hr' y b ltac:(lra) ltac:(lra)).
  specialize (hs' y b ltac:(lra) ltac:(lra)).
  replace (f y b+g y b-(f x a+g x a)) with ((f y b-f x a)+(g y b-g x a)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang|lra].
Qed.

Lemma jc_at_mul f g x a (hf:joint_cont f x a) (hg:joint_cont g x a) :
    joint_cont (fun y b=>f y b*g y b) x a.
Proof.
  intros e he.
  pose (d:=e/(Rabs (g x a)+Rabs (f x a)+1)).
  pose proof (Rabs_pos (g x a)). pose proof (Rabs_pos (f x a)).
  assert (hd : 0<d) by (unfold d; apply Rdiv_lt_0_compat; lra).
  destruct (hf d hd) as [r [hr hr']].
  destruct (hg (Rmin d 1) (Rmin_pos d 1 hd ltac:(lra))) as [s [hs hs']].
  exists (Rmin r s). split; [apply Rmin_pos; auto|].
  intros y b hy hb. pose proof (Rmin_l r s). pose proof (Rmin_r r s).
  specialize (hr' y b ltac:(lra) ltac:(lra)).
  specialize (hs' y b ltac:(lra) ltac:(lra)).
  pose proof (Rmin_l d 1). pose proof (Rmin_r d 1).
  pose proof (Rabs_triang_inv (g y b) (g x a)).
  replace (f y b*g y b-f x a*g x a)
    with ((f y b-f x a)*g y b+f x a*(g y b-g x a)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang|]. rewrite !Rabs_mult.
  assert (heq:d*(Rabs (g x a)+Rabs (f x a)+1)=e) by (unfold d; field; lra).
  pose proof (Rabs_pos (g y b)). pose proof (Rabs_pos (f y b-f x a)).
  assert (A:Rabs (f y b-f x a)*Rabs (g y b) < d*(Rabs (g x a)+1)) by nra.
  assert (B:Rabs (f x a)*Rabs (g y b-g x a) <= d*Rabs (f x a)) by nra.
  nra.
Qed.

Lemma jc_add f g (hf:JC f) (hg:JC g) : JC (fun x a=>f x a+g x a).
Proof. intros x a. apply jc_at_add; auto. Qed.
Lemma jc_mul f g (hf:JC f) (hg:JC g) : JC (fun x a=>f x a*g x a).
Proof. intros x a. apply jc_at_mul; auto. Qed.
Lemma jc_opp f (hf:JC f) : JC (fun x a=> -f x a).
Proof.
  apply (jc_comp f Ropp hf).
  intros x a. exact (continuity_pt_opp id _ (derivable_continuous_pt _ _ (derivable_pt_id _))).
Qed.
Lemma jc_sub f g (hf:JC f) (hg:JC g) : JC (fun x a=>f x a-g x a).
Proof. exact (jc_add _ _ hf (jc_opp _ hg)). Qed.
Lemma jc_scale c f (hf:JC f) : JC (fun x a=>c*f x a).
Proof. exact (jc_mul _ _ (jc_const c) hf). Qed.
Lemma jc_inv f (hf:JC f) (hn:forall x a,f x a<>0) : JC (fun x a=> /f x a).
Proof.
  apply (jc_comp f Rinv hf).
  intros x a. exact (continuity_pt_inv id _ (derivable_continuous_pt _ _ (derivable_pt_id _)) (hn x a)).
Qed.
Lemma jc_div f g (hf:JC f) (hg:JC g) (hn:forall x a,g x a<>0) :
    JC (fun x a=>f x a/g x a).
Proof. exact (jc_mul _ _ hf (jc_inv _ hg hn)). Qed.
Lemma jc_sqrt f (hf:JC f) (hn:forall x a,0<=f x a) : JC (fun x a=>sqrt (f x a)).
Proof. apply jc_comp; [exact hf|]. intros x a. apply continuity_pt_sqrt, hn. Qed.
Lemma jc_diag f (hf:JC f) : JC (fun _ a=>f a a).
Proof.
  intros x a e he. destruct (hf a a e he) as [d [hd H]].
  exists d. split; [exact hd|]. intros y b _ hb. exact (H b b hb hb).
Qed.
Lemma jc_map f g h (hf:JC f) (hg:JC g) (hh:JC h) :
    JC (fun x a=>f (g x a) (h x a)).
Proof.
  intros x a e he. destruct (hf (g x a) (h x a) e he) as [d [hd H]].
  destruct (hg x a d hd) as [r [hr G]]. destruct (hh x a d hd) as [s [hs K]].
  exists (Rmin r s). split; [apply Rmin_pos; auto|].
  intros y b hy hb. pose proof (Rmin_l r s). pose proof (Rmin_r r s).
  apply H; [apply G|apply K]; lra.
Qed.
Lemma jc_path f (x a:R->R) (t:R) (hf:JC f) (hx:continuity_pt x t) (ha:continuity_pt a t) :
    continuity_pt (fun u=>f (x u) (a u)) t.
Proof.
  intros e he. destruct (hf (x t) (a t) e he) as [d [hd H]].
  destruct (hx d hd) as [r [hr G]]. destruct (ha d hd) as [s [hs K]].
  exists (Rmin r s). split; [apply Rmin_pos; auto|].
  intros y [hy hb]. apply H.
  - apply G. split; [exact hy | exact (Rlt_le_trans _ _ _ hb (Rmin_l r s))].
  - apply K. split; [exact hy | exact (Rlt_le_trans _ _ _ hb (Rmin_r r s))].
Qed.
