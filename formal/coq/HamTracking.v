(** From uniform local velocity approximation to one finite word.
    The word works simultaneously for all reference paths in the
    prescribed box, including their tangent vectors. The allowable
    initial defect is fixed before the splitting is selected. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export HamJetNear HamStability.
Local Open Scope R_scope.

Lemma acts_euler F G t (a:ActsOnJets F G) :
   ActsOnJets (euler_map t F) (fun z i=>z i+t*G z i).
Proof.
  intros f g p z jets.
  destruct (a f g p z jets) as (x & y & u & v).
  destruct jets as (A & B & C & D). unfold euler_map.
  split; [cbn [fst];now rewrite x,A|].
  split; [cbn [snd];now rewrite y,B|].
  exact (conj (derivable_pt_lim_plus _ _ _ _ _ C (derivable_pt_lim_scal _ t _ _ u))
              (derivable_pt_lim_plus _ _ _ _ _ D (derivable_pt_lim_scal _ t _ _ v))).
Qed.

Lemma acts_compose F G U V (a:ActsOnJets F U) (b:ActsOnJets G V) :
   ActsOnJets (after F G) (fun z=>U (V z)).
Proof.
  intros f g p z hj. exact (a _ _ _ _ (b f g p z hj)).
Qed.

Lemma split_available F (sp:SplitFlow F) : Available F.
Proof.
  induction sp; [apply flow_available|apply combine;assumption].
Qed.

Lemma jet_word F U M e (pm:0<=M) (pe:0<e)
    (a:Available F) (act:ActsOnJets F U) :
    exists W H, Word W /\ ActsOnJets W H /\
       forall z,state_bound M z -> state_near e (H z) (U z).
Proof.
  set (d:=e/(1+2*M)). assert (pd:0<d) by (apply Rdiv_lt_0_compat;lra).
  destruct (finite_word F a d M pd pm) as (W & word & near).
  pose proof (word_poly W word) as pw.
  destruct (poly_lift (fun _=>W) pw) as (H & acts & _).
  exists W,(H 0). split; [exact word|]. split; [exact (acts 0)|].
  intros z bz. replace e with ((1+2*M)*d) by (unfold d;field;lra).
  exact (jet_near _ _ _ _ _ _ pw (available_poly _ a) (Rlt_le _ _ pd) pm
    (acts 0) act near z bz).
Qed.

Definition StepFamily (G:R->R->JState->JState) :=
  forall t h,exists F,Available F /\
     ActsOnJets F (fun z i=>z i+h*G t h z i).

Lemma jet_composition G (steps:StepFamily G) h n :
    exists F,Available F /\ ActsOnJets F (integrate_steps G h n).
Proof.
  induction n as [|n [F [a act]]].
  - exists ident. split.
    + refine (agree _ _ (base_shift 0 0) _).
      intros x y. unfold ident,shift. f_equal;ring.
    + intros f g p z jets. exact jets.
  - destruct (steps (INR n*h) h) as (H & b & jets).
    exists (after H F). split;[apply combine;assumption|].
    exact (acts_compose _ _ _ _ jets act).
Qed.

Definition JetTracks (M T r e:R) (F:R->R->JState->JState) (H:JState->JState) :=
  forall Z D:R->JState,
  (forall t,0<=t<=T -> state_bound M (Z t)) ->
  (forall i t,0<=t<=T -> derivable_pt_lim (fun s=>Z s i) t (D t i)) ->
  (forall t,0<=t<=T -> state_near r (D t) (F t 0 (Z t))) ->
  state_near e (H (Z 0)) (Z T).

Theorem track_steps M K T e (pm:0<=M) (pk:1<=K) (pt:0<T) (pe:0<e) :
  exists r,0<r /\ forall F G:R->R->JState->JState,
    step_control F T (M+1) K -> StepFamily G ->
    (exists b,0<b /\ forall h t z,0<h<=b -> 0<=t<=T -> state_bound (M+1) z ->
        state_near r (G t h z) (F t h z)) ->
    exists W H, Word W /\ ActsOnJets W H /\ JetTracks M T r e F H.
Proof.
  destruct (uniform_tolerance K T (e/2) pk pt ltac:(lra)) as (r & pr & size & acc).
  exists r. split; [lra|]. intros F G ctrl steps (b & pb & impl).
  assert (pos:0<Rmin 1 (Rmin b (r/(K+1))))
    by (repeat apply Rmin_pos; try apply Rdiv_lt_0_compat;lra).
  destruct (time_mesh T _ pt pos) as (h & n & ph & pn & endpt).
  assert (ab:0<h<=1 /\ 0<h<=b /\ (K+1)*h<=r).
  { split;[destruct ph;unfold Rmin in *; repeat destruct Rle_dec;lra|].
    assert (le:h<=Rmin b (r/(K+1))) by
       (eapply Rle_trans; [exact (proj2 ph)|apply Rmin_r]).
    split;[split;[lra|eapply Rle_trans;[exact le|apply Rmin_l]]|].
    eapply Rle_trans; [apply Rmult_le_compat_l;[lra|eapply Rle_trans;[exact le|apply Rmin_r]]|].
    right; field;lra. }
  destruct ab as (unit & step & fine).
  destruct (jet_composition G steps h n) as (U & av & jet).
  destruct (jet_word U _ M (e/2) pm ltac:(lra) av jet) as (W & H & word & act & approx).
  exists W,H. split; [exact word|]. split;[exact act|].
  intros Z D box der ref.
  pose proof (integrate_stability F G Z D M K T r ctrl pk ltac:(lra)
    box der ref h n unit fine ltac:(lra) size (fun t z=>impl h t z step)) as global.
  rewrite endpt in global.
  intro i. specialize (global i). specialize (approx (Z 0) (box 0 ltac:(lra)) i).
  replace (H (Z 0) i-Z T i) with
    ((H (Z 0) i-integrate_steps G h n (Z 0) i)+(integrate_steps G h n (Z 0) i-Z T i)) by ring.
  eapply Rle_trans;[apply Rabs_triang|]. lra.
Qed.

(** A fixed autonomous polynomial Hamiltonian. Only its vector field at
    step length zero needs the uniform Lipschitz bound K. Constants for
    the chosen decomposition affect the mesh, hence can depend on L. *)
Theorem track_hamiltonian M K T e (pm:0<=M) (pk:1<=K) (pt:0<T) (pe:0<e) :
  exists r,0<r /\ forall L G,JetControl G M K ->
    ActsOnJets (split_velocity L 0) G ->
    exists W H, Word W /\ ActsOnJets W H /\
      forall Z D:R->JState,
      (forall t,0<=t<=T -> state_bound M (Z t)) ->
      (forall i t,0<=t<=T -> derivable_pt_lim (fun s=>Z s i) t (D t i)) ->
      (forall t,0<=t<=T -> state_near r (D t) (G (Z t))) ->
      state_near e (H (Z 0)) (Z T).
Proof.
  destruct (track_steps M K T e pm pk pt pe) as (r & pr & main).
  exists r. split;[exact pr|]. intros L G [bound lip] act.
  destruct (poly_lift _ (split_velocity_poly L)) as (P & A & ctrl).
  destruct (ctrl M pm) as (C & pc & step).
  apply (main (fun _ _=>G) (fun _=>P)).
  - split;[intros;now apply bound|].
    intros t s h k z w d ht hs ph q bz bw u v close. exact (lip z w d bz bw close).
  - intros t h. exists (split_map L h). split.
    + apply split_available,split_map_flow.
    + exact (acts_euler _ _ h (A h)).
  - exists (Rmin 1 (r/C)). split.
    + apply Rmin_pos;[lra|apply Rdiv_lt_0_compat;lra].
    + intros h t z [ph bh] ht bz.
      assert (unit:Rabs h<=1) by
        (rewrite Rabs_right by lra;eapply Rle_trans;[exact bh|apply Rmin_l]).
      assert (small:C*h<=r).
      { eapply Rle_trans; [apply Rmult_le_compat_l;[lra|eapply Rle_trans;[exact bh|apply Rmin_r]]|].
        right; field;lra. }
      assert (self:state_near h z z) by (intro i;rewrite Rminus_diag,Rabs_R0;lra).
      pose proof (proj2 (step T) t t h 0 z z h ht ht unit
        ltac:(rewrite Rabs_R0;lra) bz bz ltac:(rewrite Rminus_diag,Rabs_R0;lra)
        ltac:(rewrite Rminus_0_r,Rabs_right;lra) self) as dist.
      intro i. rewrite <- (acts_unique _ _ _ (A 0) act z i).
      exact (Rle_trans _ _ _ (dist i) small).
Qed.
