(** One finite word acts on the whole list, with the same original
    labels used by the physical tracking problem. Postcompose with the
    vertical shear, then orient each input exactly as in short_arc. *)
From Coq Require Import Reals List Psatz Field.
From Snitch Require Export ShortenJets HamTracking WordComposition.
Local Open Scope R_scope.

Theorem contract_word L (sm:SmoothList L) (approx:ShortenHamiltonians L) T
    (pt:0<T) e (pe:0<e) :
    exists W H,Word W /\ ActsOnJets W H /\
    forall A,In A L -> forall u,0<=u<=1 ->
      state_near e (H (arc_jet A u)) (reference A u T).
Proof.
  destruct (smooth_list_box _ sm) as (M & pm & box).
  destruct (split_shorten L approx M pm) as (K & pk & choose).
  destruct (track_hamiltonian M K T e ltac:(lra) pk pt pe) as (r & pr & track).
  destruct (choose r pr) as (B & G & act & ctrl & fit).
  destruct (track B G ctrl act) as (W & H & word & jets & near).
  exists W,H. split;[exact word|]. split;[exact jets|].
  intros A mem u hu. pose proof (proj1 (proj2 sm) _ mem) as arc.
  rewrite <-reference_initial. apply (near (reference A u) (reference_dt A u)).
  - intros t ht. exact (reference_box _ _ (box A mem) u hu t (proj1 ht)).
  - intros i t ht. exact (reference_derivative A arc u hu i t (proj1 ht)).
  - intros t ht. exact (reference_defect A arc _ _ act _ (fit A mem) u hu t (proj1 ht)).
Qed.

Definition shear_jet k (z:JState) :=
  jdata (z JX) (z JY+k*z JX) (z JU) (z JV+k*z JU).

Definition shear_linear k := vertical (fun x=>k*x).

Lemma shear_jets k : ActsOnJets (shear_linear k) (shear_jet k).
Proof.
  intros f g t z (x & y & u & v). split;[exact x|].
  split;[cbn [shear_linear vertical shear_jet jdata snd];now rewrite x,y|].
  exact (conj u (derivable_pt_lim_plus _ _ _ _ _ v (derivable_pt_lim_scal _ k _ _ u))).
Qed.

Lemma shear_near k e z w (near:state_near e z w) :
    state_near ((1+Rabs k)*e) (shear_jet k z) (shear_jet k w).
Proof.
  pose proof (Rabs_pos k). assert (pe:0<=e) by
    (eapply Rle_trans;[apply Rabs_pos|exact (near JX)]).
  assert (aux:forall i j,Rabs (z i+k*z j-(w i+k*w j))<=(1+Rabs k)*e).
  { intros i j. replace (z i+k*z j-(w i+k*w j)) with
      ((z i-w i)+k*(z j-w j)) by ring.
    eapply Rle_trans;[apply Rabs_triang|]. rewrite Rabs_mult.
    pose proof (near i). pose proof (near j). nra. }
  intro i. specialize (near i).
  destruct i;cbn [shear_jet jdata];try apply aux;nra.
Qed.

Lemma sheared_word L (sm:SmoothList L) (approx:ShortenHamiltonians L) k T
    (pt:0<T) e (pe:0<e) :
    exists W H,Word W /\ ActsOnJets W H /\
    forall A,In A L -> forall u,0<=u<=1 ->
      state_near e (H (arc_jet A u)) (shear_jet k (reference A u T)).
Proof.
  set (d:=e/2/(1+Rabs k)).
  assert (pd:0<d) by (unfold d;pose proof (Rabs_pos k);apply Rdiv_lt_0_compat;lra).
  destruct (contract_word L sm approx T pt d pd) as (F & G & word & jets & close).
  assert (av:Available F).
  { clear jets close. induction word;[apply base_kick|apply base_shift|apply combine];auto. }
  assert (lin:Available (shear_linear k)).
  { apply (agree _ _ (can_monomial 1 k)). intros x y.
    unfold V,shear_linear,vertical. f_equal;ring. }
  destruct (smooth_list_box _ sm) as (M & pm & box).
  destruct (jet_word _ _ M (e/2) ltac:(lra) ltac:(lra) (combine _ _ lin av)
    (acts_compose _ _ _ _ (shear_jets k) jets)) as (W & H & wf & acts & near).
  exists W,H. split;[exact wf|]. split;[exact acts|].
  intros A mem u hu.
  pose proof (reference_box _ _ (box _ mem) u hu 0 ltac:(lra)) as bz.
  rewrite reference_initial in bz.
  pose proof (shear_near k _ _ _ (close _ mem u hu)) as sn.
  replace ((1+Rabs k)*d) with (e/2) in sn by (unfold d;field;pose proof (Rabs_pos k);lra).
  intro i. specialize (near _ bz i). specialize (sn i).
  replace e with (e/2+e/2) by lra.
  exact (within_add _ _ _ _ _ near sn).
Qed.

Definition oriented k A : FarArc :=
  let a:=short_param 1 (shear_arc k A) in
  {|ax:=fun u=>ax A (a u); ay:=fun u=>ay A (a u)|}.

Lemma oriented_data j k L (sm:SmoothList L) : regular_data j (map (oriented k) L).
Proof.
  intros B mem. apply in_map_iff in mem. destruct mem as (A & <- & inside).
  destruct (proj1 (proj2 (smooth_list_frames j L sm)) A inside) as [x [y _]].
  split;[exact (short_comp j 1 (shear_arc k A) _ ltac:(lra) x)|
         exact (short_comp j 1 (shear_arc k A) _ ltac:(lra) y)].
Qed.

Lemma orient_coord e A f g h
    (eq:forall u,h u=f (short_param 1 A u))
    (close:forall u,0<=u<=1 -> Rabs (g u-f u)<=e /\
       exists a b,derivable_pt_lim f u a /\ derivable_pt_lim g u b /\ Rabs (b-a)<=e) :
    coord_close e h (fun u=>g (short_param 1 A u)).
Proof.
  intros u hu.
  destruct (close _ (short_param_range 1 A u Rlt_0_1 hu)) as [pos (a & b & df & dg & gap)].
  split;[rewrite eq;exact pos|]. intros d der.
  pose proof (short_param_deriv 1 A u) as p.
  assert (dh:derivable_pt_lim h u (a*short_rate 1 A)).
  { eapply derivable_pt_lim_ext;[|exact (derivable_pt_lim_comp _ _ _ _ _ p df)].
    intro x. symmetry. apply eq. }
  rewrite (uniqueness_limite _ _ _ _ der dh). exists (b*short_rate 1 A).
  split;[exact (derivable_pt_lim_comp _ _ _ _ _ p dg)|].
  rewrite <-Rmult_minus_distr_r,Rabs_mult. unfold short_rate.
  destruct Rlt_dec;[rewrite Rabs_Ropp|];rewrite Rabs_R1,Rmult_1_r;exact gap.
Qed.

Lemma orient_target k T A u :
    let D:=shear_arc k A in
    let B:=shear_arc k (contract_arc T A) in
    ax (short_arc (exp (-T)) D) u=ax B (short_param 1 D u) /\
    ay (short_arc (exp (-T)) D) u=ay B (short_param 1 D u).
Proof.
  assert (eq:short_param (exp (-T)) (shear_arc k A) u=
      exp (-T)*short_param 1 (shear_arc k A) u).
  { unfold short_param. destruct Rlt_dec;ring. }
  cbv zeta. cbn [short_arc shear_arc contract_arc ax ay]. cbn [shear_arc ay] in eq.
  rewrite eq. auto.
Qed.

Lemma orient_close e k T A W H (pt:0<T) (arc:SmoothArc A)
    (jets:ActsOnJets W H)
    (near:forall u,0<=u<=1 -> state_near e (H (arc_jet A u)) (shear_jet k (reference A u T))) :
    let B:=short_arc (exp (-T)) (shear_arc k A) in
    let C:=image_arc W (oriented k A) in
    coord_close e (ax B) (ax C) /\ coord_close e (ay B) (ay C).
Proof.
  set (F:=shear_arc k (contract_arc T A)).
  set (G:=image_arc W A).
  assert (j:forall u,0<=u<=1 -> HasJet (ax F) (ay F) u (shear_jet k (reference A u T)) /\
        HasJet (ax G) (ay G) u (H (arc_jet A u))).
  { intros u hu. split.
    - exact (shear_jets _ _ _ _ _ (reference_exact _ arc _ _ hu (Rlt_le _ _ pt))).
    - exact (jets _ _ _ _ (arc_jet_exact _ arc _ hu)). }
  split.
  - apply (orient_coord e (shear_arc k A) (ax F) (ax G) _
      (fun u=>proj1 (orient_target k T A u))).
    intros u hu. destruct (j u hu) as [(x & _ & a & _) (y & _ & b & _)].
    split;[rewrite x,y;exact (near u hu JX)|].
    eexists _,_. exact (conj a (conj b (near u hu JU))).
  - apply (orient_coord e (shear_arc k A) (ay F) (ay G) _
      (fun u=>proj2 (orient_target k T A u))).
    intros u hu. destruct (j u hu) as [(_ & x & _ & a) (_ & y & _ & b)].
    split;[rewrite x,y;exact (near u hu JY)|].
    eexists _,_. exact (conj a (conj b (near u hu JV))).
Qed.

Theorem ideal_shortening L (sm:SmoothList L) (approx:ShortenHamiltonians L)
    k T (pt:0<T) j e (pe:0<e) :
    exists W,Word W /\ forall A,In A L ->
      arc_close j e (short_arc (exp (-T)) (shear_arc k A)) (image_arc W (oriented k A)).
Proof.
  destruct (sheared_word L sm approx k T pt e pe) as (W & H & word & acts & near).
  exists W. split;[exact word|]. intros A mem.
  pose proof (regular_data_image _ _ (oriented_data j k L sm) _ (word_poly _ word)) as reg.
  destruct (reg (image_arc W (oriented k A)) ltac:(apply in_map,in_map;exact mem)) as [x y].
  split;[exact x|]. split;[exact y|].
  exact (orient_close _ _ _ _ _ _ pt (proj1 (proj2 sm) A mem) acts (near _ mem)).
Qed.
