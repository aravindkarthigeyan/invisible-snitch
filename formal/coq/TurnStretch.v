(** The normalized turn exchanges which coordinate is large. Use
    the physical axial stretch with its actual gain ratio, then
    recover a bounded pair of offsets using the new length unit. *)
From Coq Require Import Reals Psatz Field FunctionalExtensionality.
From Snitch Require Export TurnLaw.
From Snitch Require Import Initial.
Local Open Scope R_scope.

Lemma turn_first j M f (hj:(1<=j)%nat) (h:Small j M f) : Small 1 M f.
Proof.
  induction j;[lia|]. destruct j;[exact h|].
  apply IHj;[lia|exact (sm_drop _ _ _ h)].
Qed.

Lemma turn_neg M f (h:Small 1 M f) : Small 1 M (fun x=> -f x).
Proof.
  pose proof (sm_scale 1 M (-1) f h) as a.
  replace (Rabs (-1)*M) with M in a by (rewrite Rabs_left;lra).
  replace (fun x=> -f x) with (fun x=> -1*f x)
    by (apply functional_extensionality;intro;ring). exact a.
Qed.

Lemma turn_bound j M e f g (hj:(1<=j)%nat) (fg:finite_norm j g)
    (sf:Small 1 M f) (near:coord_close e f g) : Small 1 (M+e) g.
Proof.
  destruct fg as [N ng]. apply launch_tighten; [exists N;exact (turn_first _ _ _ hj ng)|].
  intros u hu. destruct sf as [cf [df [vf bf]]].
  destruct (near u hu) as [b v].
  destruct (v _ (vf u hu)) as (d & vd & bd).
  pose proof (Rabs_triang_inv (g u) (f u)).
  pose proof (Rabs_triang_inv d (df u)).
  pose proof (proj2 (cf u hu)). pose proof (proj2 (proj1 bf u hu)).
  split; [lra|]. exists d. split;[assumption|lra].
Qed.

Lemma turn_quarter_bound j M e A B (hj:(1<=j)%nat)
    (sx:Small 1 M (ax A)) (sy:Small 1 M (ay A))
    (near:arc_close j e (image_arc quarter A) B) :
      Small 1 (M+e) (ax B) /\ Small 1 (M+e) (ay B).
Proof.
  destruct near as (fx & fy & cx & cy).
  exact (conj (turn_bound _ _ _ _ _ hj fx sy cx)
    (turn_bound _ _ _ _ _ hj fy (turn_neg _ _ sx) cy)).
Qed.

Lemma turn_threshold m n h D r0 d0
    (pm:0<m) (pn:0<n) (ph:0<h) (pr:1<=r0) (pd:0<d0) :
    exists d,0<d /\ forall R0 L,turn_scales d R0 L ->
      let r:=h*R0/(m*L) in let K:=m*L/n in
      turn_scales d0 R0 L /\ r0<=r /\ D<=r /\ 1<=K /\ r*K=h*R0/n.
Proof.
  set (N:=Rmax r0 D).
  assert (b:r0<=N /\ D<=N) by (split;[apply Rmax_l|apply Rmax_r]).
  set (d:=Rmin d0 (Rmin (m/n) (h/(N*m)))).
  assert (bd:0<d /\ d<=d0 /\ d<=m/n /\ d<=h/(N*m)).
  { assert (p:0<h/(N*m)) by (apply Rdiv_lt_0_compat;nra).
    pose proof (Rdiv_lt_0_compat _ _ pm pn). unfold d,Rmin. repeat destruct Rle_dec;lra. }
  exists d. split;[tauto|]. intros R0 L (pR & pL & li & lr & l3) r K.
  assert (big:N<=r).
  { assert (s:L/R0<=h/(N*m)) by lra.
    apply (Rmult_le_compat_r (R0*(N*m))) in s;
      [|left;apply Rmult_lt_0_compat; [lra|nra]].
    replace (L/R0*(R0*(N*m))) with (N*(m*L)) in s by (field;lra).
    replace (h/(N*m)*(R0*(N*m))) with (h*R0) in s by (field;lra).
    apply Rmult_le_reg_r with (m*L);[nra|]. unfold r.
    replace (h*R0/(m*L)*(m*L)) with (h*R0) by (field;lra). exact s. }
  assert (gain:1<=K).
  { assert (s:/L<=m/n) by lra. apply (Rmult_le_compat_r L) in s;[|lra].
    rewrite Rinv_l in s by lra. replace (m/n*L) with K in s by (unfold K;field;lra). exact s. }
  split;[unfold turn_scales;lra|]. split;[lra|]. split;[lra|].
  split;[assumption|unfold r,K;field;lra].
Qed.

Theorem turn_stretch p (hp:(2<=p)%nat) (W:StraightTurn p) (law:TurnLaw p W) :
    SwapMotion p.
Proof.
  intros M hm D e pe.
  destruct (law M hm (e/2) ltac:(lra)) as (d0 & pd & turn).
  destruct (physical_axial_stretch _ hp (M+e/2) ltac:(lra) (e/2) ltac:(lra))
      as (r0 & pr & stretch).
  destruct (turn_threshold _ _ _ D _ _ (tm_pos W) (tn_pos W) (th_pos W) pr pd)
      as (d & pos & size).
  exists d. split;[exact pos|]. intros R0 L small.
  set (r:=th W*R0/(tm W*L)). set (K:=tm W*L/tn W).
  destruct (size R0 L small) as (scaled & high & large & gain & eq).
  destruct (turn _ _ scaled) as (F & H & t & adm & cont & act).
  destruct (stretch r K high gain) as (G & u & adm2 & cont2 & act2).
  destruct (physical_compose _ _ _ (tn_pos W) (tunit W) H t adm cont G u adm2 cont2)
      as (J & T & ad & ct & join).
  exists (stretch_range p r K),(tn W*K),(ta W),(tb W),
    (fun A=>stretch_arc p r K (F A)),J,T.
  split.
  - exact (Rle_trans _ _ _ large (proj1 (stretch_scale p hp r K (Rle_trans _ _ _ pr high) gain))).
  - split;[apply Rmult_lt_0_compat;[apply tn_pos|exact (Rlt_le_trans _ _ _ Rlt_0_1 gain)]|].
    split;[apply tunit|]. split;[exact ad|]. split;[exact ct|].
    intros A j hj fx fy sx sy.
    destruct (act A j hj fx fy sx sy) as [near move].
    destruct (turn_quarter_bound _ _ _ A _ hj sx sy near) as [bx by0].
    destruct (act2 (F A) j (proj1 near) (proj1 (proj2 near)) bx by0) as [near2 move2].
    split;[exact (arc_chain _ _ _ _ _ near near2)|].
    intros x hx. specialize (move2 x hx). change (r*K=th W*R0/tn W) in eq.
    rewrite eq in move2.
    pose proof (join _ _ _ _ (move x hx) move2) as out.
    rewrite similarity_compose in out.
    replace (ta W*1-tb W*0) with (ta W) in out by ring.
    replace (tb W*1+ta W*0) with (tb W) in out by ring. exact out.
Qed.
