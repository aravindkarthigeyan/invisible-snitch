(** Spatial first jets of polynomial splitting maps. The lift is proved
    to act on the value and tangent of any differentiable input curve.
    On each larger box it is bounded and Lipschitz in both the state
    and the step length, uniformly down to step length zero. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export HamStep HamIteration.
Local Open Scope R_scope.

Inductive JCoord := JX | JY | JU | JV.
Definition JState := JCoord->R.
Definition jdata (x y u v:R) : JState :=
  fun i=>match i with JX=>x | JY=>y | JU=>u | JV=>v end.

Definition HasJet (f g:R->R) a (z:JState) :=
  f a=z JX /\ g a=z JY /\
  derivable_pt_lim f a (z JU) /\ derivable_pt_lim g a (z JV).

Definition ActsOnJets (F:Map2) (G:JState->JState) :=
  forall f g a z,HasJet f g a z ->
    HasJet (fun t=>fst (F (f t) (g t))) (fun t=>snd (F (f t) (g t))) a (G z).

Definition JScalar := R->JState->R.
Inductive JExpr : JScalar->Prop :=
| je_const c : JExpr (fun _ _=>c)
| je_step : JExpr (fun h _=>h)
| je_coord i : JExpr (fun _ z=>z i)
| je_opp f : JExpr f -> JExpr (fun h z=> -f h z)
| je_plus f g : JExpr f -> JExpr g -> JExpr (fun h z=> f h z+g h z)
| je_mult f g : JExpr f -> JExpr g -> JExpr (fun h z=> f h z*g h z).

Lemma poly_jet f (pf:Poly f) :
    JExpr (fun h z=>f h (z JX) (z JY)) /\
    exists df,JExpr df /\
      forall h x y a z,HasJet x y a z ->
      derivable_pt_lim (fun t=>f h (x t) (y t)) a (df h z).
Proof.
  induction pf as [c| | | |f A [jf [df [jd der]]]|f g A [jf [df [jd der]]] B [jg [dg [jv dv]]]|
    f g A [jf [df [jd der]]] B [jg [dg [jv dv]]]].
  - split; [apply je_const|]. exists (fun _ _=>0). split; [apply je_const|].
    intros;apply derivable_pt_lim_const.
  - split; [apply je_step|]. exists (fun _ _=>0). split; [apply je_const|].
    intros;apply derivable_pt_lim_const.
  - split; [apply je_coord|]. exists (fun _ z=>z JU). split; [apply je_coord|].
    intros h x y a z [_ [_ [d _]]]. exact d.
  - split; [apply je_coord|]. exists (fun _ z=>z JV). split; [apply je_coord|].
    intros h x y a z [_ [_ [_ d]]]. exact d.
  - split; [apply je_opp;exact jf|]. exists (fun h z=> -df h z).
    split; [apply je_opp;exact jd|]. intros h x y a z jets.
    exact (derivable_pt_lim_opp _ _ _ (der h x y a z jets)).
  - split; [apply je_plus;assumption|]. exists (fun h z=>df h z+dg h z).
    split; [apply je_plus;assumption|]. intros h x y a z jets.
    exact (derivable_pt_lim_plus _ _ _ _ _ (der h x y a z jets) (dv h x y a z jets)).
  - split; [apply je_mult;assumption|].
    exists (fun h z=>df h z*g h (z JX) (z JY)+f h (z JX) (z JY)*dg h z).
    split;[apply je_plus;apply je_mult;assumption|]. intros h x y a z jets.
    pose proof (derivable_pt_lim_mult _ _ _ _ _ (der h x y a z jets) (dv h x y a z jets)) as d.
    destruct jets as [hx [hy _]]. cbn beta in d. rewrite hx,hy in d. exact d.
Qed.

Definition JetControl (G:JState->JState) M K :=
  (forall z,state_bound (M+1) z -> state_bound K (G z)) /\
  (forall z w d,state_bound (M+1) z -> state_bound (M+1) w ->
       state_near d z w -> state_near (K*d) (G z) (G w)).

Definition jbound (f:JScalar) M K :=
  (forall h z,Rabs h<=1 -> state_bound M z -> Rabs (f h z)<=K) /\
  (forall h k z w d,Rabs h<=1 -> Rabs k<=1 -> state_bound M z ->
    state_bound M w -> Rabs (h-k)<=d -> state_near d z w -> Rabs (f h z-f k w)<=K*d).

Lemma jet_bounded f M (p:0<=M) (jf:JExpr f) :
    exists K,0<=K /\ jbound f M K.
Proof.
  induction jf as [c| |i|f A [K [pk [u v]]]|f g A [K [pk [u v]]] B [L [pl [r s]]]|
        f g A [K [pk [u v]]] B [L [pl [r s]]]].
  - exists (Rabs c). split;[apply Rabs_pos|]. split;[intros;lra|].
    intros h k z w d _ _ _ _ hd _. rewrite Rminus_diag,Rabs_R0.
    apply Rmult_le_pos; [apply Rabs_pos|pose proof (Rabs_pos (h-k));lra].
  - exists 1. split;[lra|]. split;intros;lra.
  - exists (1+M). split;[lra|]. split.
    + intros h z _ bound. specialize (bound i). lra.
    + intros h k z w d _ _ _ _ hd near. specialize (near i).
      pose proof (Rabs_pos (h-k));nra.
  - exists K. split; [exact pk|]. split.
    + intros h z ph bz. rewrite Rabs_Ropp. exact (u _ _ ph bz).
    + intros h k z w d ph q bz bw hd near.
      replace (- f h z - - f k w) with (-(f h z-f k w)) by ring.
      rewrite Rabs_Ropp. exact (v _ _ _ _ _ ph q bz bw hd near).
  - exists (K+L). split;[lra|]. split.
    + intros h z ph bz. eapply Rle_trans;[apply Rabs_triang|].
      apply Rplus_le_compat;auto.
    + intros h k z w d ph q bz bw hd near.
      replace (f h z+g h z-(f k w+g k w)) with ((f h z-f k w)+(g h z-g k w)) by ring.
      eapply Rle_trans;[apply Rabs_triang|]. rewrite Rmult_plus_distr_r.
      apply Rplus_le_compat;auto.
  - exists (2*K*L). split;[nra|]. split.
    + intros h z ph bz. rewrite Rabs_mult. eapply Rle_trans with (K*L);[|nra].
      apply Rmult_le_compat;try apply Rabs_pos;auto.
    + intros h k z w d ph q bz bw hd near.
      replace (f h z*g h z-f k w*g k w) with
        ((f h z-f k w)*g h z+f k w*(g h z-g k w)) by ring.
      eapply Rle_trans;[apply Rabs_triang|]. rewrite !Rabs_mult.
      replace (2*K*L*d) with (K*d*L+K*(L*d)) by ring.
      apply Rplus_le_compat;apply Rmult_le_compat;try apply Rabs_pos;auto.
Qed.

Lemma jet_widen f M K L (bd:jbound f M K) (le:K<=L) : jbound f M L.
Proof.
  destruct bd as [u v]. split.
  - intros h z a b. specialize (u _ _ a b);lra.
  - intros h k z w d ph q bz bw hd near. specialize (v _ _ _ _ _ ph q bz bw hd near).
    pose proof (Rabs_pos (h-k));nra.
Qed.

Theorem poly_lift (F:R->Map2) (pf:PolyFamily F) :
  exists G,(forall h,ActsOnJets (F h) (G h)) /\
    forall M,0<=M -> exists K,1<=K /\ forall T,step_control (fun _=>G) T (M+1) K.
Proof.
  destruct pf as [x y].
  destruct (poly_jet _ x) as (jx & u & ju & du).
  destruct (poly_jet _ y) as (jy & v & jv & dv).
  set (X:=fun h (z:JState)=>fst (F h (z JX) (z JY))) in *.
  set (Y:=fun h (z:JState)=>snd (F h (z JX) (z JY))) in *.
  exists (fun h z=>jdata (X h z) (Y h z) (u h z) (v h z)). split.
  - intros h f g a z jets. destruct jets as [a1 [b1 [p q]]].
    split;[cbn [jdata];unfold X;now rewrite a1,b1|].
    split;[cbn [jdata];unfold Y;now rewrite a1,b1|].
    exact (conj (du h f g a z ltac:(unfold HasJet;tauto))
                (dv h f g a z ltac:(unfold HasJet;tauto))).
  - intros M pm. assert (big:0<=M+1) by lra.
    destruct (jet_bounded _ _ big jx) as [A [pa a]].
    destruct (jet_bounded _ _ big jy) as [B [pb b]].
    destruct (jet_bounded _ _ big ju) as [C [pc c]].
    destruct (jet_bounded _ _ big jv) as [D [pd d]].
    set (K:=1+A+B+C+D).
    assert (bounds:forall i, jbound
      (fun h z=>jdata (X h z) (Y h z) (u h z) (v h z) i) (M+1) K).
    { intro i. destruct i;cbn [jdata];eapply jet_widen;
        [exact a|unfold K;lra|exact b|unfold K;lra|exact c|unfold K;lra|exact d|unfold K;lra]. }
    exists K. split;[unfold K;lra|]. intro T. split.
    + intros t h z ht ph bz i. exact (proj1 (bounds i) _ _ ph bz).
    + intros t s h k z w e ht hs ph pk bz bw ts de near i.
      exact (proj2 (bounds i) _ _ _ _ _ ph pk bz bw de near).
Qed.
