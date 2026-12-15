(** Sequential physical preparations.

    A stage hands the next one coordinates relative to its own final
    hunter position. Composition translates both paths by this position.
    The total duration is additive, even when one duration is zero. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export Model Glue.
Local Open Scope R_scope.

(** The endpoint may either be a hit or a surviving label. *)
Definition Until (v:R) (P S:Path) (x:Point) (A:R) :=
  S 0 = x /\ 0 <= A /\
  (forall t, 0 <= t <= A -> ContinuousAt S t) /\
  (forall t, 0 <= t < A -> S t <> P t) /\
  (forall t, 0 < t < A -> Outward v P S t).

Lemma joined_end A b c F G (hb:0<=b) (hm:shifted A c G A = F A) :
    joined A c F G (A+b) = (fst c + X G b, snd c + Y G b).
Proof.
  assert (eq:joined A c F G (A+b) = shifted A c G (A+b)).
  { destruct hb as [h|h].
    - apply joined_right. lra.
    - subst b. rewrite Rplus_0_r, joined_left by lra. symmetry. exact hm. }
  rewrite eq. unfold shifted. replace (A+b-A) with b by ring. reflexivity.
Qed.

(** The outgoing bearing determines the target derivative at an internal
    join, even if the hunter changes its direction of travel there. *)
Lemma until_compose v P Q S F x A b
    (hA:0<=A) (cp:ContinuousAt P A) (cq:ContinuousAt Q 0) (hq:Q 0=origin)
    (hs:S 0=x) (cs:forall t, 0<=t<=A -> ContinuousAt S t)
    (ns:forall t, 0<=t<=A -> S t<>P t)
    (ds:forall t, 0<t<A -> Outward v P S t)
    (hf:Until v Q F (X S A-X P A,Y S A-Y P A) b) :
    Until v (joined A (P A) P Q) (joined A (P A) S F) x (A+b).
Proof.
  destruct hf as [hf [hb [cf [nf df]]]].
  pose (J := joined A (P A) P Q).
  pose (U := joined A (P A) S F).
  assert (cu:forall t,0<=t<=A+b -> ContinuousAt U t).
  { intros t ht. unfold U. apply joined_cont.
    - symmetry. apply shift_match. exact hf.
    - intros. apply cs. lra.
    - intros. apply cf. lra. }
  assert (nu:forall t, 0<=t<A+b -> U t<>J t).
  { intros t ht. unfold U,J. destruct (Rle_dec t A).
    - rewrite !joined_left by lra. apply ns. lra.
    - rewrite !joined_right by lra. apply shift_ne. apply nf. lra. }
  assert (du:forall t, 0<t<A+b -> t<>A -> Outward v J U t).
  { intros t ht hne. apply joined_outward_off; [exact hne| |].
    - intros. apply ds. lra.
    - intros. apply df. lra. }
  split; [now rewrite joined_left|].
  split; [lra|]. split; [exact cu|]. split; [exact nu|].
  intros t ht. destruct (Req_dec t A) as [->|hn]; [|exact (du t ht hn)].
  apply (outward_fill v J U A (A+b) ht cu).
  - unfold J. apply joined_cont.
    + symmetry. apply shift_origin. exact hq.
    + intros. exact cp.
    + intros. now rewrite Rminus_diag.
  - apply nu. lra.
  - exact du.
Qed.

Theorem stage_compose v C D E P Q A B (hp:Stage v C D P A) (hq:Stage v D E Q B) :
    Stage v C E (joined A (P A) P Q) (A+B).
Proof.
  destruct hp as [ap [cp p]], hq as [aq [cq q]].
  pose proof (proj1 (proj2 ap)) as hA.
  pose proof (proj1 (proj2 aq)) as hB.
  pose proof (shift_origin A (P A) Q (proj1 aq)) as jm.
  split; [exact (joined_admissible _ _ _ _ ap aq)|]. split.
  - intros t ht. apply joined_cont; [symmetry; exact jm| |].
    + intros. apply cp. lra.
    + intros. apply cq. lra.
  - intros x hx.
    destruct (p x hx) as [[S [b [hb hit]]]|[S [hs [cs [ns [ds hD]]]]]].
    + left. exists S,b. split; [lra|]. apply hit_in_first_stage; assumption.
    + pose proof (fun F b => until_compose v P Q S F x A b hA
        (cp A ltac:(lra)) (cq 0 ltac:(lra)) (proj1 aq) hs cs ns ds) as glue.
      destruct (q _ hD) as [[F [b [ht [hf [hb [cf [nf [df hit]]]]]]]]|
                            [F [hf [cf [nf [df hE]]]]]].
      * left. exists (joined A (P A) S F), (A+b).
        destruct (glue F b (conj hf (conj hb (conj cf (conj nf df))))) as
            [hi [ht' [cu [nu du]]]].
        split; [lra|]. split; [exact hi|]. split; [exact ht'|].
        split; [exact cu|]. split; [exact nu|]. split; [exact du|].
        rewrite (joined_end _ _ _ _ _ hb (shift_match _ _ _ _ hf)),
                (joined_end _ _ _ _ _ hb jm). unfold X,Y. now rewrite hit.
      * right. exists (joined A (P A) S F).
        assert (fu:Until v Q F (X S A-X P A,Y S A-Y P A) B).
        { split; [exact hf|]. split; [exact hB|]. split; [exact cf|].
          split; [intros t ht; apply nf; lra|exact df]. }
        destruct (glue F B fu) as [hi [_ [cu [_ du]]]].
        split; [exact hi|]. split; [exact cu|]. split.
        -- intros t ht. destruct (Rle_dec t A).
           ++ rewrite !joined_left by lra. apply ns. lra.
           ++ rewrite !joined_right by lra. apply shift_ne. apply nf. lra.
        -- split; [exact du|]. unfold X,Y.
           rewrite (joined_end _ _ _ _ _ hB (shift_match _ _ _ _ hf)),
                   (joined_end _ _ _ _ _ hB jm). cbn [fst snd].
           replace (fst (P A) + X F B - (fst (P A) + X Q B)) with (X F B-X Q B) by ring.
           replace (snd (P A) + Y F B - (snd (P A) + Y Q B)) with (Y F B-Y Q B) by ring.
           exact hE.
Qed.

Theorem prepared_trans v C D E (hp:Prepared v C D) (hq:Prepared v D E) :
    Prepared v C E.
Proof.
  destruct hp as [P [A hp]], hq as [Q [B hq]].
  exists (joined A (P A) P Q), (A+B). exact (stage_compose _ _ _ _ _ _ _ _ hp hq).
Qed.

(** Actual initial labels may form a subset, and the next stage may
    include extra auxiliary labels. *)
Theorem stage_mono v C D (C' D':Family) P A (hp:Stage v C D P A)
    (hi:forall x,C' x -> C x) (ho:forall x,D x -> D' x) :
    Stage v C' D' P A.
Proof.
  destruct hp as [ha [hc p]]. split; [exact ha|]. split; [exact hc|].
  intros x hx. destruct (p x (hi x hx)) as [hit|[S [hs [cs [ns [ds out]]]]]].
  - left. exact hit.
  - right. exists S. exact (conj hs (conj cs (conj ns (conj ds (ho _ out))))).
Qed.

Lemma stage_zero v C : Stage v C C (fun _=>origin) 0.
Proof.
  split.
  - split; [reflexivity|]. split; [lra|]. intros s t hs hst ht.
    unfold sqdist, origin, length2. simpl. nra.
  - split.
    + intros t _. split; apply continuity_pt_const; intros u w; reflexivity.
    + intros [x y] hx. destruct (Req_dec (x*x+y*y) 0).
      * assert (x=0) by nra. assert (y=0) by nra. subst x y. left. exists (fun _=>origin),0. split; [lra|].
        apply origin_hit. reflexivity.
      * right. exists (fun _=>(x,y)). split; [reflexivity|]. split.
        -- intros t _. split; apply continuity_pt_const; intros u w; reflexivity.
        -- split; [intros t _ h; injection h; intros; nra|]. split; [intros; lra|].
           unfold X,Y,origin. simpl. now rewrite !Rminus_0_r.
Qed.

(** Compile a prescribed finite list of relative maneuvers to one path.
    Entries beyond the chosen length are not constrained. *)
Fixpoint elapsed (A:nat->R) (n:nat) :=
  match n with
  | O => 0
  | S k => elapsed A k + A k
  end.

Fixpoint concatenate (P:nat->Path) (A:nat->R) (n:nat) : Path :=
  match n with
  | O => fun _=>origin
  | S k => let H:=concatenate P A k in joined (elapsed A k) (H (elapsed A k)) H (P k)
  end.

Theorem finite_stages v (C:nat->Family) (P:nat->Path) (A:nat->R) n
    (h:forall i,(i<n)%nat -> Stage v (C i) (C (S i)) (P i) (A i)) :
    Stage v (C O) (C n) (concatenate P A n) (elapsed A n).
Proof.
  induction n as [|n ih]; [apply stage_zero|].
  exact (stage_compose _ _ _ _ _ _ _ _ (ih (fun i hi=>h i ltac:(lia)))
           (h n ltac:(lia))).
Qed.

Theorem finite_preparations v (C:nat->Family) n
    (h:forall i,(i<n)%nat -> Prepared v (C i) (C (S i))) :
    Prepared v (C O) (C n).
Proof.
  induction n as [|n ih].
  - exists (fun _=>origin),0. apply stage_zero.
  - exact (prepared_trans _ _ _ _ (ih (fun i hi=>h i ltac:(lia))) (h n ltac:(lia))).
Qed.

Corollary finite_splice v (C:nat->Family) P A n T
    (h:forall i,(i<n)%nat -> Stage v (C i) (C (S i)) (P i) (A i))
    (win:WinsWithin v (C n) T) : WinsWithin v (C O) (elapsed A n+T).
Proof.
  exact (splice_within _ _ _ _ _ _ (finite_stages _ _ _ _ _ h) win).
Qed.
