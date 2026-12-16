(** Sequential physical realization. The second path is scaled in
    space and time and rotated into the frame left by the first.
    The trajectory and duration are fixed before quantifying over
    labels, so the same joined trajectory works for the entire list. *)
From Coq Require Import Reals List Psatz Field FunctionalExtensionality.
From Snitch Require Export WordMotion.
From Snitch Require Import SimilarStage RadialGlue.
Local Open Scope R_scope.

Lemma similar_survivor s a b (hs:0<s) (rot:a*a+b*b=1)
    v u K w q (sur:survives v u K w q) :
    survives v (s*u) (similar_path s a b K)
      (similarity s a b w) (similarity s a b q).
Proof.
  destruct sur as (P & init & cp & dis & out & <-).
  assert (rescale:forall x:R,s*(x/s)=x) by (intro;field;lra).
  exists (similar_path s a b P). split.
  - unfold similar_path. now rewrite Rdiv_0_l,init.
  - split.
    + intros x hx. specialize (rescale x). apply similar_continuity,cp;nra.
    + split.
      * intros x hx eq. specialize (rescale x). apply (dis (x/s) ltac:(nra)).
        exact (similarity_injective s a b hs rot _ _ eq).
      * split.
        -- intros x hx. specialize (rescale x). apply (similar_outward _ _ _ hs rot),out;nra.
        -- unfold X,Y,similar_path. replace (s*u/s) with u by (field;lra).
           apply similarity_sub.
Qed.

Theorem physical_compose s a b (hs:0<s) (rot:a*a+b*b=1)
    H t (h:Admissible H t) (hc:forall x,0<=x<=t -> ContinuousAt H x)
    K u (k:Admissible K u) (kc:forall x,0<=x<=u -> ContinuousAt K x) :
    exists J T,Admissible J T /\
      (forall x,0<=x<=T -> ContinuousAt J x) /\
      forall v z w q,survives v t H z (similarity s a b w) ->
        survives v u K w q -> survives v T J z (similarity s a b q).
Proof.
  set (M:=similar_path s a b K).
  pose proof (similar_admissible _ _ _ hs rot _ _ k) as adm.
  assert (cont:forall x,0<=x<=s*u -> ContinuousAt M x).
  { intros x hx. assert (s*(x/s)=x) by (field;lra).
    apply similar_continuity,kc;nra. }
  pose proof (proj1 (proj2 h)) as ht. pose proof (proj1 (proj2 adm)) as hu.
  exists (joined t (H t) H M),(t+s*u).
  split;[exact (joined_admissible _ _ _ _ h adm)|]. split.
  - intros x hx. apply joined_cont.
    + symmetry. exact (shift_origin _ _ _ (proj1 adm)).
    + intro left. apply hc;lra.
    + intro right. apply cont;lra.
  - intros v z w q first second.
    exact (survivors_compose _ _ _ _ _ _ _ _ ht hu
      (hc t ltac:(lra)) (cont 0 ltac:(lra)) (proj1 adm) first
      (similar_survivor _ _ _ hs rot _ _ _ _ _ second)).
Qed.

Lemma similarity_compose s a b r c d z :
    similarity s a b (similarity r c d z)=
      similarity (s*r) (a*c-b*d) (b*c+a*d) z.
Proof. unfold similarity. cbn [fst snd]. f_equal;ring. Qed.

Lemma unit_rotation_compose a b c d (rot:a*a+b*b=1) (turn:c*c+d*d=1) :
    (a*c-b*d)*(a*c-b*d)+(b*c+a*d)*(b*c+a*d)=1.
Proof.
  transitivity ((a*a+b*b)*(c*c+d*d));[ring|rewrite rot,turn;ring].
Qed.

Lemma paired_compose {A B C:Type} (f:A->B->Prop) (g:B->C->Prop)
    (h:A->C->Prop) (comp:forall a b c,f a b -> g b c -> h a c)
    L M N (first:Forall2 f L M) (second:Forall2 g M N) :
    Forall2 h L N.
Proof.
  revert N second. induction first as [|a b L M ab rest ih];intros N second.
  - inversion second. constructor.
  - inversion second;subst. constructor;[eapply comp|apply ih];eassumption.
Qed.

Theorem moves_list_compose p R0 R1 R2 L0 L1 L2
    (first:moves_list p R0 R1 L0 L1) (second:moves_list p R1 R2 L1 L2) :
    moves_list p R0 R2 L0 L2.
Proof.
  destruct first as (s & a & b & H & t & hs & rot & h & hc & left).
  destruct second as (r & c & d & K & u & hr & turn & k & kc & right).
  destruct (physical_compose _ _ _ hs rot _ _ h hc _ _ k kc)
    as (J & T & adm & cont & join).
  exists (s*r),(a*c-b*d),(b*c+a*d),J,T.
  split;[now apply Rmult_lt_0_compat|].
  split;[now apply unit_rotation_compose|]. split;[exact adm|]. split;[exact cont|].
  refine (paired_compose _ _ _ _ _ _ _ left right).
  intros A B C ab bc x hx. rewrite <-similarity_compose.
  exact (join _ _ _ _ (ab x hx) (bc x hx)).
Qed.

(** Polynomial changes of the reference data preserve finite norms
    through the same derivative order. This supplies precisely the
    regularity premise for the second operation. *)
Lemma word_poly_norm j x y (hx:finite_norm j x) (hy:finite_norm j y)
    f (poly:Poly f) :
    finite_norm j (fun u=>f 0 (x u) (y u)).
Proof.
  induction poly as [k| | | |f pf ih|f g pf ih pg ih'|f g pf ih pg ih'].
  - apply fn_constant.
  - apply fn_constant.
  - exact hx.
  - exact hy.
  - change (finite_norm j (fun u=> -f 0 (x u) (y u))).
    replace (fun u=> -f 0 (x u) (y u)) with (fun u=> -1*f 0 (x u) (y u))
      by (apply functional_extensionality;intro;ring).
    exact (fn_mul _ _ _ (fn_constant j (-1)) ih).
  - exact (fn_sum _ _ _ ih ih').
  - exact (fn_mul _ _ _ ih ih').
Qed.

Lemma regular_data_image j L (reg:regular_data j L) F (poly:PolyMap F) :
    regular_data j (map (image_arc F) L).
Proof.
  intros A mem. apply in_map_iff in mem. destruct mem as (B & <- & inside).
  destruct (reg _ inside) as [hx hy].
  split;[exact (word_poly_norm _ _ _ hx hy _ (proj1 poly))|
         exact (word_poly_norm _ _ _ hx hy _ (proj2 poly))].
Qed.

(** Choose intermediate accuracy and radius by asking the second
    realization what input it needs. The first realizes G to that
    accuracy before applying the realization of F. *)
Theorem realizes_after F G (poly:PolyMap G) (rf:Realizes F) (rg:Realizes G) :
    Realizes (after F G).
Proof.
  intros p hp L reg e D pe.
  destruct (rf p hp _ (regular_data_image _ _ reg G poly) e D pe)
    as (d & N & pd & next).
  destruct (rg p hp L reg d N pd) as (delta & M & pos & start).
  exists delta,M. split;[exact pos|].
  intros R0 B large close.
  destruct (start R0 B large close) as (R1 & C & far & good & first).
  destruct (next R1 C far good) as (R2 & K & endpt & approx & second).
  exists R2,K. split;[exact endpt|]. split.
  - rewrite map_map in approx. exact approx.
  - exact (moves_list_compose _ _ _ _ _ _ _ first second).
Qed.

Theorem words_realized (kick_ok:forall k,0<k -> Realizes (kick k))
    (shift_ok:forall r s,Realizes (shift r s)) F (w:Word F) :
    Realizes F.
Proof.
  induction w as [k pk|r s|F G wf rf wg rg].
  - exact (kick_ok k pk).
  - exact (shift_ok r s).
  - exact (realizes_after _ _ (word_poly _ wg) rf rg).
Qed.
