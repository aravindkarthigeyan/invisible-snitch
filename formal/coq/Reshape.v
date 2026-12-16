(** A reduction with explicit input scales and tolerances. No output
    family may omit a label, including any limiting label on the axis. *)
From Coq Require Import Reals Psatz List.
From Snitch Require Export Surgery ShortenIdeal FrameShift ProfileLaunch.
Local Open Scope R_scope.

Definition launch_pair p T R0 s a b H t A B :=
  forall u,0<=u<=1 -> survives (normalized p) t H
    (launch_position p 1 T A u) (similarity s a b (R0+ax B u,ay B u)).

Definition Balancing :=
  forall p (hp:(2<=p)%nat) L,regular_data (p+3) L ->
  forall T0 D e,0<e -> exists T R0 B s a b H t,
    T0<T /\ D<=R0 /\ 0<s /\ a*a+b*b=1 /\ Admissible H t /\
    (forall x,0<=x<=t -> ContinuousAt H x) /\
    Forall2 (arc_close (p+3) e) L B /\
    Forall2 (launch_pair p T R0 s a b H t) L B.

Lemma coord_chain e f g h (ab:coord_close (e/2) f g) (bc:coord_close (e/2) g h) :
    coord_close e f h.
Proof.
  intros u hu. destruct (ab u hu) as [pos vel],(bc u hu) as [pos' vel'].
  assert (add:forall x y z,Rabs (y-x)<=e/2 -> Rabs (z-y)<=e/2 -> Rabs (z-x)<=e).
  { intros x y z xy yz. replace (z-x) with (y-x+(z-y)) by ring.
    eapply Rle_trans;[apply Rabs_triang|lra]. }
  split;[eapply add;eassumption|]. intros d der.
  destruct (vel d der) as (v & dv & err).
  destruct (vel' v dv) as (w & dw & err'). exists w. split;[assumption|eapply add;eassumption].
Qed.

Lemma arc_chain j e A B C (ab:arc_close j (e/2) A B) (bc:arc_close j (e/2) B C) :
    arc_close j e A C.
Proof.
  destruct ab as (_ & _ & ax1 & ay1),bc as (fx & fy & ax2 & ay2).
  exact (conj fx (conj fy (conj (coord_chain _ _ _ _ ax1 ax2) (coord_chain _ _ _ _ ay1 ay2)))).
Qed.


Definition KickMotions := forall k,0<k -> Realizes (kick k).
Definition ApproximateShortening := forall L,SmoothList L -> ShortenHamiltonians L.

Theorem physical_reshaping (balance:Balancing) (kicks:KickMotions)
    (shorten:ApproximateShortening) : LongReshaping.
Proof.
  intros p C D c d T0 hp dc rot _ E good _ _.
  destruct (rotate_decomposition c d rot _ _ _ dc) as (F & dec & _).
  destruct (embedded_profiles p hp E F dec good 1 Rlt_0_1)
    as (L & prof & sm & initial).
  exists 1,L. split;[assumption|]. split;[assumption|].
  intros k tau e Dmin pt pe.
  destruct (ideal_shortening L sm (shorten L sm) k tau pt (p+3)%nat (e/2) ltac:(lra))
    as (W & word & ideal).
  destruct (words_realized kicks shift_realized W word p hp _
    (oriented_data (p+3) k L sm) (e/2) Dmin ltac:(lra)) as (delta & M & pd & act).
  destruct (balance p hp _ (oriented_data (p+3) k L sm) T0 M delta pd)
    as (T & R0 & B & s & a & b & H & t & late & range & ps & rot1 & adm & cont & close & launch).
  destruct (act _ _ range close)
    as (R1 & K & far & land & r & i & j & G & u & pr & rot2 & adm2 & cont2 & move).
  destruct (physical_compose s a b ps rot1 H t adm cont G u adm2 cont2)
    as (J & v & ad & ct & join).
  exists T,R1,K,(s*r),(a*i-b*j),(b*i+a*j).
  split;[assumption|]. split;[assumption|]. split;[nra|].
  split;[now apply unit_rotation_compose|].
  exists J,v. split;[assumption|]. split;[assumption|].
  assert (joined:Forall2 (launch_pair p T R1 (s*r) (a*i-b*j) (b*i+a*j) J v)
      (map (oriented k) L) K).
  { refine (paired_compose _ _ _ _ _ _ _ launch move).
    intros A B' C' first last x hx. rewrite <-similarity_compose.
    exact (join _ _ _ _ (first x hx) (last x hx)). }
  assert (matched:Forall2
    (fun A B'=>arc_close (p+3) (e/2) (image_arc W (oriented k A)) B' /\
      launch_pair p T R1 (s*r) (a*i-b*j) (b*i+a*j) J v (oriented k A) B') L K).
  { clear -joined land. revert K joined land.
    induction L as [|A L ih];intros K joined land;inversion joined;subst;inversion land;subst;constructor.
    - split;assumption.
    - now apply ih. }
  clear -matched ideal hp.
  induction matched as [|A B L K pair tail ih];constructor.
  - split;[exact (arc_chain _ _ _ _ _ (ideal A (or_introl eq_refl)) (proj1 pair))|].
    intros x z hx hz. cbv zeta. rewrite Rplus_0_l. intro eq.
    rewrite (launch_label p hp 1 Rlt_0_1 T z (oriented k A) x eq).
    exact (proj2 pair x hx).
  - apply ih. intros A' mem. apply ideal. now right.
Qed.

Theorem smooth_curves_of_motions :
    Balancing -> KickMotions -> ApproximateShortening -> SmoothCurves.
Proof.
  intros bal kicks shorten. apply smooth_curves_of_long_reshaping.
  exact (physical_reshaping bal kicks shorten).
Qed.
