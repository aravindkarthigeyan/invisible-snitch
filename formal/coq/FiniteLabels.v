(** Exact simultaneous capture of any finite family. At normalized
    speed V=(p-1)/p and radius bound r, run toward one selected label
    for p*r. The radius bound on the remaining labels becomes 2*p*r.
    The proof never requires knowing which label was the true one. *)
From Coq Require Import Reals Psatz Field List.
From Snitch Require Import StraightRun SimilarStage Geometry Uniqueness Speed.

Local Open Scope R_scope.

Definition distance0 (x:Point) := range (fst x) (snd x).

Lemma distance0_nonnegative x : 0<=distance0 x.
Proof. apply sqrt_pos. Qed.

Lemma distance0_rotation c d (hr:c*c+d*d=1) x :
   distance0 (similarity 1 c d x)=distance0 x.
Proof.
  unfold distance0, similarity, range, norm2. cbn [fst snd].
  f_equal. transitivity ((c*c+d*d)*(fst x ^ 2+snd x ^ 2)).
  - ring.
  - rewrite hr. ring.
Qed.

(** The origin is allowed and can use any heading. *)
Lemma heading z : exists c d, c*c+d*d=1 /\
    similarity 1 c (-d) z = (distance0 z,0).
Proof.
  destruct z as [x y]. set (r:=distance0 (x,y)).
  assert (h:r^2=x^2+y^2) by apply range_sq.
  destruct (Req_dec r 0) as [hz|hz].
  - assert (x=0) by nra. assert (y=0) by nra.
    exists 1,0. split; [ring|]. unfold similarity. cbn [fst snd]. f_equal; nra.
  - exists (x/r),(y/r). split.
    + replace (x/r*(x/r)+y/r*(y/r)) with ((x^2+y^2)/r^2) by (field;lra).
      rewrite <-h. field;lra.
    + unfold similarity. cbn [fst snd]. f_equal; [|field;lra].
      replace (1*(x/r*x - - (y/r)*y)) with ((x^2+y^2)/r) by (field;lra).
      rewrite <-h. field;lra.
Qed.

(** During a straight run the range derivative is V minus the axial
    direction cosine. It is therefore at most V+1. *)
Lemma straight_gap_deriv v S t (ne:S t<>straight t) (law:Outward v straight S t) :
    derivable_pt_lim (gap S straight) t
      (v-(X S t-t)/gap S straight t).
Proof.
  destruct (model_target _ _ _ _ ne law) as [pos [dx dy]].
  set (z:=fun a=>X S a-X straight a).
  set (y:=fun a=>Y S a-Y straight a).
  assert (st:straightAt v z y t).
  { split; [exact pos|]. split.
    - replace (v*z t/rho z y t) with (v*(z t/rho z y t)) by (unfold Rdiv;ring).
      exact (derivable_pt_lim_minus _ _ _ _ _ dx (derivable_pt_lim_id t)).
    - replace (v*y t/rho z y t) with (v*(y t/rho z y t)-0) by (unfold Rdiv;ring).
      exact (derivable_pt_lim_minus _ _ _ _ _ dy (derivable_pt_lim_const 0 t)). }
  exact (proj1 (straight_D _ _ _ _ st)).
Qed.

Lemma straight_gap_bound v T z q (ht:0<=T) (sur:survives v T straight z q) :
    distance0 q <= distance0 z+(v+1)*T.
Proof.
  destruct sur as [S [hs [hc [hn [hd he]]]]].
  assert (h0:gap S straight 0=distance0 z).
  { unfold gap,X,Y,straight,distance0. cbn [fst snd].
    now rewrite hs,!Rminus_0_r. }
  assert (hb:gap S straight T=distance0 q) by (rewrite <-he;reflexivity).
  destruct ht as [ht|ht]; [|subst T; lra].
  destruct (interval_slope (gap S straight)
      (fun a=>v-(X S a-a)/gap S straight a) 0 T ht
      (fun t h=>gap_cont _ _ _ (hc _ h) (straight_cont _))
      (fun t h=>straight_gap_deriv _ _ _ (hn t ltac:(lra)) (hd t h)))
      as [u [hu e]].
  assert (hp:0<gap S straight u) by (apply positive_gap,hn;lra).
  assert (sq:(gap S straight u)^2=(X S u-u)^2+(Y S u-0)^2)
    by apply range_sq.
  assert (l:-1<=(X S u-u)/gap S straight u).
  { apply (Rmult_le_reg_r (gap S straight u)); [exact hp|].
    replace ((X S u-u)/gap S straight u * gap S straight u) with (X S u-u)
      by (field;lra). nra. }
  nra.
Qed.

Lemma finite_leg p (hp:(2<=p)%nat) (C:Family) r (hr:0<=r)
    z l (cover:forall x,C x -> In x (z::l)) (bound:forall x,C x -> distance0 x<=r) :
  exists (P:Path) (D:Family) (f:Point->Point),
     Stage (normalized p) C D P (INR p*r) /\
     (forall y,D y -> In y (map f l)) /\
     (forall y,D y -> distance0 y<=2*INR p*r).
Proof.
  destruct (heading z) as [c [d [rot axis]]].
  assert (irot:c*c+ -d* -d=1) by nra.
  pose proof (F_p_lower _ hp) as h.
  set (T:=INR p*r).
  set (f:=fun x=>similarity 1 c d (runEnd p T (similarity 1 c (-d) x))).
  assert (ht:0<=T) by (unfold T;nra).
  assert (ad:(1-normalized p)*T=r) by (unfold normalized,T;field;lra).
  exists (similar_path 1 c d straight),
    (Image 1 c d (afterRun p T (Image 1 c (-d) C))),f.
  split; [apply stage_rotated_preimage; [exact rot|now apply straight_stage]|].
  split.
  - intros y [w [[q [[x [hx ->]] [hs ->]]] ->]].
    destruct (cover _ hx) as [eq|tail].
    + subst x. rewrite axis in hs. exfalso. apply hs.
      split; [reflexivity|]. cbn [fst]. rewrite ad. split.
      * apply distance0_nonnegative.
      * apply bound. exact hx.
    + exact (in_map f l x tail).
  - intros y [w [[q [[x [hx ->]] [hs ->]]] ->]].
    pose proof (straight_gap_bound _ _ _ _ ht (straight_survivor p hp T ht _ hs)) as gb.
    rewrite (distance0_rotation _ _ rot).
    rewrite (distance0_rotation _ _ irot) in gb.
    specialize (bound _ hx). unfold T in *. nra.
Qed.

Definition finiteTime (p n:nat) (r:R) :=
  INR p*r*((2*INR p)^n-1)/(2*INR p-1).

Lemma finiteTime_step p n r (hp:(2<=p)%nat) :
  finiteTime p (S n) r = INR p*r+finiteTime p n (2*INR p*r).
Proof.
  pose proof (F_p_lower _ hp).
  unfold finiteTime. simpl pow. field;lra.
Qed.

Theorem finite_capture_normalized p (hp:(2<=p)%nat) n (l:list Point)
    (hn:List.length l=n) (C:Family) r (hr:0<=r)
    (cover:forall x,C x -> In x l) (bound:forall x,C x -> distance0 x<=r) :
   WinsWithin (normalized p) C (finiteTime p n r).
Proof.
  revert l hn C r hr cover bound.
  induction n as [|n ih]; intros [|z l] hn C r hr cover bound; try discriminate.
  - exists straight. split.
    + apply straight_admissible. unfold finiteTime,Rdiv. simpl pow.
      right. ring.
    + intros x hx. contradiction (cover x hx).
  - destruct (finite_leg p hp C r hr z l cover bound) as [P [D [f [stage [hc hb]]]]].
    rewrite finiteTime_step by assumption.
    apply (splice_within _ _ _ _ _ _ stage).
    apply (ih (map f l)); [rewrite length_map; simpl in hn;lia| |exact hc|exact hb].
    pose proof (F_p_lower _ hp). nra.
Qed.

Theorem finite_labels_deadline v (C:Family) (l:list Point) r (hv:0<v<1) (hr:0<=r)
    (cover:forall x,C x -> In x l) (bound:forall x,C x -> distance0 x<=r) :
   exists p, (2<=p)%nat /\ INR p-1 < 1/(1-v)<=INR p /\
    WinsWithin v C (finiteTime p (List.length l) r * (normalized p/v)).
Proof.
  destruct (choose_integer_speed v hv) as [p [hp [ceil [hv' _]]]].
  exists p. split; [exact hp|]. split; [exact ceil|].
  pose proof (finite_capture_normalized p hp _ l eq_refl C r hr cover bound) as w.
  set (V:=normalized p). fold V in w.
  change (v<=V) in hv'.
  assert (hV:0<V) by lra.
  pose proof (retime_cancel V v hV) as he.
  assert (hk:0<v/V<=1) by (split;nra).
  pose proof (retime_win C _ _ _ hk w) as win.
  rewrite he in win. fold V.
  replace (finiteTime p (List.length l) r*(V/v)) with
      (finiteTime p (List.length l) r/(v/V)) by (field;lra).
  exact win.
Qed.

Lemma finite_radius (l:list Point) :
   exists r, 0<=r /\ forall x,In x l -> distance0 x<=r.
Proof.
  induction l as [|z l ih].
  - exists 0. split; [lra|intros x h; inversion h].
  - destruct ih as [r [hr h]].
    exists (Rmax (distance0 z) r). split; [apply Rle_trans with r; [exact hr|apply Rmax_r]|].
    intros x [<-|hx]; [apply Rmax_l|].
    exact (Rle_trans _ _ _ (h _ hx) (Rmax_r _ _)).
Qed.

(** Finiteness means containment in a finite list. Extra entries and
    repeated points are permitted. *)
Theorem finite_set_capture v (C:Family) (hv:0<v<1)
    (hc:exists l:list Point,forall x,C x -> In x l) :
   Wins v C.
Proof.
  destruct hc as [l cover].
  destruct (finite_radius l) as [r [hr hb]].
  destruct (finite_labels_deadline v C l r hv hr cover (fun x hx=>hb _ (cover _ hx)))
      as [p [_ [_ w]]].
  eexists. exact w.
Qed.
