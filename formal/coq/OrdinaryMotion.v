(** Every survivor of a straight run has a smooth neighborhood in its
    original parameter. On the axis the signs of the abscissa and of
    the remaining chart coordinate select the appropriate inverse.
    No transversality or finite order of contact with the axis is needed. *)
From Coq Require Import Reals Psatz Field.
From Snitch Require Export OffAxis RegularMotion.
From Snitch Require Import BackOrdinary FrontChart Bearing DivideInterior SegmentInverse.
Local Open Scope R_scope.

Lemma centered_positive_pair f g a (ha:0<a<1)
    (cf:continuity_pt f a) (cg:continuity_pt g a) (pf:0<f a) (pg:0<g a) :
    exists h,0<h /\ forall t,0<t<1 ->
      0<centered_label a h t<1 /\
      0<f (centered_label a h t) /\ 0<g (centered_label a h t).
Proof.
  destruct (crossing_cont _ _ _ cf pf) as [b [pb fb]].
  destruct (crossing_cont _ _ _ cg pg) as [c [pc gc]].
  set (h:=Rmin (Rmin b c) (Rmin a (1-a))).
  assert (bounds:0<h /\ h<=b /\ h<=c /\ h<=a /\ h<=1-a).
  { unfold h,Rmin. repeat destruct Rle_dec;lra. }
  exists h. split;[tauto|]. intros t ht.
  assert (close:Rabs (centered_label a h t-a)<h)
    by (apply Rabs_def1;unfold centered_label;nra).
  specialize (fb (centered_label a h t) ltac:(lra)).
  specialize (gc (centered_label a h t) ltac:(lra)).
  apply Rabs_def2 in fb,gc,close. lra.
Qed.

Lemma centered_path_smooth P a h
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    (rng:forall t,0<t<1 -> 0<centered_label a h t<1) :
    let Z:=fun t=>P (centered_label a h t) in
    forall n,Corder n (X Z) /\ Corder n (Y Z).
Proof.
  intros Z n.
  assert (cg:Corder n (centered_label a h)).
  { unfold centered_label. apply corder_plus; [apply corder_const|].
    apply corder_mult; [apply corder_const|].
    apply corder_minus; [apply rational_smooth,rat_id|apply corder_const]. }
  exact (conj (corder_comp _ _ _ (proj1 (hs n)) cg rng)
              (corder_comp _ _ _ (proj2 (hs n)) cg rng)).
Qed.

Lemma remainingB_cont p T P a (cx:continuity_pt (X P) a)
    (cy:continuity_pt (Y P) a) :
    continuity_pt (fun t=>remainingB p (X P t) (Y P t) T) a.
Proof.
  assert (cl:continuity_pt (fun t=>length (X P t) (Y P t)) a).
  { apply (continuity_pt_comp (fun t=>length2 (X P t) (Y P t)) sqrt).
    - exact (continuity_pt_plus _ _ _ (continuity_pt_mult _ _ _ cx cx)
            (continuity_pt_mult _ _ _ cy cy)).
    - apply continuity_pt_sqrt. unfold length2; nra. }
  exact (continuity_pt_minus _ _ _
    (continuity_pt_plus _ _ _ cx (continuity_pt_scal _ (normalized p) _ cl))
    (cont_d _ _ _ (derivable_pt_lim_const ((1-normalized p^2)*T) a))).
Qed.

Theorem ordinary_motion p (hp:(2<=p)%nat) T (ht:0<=T) (P:Path)
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (alive:~struck p T (P a)) :
    exists h,0<h /\
    (forall t,0<t<1 -> 0<centered_label a h t<1 /\
        ~struck p T (P (centered_label a h t))) /\
    let Z:=fun t=>P (centered_label a h t) in
    let F:=fun t=>runEnd p T (Z t) in
    let Q:=fun t=>endAfter p T (Z t) in
    (forall n,Corder n (X F) /\ Corder n (Y F)) /\
    (forall n,Corder n (X Q) /\ Corder n (Y Q)).
Proof.
  destruct (Req_dec (Y P a) 0) as [axis|off].
  2:{ destruct (off_axis_near p hp T P hs a ha off) as [h [ph [ok smooth]]].
      exists h. split; [exact ph|]. split; [|exact smooth].
      intros t ht'. destruct (ok t ltac:(lra)) as [rng ne].
      split; [exact rng|]. intros [eq _]. exact (ne eq). }
  pose proof (corder_cont _ _ (proj1 (hs O)) _ ha) as cx.
  pose proof (corder_cont _ _ (proj2 (hs O)) _ ha) as cy.
  pose proof (remainingB_cont p T P a cx cy) as cb.
  set (B:=fun t=>remainingB p (X P t) (Y P t) T) in *.
  pose proof (normalized_range _ hp) as hv.
  destruct (bearing_length (X P a) 0) as [pos sq].
  destruct (Rlt_dec (X P a) 0) as [neg|nonneg].
  - assert (bl:B a<0).
    { unfold B,remainingB,straightB. rewrite axis.
      assert (length (X P a) 0= -X P a) as len by nra.
      rewrite len. assert (0<1-normalized p^2) by nra. nra. }
    destruct (centered_positive_pair (fun t=> -X P t) (fun t=> -B t) a ha
      (continuity_pt_opp _ _ cx) (continuity_pt_opp _ _ cb) ltac:(lra) ltac:(lra))
      as [h [ph ok]].
    exists h. split; [exact ph|]. split.
    + intros t ht'. specialize (ok t ht'). split; [tauto|].
      intros [_ [le _]]. change (0<=X P (centered_label a h t)) in le. lra.
    + apply (negative_axis_smooth p hp T (fun t=>P (centered_label a h t))).
      * apply centered_path_smooth; [exact hs|]. intros t h0. exact (proj1 (ok t h0)).
      * intros t h0. change (X P (centered_label a h t)<0). specialize (ok t h0). lra.
      * intros t h0. change (B (centered_label a h t)<0). specialize (ok t h0). lra.
  - assert (ahead:(1-normalized p)*T<X P a).
    { apply Rnot_le_lt. intro le. apply alive. split; [exact axis|].
      change (0<=X P a<=(1-normalized p)*T). lra. }
    assert (xpos:0<X P a) by nra.
    assert (br:0<B a).
    { unfold B,remainingB,straightB. rewrite axis.
      assert (length (X P a) 0=X P a) as len by nra.
      rewrite len. replace (X P a+normalized p*X P a-(1-normalized p^2)*T)
       with ((1+normalized p)*(X P a-(1-normalized p)*T)) by ring.
      apply Rmult_lt_0_compat; lra. }
    destruct (centered_positive_pair _ _ a ha cx cb xpos br) as [h [ph ok]].
    set (Z:=fun t=>P (centered_label a h t)).
    assert (rng:forall t,0<t<1 -> 0<centered_label a h t<1)
      by (intros t h0;exact (proj1 (ok t h0))).
    destruct (front_smooth p hp T Z (centered_path_smooth P a h hs rng)
      (fun t h0=>proj1 (proj2 (ok t h0))) (fun t h0=>proj2 (proj2 (ok t h0))))
      as [cf [cq safe]].
    exists h. split; [exact ph|]. split; [|exact (conj cf cq)].
    intros t h0. exact (conj (rng t h0) (proj1 (safe t h0))).
Qed.

(** The same centered restriction works for every derivative order.
    It also gives an extension in the original coordinates. *)
Theorem ordinary_local p (hp:(2<=p)%nat) T (ht:0<=T) (P:Path)
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (alive:~struck p T (P a)) :
    exists d,0<d /\
      (forall t,Rabs (t-a)<d -> 0<t<1 /\ ~struck p T (P t)) /\
      forall n, path_extension n (fun t=>runEnd p T (P t)) a d /\
                path_extension n (fun t=>endAfter p T (P t)) a d.
Proof.
  destruct (ordinary_motion p hp T ht P hs a ha alive) as [h [ph [ok [cf cq]]]].
  exists (h/4). split; [lra|]. split.
  - intros t near. apply Rabs_def2 in near.
    assert (mid:0<1/2+(t-a)/h<1).
    { split;apply (Rmult_lt_reg_r h);try exact ph;
        replace ((1/2+(t-a)/h)*h) with (h/2+t-a) by (field;lra);lra. }
    specialize (ok _ mid).
    replace (centered_label a h (1/2+(t-a)/h)) with t in ok
      by (unfold centered_label;field;lra). exact ok.
  - intro n. split.
    + exact (centered_path_extension n _ _ _ ph (proj1 (cf n)) (proj2 (cf n))).
    + exact (centered_path_extension n _ _ _ ph (proj1 (cq n)) (proj2 (cq n))).
Qed.

Lemma path_extension_smooth n (P:Path)
    (loc:forall a,0<a<1 -> exists d,0<d /\ path_extension n P a d) :
    Corder n (X P) /\ Corder n (Y P).
Proof.
  split; apply corder_of_wide_local; intros a ha;
    destruct (loc a ha) as [d [pd [G [gx [gy eq]]]]].
  - exists (a-d),(a+d),(X G). split; [lra|]. split; [exact gx|].
    intros t ht. unfold X. rewrite eq; [reflexivity|apply Rabs_def1;lra].
  - exists (a-d),(a+d),(Y G). split; [lra|]. split; [exact gy|].
    intros t ht. unfold Y. rewrite eq; [reflexivity|apply Rabs_def1;lra].
Qed.

Theorem ordinary_smooth p (hp:(2<=p)%nat) T (ht:0<=T) (P:Path)
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    (safe:forall t,0<t<1 -> ~struck p T (P t)) :
    let F:=fun t=>runEnd p T (P t) in
    let Q:=fun t=>endAfter p T (P t) in
    (forall n,Corder n (X F) /\ Corder n (Y F)) /\
    (forall n,Corder n (X Q) /\ Corder n (Y Q)).
Proof.
  split; intro n; apply path_extension_smooth; intros a ha;
    destruct (ordinary_local p hp T ht P hs a ha (safe a ha)) as [d [pd [_ loc]]];
    exists d; split; [exact pd|apply loc|exact pd|apply loc].
Qed.

Lemma centered_velocity P a h t u v
    (vel:Velocity P (centered_label a h t) u v) :
    Velocity (fun x=>P (centered_label a h x)) t (u*h) (v*h).
Proof.
  pose proof (seg_affine a h (1/2) t) as dh.
  split; [exact (derivable_pt_lim_comp _ _ _ _ _ dh (proj1 vel))
         |exact (derivable_pt_lim_comp _ _ _ _ _ dh (proj2 vel))].
Qed.

(** Under the affine change of parameter the squared speed scales by
    h^2. Both subsequent stages give at least this scaled speed. *)
Theorem ordinary_immersion p (hp:(2<=p)%nat) T (ht:0<=T) (P:Path)
    (hs:forall n,Corder n (X P) /\ Corder n (Y P))
    a (ha:0<a<1) (alive:~struck p T (P a))
    u v (vel:Velocity P a u v) (nz:0<u*u+v*v) :
    exists h,0<h /\
    (forall t,0<t<1 -> 0<centered_label a h t<1 /\
        ~struck p T (P (centered_label a h t))) /\
    let Z:=fun t=>P (centered_label a h t) in
    let F:=fun t=>runEnd p T (Z t) in
    let Q:=fun t=>endAfter p T (Z t) in
    (forall n,Corder n (X F) /\ Corder n (Y F)) /\
    (forall n,Corder n (X Q) /\ Corder n (Y Q)) /\
    (exists s t,Velocity F (1/2) s t /\ 0<s*s+t*t /\ (u*u+v*v)*h^2<=s*s+t*t) /\
    (exists s t,Velocity Q (1/2) s t /\ 0<s*s+t*t /\ (u*u+v*v)*h^2<=s*s+t*t).
Proof.
  destruct (ordinary_motion p hp T ht P hs a ha alive) as [h [ph [ok [cf cq]]]].
  set (Z:=fun t=>P (centered_label a h t)).
  assert (safe:forall t,0<t<1 -> ~struck p T (Z t))
    by (intros t h0;exact (proj2 (ok t h0))).
  assert (vz:Velocity Z (1/2) (u*h) (v*h)).
  { apply centered_velocity.
    replace (centered_label a h (1/2)) with a by (unfold centered_label;ring). exact vel. }
  assert (eq:(u*u+v*v)*h^2=u*h*(u*h)+v*h*(v*h)) by ring.
  assert (speed:0<u*h*(u*h)+v*h*(v*h)) by
     (rewrite <-eq;apply Rmult_lt_0_compat;[exact nz|nra]).
  exists h. split; [exact ph|]. split; [exact ok|]. split; [exact cf|].
  split; [exact cq|]. rewrite eq. split.
  - refine (immersion_by_expansion Z _ cf _ (1/2) ltac:(lra) _ _ vz speed).
    intros x y hx hy. exact (straight_separation p hp T ht _ _ (safe x hx) (safe y hy)).
  - exact (endAfter_immersion p hp T ht Z safe cq (1/2) ltac:(lra) _ _ vz speed).
Qed.

(** Restrict an arc or a loop to a thinner parameter neighborhood of
    its trace. The original periodicity law survives the rescaling. *)
Lemma centered_component C P l r
    (src:RegularParam l r P) (shape:IsArc l r P \/ IsLoop l r P)
    (trace:forall z,C z <-> exists t,l<=t<=r /\ z=P t)
    a h (ph:0<h) (rng:forall t,0<t<1 -> 0<centered_label a h t<1)
    L U (pL:0<L) (lu:L<U) (u1:U<1)
    (left:centered_label a h L=l) (right:centered_label a h U=r) :
    let Z:=fun t=>P (centered_label a h t) in
    RegularParam L U Z /\ (IsArc L U Z \/ IsLoop L U Z) /\
    (forall z,C z <-> exists t,L<=t<=U /\ z=Z t).
Proof.
  intro Z. set (q:=centered_label a h) in *.
  assert (mono:forall x y,x<y -> q x<q y)
    by (intros x y xy;unfold q,centered_label;nra).
  assert (rev:forall x y,q x<=q y -> x<=y).
  { intros x y xy. apply Rnot_lt_le. intro gt. specialize (mono y x gt). lra. }
  assert (map:forall t,L<=t<=U -> l<=q t<=r).
  { intros t inside. rewrite <-left,<-right. unfold q,centered_label;nra. }
  split.
  - split; [exact (centered_path_smooth _ _ _ (proj1 src) rng)|].
    intros t ht. destruct (proj2 src _ (map t ht)) as [u [v [vel nz]]].
    exists (u*h),(v*h). split; [exact (centered_velocity _ _ _ _ _ _ vel)|].
    replace (u*h*(u*h)+v*h*(v*h)) with ((u*u+v*v)*h^2) by ring.
    apply Rmult_lt_0_compat; [exact nz|nra].
  - split.
    + destruct shape as [arc|[loop seam]].
      * left. intros x y hx hy eq.
        pose proof (arc _ _ (map x hx) (map y hy) eq).
        apply Rle_antisym;apply rev;lra.
      * right. split.
        -- intros x y hx hy eq.
           assert (half:forall t,L<=t<U -> l<=q t<r).
           { intros t h0. split; [apply map;lra|rewrite <-right;apply mono;lra]. }
           pose proof (loop _ _ (half x hx) (half y hy) eq).
           apply Rle_antisym;apply rev;lra.
        -- intros x hx hx'. unfold Z. fold q.
           assert (shift:q (x+(U-L))=q x+(r-l)).
           { rewrite <-left,<-right. unfold q,centered_label. ring. }
           rewrite shift. apply seam.
           ++ apply rng;lra.
           ++ rewrite <-shift. apply rng;lra.
    + intro z. rewrite trace. split.
      * intros [x [hx ->]]. exists (1/2+(x-a)/h).
        assert (inv:q (1/2+(x-a)/h)=x) by (unfold q,centered_label;field;lra).
        split.
        -- split;apply rev;rewrite inv; lra.
        -- unfold Z. fold q. now rewrite inv.
      * intros [t [ht ->]]. exists (q t). exact (conj (map t ht) eq_refl).
Qed.

(** For an untouched component, the safe set need only contain the
    compact trace. The supplied extension across either endpoint may
    intersect the struck segment elsewhere. *)
Theorem ordinary_component p (hp:(2<=p)%nat) T (ht:0<=T)
    C (src:Component C) (safe:forall z,C z -> ~struck p T z) :
    Component (postWait p T C) /\ ~postWait p T C origin.
Proof.
  destruct src as (P & l & r & hl & lr & hr & reg & shape & trace).
  assert (inside:forall t,l<=t<=r -> 0<t<1 /\ ~struck p T (P t)).
  { intros t ht'. split;[lra|]. apply safe,trace. now exists t. }
  destruct (ordinary_local p hp T ht P (proj1 reg) l ltac:(lra)
     (proj2 (inside l ltac:(lra)))) as [b [pb [cl _]]].
  destruct (ordinary_local p hp T ht P (proj1 reg) r ltac:(lra)
     (proj2 (inside r ltac:(lra)))) as [c [pc [cr _]]].
  set (a:=(l+r)/2). set (d:=Rmin b c). set (h:=r-l+d).
  assert (bounds:0<d /\ d<=b /\ d<=c) by (unfold d,Rmin;destruct Rle_dec;lra).
  assert (ph:0<h) by (unfold h;lra).
  assert (ok:forall t,0<t<1 -> 0<centered_label a h t<1 /\
                          ~struck p T (P (centered_label a h t))).
  { intros t h0. set (x:=centered_label a h t).
    assert (range:l-d/2<x<r+d/2) by (unfold x,a,h,centered_label;nra).
    destruct (Rlt_dec x l); [apply cl;apply Rabs_def1;lra|].
    destruct (Rlt_dec r x); [apply cr;apply Rabs_def1;lra|]. apply inside;lra. }
  set (L:=1/2+(l-a)/h). set (U:=1/2+(r-a)/h).
  assert (left:centered_label a h L=l) by (unfold centered_label,L;field;lra).
  assert (right:centered_label a h U=r) by (unfold centered_label,U;field;lra).
  assert (mid:0<L /\ L<U /\ U<1).
  { unfold centered_label in left,right. unfold a in left,right.
    assert (hh:h=r-l+d) by reflexivity. split; [nra|]. split; nra. }
  destruct mid as [pl [lu u1]].
  destruct (centered_component C P l r reg shape trace a h ph
    (fun t ht'=>proj1 (ok t ht')) L U pl lu u1 left right) as [src [shape' trace']].
  set (Z:=fun t=>P (centered_label a h t)).
  exact (endAfter_component p hp T ht C Z L U pl lu u1 src shape' trace' safe
     (proj2 (ordinary_smooth p hp T ht Z (proj1 src) (fun t h0=>proj2 (ok t h0))))).
Qed.

Theorem ordinary_family p (hp:(2<=p)%nat) T (ht:0<=T)
    C (src:FamilyOfCurves C) (safe:forall z,C z -> ~struck p T z) :
    FamilyOfCurves (postWait p T C).
Proof.
  induction src as [C empty|A B C comp _ rest ih dis union].
  - apply empty_curves. intros z mem.
    destruct (proj1 (postWait_iff p hp T ht C z) mem) as [x [cx _]].
    exact (empty x cx).
  - assert (sa:forall z,A z -> ~struck p T z).
    { intros z az. apply safe,union. now left. }
    assert (sb:forall z,B z -> ~struck p T z).
    { intros z bz. apply safe,union. now right. }
    destruct (ordinary_component p hp T ht A comp sa) as [component fresh].
    refine (add_curve _ _ _ component fresh (ih sb) _ _).
    + intros z az bz.
      destruct (proj1 (postWait_iff p hp T ht A z) az) as [x [ax [nx ex]]].
      destruct (proj1 (postWait_iff p hp T ht B z) bz) as [y [by' [ny ey]]].
      assert (eq:x=y).
      { apply (limit_source_unique p hp T ht A B x y z).
        - rewrite ex. exact (survivor_limit p T A x ax nx).
        - rewrite ey. exact (survivor_limit p T B y by' ny). }
      subst y. exact (dis x ax by').
    + intro z. rewrite !(postWait_iff p hp T ht). split.
      * intros [x [cx [nx eq]]]. destruct (proj1 (union _) cx) as [ax|bx].
        -- left. now exists x.
        -- right. now exists x.
      * intros [[x [ax [nx eq]]]|[x [bx [nx eq]]]];exists x;
          split;[apply union;now left|auto|apply union;now right|auto].
Qed.
