(** A single parameter for a compact arc with transverse earlier hits.
    Enlarge the interval before changing parameters. The two new
    endpoints then lie strictly inside (0,1), with an unstruck
    neighborhood even if the original extension hits the axis elsewhere. *)
From Coq Require Import Reals List Psatz Field Classical_Prop.
From Snitch Require Export CompletedRun OrdinaryMotion PowerParameters.
Local Open Scope R_scope.

Definition EarlierHits p T (P:Path) l r :=
  forall t,l<=t<=r -> struck p T (P t) ->
    l<t<r /\ 0<X P t /\ cutTime p (X P t)<T /\
    exists d,derivable_pt_lim (Y P) t d /\ d<>0.

Lemma arc_struck_list p (hp:(2<=p)%nat) T (ht:0<=T)
    P l r (hl:0<l) (lr:l<r) (hr:r<1) (reg:RegularParam l r P)
    (hit:EarlierHits p T P l r) :
    exists hits:list R,forall x,In x hits <-> l<=x<=r /\ struck p T (P x).
Proof.
  set (E:=fun x=>struck p T (P x)).
  assert (iso:forall x,l<=x<=r -> exists d,0<d /\
      forall y,l<=y<=r -> Rabs(y-x)<d -> E y -> y=x).
  { intros x hx. destruct (classic (E x)) as [caught|safe].
    - destruct (hit _ hx caught) as (_ & _ & _ & m & der & nz).
      destruct (simple_zero_isolated (Y P) x m (proj1 caught) der nz) as (d & pd & unique).
      exists d. split;[exact pd|].
      intros y _ near hy. exact (unique y near (proj1 hy)).
    - destruct (ordinary_local p hp T ht P (proj1 reg) x ltac:(lra) safe)
        as (d & pd & local & _).
      exists d. split;[exact pd|]. intros y _ near hy.
      contradiction (proj2 (local _ near) hy). }
  destruct (isolated_on_interval E _ _ (Rlt_le _ _ lr) iso) as (L & all).
  assert (trim:exists K:list R,forall x,In x K <-> In x L /\ l<=x<=r /\ E x).
  { clear all. induction L as [|a L ih].
    - exists nil. cbn. tauto.
    - destruct ih as [K spec]. destruct (classic (l<=a<=r /\ E a)) as [yes|no].
      + exists (a::K). intro x. cbn. rewrite spec.
        split;[intros [<-|h];tauto|]. intros [[<-|mem] h];tauto.
      + exists K. intro x. rewrite spec. cbn.
        split;[tauto|]. intros [[<-|mem] h];tauto. }
  destruct trim as [K spec]. exists K. intro x. rewrite spec. split.
  - tauto.
  - intros [hx caught]. split;[exact (all _ hx caught)|auto].
Qed.

(** Properties used in the global completion of the parametrized arc.
    The order condition only concerns preimages of struck labels. *)
Record ArcPower p T (P:Path) l r (q:R->R) L U : Prop := {
  ap_bounds : 0<L /\ L<U /\ U<1;
  ap_smooth : forall n,Corder n q;
  ap_interior : forall t,0<t<1 -> 0<q t<1;
  ap_strict : forall x y,x<y -> q x<q y;
  ap_map : forall t,L<=t<=U -> l<=q t<=r;
  ap_cover : forall x,l<=x<=r -> exists t,L<=t<=U /\ q t=x;
  ap_regular : forall t,0<t<1 -> ~struck p T (P (q t)) ->
    exists d,0<d /\ derivable_pt_lim q t d;
  ap_hit : forall t,0<t<1 -> struck p T (P (q t)) ->
    l<q t<r /\ 0<X P (q t) /\ cutTime p (X P (q t))<T /\
    exists h,(forall n,Corder n h) /\ h t<>0 /\
        forall x,0<x<1 -> Y P (q x)=(x-t)^(2*p-1)*h x
}.

Theorem arc_parameters_in p (hp:(2<=p)%nat) T (ht:0<=T)
    P l r (hl:0<l) (lr:l<r) (hr:r<1) (reg:RegularParam l r P)
    (hit:EarlierHits p T P l r) (e:R) (pe:0<e) :
    exists q L U, ArcPower p T P l r q L U /\
      forall t,0<t<1 -> l-e<q t<r+e.
Proof.
  destruct (arc_struck_list p hp T ht P l r hl lr hr reg hit) as [hits spec].
  assert (safeL:~struck p T (P l)).
  { intro h. pose proof (proj1 (hit l ltac:(lra) h)). lra. }
  assert (safeR:~struck p T (P r)).
  { intro h. pose proof (proj1 (hit r ltac:(lra) h)). lra. }
  destruct (ordinary_local _ hp _ ht _ (proj1 reg) l ltac:(lra) safeL)
    as (a & pa & left & _).
  destruct (ordinary_local _ hp _ ht _ (proj1 reg) r ltac:(lra) safeR)
    as (b & pb & right & _).
  set (d:=Rmin (Rmin a b) (Rmin e (Rmin l (1-r))) / 2).
  assert (hd:0<d /\ d<a /\ d<b /\ d<l /\ r+d<1 /\ d<e)
    by (unfold d,Rmin;repeat destruct Rle_dec;lra).
  destruct (power_interval p hp hits (l-d) (r+d) ltac:(lra) ltac:(lra) ltac:(lra))
    as (q & sm & (up & onto) & first & last & inside & _ & vel & order).
  destruct (onto l) as [L lower]. destruct (onto r) as [U upper].
  assert (rev:forall x y,q x<=q y -> x<=y).
  { intros x y le. apply Rnot_lt_le. intro gt. pose proof (up y x gt). lra. }
  assert (bd:0<L /\ L<U /\ U<1).
  { pose proof (rev 0 L ltac:(lra)). pose proof (rev L U ltac:(lra)).
    pose proof (rev U 1 ltac:(lra)). split.
    - destruct (Req_dec L 0);[subst;lra|lra].
    - split.
      + destruct (Req_dec U L);[subst;lra|lra].
      + destruct (Req_dec U 1);[subst;lra|lra]. }
  exists q,L,U. split.
  2:{ intros t ht'. pose proof (up 0 t (proj1 ht')). pose proof (up t 1 (proj2 ht')). lra. }
  constructor;try assumption.
  - intros t [lo hi]. split.
    + destruct (Rle_lt_or_eq_dec _ _ lo);[pose proof (up _ _ r0);lra|subst;lra].
    + destruct (Rle_lt_or_eq_dec _ _ hi);[pose proof (up _ _ r0);lra|subst;lra].
  - intros x hx. destruct (onto x) as [t eq]. exists t. split;[split;apply rev;lra|exact eq].
  - intros t ht' safe. apply vel; [exact ht'|]. rewrite spec. tauto.
  - intros t ht' caught.
    assert (range:l<=q t<=r).
    { pose proof (up 0 t (proj1 ht')). pose proof (up t 1 (proj2 ht')).
      destruct (Rlt_dec (q t) l).
      - contradiction (proj2 (left (q t) ltac:(apply Rabs_def1;lra)) caught).
      - destruct (Rlt_dec r (q t));[|lra].
        contradiction (proj2 (right (q t) ltac:(apply Rabs_def1;lra)) caught). }
    destruct (hit _ range caught) as (x & pos & early & m & der & nz).
    split;[exact x|]. split;[exact pos|]. split;[exact early|].
    destruct (transverse_power q t (2*p-1) (Y P) m sm inside
      (order t (proj2 (spec _) (conj range caught))) ht'
      (fun n=>proj2 (proj1 reg n)) (proj1 caught) der nz)
      as (g & smooth & gt & form).
    exists g. split;[exact smooth|]. split;[intro bad;rewrite bad in gt;lra|exact form].
Qed.

Theorem arc_parameters p (hp:(2<=p)%nat) T (ht:0<=T)
    P l r (hl:0<l) (lr:l<r) (hr:r<1) (reg:RegularParam l r P)
    (hit:EarlierHits p T P l r) :
    exists q L U, ArcPower p T P l r q L U.
Proof.
  destruct (arc_parameters_in p hp T ht P l r hl lr hr reg hit 1 Rlt_0_1)
    as (q & L & U & param & _).
  now exists q,L,U.
Qed.
