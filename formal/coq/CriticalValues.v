(** Regular values in dimension one on a compact interval. The proof
    uses only Heine's theorem, the mean value theorem and a finite
    family of small-diameter sets. Both endpoints are included. *)
From Coq Require Import Reals Psatz Field Classical_Prop.
Local Open Scope R_scope.

(** If n sets have diameter at most e, their union misses an open
    subinterval of each interval longer than n*e. Either a short
    initial segment is already free, or a set meets that segment.
    In the latter case discard this set and shorten the interval. *)
Lemma finite_diameter_gap (n:nat) e (he:0<=e) :
  forall (P:nat->R->Prop) a b,
    (forall k,(k<n)%nat -> forall x y,P k x -> P k y -> x-y<=e) ->
    INR n*e<b-a ->
    exists u v,a<u /\ u<v /\ v<b /\
       forall t,u<t<v -> forall k,(k<n)%nat -> ~P k t.
Proof.
  induction n as [|n rec]; intros P a b diam margin.
  - cbn [INR] in margin. exists ((2*a+b)/3),((a+2*b)/3).
    split; [lra|]. split; [lra|]. split; [lra|]. intros t h k hk. lia.
  - rewrite S_INR in margin.
    set (h:=(b-a-(INR n+1)*e)/2).
    pose proof (pos_INR n) as np.
    assert (slack:0<h /\ a+h<b /\ INR n*e<b-(a+h+e)) by
       (unfold h;repeat split;nra).
    destruct (classic (exists k t,(k<S n)%nat /\ a<t<a+h /\ P k t))
      as [[i [x [hi [hx hpx]]]]|empty].
    + set (Q:=fun (k:nat) => if Nat.eq_dec k i then P n else P k).
      assert (dq:forall k,(k<n)%nat -> forall x y,Q k x->Q k y->x-y<=e).
      { intros k hk. unfold Q. destruct Nat.eq_dec; apply diam; lia. }
      destruct (rec Q (a+h+e) b dq (proj2 (proj2 slack)))
          as [u [v [hu [uv [vb skip]]]]].
      exists u,v. split; [lra|]. split; [exact uv|]. split; [exact vb|].
      intros t ht k hk hpt.
      destruct (Nat.eq_dec k i) as [eq|ne].
      * subst k. specialize (diam i hi t x hpt hpx). lra.
      * destruct (Nat.eq_dec k n) as [->|kn].
        -- apply (skip t ht i ltac:(lia)). unfold Q. destruct Nat.eq_dec; [exact hpt|lia].
        -- apply (skip t ht k ltac:(lia)). unfold Q. destruct Nat.eq_dec; [lia|exact hpt].
    + exists (a+h/3),(a+2*h/3). split; [lra|]. split; [lra|]. split; [lra|].
      intros t ht k hk hpt. apply empty. exists k,t. split; [exact hk|]. split; [lra|exact hpt].
Qed.

(** A point on the right boundary belongs to the last cell. *)
Lemma equal_grid_cell (n:nat) (w x:R) (hn:(0<n)%nat) (hw:0<w)
    (hx:0<=x<=INR n*w) :
    exists k,(k<n)%nat /\ INR k*w<=x<=INR (S k)*w.
Proof.
  induction n as [|n rec]; [lia|].
  destruct (Rle_dec (INR n*w) x) as [hi|hi].
  - exists n. split; [lia|lra].
  - assert (nn:(0<n)%nat).
    { destruct n; [cbn [INR] in hi; lra|lia]. }
    destruct (rec nn ltac:(lra)) as [k [hk hr]].
    exists k. split; [lia|assumption].
Qed.

Lemma critical_oscillation f df l r
    (hd:forall x,l<=x<=r -> derivable_pt_lim f x (df x))
    (e delta w:R) (he:0<e) (hw:0<w<delta)
    (unif:forall x y,l<=x<=r -> l<=y<=r -> Rabs(x-y)<delta -> Rabs(df x-df y)<e)
    x y (hx:l<=x<=r) (hy:l<=y<=r) (dx:df x=0) (dy:df y=0)
    (hclose:-w<=x-y<=w) : f x-f y<=e*w.
Proof.
  destruct (Rtotal_order x y) as [lt|[eq|gt]].
  - destruct (MVT_cor2 f df x y lt (fun t h=>hd t ltac:(lra))) as [t [id ht]].
    pose proof (unif t x ltac:(lra) hx ltac:(apply Rabs_def1;lra)) as small.
    rewrite dx,Rminus_0_r in small. apply Rabs_def2 in small. nra.
  - subst y. nra.
  - destruct (MVT_cor2 f df y x gt (fun t h=>hd t ltac:(lra))) as [t [id ht]].
    pose proof (unif t y ltac:(lra) hy ltac:(apply Rabs_def1;lra)) as small.
    rewrite dy,Rminus_0_r in small. apply Rabs_def2 in small. nra.
Qed.

(** For a desired image interval (a,b), choose a mesh so fine that
    each cell containing a critical point has derivative oscillation
    below (b-a)/(2*(r-l)). The sum of the critical image diameters
    is at most half the available interval. *)
Theorem regular_subinterval f df l r (hl:l<r)
    (hd:forall x,l<=x<=r -> derivable_pt_lim f x (df x))
    (hc:forall x,l<=x<=r -> continuity_pt df x) a b (hab:a<b) :
    exists u v, a<u /\ u<v /\ v<b /\
      forall t,u<t<v -> forall x,l<=x<=r -> f x=t -> df x<>0.
Proof.
  set (e:=(b-a)/(2*(r-l))).
  assert (pe:0<e) by (apply Rdiv_lt_0_compat;lra).
  destruct (Heine df _ (compact_P3 l r) hc (mkposreal _ pe)) as [[delta pd] uc].
  change (forall x y,l<=x<=r -> l<=y<=r -> Rabs(x-y)<delta -> Rabs(df x-df y)<e) in uc.
  destruct (archimed_cor1 (delta/(r-l)) ltac:(apply Rdiv_lt_0_compat;lra)) as [n [mesh hn]].
  pose proof (lt_0_INR n hn) as pn.
  set (w:=(r-l)* / INR n).
  assert (pw:0<w<delta).
  { unfold w. split; [apply Rmult_lt_0_compat; [lra|apply Rinv_0_lt_compat;lra]|].
    assert ((r-l)*(delta/(r-l))=delta) by (field;lra). nra. }
  assert (size:INR n*w=r-l) by (unfold w;field;lra).
  assert (slack:INR n*(e*w)<b-a).
  { replace (INR n*(e*w)) with (e*(INR n*w)) by ring. rewrite size.
    replace (e*(r-l)) with ((b-a)/2) by (unfold e;field;lra). lra. }
  set (P:=fun (k:nat) t=>exists x,l<=x<=r /\
      INR k*w<=x-l<=INR (S k)*w /\ df x=0 /\ f x=t).
  assert (diam:forall k,(k<n)%nat -> forall t u,P k t -> P k u -> t-u<=e*w).
  { intros k _ t u [x [hx [mx [dx <-]]]] [y [hy [my [dy <-]]]].
    rewrite S_INR in mx,my.
    apply (critical_oscillation _ _ _ _ hd e delta w pe pw uc x y hx hy dx dy). nra. }
  destruct (finite_diameter_gap n (e*w) ltac:(nra) P a b diam slack)
    as [u [v [hu [uv [vb free]]]]].
  exists u,v. split; [exact hu|]. split; [exact uv|]. split; [exact vb|].
  intros t ht x hx eq crit.
  destruct (equal_grid_cell n w (x-l) hn (proj1 pw) ltac:(lra)) as [k [hk mx]].
  apply (free t ht k hk). exists x. exact (conj hx (conj mx (conj crit eq))).
Qed.
