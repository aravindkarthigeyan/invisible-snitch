(** Global completion of a compact arc with any number of transverse
    earlier hits. One common parameter resolves all its singularities.
    Unstruck points retain regularity by noncontraction. A signed
    local chart gives a nonzero velocity at each inserted point. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export ArcTrace EarlierChart.
Local Open Scope R_scope.

Lemma power_path_smooth p T P l r q L U (param:ArcPower p T P l r q L U)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P)) :
    let B:=fun t=>P (q t) in forall n,Corder n (X B) /\ Corder n (Y B).
Proof.
  intros B n.
  pose proof (ap_smooth _ _ _ _ _ _ _ _ param n) as sm.
  pose proof (ap_interior _ _ _ _ _ _ _ _ param) as rng.
  exact (conj (corder_comp _ _ _ (proj1 (smooth n)) sm rng)
              (corder_comp _ _ _ (proj2 (smooth n)) sm rng)).
Qed.

Lemma power_path_hit p (hp:(2<=p)%nat) T P l r q L U
    (param:ArcPower p T P l r q L U)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P))
    t (ht:0<t<1) (caught:struck p T (P (q t))) :
    let Q:=fun x=>arc_output p T (P (q x)) in
      (exists d,0<d /\ forall n,path_extension n Q t d) /\
      (exists u v,Velocity Q t u v /\ 0<u*u+v*v).
Proof.
  intro Q.
  destruct (ap_hit _ _ _ _ _ _ _ _ param t ht caught)
    as (_ & pos & late & g & sg & nz & form).
  set (B:=fun x=>P (q x)).
  apply (earlier_local p hp T B Q t ht (power_path_smooth _ _ _ _ _ _ _ _ param smooth)
           pos late g sg nz form).
  - exact (arc_output_hit _ _ _ caught).
  - intros u _ nonzero. apply arc_output_live.
    intro hit. exact (nonzero (proj1 hit)).
Qed.

Theorem power_output_smooth p (hp:(2<=p)%nat) T (ht:0<=T) P l r q L U
    (param:ArcPower p T P l r q L U)
    (smooth:forall n,Corder n (X P) /\ Corder n (Y P)) :
    let Q:=fun t=>arc_output p T (P (q t)) in
      forall n,Corder n (X Q) /\ Corder n (Y Q).
Proof.
  intros Q n. apply path_extension_smooth. intros a ha.
  destruct (arc_struck_dec p T (P (q a))) as [caught|safe].
  - destruct (proj1 (power_path_hit p hp T P l r q L U param smooth a ha caught))
      as (d & pos & ext). exists d. split; [exact pos|exact (ext n)].
  - destruct (arc_output_local p hp T ht (fun t=>P (q t))
               (power_path_smooth _ _ _ _ _ _ _ _ param smooth) a ha safe)
      as (d & pos & ext). exists d. split; [exact pos|exact (ext n)].
Qed.

Theorem arc_complete p (hp:(2<=p)%nat) T (ht:0<=T)
    C (stage:CompletedStage p T C) (A:Family) (sub:forall z,A z -> C z)
    P l r (hl:0<l) (lr:l<r) (hr:r<1) (reg:RegularParam l r P) (arc:IsArc l r P)
    (trace:forall z,A z <-> exists t,l<=t<=r /\ z=P t)
    (hit:forall t,l<=t<=r -> struck p T (P t) ->
      l<t<r /\ 0<X P t /\ cutTime p (X P t)<T /\
      exists d,derivable_pt_lim (Y P) t d /\ d<>0) :
  exists (Q:Path) L R0,0<L /\ L<R0 /\ R0<1 /\
      RegularParam L R0 Q /\ IsArc L R0 Q /\
      (forall z,completedFront p T A z <-> exists t,L<=t<=R0 /\ z=Q t).
Proof.
  destruct (arc_parameters p hp T ht P l r hl lr hr reg hit) as (q & L & U & param).
  destruct (ap_bounds _ _ _ _ _ _ _ _ param) as (pos & span & endpt).
  exists (fun t=>arc_output p T (P (q t))),L,U. split; [exact pos|].
  split;[exact span|]. split;[exact endpt|].
  split.
  - pose proof (power_output_smooth p hp T ht P l r q L U param (proj1 reg)) as sm.
    split; [exact sm|]. intros t rng.
    destruct (arc_struck_dec p T (P (q t))) as [caught|safe].
    + exact (proj2 (power_path_hit p hp T P l r q L U param (proj1 reg)
               t ltac:(lra) caught)).
    + exact (arc_output_velocity p hp T C stage A sub P l r reg trace hit
               q L U param sm t rng safe).
  - split.
    + exact (arc_output_injection p hp T C stage A sub P l r arc trace hit q L U param).
    + exact (arc_output_trace p hp T A P l r trace hit q L U param).
Qed.
