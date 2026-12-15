(** Generic slopes shared by a finite family. Choose narrower open
    intervals component by component so the final interval still
    satisfies every earlier transversality condition. *)
From Coq Require Import Reals Psatz List Classical_Prop.
From Snitch Require Export RayFinite RaySlope.
Local Open Scope R_scope.

(** A finite cover can be trimmed to an exact enumeration with no
    repetitions. No effective decidability of curve membership is used. *)
Lemma trim_cover (D:Family) (L:list Point) :
   exists K:list Point, NoDup K /\ forall z, In z K <-> In z L /\ D z.
Proof.
  induction L as [|z L ih].
  - exists nil. split; [constructor|]. intro y. simpl. tauto.
  - destruct ih as [K [nd ex]].
    destruct (classic (D z /\ ~In z K)) as [[dz out]|skip].
    + exists (z::K). split; [now constructor|].
      intro y. simpl. rewrite ex. split.
      * intros [<-|[h dy]]; auto.
      * intros [[<-|h] dy]; auto.
    + exists K. split; [exact nd|]. intro y. simpl. split.
      * rewrite ex. tauto.
      * intros [[<-|h] dy]; [apply NNPP;tauto|apply ex;tauto].
Qed.

Theorem crossings_exact t C (h:GoodFamily t C) :
   exists L:list Point, NoDup L /\ forall z,In z L <-> C z /\ OnRay t z.
Proof.
  destruct (finite_crossings _ _ h) as [L cover].
  destruct (trim_cover (fun z=>C z /\ OnRay t z) L) as [K [nd ex]].
  exists K. split; [exact nd|]. intro z. rewrite ex. specialize (cover z). tauto.
Qed.

(** One choice of charts and decomposition for all slopes in (u,v). *)
Inductive CommonRays (u v:R) : Family -> Prop :=
| empty_rays : forall C:Family, (forall z,~C z) -> CommonRays u v C
| add_rays : forall (A B C:Family) (P:Path) (l r:R),
    0<l -> l<r -> r<1 -> RegularParam l r P -> (IsArc l r P \/ IsLoop l r P) ->
    (forall z,A z <-> exists x,l<=x<=r /\ z=P x) ->
    (forall t,u<t<v -> ~OnRay t (P l) /\ ~OnRay t (P r) /\
      (forall x,l<=x<=r -> OnRay t (P x) ->
          exists dx dy,Velocity P x dx dy /\ dy-t*dx<>0)) ->
    ~A origin -> CommonRays u v B -> (forall z,A z -> ~B z) ->
    (forall z,C z <-> A z \/ B z) -> CommonRays u v C.

Lemma common_good u v C (h:CommonRays u v C) t (ht:u<t<v) : GoodFamily t C.
Proof.
  induction h as [C no|A B C P l r hl hlt hr reg kind im tr ho hb ih disj un].
  - apply empty_good. exact no.
  - apply (add_good t A B C); try assumption.
    exists P,l,r. exact (conj hl (conj hlt (conj hr (conj reg (conj kind (conj im (tr t ht))))))).
Qed.

Theorem generic_common C (hc:FamilyOfCurves C) a b (hab:a<b) :
    exists u v,a<u /\ u<v /\ v<b /\ CommonRays u v C.
Proof.
  revert a b hab. induction hc as [C no|A B C hA ho hB ih disj un]; intros a b hab.
  - exists ((2*a+b)/3),((a+2*b)/3). split; [lra|]. split; [lra|].
    split; [lra|]. apply empty_rays. exact no.
  - destruct hA as [P [l [r [hl [hlt [hr [reg [kind im]]]]]]]].
    assert (avoid:forall x,l<=x<=r -> P x<>origin).
    { intros x hx eq. apply ho,im. exists x. auto. }
    destruct (generic_chart P l r hl hlt hr reg avoid a b hab)
      as [s [t [left [st [right tr]]]]].
    destruct (ih s t st) as [u [v [su [uv [vt tail]]]]].
    exists u,v. split; [lra|]. split; [exact uv|]. split; [lra|].
    apply (add_rays u v A B C P l r); try assumption.
    intros q hq. apply tr. lra.
Qed.

Theorem generic_family C (hc:FamilyOfCurves C) a b (hab:a<b) :
    exists u v,a<u /\ u<v /\ v<b /\ forall t,u<t<v -> GoodFamily t C.
Proof.
  destruct (generic_common _ hc _ _ hab) as [u [v [l [m [r all]]]]].
  exists u,v. exact (conj l (conj m (conj r (common_good u v C all)))).
Qed.

(** If a distinguished subfamily meets every ray of an open slope
    interval, we can choose a ray that is regular for the whole family
    and a first intersection with just the distinguished subfamily. *)
Theorem generic_first_crossing C (hc:FamilyOfCurves C)
    (D:Family) (sub:forall z,D z -> C z) a b (hab:a<b)
    (meet:forall t,a<t<b -> exists z,D z /\ OnRay t z) :
    exists t,a<t<b /\ GoodFamily t C /\
      exists z,D z /\ OnRay t z /\
        forall y,D y -> OnRay t y -> fst z<=fst y /\ (fst z=fst y -> z=y).
Proof.
  destruct (generic_family _ hc a b hab) as [u [v [l [m [r all]]]]].
  set (t:=(u+v)/2).
  assert (ok:a<t<b) by (unfold t;lra).
  pose proof (all t ltac:(unfold t;lra)) as good.
  exists t. split; [exact ok|]. split; [exact good|].
  exact (nearest_forward_crossing t C good D sub (meet t ok)).
Qed.
