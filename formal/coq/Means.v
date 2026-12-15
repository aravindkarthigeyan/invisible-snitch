(** Factor the inverse transform into p successive weighted averages.
    avgs j k uses rates j+1 through j+k. *)
From Coq Require Import Reals Psatz.
From Snitch Require Export Average.
Open Scope R_scope.

Fixpoint avgs (j k:nat) (h:Field) : Field :=
  match k with
  | O => h
  | S l => avg j (avgs (S j) l h)
  end.

Lemma avgs_joint j k h (hh:JC h) : JC (avgs j k h).
Proof.
  revert j. induction k; intro j; [exact hh|]. cbn [avgs]. apply avg_joint, IHk.
Qed.

Lemma avgs_gx j k h (hh:GX h) : GX (avgs j k h).
Proof.
  revert j. induction k; intro j; [exact hh|]. cbn [avgs]. apply avg_gx, IHk.
Qed.

Lemma avgs_time j k h (hx:GX h) (ht:GT h) : GT (avgs j k h).
Proof.
  revert j. induction k; intro j; [exact ht|]. cbn [avgs].
  apply avg_time; [apply avgs_gx; exact hx|apply IHk].
Qed.

Lemma avgs_diag j k h (hh:JC h) a : avgs j k h a a = h a a.
Proof.
  revert j. induction k; intro j; [reflexivity|]. cbn [avgs].
  rewrite avg_diag; [apply IHk|now apply avgs_joint].
Qed.

Lemma avgs_reg j k h m (hh:Reg m h) : Reg m (avgs j k h).
Proof.
  revert j. induction k; intro j; [exact hh|]. cbn [avgs]. apply avg_reg, IHk.
Qed.

Lemma avgs_close j k f g e (hf:JC f) (hg:JC g) (hc:Close e f g) :
    Close e (avgs j k f) (avgs j k g).
Proof.
  revert j. induction k; intro j; [exact hc|]. cbn [avgs].
  apply avg_near; [now apply avgs_joint|now apply avgs_joint|apply IHk].
Qed.
