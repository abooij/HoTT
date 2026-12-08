(** * Directed-complete partial orders *)

From HoTT Require Import Basics Types TruncType Truncations.Core.
From HoTT.Classes.interfaces Require Import canonical_names orders.
From HoTT.Spaces Require Import Nat.Core.

(** We develop domain theory following de Jong and Escardó, "Domain theory in constructive and predicative univalent foundations" (CSL 2021), and its formalization in the [DomainTheory] directory of the TypeTopology library. Suprema are taken of families [x : I -> A] rather than of subsets of [A]. Without propositional resizing it matters which universe the index types [I] live in: for a universe [v], a _[v]-dcpo_ is a partial order in which every directed family indexed by a type in [Type@{v}] has a supremum. The carrier and the order may live in other universes. The universe parameters of [IsDcpo@{v u t s}] are the index universe [v], the universe [u] of the carrier, the universe [t] of the order, and a universe [s] containing the other three, in which the statements about directed families live. *)

(** ** Suprema and directed families *)

(** The universe parameters are [u] for the carrier, [t] for the order, [w] for the index type of a family, and [s], containing the other three, for the statements that a family is directed or has a given supremum. *)

Definition IsUpperBound@{u t w} {A : Type@{u}} {Ale : Le@{u t} A} {I : Type@{w}}
  (x : I -> A) (a : A)
  := forall i, x i ≤ a.

Section Sup.
  Universes u t w s.
  Constraint u <= s, t <= s, w <= s.
  Context {A : Type@{u}} {Ale : Le@{u t} A}.

  Definition IsSup {I : Type@{w}} (x : I -> A) (a : A)
    := prod@{s s} (IsUpperBound x a) (forall b, IsUpperBound x b -> a ≤ b).

  Definition IsSemidirected {I : Type@{w}} (x : I -> A)
    := forall i j,
      merely@{s} (sig@{w t} (fun k => prod@{t t} (x i ≤ x k) (x j ≤ x k))).

  Definition IsDirected {I : Type@{w}} (x : I -> A)
    := prod@{w s} (merely@{w} I) (IsSemidirected x).

End Sup.

(** Assuming [Funext], [IsSemidirected x] and [IsDirected x] are propositions, and if moreover [Ale] is a mere relation, then so are [IsUpperBound x a] and [IsSup x a]. Typeclass search finds these instances by unfolding the definitions, so we do not declare them separately. The two components of a proof of [IsSup x a] are accessed with [fst] and [snd]. *)

Section SupTheory.
  Context {A : Type} {Ale : Le A}.

  Definition path_issup `{!AntiSymmetric Ale} {I : Type} (x : I -> A) {a b : A}
    (p : IsSup x a) (q : IsSup x b)
    : a = b
    := antisymmetry Ale a b (snd p b (fst q)) (snd q a (fst p)).

  #[export] Instance ishprop_hassup `{Funext} `{!is_mere_relation A Ale}
    `{!AntiSymmetric Ale} {I : Type} (x : I -> A)
    : IsHProp {a : A & IsSup x a}.
  Proof.
    apply hprop_allpath.
    intros [a p] [b q].
    apply path_sigma_hprop.
    exact (path_issup x p q).
  Defined.

End SupTheory.

(** ** Dcpos *)

(** The suprema are given as structure, but by [ishprop_hassup] this is a property. *)
Class IsDcpo@{v u t s} {A : Type@{u}} (Ale : Le@{u t} A) := {
  isdcpo_partialorder :: PartialOrder Ale ;
  dcpo_hassup : forall (I : Type@{v}) (x : I -> A),
    IsDirected@{u t v s} x -> sig@{u s} (fun a => IsSup@{u t v s} x a)
}.

Arguments dcpo_hassup {A Ale _} I x _.

Section DcpoSup.
  Universes v u t s.
  Context {A : Type@{u}} {Ale : Le@{u t} A} `{!IsDcpo@{v u t s} Ale}.

  Definition dcpo_sup {I : Type@{v}} (x : I -> A) (d : IsDirected x) : A
    := (dcpo_hassup I x d).1.

  Definition issup_dcpo_sup {I : Type@{v}} (x : I -> A) (d : IsDirected x)
    : IsSup x (dcpo_sup x d)
    := (dcpo_hassup I x d).2.

  Definition path_dcpo_sup {I : Type@{v}} (x : I -> A) (d : IsDirected x)
    {s : A} (p : IsSup x s)
    : dcpo_sup x d = s
    := path_issup x (issup_dcpo_sup x d) p.

End DcpoSup.

(** ** Directed families *)

Section Directed.
  Context {A : Type} {Ale : Le A}.

  Definition isdirected_compose {B : Type} {Ble : Le B} (f : A -> B)
    `{!OrderPreserving f} {I : Type} (x : I -> A) (d : IsDirected x)
    : IsDirected (f o x).
  Proof.
    split.
    - exact (fst d).
    - intros i j.
      refine (Trunc_functor _ _ (snd d i j)).
      intros [k [p q]].
      exists k. split; apply (order_preserving f); assumption.
  Defined.

  Definition increasing_sequence_le `{!PreOrder Ale} (x : nat -> A)
    (c : forall n, x n ≤ x n.+1%nat) {n m : nat} (l : (n <= m)%nat)
    : x n ≤ x m.
  Proof.
    induction l as [|k l' IHl].
    - reflexivity.
    - exact (transitivity IHl (c k)).
  Defined.

  Definition isdirected_increasing_sequence `{!PreOrder Ale} (x : nat -> A)
    (c : forall n, x n ≤ x n.+1%nat)
    : IsDirected x.
  Proof.
    split.
    - exact (tr 0%nat).
    - intros n m.
      apply tr; exists (m + n)%nat.
      split.
      + exact (increasing_sequence_le x c (leq_add_l n m)).
      + exact (increasing_sequence_le x c (leq_add_r m n)).
  Defined.

End Directed.

(** ** Monotone and Scott continuous maps *)

(** Monotone maps are the [OrderPreserving] maps of [Classes.interfaces.orders]. *)

Class IsScottContinuous@{v u t s u' t' s'} {A : Type@{u}} {B : Type@{u'}}
  {Ale : Le@{u t} A} {Ble : Le@{u' t'} B} `{!IsDcpo@{v u t s} Ale} (f : A -> B)
  := scott_continuous : forall (I : Type@{v}) (x : I -> A) (d : IsDirected x),
      IsSup@{u' t' v s'} (f o x) (f (dcpo_sup x d)).

Arguments scott_continuous {A B Ale Ble _} f {_} I x d.

Section ScottContinuous.
  Universes v u t s u' t' s'.
  Context {A : Type@{u}} {B : Type@{u'}} {Ale : Le@{u t} A} {Ble : Le@{u' t'} B}
    `{!IsDcpo@{v u t s} Ale}.

  #[export] Instance ishprop_isscottcontinuous `{Funext}
    `{!is_mere_relation B Ble} (f : A -> B)
    : IsHProp (IsScottContinuous@{v u t s u' t' s'} f).
  Proof.
    unfold IsScottContinuous; exact _.
  Defined.

  Local Definition isdirected_bool_rec (x y : A) (p : x ≤ y)
    : IsDirected (Bool_rec A y x).
  Proof.
    split.
    - exact (tr true).
    - intros i j.
      apply tr; exists true.
      split; destruct i, j; first [exact p | reflexivity].
  Defined.

  Local Definition issup_bool_rec (x y : A) (p : x ≤ y)
    : IsSup (Bool_rec A y x) y.
  Proof.
    split.
    - intros [|]; [reflexivity | exact p].
    - intros t ub.
      exact (ub true).
  Defined.

  (** For [x ≤ y], [y] is the supremum of the directed family [Bool_rec A y x], which sends [true] to [y] and [false] to [x], so [f y] is the supremum of [f x] and [f y]. *)
  #[export] Instance orderpreserving_isscottcontinuous (f : A -> B)
    `{!IsScottContinuous@{v u t s u' t' s'} f}
    : OrderPreserving f.
  Proof.
    intros x y p.
    pose (d := isdirected_bool_rec x y p).
    exact (transport (fun z => f x ≤ f z)
             (path_dcpo_sup (Bool_rec A y x) d (issup_bool_rec x y p))
             (fst (scott_continuous f Bool (Bool_rec A y x) d) false)).
  Defined.

End ScottContinuous.

(** ** Pointed dcpos *)

Class IsPointedDcpo@{v u t s} {A : Type@{u}} (Ale : Le@{u t} A) `{Bottom A} := {
  ispointeddcpo_isdcpo :: IsDcpo@{v u t s} Ale ;
  bottom_least : forall x, ⊥ ≤ x
}.

Arguments bottom_least {A Ale _ _} x.

(** ** Subdcpos *)

Section Subdcpo.
  Universes v u t s.
  Context {A : Type@{u}} {Ale : Le@{u t} A} `{!IsDcpo@{v u t s} Ale}.

  Class IsSubdcpo (B : A -> HProp) :=
    issubdcpo : forall (I : Type@{v}) (x : I -> A) (d : IsDirected x),
      (forall i, B (x i)) -> B (dcpo_sup x d).

End Subdcpo.

Arguments IsSubdcpo {A} Ale {_} B.
Arguments issubdcpo {A Ale _} B {_} I x d _.

(** The order on [A] restricted to the subtype determined by [B]. *)
Definition subdcpo_le {A : Type} {Ale : Le A} (B : A -> HProp)
  : Le {a : A & B a}
  := fun a b => a.1 ≤ b.1.

(** The subtype determined by a subdcpo, with the restricted order, is a dcpo, and the inclusion is Scott continuous. *)
Section SubdcpoTheory.
  Universes v u t s.
  Context {A : Type@{u}} {Ale : Le@{u t} A} `{!IsDcpo@{v u t s} Ale}
    (B : A -> HProp) `{!IsSubdcpo Ale B}.

  (** A family in the subtype is directed precisely when its image in [A] is, and suprema of such families are computed in [A]. *)
  #[export] Instance isdcpo_subdcpo : IsDcpo (subdcpo_le B).
  Proof.
    snapply Build_IsDcpo.
    - snapply Build_PartialOrder.
      + exact _.
      + intros a b.
        change (IsHProp (a.1 ≤ b.1)).
        exact _.
      + split.
        * intros a.
          change (a.1 ≤ a.1).
          reflexivity.
        * intros a b c p q.
          change (a.1 ≤ b.1) in p; change (b.1 ≤ c.1) in q.
          change (a.1 ≤ c.1).
          exact (transitivity p q).
      + intros a b p q.
        apply path_sigma_hprop.
        exact (antisymmetry Ale a.1 b.1 p q).
    - intros I x d.
      exists (dcpo_sup (pr1 o x) d;
              issubdcpo B I (pr1 o x) d (fun i => (x i).2)).
      split.
      + exact (fst (issup_dcpo_sup (pr1 o x) d)).
      + intros b ub.
        exact (snd (issup_dcpo_sup (pr1 o x) d) b.1 ub).
  Defined.

  #[export] Instance isscottcontinuous_pr1_subdcpo
    : IsScottContinuous (Ale:=subdcpo_le B) (Ble:=Ale)
        (pr1 : {a : A & B a} -> A).
  Proof.
    intros I x d.
    exact (issup_dcpo_sup (pr1 o x) d).
  Defined.

End SubdcpoTheory.
