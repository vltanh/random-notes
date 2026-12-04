import Mathlib

namespace RegularizationDraft

open Finset

def PairMask (Leaf : Type*) [DecidableEq Leaf] := {p : Finset Leaf // p.card = 2}

def MaskTable (Leaf : Type*) [DecidableEq Leaf] :=
  PairMask Leaf → Option (Finset Leaf)

def Anchored {Leaf : Type*} [DecidableEq Leaf] (table : MaskTable Leaf) : Prop :=
  ∀ pair mask, table pair = some mask → pair.val ⊆ mask

def Obeys {Leaf : Type*} [DecidableEq Leaf] (table : MaskTable Leaf)
    (target : Finset Leaf) : Prop :=
  ∀ pair mask, table pair = some mask → pair.val ⊆ target → mask ⊆ target

def Closed {Leaf : Type*} [DecidableEq Leaf] (table : MaskTable Leaf) : Prop :=
  Anchored table ∧ ∀ pair mask, table pair = some mask → Obeys table mask

def Sparse {Leaf : Type*} [DecidableEq Leaf] (table : MaskTable Leaf)
    (p q : PairMask Leaf) : Prop :=
  (p.val ∩ q.val).card = 1 ∧
    ∃ a b, table p = some a ∧ table q = some b ∧ p.val ⊆ b

def ClusterFamily {Leaf : Type*} [DecidableEq Leaf] (table : MaskTable Leaf) :
    Set (Finset Leaf) :=
  {mask | (∃ x : Leaf, mask = {x}) ∨ ∃ pair, table pair = some mask}

noncomputable def CloseWith {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (obeys : Finset Leaf → Prop) (seed : Finset Leaf) : Finset Leaf := by
  classical
  exact univ.filter (fun x => ∀ target, seed ⊆ target → obeys target → x ∈ target)

def Enable {Leaf : Type*} [DecidableEq Leaf] (table : MaskTable Leaf)
    (premise : PairMask Leaf) (x : Leaf) (target : Finset Leaf) : Prop :=
  Obeys table target ∧ (premise.val ⊆ target → x ∈ target)

def SameSupport {Leaf : Type*} [DecidableEq Leaf] (first second : MaskTable Leaf) : Prop :=
  ∀ p, (∃ row, first p = some row) ↔ ∃ row, second p = some row


def ExactView {Leaf : Type*} [DecidableEq Leaf]
    (view : PairMask Leaf → PairMask Leaf → Prop) (table : MaskTable Leaf) : Prop :=
  Closed table ∧ ∀ p q, Sparse table p q ↔ view p q

def AddSupport {Leaf : Type*} [DecidableEq Leaf]
    (table : MaskTable Leaf) (p : PairMask Leaf) : MaskTable Leaf :=
  fun q => if q = p then some p.val else table q

noncomputable def Expand {Leaf : Type*} [Fintype Leaf] [DecidableEq Leaf]
    (table : MaskTable Leaf) (p : PairMask Leaf) (x : Leaf) : MaskTable Leaf :=
  fun q => (table q).map (CloseWith (Enable table p x))

end RegularizationDraft
