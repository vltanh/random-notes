import Mathlib

namespace BudgetedCacheDraft

open Finset
open scoped BigOperators

structure Span where
  start : ℕ
  stop : ℕ
  saving : ℕ
deriving DecidableEq

def Alive (span : Span) (t : ℕ) : Prop := span.start ≤ t ∧ t < span.stop

instance (span : Span) (t : ℕ) : Decidable (Alive span t) :=
  inferInstanceAs (Decidable (span.start ≤ t ∧ t < span.stop))

def Occupancy {Item : Type*} [DecidableEq Item]
    (interval : Item → Span) (chosen : Finset Item) (time : ℕ) : ℕ :=
  (chosen.filter fun i => Alive (interval i) time).card

def Fits {Item : Type*} [DecidableEq Item]
    (interval : Item → Span) (chosen : Finset Item) (capacity : ℕ) : Prop :=
  ∀ time, Occupancy interval chosen time ≤ capacity

def Compatible (a b : Span) : Prop :=
  a.stop ≤ b.start ∨ b.stop ≤ a.start

def Saved {Item : Type*} (interval : Item → Span) (chosen : Finset Item) : ℕ :=
  ∑ i ∈ chosen, (interval i).saving

def Work {Item : Type*} (baseline : ℕ) (interval : Item → Span)
    (chosen : Finset Item) : ℕ :=
  baseline - Saved interval chosen

def liveAfter {Key Pair : Type*} [DecidableEq Key]
    (projection : Pair → Key) (order : List Pair) (time : ℕ) : Finset Key :=
  ((order.take time).map projection).toFinset ∩ ((order.drop time).map projection).toFinset

def archivedAfter {Key Pair : Type*} [DecidableEq Key]
    (projection : Pair → Key) (order : List Pair) (time : ℕ) : Finset Key :=
  match (order.take time).getLast? with
  | none => liveAfter projection order time
  | some active => (liveAfter projection order time).erase (projection active)

def gridOrder (d : ℕ) : List (Fin d × Fin d) :=
  (List.finRange d).flatMap (fun i => (List.finRange d).map (fun j => (i, j)))

def Hamming {Taxon : Type*} [Fintype Taxon] (a b : Taxon → Bool) : ℕ :=
  (univ.filter fun i => a i ≠ b i).card

def GridDistance {Taxon : Type*} [Fintype Taxon]
    (a b : (Taxon → Bool) × (Taxon → Bool)) : ℕ :=
  Hamming a.1 b.1 + Hamming a.2 b.2

end BudgetedCacheDraft
