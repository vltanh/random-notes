import AnchoredHybrids.Model

namespace AnchoredHybridsDraft

open Finset

variable {I X V : Type*} [Fintype I] [Fintype X] [Fintype V]
  [DecidableEq I] [PartialOrder I] [DecidableLE I] [DecidableEq V]

theorem anchored_constraints_force_signatures
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) :
    (∀ x, ActualSignature g row (leaf x) = Augmented m x) ∧
    ∀ i, ActualSignature g row (row i) = Principal i := by
  sorry

theorem mixed_signature_has_hybrid
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) (s : Finset I) (hs : s ∈ MixedSignatures m) :
    ∃ v, Hybrid g v ∧ ActualSignature g row v = s := by
  sorry

theorem anchored_global_lower
    (m : X → Finset I) (g : DAG V) (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) :
    (MixedSignatures m).card ≤ HybridCount g := by
  sorry

theorem ancestor_forest_optimum
    (m : X → Finset I) (hf : ForestOrder I) (hu : ∀ x, Upward (m x))
    (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : Nat) (g : DAG (Fin n)) (row : I ↪ Fin n) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ RealizesAnchored m g row leaf ∧ HybridCount g = (MixedSignatures m).card := by
  sorry

theorem antichain_block_lower
    (m : X → Finset I) (ha : AllIncomparable I) (g : DAG V)
    (row : I ↪ V) (leaf : LeafLabel I X ↪ V)
    (h : RealizesAnchored m g row leaf) (hr : Rooted g) :
    BlockBudget m ≤ Level g := by
  sorry

theorem antichain_simultaneous_optimum
    (m : X → Finset I) (ha : AllIncomparable I) (hne : Nonempty (LeafLabel I X)) :
    ∃ (n : Nat) (g : DAG (Fin n)) (row : I ↪ Fin n) (leaf : LeafLabel I X ↪ Fin n),
      Rooted g ∧ RealizesAnchored m g row leaf ∧
        HybridCount g = (MixedSignatures m).card ∧ Level g = BlockBudget m := by
  sorry

end AnchoredHybridsDraft
