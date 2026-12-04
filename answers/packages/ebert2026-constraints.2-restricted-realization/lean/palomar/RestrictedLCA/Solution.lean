import RestrictedLCA.Defs

namespace RestrictedLCAChallenge
open RestrictedLCA

/-- The merge rule and local root test agree, with internal rows deferred. -/
theorem root_rules_iff {X B : Type} [DecidableEq B] (part : X → B)
    (p q : X × X) (kind : Kind) :
    closedUnderRule part p q kind ↔ rootOK kind (atRoot part p q) := by
  sorry

/-- At a binary anchor the two copies occupy the same exclusive child. -/
theorem anchor_sides (a b c : Finset Bool) (ha : a.Nonempty) (hb : b.Nonempty)
    (hc : c.Nonempty) (hac : Disjoint a c) (hbc : Disjoint b c) :
    ∃ t : Bool, a = {t} ∧ b = {t} ∧ c = {!t} := by
  sorry

/-- Encoding an exactly-one clause by two binary-branch equalities. -/
theorem exact_one_gadget (a b c : Bool) :
    (∃ z, boolEquality a b z false ∧ boolEquality z c true false) ↔
      bit a + bit b + bit c = 1 := by
  sorry

/-- The selector instance is always feasible and forces d precisely on no-inputs. -/
theorem selector_forced (C : List Clause) :
    (∃ value, SelectorModel C true value) ∧
    ((∀ d value, SelectorModel C d value → d = true) ↔
      ¬ ∃ value, ∀ c ∈ C, clauseSum value c = 1) := by
  sorry

end RestrictedLCAChallenge
