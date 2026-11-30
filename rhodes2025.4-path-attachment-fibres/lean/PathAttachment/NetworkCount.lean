module

public import Mathlib

@[expose] public section

noncomputable section

namespace PathAttachment

/-! Actual finite directed-graph degree counts and a literal acyclic binary
ladder. This file is a source-reviewed draft; it has not been compiled. -/

inductive VertexRole where
  | source
  | branch
  | hybrid
  | sink
  deriving DecidableEq

noncomputable def inDegree {V : Type*} [Fintype V]
    (arc : V → V → Prop) (v : V) : ℕ := by
  classical
  exact ∑ u, if arc u v then 1 else 0

noncomputable def outDegree {V : Type*} [Fintype V]
    (arc : V → V → Prop) (v : V) : ℕ := by
  classical
  exact ∑ u, if arc v u then 1 else 0

noncomputable def roleCount {V : Type*} [Fintype V]
    (role : V → VertexRole) (r : VertexRole) : ℕ := by
  classical
  exact ∑ v, if role v = r then 1 else 0

def requiredIn : VertexRole → ℕ
  | .source => 0
  | .branch => 1
  | .hybrid => 2
  | .sink => 1

def requiredOut : VertexRole → ℕ
  | .source => 1
  | .branch => 2
  | .hybrid => 1
  | .sink => 0

def BinaryDegrees {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole) : Prop :=
  ∀ v, inDegree arc v = requiredIn (role v) ∧
       outDegree arc v = requiredOut (role v)

theorem degree_sum_balance {V : Type*} [Fintype V]
    (arc : V → V → Prop) :
    ∑ v, inDegree arc v = ∑ v, outDegree arc v := by
  classical
  simp only [inDegree, outDegree]
  exact Finset.sum_comm

theorem binary_degree_count {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole)
    (h : BinaryDegrees arc role) :
    roleCount role .hybrid + roleCount role .sink =
      roleCount role .source + roleCount role .branch := by
  classical
  have hv (v : V) :
      outDegree arc v + (if role v = .hybrid then 1 else 0) +
          (if role v = .sink then 1 else 0) =
      inDegree arc v + (if role v = .source then 1 else 0) +
          (if role v = .branch then 1 else 0) := by
    rw [(h v).1, (h v).2]
    cases role v <;> decide
  have hs :
      (∑ v, outDegree arc v + (if role v = .hybrid then 1 else 0) +
        (if role v = .sink then 1 else 0)) =
      ∑ v, inDegree arc v + (if role v = .source then 1 else 0) +
        (if role v = .branch then 1 else 0) :=
    Finset.sum_congr rfl (fun v _ => hv v)
  simp only [Finset.sum_add_distrib] at hs
  have hb := degree_sum_balance arc
  change (∑ v, outDegree arc v) + roleCount role .hybrid +
      roleCount role .sink =
    (∑ v, inDegree arc v) + roleCount role .source +
      roleCount role .branch at hs
  omega

/-- Every binary off-backbone graph with k boundary sources and one leaf has
exactly k-1+b reticulations, where b is its number of ordinary branching nodes.
The double-counting result does not need acyclicity. -/
theorem one_sink_reticulation_count {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole)
    (h : BinaryDegrees arc role) (hone : roleCount role .sink = 1)
    (hsource : 0 < roleCount role .source) :
    roleCount role .hybrid = roleCount role .source - 1 +
      roleCount role .branch := by
  have hc := binary_degree_count arc role h
  omega

theorem one_sink_reticulation_lower {V : Type*} [Fintype V]
    (arc : V → V → Prop) (role : V → VertexRole)
    (h : BinaryDegrees arc role) (hone : roleCount role .sink = 1) :
    roleCount role .source - 1 ≤ roleCount role .hybrid := by
  have hc := binary_degree_count arc role h
  omega

theorem inDegree_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Prop) (v : V) (s : Finset V)
    (hs : ∀ u, arc u v ↔ u ∈ s) : inDegree arc v = s.card := by
  classical
  unfold inDegree
  simp_rw [hs]
  simp

theorem outDegree_eq_card {V : Type*} [Fintype V] [DecidableEq V]
    (arc : V → V → Prop) (v : V) (s : Finset V)
    (hs : ∀ u, arc v u ↔ u ∈ s) : outDegree arc v = s.card := by
  classical
  unfold outDegree
  simp_rw [hs]
  simp

/- Sources have labels 0,...,k-1; hybrids have labels k,...,2k-2;
the single leaf has label 2k-1. For k=1 the graph is the single arc 0→1. -/
def ladderNatArc (k u v : ℕ) : Prop :=
  (u < k ∧ v = k + (u - 1)) ∨
    (k ≤ u ∧ u + 1 < 2 * k ∧ v = u + 1)

def ladderArc (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  ladderNatArc k u.val v.val

def ladderRole (k : ℕ) (v : Fin (2 * k)) : VertexRole :=
  if v.val < k then .source
  else if v.val + 1 < 2 * k then .hybrid else .sink

theorem ladderNatArc_strict {k u v : ℕ}
    (h : ladderNatArc k u v) : u < v := by
  unfold ladderNatArc at h
  omega

theorem ladderNatArc_bounded {k u v : ℕ} (hk : 0 < k)
    (h : ladderNatArc k u v) : u < 2 * k ∧ v < 2 * k := by
  unfold ladderNatArc at h
  omega

theorem ladder_source_predecessors {k u v : ℕ} (hv : v < k) :
    ¬ ladderNatArc k u v := by
  unfold ladderNatArc
  omega

theorem ladder_first_predecessors {k u : ℕ} (hk : 2 ≤ k) :
    ladderNatArc k u k ↔ u = 0 ∨ u = 1 := by
  unfold ladderNatArc
  omega

theorem ladder_later_predecessors {k u v : ℕ}
    (hv₁ : k < v) (hv₂ : v + 1 < 2 * k) :
    ladderNatArc k u v ↔ u = v - k + 1 ∨ u = v - 1 := by
  unfold ladderNatArc
  omega

theorem ladder_sink_predecessors {k u : ℕ} (hk : 0 < k) :
    ladderNatArc k u (2 * k - 1) ↔ u = 2 * k - 2 := by
  unfold ladderNatArc
  omega

theorem ladder_source_successor {k u v : ℕ} (hu : u < k) :
    ladderNatArc k u v ↔ v = k + (u - 1) := by
  unfold ladderNatArc
  omega

theorem ladder_hybrid_successor {k u v : ℕ}
    (hu₁ : k ≤ u) (hu₂ : u + 1 < 2 * k) :
    ladderNatArc k u v ↔ v = u + 1 := by
  unfold ladderNatArc
  omega

theorem ladder_sink_successors {k v : ℕ} (hk : 0 < k) :
    ¬ ladderNatArc k (2 * k - 1) v := by
  unfold ladderNatArc
  omega

theorem ladder_binary_degrees (k : ℕ) (hk : 0 < k) :
    BinaryDegrees (ladderArc k) (ladderRole k) := by
  classical
  intro v
  have hvbound := v.isLt
  by_cases hv₁ : v.val < k
  · have hin : inDegree (ladderArc k) v = 0 := by
      rw [inDegree_eq_card (ladderArc k) v ∅]
      · simp
      · intro u
        simp only [Finset.not_mem_empty, iff_false, ladderArc]
        exact ladder_source_predecessors hv₁
    let t : Fin (2 * k) := ⟨k + (v.val - 1), by omega⟩
    have hout : outDegree (ladderArc k) v = 1 := by
      rw [outDegree_eq_card (ladderArc k) v {t}]
      · simp
      · intro u
        simp only [ladderArc, Finset.mem_singleton, Fin.ext_iff]
        exact ladder_source_successor hv₁
    simpa [ladderRole, hv₁, requiredIn, requiredOut] using And.intro hin hout
  · by_cases hv₂ : v.val + 1 < 2 * k
    · have hin : inDegree (ladderArc k) v = 2 := by
        by_cases heq : v.val = k
        · have hk₂ : 2 ≤ k := by omega
          let a : Fin (2 * k) := ⟨0, by omega⟩
          let b : Fin (2 * k) := ⟨1, by omega⟩
          have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
          rw [inDegree_eq_card (ladderArc k) v {a, b}]
          · simp [hab]
          · intro u
            simp only [ladderArc, heq, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
            exact ladder_first_predecessors hk₂
        · have hvgt : k < v.val := by omega
          let a : Fin (2 * k) := ⟨v.val - k + 1, by omega⟩
          let b : Fin (2 * k) := ⟨v.val - 1, by omega⟩
          have hab : a ≠ b := by
            intro h
            have h' := congrArg Fin.val h
            change v.val - k + 1 = v.val - 1 at h'
            omega
          rw [inDegree_eq_card (ladderArc k) v {a, b}]
          · simp [hab]
          · intro u
            simp only [ladderArc, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
            exact ladder_later_predecessors hvgt hv₂
      let t : Fin (2 * k) := ⟨v.val + 1, hv₂⟩
      have hout : outDegree (ladderArc k) v = 1 := by
        rw [outDegree_eq_card (ladderArc k) v {t}]
        · simp
        · intro u
          simp only [ladderArc, Finset.mem_singleton, Fin.ext_iff]
          exact ladder_hybrid_successor (by omega) hv₂
      simpa [ladderRole, hv₁, hv₂, requiredIn, requiredOut] using And.intro hin hout
    · have heq : v.val = 2 * k - 1 := by omega
      let a : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
      have hin : inDegree (ladderArc k) v = 1 := by
        rw [inDegree_eq_card (ladderArc k) v {a}]
        · simp
        · intro u
          simp only [ladderArc, heq, Finset.mem_singleton, Fin.ext_iff]
          exact ladder_sink_predecessors hk
      have hout : outDegree (ladderArc k) v = 0 := by
        rw [outDegree_eq_card (ladderArc k) v ∅]
        · simp
        · intro u
          simp only [ladderArc, heq, Finset.not_mem_empty, iff_false]
          exact ladder_sink_successors hk
      simpa [ladderRole, hv₁, hv₂, requiredIn, requiredOut] using And.intro hin hout

theorem ladder_path_strict {k : ℕ} {u v : Fin (2 * k)}
    (h : Relation.TransGen (ladderArc k) u v) : u.val < v.val := by
  induction h with
  | single h => exact ladderNatArc_strict h
  | tail _ h ih => exact lt_trans ih (ladderNatArc_strict h)

theorem ladder_acyclic (k : ℕ) (v : Fin (2 * k)) :
    ¬ Relation.TransGen (ladderArc k) v v := by
  intro h
  exact (lt_irrefl v.val) (ladder_path_strict h)

theorem ladder_source_count (k : ℕ) :
    roleCount (ladderRole k) .source = k := by
  classical
  have hp (v : Fin (2 * k)) : ladderRole k v = .source ↔ v.val < k := by
    unfold ladderRole
    split_ifs <;> simp_all
  unfold roleCount
  simp_rw [hp]
  calc
    (∑ v : Fin (2 * k), if v.val < k then 1 else 0) =
        Fintype.card {v : Fin (2 * k) // v.val < k} := by
      rw [Fintype.card_subtype]
      simp
    _ = k := Fintype.card_fin_lt_of_le (by omega)

theorem ladder_branch_count (k : ℕ) :
    roleCount (ladderRole k) .branch = 0 := by
  classical
  have hp (v : Fin (2 * k)) : ladderRole k v ≠ .branch := by
    unfold ladderRole
    split_ifs <;> decide
  simp [roleCount, hp]

theorem ladder_sink_count (k : ℕ) (hk : 0 < k) :
    roleCount (ladderRole k) .sink = 1 := by
  classical
  let v : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hp (u : Fin (2 * k)) : ladderRole k u = .sink ↔ u = v := by
    have hubound := u.isLt
    simp only [ladderRole, Fin.ext_iff]
    change (if u.val < k then VertexRole.source
      else if u.val + 1 < 2 * k then VertexRole.hybrid else VertexRole.sink) =
        VertexRole.sink ↔ u.val = 2 * k - 1
    split_ifs <;> simp_all <;> omega
  unfold roleCount
  simp_rw [hp]
  simp

theorem ladder_reticulation_count (k : ℕ) (hk : 0 < k) :
    roleCount (ladderRole k) .hybrid = k - 1 := by
  have h := binary_degree_count (ladderArc k) (ladderRole k)
    (ladder_binary_degrees k hk)
  rw [ladder_source_count, ladder_branch_count, ladder_sink_count k hk] at h
  omega

end PathAttachment
