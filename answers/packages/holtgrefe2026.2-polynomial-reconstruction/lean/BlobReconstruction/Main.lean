import BlobReconstruction.Defs

namespace BlobReconstruction

/-- Section 2. A largest restriction retains all reticulations once one candidate
    triple contains a crucial set. Strict loss excludes all noncrucial seeds. -/
theorem maximum_triple_is_crucial {α : Type*} [DecidableEq α]
    (triples : Finset (Finset α)) (count : Finset α → ℕ) (full : ℕ)
    (crucial : Finset α → Prop) (seed : Finset α)
    (hseed : seed ∈ triples)
    (hmax : ∀ t ∈ triples, count t ≤ count seed)
    (hfull : ∃ t ∈ triples, count t = full)
    (hloss : ∀ t ∈ triples, ¬ crucial t → count t < full) :
    crucial seed := by
  sorry

/-- Lemma 2. A new subdivision vertex permits precisely the two local
    orientation patterns used for inverse leaf deletion. -/
theorem suppress_inserted_leaf (edges : Finset Edge) (atEdge : Edge) (w x : ℕ)
    (hin : atEdge ∈ edges)
    (hfresh : ∀ e ∈ edges, match e with
      | .undirected a b => w ≠ a ∧ w ≠ b ∧ x ≠ a ∧ x ≠ b
      | .arc a b => w ≠ a ∧ w ≠ b ∧ x ≠ a ∧ x ≠ b)
    (hnew : w ≠ x) :
    suppressInsertion (insertedEdges edges atEdge w x) atEdge w x = edges := by
  sorry

/-- Section 2. The encoding theorem is abstracted as a distinguishing query
    on the full prefix. Agreement on the old prefix forces the new leaf in it. -/
theorem distinguishing_query_uses_new_leaf {α β : Type*} [DecidableEq α]
    (old : Finset α) (newLeaf : α) (q : ℕ)
    (first second : Finset α → β)
    (hold : ∀ s ⊆ old, s.card = q → first s = second s)
    (hdist : ∃ s ⊆ insert newLeaf old, s.card = q ∧ first s ≠ second s) :
    ∃ s ⊆ insert newLeaf old, s.card = q ∧ newLeaf ∈ s ∧ first s ≠ second s := by
  sorry

/-- Section 2. Filtering with a distinguishing answer retains the true
    candidate and drops the cardinality. -/
theorem elimination_preserves_truth {C O : Type*} [DecidableEq C] [DecidableEq O]
    (survivors : Finset C) (observe : C → O) (truth wrong : C)
    (htruth : truth ∈ survivors) (hwrong : wrong ∈ survivors)
    (hdist : observe wrong ≠ observe truth) :
    truth ∈ survivors.filter (fun c => observe c = observe truth) ∧
    (survivors.filter (fun c => observe c = observe truth)).card < survivors.card := by
  sorry

/-- Section 3. A bounded-degree piece has quadratic level-two cost and
    cubic level-three cost, including seed acquisition and all eliminations. -/
theorem piece_budget_bounds (d : ℕ) :
    pieceBudget 4 d ≤ 10 * (d + 1)^2 ∧
    pieceBudget 5 d ≤ 10 * (d + 1)^3 := by
  sorry

/-- Section 3. Summing the per-piece bounds preserves the global exponent. -/
theorem sum_of_degree_powers (degrees : List ℕ) (p : ℕ) (hp : p > 0) :
    (degrees.map (fun d => d^p)).sum ≤ (degrees.sum)^p := by
  sorry

/-- Section 3. An injective assignment of labelled trees to fixed-length
    padded oracle transcripts requires sufficient decision-tree capacity. -/
theorem transcript_count_bound
    (objects outcomes calls : ℕ)
    (encode : Fin objects → (Fin calls → Fin outcomes))
    (hinj : Function.Injective encode) :
    objects ≤ transcriptCapacity outcomes calls := by
  sorry

end BlobReconstruction
