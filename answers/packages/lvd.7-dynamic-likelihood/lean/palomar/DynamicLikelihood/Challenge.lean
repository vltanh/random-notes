import DynamicLikelihood.Model

namespace DynamicLikelihoodDraft

open Finset
open scoped BigOperators

theorem unary_edge_sums_to_factor {State : Type*} [Fintype State] [DecidableEq State]
    (unary : State → ℝ) (pinned x : State) :
    (∑ y, unaryEdge unary pinned x y) = unary x := by
  sorry

theorem conditional_join_keeps_boundary
    {State Left Right : Type*} [Fintype Left] [Fintype Right]
    (left : State → Left → ℝ) (right : State → Right → ℝ) (x : State) :
    (∑ a, ∑ b, left x a * right x b) =
      conditionalLeft left x * conditionalLeft right x := by
  sorry

theorem conditional_join_sums_boundary
    {State Left Right : Type*} [Fintype State] [Fintype Left] [Fintype Right]
    (left : State → Left → ℝ) (right : State → Right → ℝ) :
    (∑ x, ∑ a, ∑ b, left x a * right x b) =
      ∑ x, conditionalLeft left x * conditionalLeft right x := by
  sorry

theorem three_coordinates_per_join {Vertex : Type*} [DecidableEq Vertex]
    (a b : Finset Vertex) (shared : Vertex)
    (smallA : a.card ≤ 2) (smallB : b.card ≤ 2)
    (commonA : shared ∈ a) (commonB : shared ∈ b) :
    (a ∪ b).card ≤ 3 := by
  sorry

theorem decorated_matrix_message {State : Type*} [Fintype State] [DecidableEq State]
    (incoming : Matrix State State ℝ) (local next : State → ℝ) :
    (decorate incoming local).mulVec next =
      incoming.mulVec (fun y => local y * next y) := by
  sorry

theorem ordered_path_append {State : Type*} [Fintype State] [DecidableEq State]
    (left right : List (Matrix State State ℝ)) :
    pathValue (left ++ right) = pathValue left * pathValue right := by
  sorry

theorem path_message_cons {State : Type*} [Fintype State] [DecidableEq State]
    (first : Matrix State State ℝ) (suffix : List (Matrix State State ℝ)) :
    pathMessage (first :: suffix) = first.mulVec (pathMessage suffix) := by
  sorry

theorem preferred_to_virtual_preserves_message
    {State : Type*} [Fintype State] [DecidableEq State]
    (incoming : Matrix State State ℝ)
    (unary : State → ℝ) (virtual : List (State → ℝ))
    (suffix : List (Matrix State State ℝ)) :
    pathMessage (decorate incoming (sideProduct unary virtual) :: suffix) =
      pathMessage [decorate incoming (sideProduct unary (virtual ++ [pathMessage suffix]))] := by
  sorry

theorem root_aggregates_prior {State : Type*} [Fintype State] [DecidableEq State]
    (prior : State → ℝ) (suffix : List (Matrix State State ℝ)) :
    (∑ x, pathMessage (decorate (1 : Matrix State State ℝ) prior :: suffix) x) =
      ∑ x, prior x * pathMessage suffix x := by
  sorry

theorem suppress_unobserved_vertex {State : Type*} [Fintype State] [DecidableEq State]
    (incoming outgoing : Matrix State State ℝ) (below : State → ℝ) :
    incoming.mulVec (outgoing.mulVec below) = (incoming * outgoing).mulVec below := by
  sorry

theorem join_work_bound (states height changed : ℕ)
    (work : Fin changed → ℕ) (changes : changed ≤ height)
    (per_join : ∀ i, work i ≤ states ^ 3) :
    (∑ i, work i) ≤ height * states ^ 3 := by
  sorry

end DynamicLikelihoodDraft
