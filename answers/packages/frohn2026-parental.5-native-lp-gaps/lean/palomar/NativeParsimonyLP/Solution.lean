module

public import NativeParsimonyLP.Defs

set_option autoImplicit false

@[expose] public section

namespace NativeParsimonyLPChallenge

open NativeParsimonyLP

theorem alternating_spine_exact (m : ℕ) (hm : 2 ≤ m) :
    LevelOne (alternating m) ∧ (alternating m).TreeChild ∧
    (alternating m).HybridChildrenLeaves ∧ (alternating m).leaves.card = m+1 ∧
    PPSValue (alternating m) binaryStates alternatingLabel false (1/2) ∧
    SPSValue (alternating m) binaryStates alternatingLabel false (1/2) ∧
    PPSValue (alternating m) binaryStates alternatingLabel true (((m+1)/2 : ℕ) : ℚ) ∧
    SPSValue (alternating m) binaryStates alternatingLabel true (((m+1)/2 : ℕ) : ℚ) := by
  sorry

theorem sps_general_lower (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (p : SPS) (hp : p.feasible N S label false) :
    (1/2 : ℚ) ≤ p.objective N := by
  sorry

theorem sps_frequency_ratio (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (s : ℕ) (hs : MostFrequent N S label s)
    (ip lp : ℚ) (hi : SPSValue N S label true ip) (hl : SPSValue N S label false lp) :
    ip ≤ 2 * ((N.leaves.card - Frequency N label s : ℕ) : ℚ) * lp := by
  sorry

theorem sps_binary_ratio (N : Network) (hN : N.TreeChild) (label : ℕ → ℕ)
    (hc : ValidCharacter N binaryStates label) (ip lp : ℚ)
    (hi : SPSValue N binaryStates label true ip)
    (hl : SPSValue N binaryStates label false lp) :
    ip ≤ 2 * ((N.leaves.card / 2 : ℕ) : ℚ) * lp := by
  sorry

theorem normal_spines_gap (k : ℕ) (hk : 1 ≤ k) :
    (normalSpine k).Normal ∧ (normalSpine k).Temporal ∧
    (normalSpine k).HybridChildrenLeaves ∧
    PPSValue (normalSpine k) binaryStates (normalLabel k) false (3/2) ∧
    SPSValue (normalSpine k) binaryStates (normalLabel k) false (3/2) ∧
    (∃ ip : ℚ, (k : ℚ) ≤ ip ∧ ip ≤ (k : ℚ)+2 ∧
      PPSValue (normalSpine k) binaryStates (normalLabel k) true ip) ∧
    (∃ ip : ℚ, (k : ℚ) ≤ ip ∧ ip ≤ (k : ℚ)+2 ∧
      SPSValue (normalSpine k) binaryStates (normalLabel k) true ip) := by
  sorry

theorem ladder_pps_exact (r : ℕ) (hr : 2 ≤ r) (diamond : Bool) :
    LevelOne (ladder r diamond) ∧ (ladder r diamond).TreeChild ∧
    (ladder r diamond).reticulations.card = r ∧
    (diamond = true → (ladder r diamond).Normal ∧ (ladder r diamond).Temporal) ∧
    PPSValue (ladder r diamond) binaryStates (ladderLabel r) true 1 ∧
    PPSValue (ladder r diamond) binaryStates (ladderLabel r) false
      ((if diamond then 2 else 1) / (2 : ℚ)^r) := by
  sorry

theorem pps_general_lower (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (p : PPS) (hp : p.feasible N S label false) :
    1 / (2 : ℚ)^N.reticulations.card ≤ p.objective N S := by
  sorry

theorem pps_frequency_ratio (N : Network) (hN : N.TreeChild) (S : Finset ℕ) (label : ℕ → ℕ)
    (hc : ValidCharacter N S label) (s : ℕ) (hs : MostFrequent N S label s)
    (ip lp : ℚ) (hi : PPSValue N S label true ip) (hl : PPSValue N S label false lp) :
    ip ≤ ((N.leaves.card - Frequency N label s : ℕ) : ℚ) *
      (2 : ℚ)^N.reticulations.card * lp := by
  sorry

theorem binary_pps_reticulation_ratio (N : Network) (hN : N.TreeChild) (label : ℕ → ℕ)
    (hc : ValidCharacter N binaryStates label) (ip lp : ℚ)
    (hi : PPSValue N binaryStates label true ip)
    (hl : PPSValue N binaryStates label false lp) :
    ip ≤ (1 + (N.reticulations.card : ℚ) * (2 : ℚ)^N.reticulations.card) * lp := by
  sorry

theorem unrestricted_zero_gap :
    zeroExample.Binary ∧ PPSValue zeroExample binaryStates zeroLabel false 0 ∧
    SPSValue zeroExample binaryStates zeroLabel false 0 ∧
    PPSValue zeroExample binaryStates zeroLabel true 1 ∧
    SPSValue zeroExample binaryStates zeroLabel true 1 := by
  sorry

end NativeParsimonyLPChallenge
