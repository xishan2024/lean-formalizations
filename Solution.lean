module

public import QuantumFormalizations.Werner.Threshold
public import QuantumFormalizations.Werner.TwoCopyTheorem

@[expose] public section

open WernerThreshold

namespace WernerPalomar

/-- Exact single-copy POVM steering threshold for standard Borel outcomes. -/
theorem singleCopy {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    HasCommonWernerLHS d η ↔ η ≤ 1 - 1 / (d : ℝ) := by
  exact WernerThreshold.werner_povm_steering_threshold hd η hη0 hη1

/-- The critical Werner state is unsteerable at one copy but steerable by projective
measurements at two copies, including at local dimension two. -/
theorem twoCopies {d : ℕ} (hd : 2 ≤ d) :
    HasCommonWernerLHS d (1 - 1 / (d : ℝ)) ∧
      ¬ HasTwinProjectiveLHS (twinState (state d (critical d))) := by
  exact WernerThreshold.two_copy_critical_minimum hd

end WernerPalomar
