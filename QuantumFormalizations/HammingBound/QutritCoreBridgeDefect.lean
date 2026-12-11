module

public import QuantumFormalizations.HammingBound.QutritBridgeHalfGap
public import QuantumFormalizations.HammingBound.QutritCoreAnalyticMultiplier
public import QuantumFormalizations.HammingBound.QutritCoreShellOne
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Sound
public import QuantumFormalizations.HammingBound.QutritSparseLateInteriorSound
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Sound
public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorSound
public import QuantumFormalizations.HammingBound.QutritTailIncrement
public import QuantumFormalizations.HammingBound.QutritFiniteCore

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Exact hypotheses to be discharged by the four finite Bernstein tests. -/
structure QutritMultiplierControls : Prop where
  lateFace : multLateC0ControlOK
  lateInterior : multLateInteriorControlOK
  earlyFace : multEarlyC0ControlOK
  earlyInterior : multEarlyInteriorControlOK

/-- Core part of the qutrit bridge: the only inputs still numerical are
the four Bernstein checks. Both s=1 and s≥2 have been connected to the
physical overlap and Lloyd values. -/
theorem qutrit_core_bridge_defect_of_checks (n t s : ℕ) (ht : 100≤t)
    (hn : bridgeValid t n) (hs : 1≤s) (hst : s≤2*t) (hcore : 29*t≤200*(2*t-s))
    (checks : QutritMultiplierControls) :
    0≤qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
      (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) := by
  obtain ⟨hlo,hhi⟩ := hn
  have hsn : s≤n := by omega
  have hvol : 0≤(alignedVolume 7 n (t:ℤ):ℝ) := by exact_mod_cast alignedVolume_nonneg 7 n (t:ℤ)
  have hfilter : 0≤qutritFilter n t s := qutritFilter_nonneg n t s
    (by exact_mod_cast (show 1≤n by omega)) (by positivity) (by positivity) (by exact_mod_cast hsn)
  have hg := (qutrit_core_half_gap n s t (by omega) hs hst hlo.le hcore).le
  have hC : qutritRadialOverlap n t (s:ℤ)=(overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) := by
    unfold qutritRadialOverlap
    rw [if_pos (by omega),Int.toNat_natCast]
  have hm : qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)≤
      2*qutritFilter n t s*qutritRadialOverlap n t (s:ℤ) := by
    by_cases he : s=1
    · simpa [he] using qutrit_core_shell_one_multiplier n t ht hlo.le (by omega)
    · exact qutrit_core_multiplier_bridge_of_controls n s t ht hlo.le (by omega) (by omega) hst hcore
        (multLateC0_physical_nonneg_of_check checks.lateFace)
        (multLateInterior_physical_nonneg_of_check checks.lateInterior)
        (multEarlyC0_physical_nonneg_of_check checks.earlyFace)
        (multEarlyInterior_physical_nonneg_of_check checks.earlyInterior)
  exact qutrit_core_defect_of_half_gap_multiplier _ _ _ _ _ hfilter hvol (by rwa [hC]) hm

/-- The full middle-window bridge is reduced to explicit finite computations. -/
theorem qutrit_full_bridge_of_checks (n t s : ℕ) (ht : 2≤t)
    (hn : bridgeValid t n) (hs : 1≤s) (hst : s≤2*t)
    (checks : QutritMultiplierControls)
    (finiteChecks : ∀ a : ℕ, 2≤a → a≤224 → finiteQutritCheckRadius a=true) :
    0≤qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
      (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) := by
  have hN : 2*t+1≤n := by have h := hn.1; omega
  by_cases hcore : 100≤t ∧ 29*t≤200*(2*t-s)
  · exact qutrit_core_bridge_defect_of_checks n t s hcore.1 hn hs hst hcore.2 checks
  by_cases hu : t≤224
  · exact qutritDefect_of_exact_check n t s hN (by omega)
      (finiteQutritCheckRadius_sound t n s hn (by unfold finiteShellValid; omega) (finiteChecks t ht hu))
  · exact qutrit_bridge_tail_defect_nonneg n t s (by omega) hn hst (by omega)

#print axioms qutrit_core_bridge_defect_of_checks
#print axioms qutrit_full_bridge_of_checks
end QuantumFormalizations.HammingBound
