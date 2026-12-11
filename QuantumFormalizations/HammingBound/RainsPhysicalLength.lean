module

public import QuantumFormalizations.HammingBound.RainsPhysicalData
public import QuantumFormalizations.HammingBound.RainsPhysicalPadding
public import QuantumFormalizations.HammingBound.RainsAbstractLength
public import QuantumFormalizations.HammingBound.SingletonPhysical

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Matrix
open scoped Matrix

/-- Rains' binary length consequence for an exact nontrivial subspace code.
The critical forbidden length is obtained by tensoring fixed ancillary qubits. -/
theorem rains_binary_length {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : Fintype.card ι=2)
    (hU : Uᴴ*U=1) (hd : quantumCodeDistanceAtLeast n d U)
    (hK : 2≤Fintype.card κ) (ht : 2*t<d) : 6*t-1≤n := by
  by_cases hsmall : t≤1
  · have hh := physicalCode_length_from_radius U hU hd hK ht
    omega
  by_contra! hn
  have hpad : n ≤ 6*t-2 := by omega
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨V,hV,hVd⟩ := rains_pad_relabel_binary hpad hq U hU hd
  refine rainsForms_critical_impossible t (by omega) (rainsPhysicalF V)
    (rainsPhysicalShadow V) (rainsPhysicalF_zero_pos V hK hV) ?_
    (rainsPhysicalShadow_nonneg V) (rainsPhysicalF_anti V) (rainsPhysicalF_shadow_diff V)
  intro i hi
  exact rainsPhysicalF_low_nonneg V hK hV hVd (by omega) (by omega)

#print axioms rains_binary_length
end QuantumFormalizations.HammingBound
