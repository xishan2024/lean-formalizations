module

public import QuantumFormalizations.HammingBound.PhysicalFramePolynomial

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Matrix
open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The four-letter Pauli-space Lloyd-square estimate gives the Hamming
bound for the same physical-code definition used in higher dimension. -/
theorem physicalCode_hamming_binary_of_shells {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : Fintype.card ι = 2) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2 ≤ Fintype.card κ) (ht : 2*t<d)
    (hshell : ∀ s, 1 ≤ s → s ≤ 2*t →
      0 < lloydAt 2 n s (t:ℤ) ∧ overlapRatio 2 n s (t:ℤ) ≤ 1) :
    (Fintype.card κ:ℝ) * (binomialVolume 3 n t:ℝ) ≤ (2:ℝ)^n := by
  have hq₂ : 2 ≤ Fintype.card ι := hq.ge
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hQ : 2+2 = (Fintype.card ι)^2 := by norm_num [hq]
  let D := physicalCodeLPData n d U hq₂ hU hd
  have hD (i s : ℕ) : D.transform i s = (krawtchoukAt 2 n s (i:ℤ):ℝ) := by
    change (krawtchoukAt (Fintype.card ι^2-2) n s (i:ℤ):ℝ) = _
    norm_num [hq]
  have h := hamming_of_raw (q:=Fintype.card ι) (k:=2) D hD hq₂ hQ ht hshell
  simpa [hq, alignedVolume_eq_binomialVolume] using h

/-- At radius zero the shell comparison has no positive-distance inputs. -/
theorem physicalCode_hamming_binary_zero {n d : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : Fintype.card ι = 2) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2 ≤ Fintype.card κ) (ht : 0 < d) :
    (Fintype.card κ:ℝ) ≤ (2:ℝ)^n := by
  have h := physicalCode_hamming_binary_of_shells (t:=0) U hq hU hd hk (by omega)
      (fun s hs hs' => by omega)
  simpa [binomialVolume_zero] using h

#print axioms physicalCode_hamming_binary_of_shells
end QuantumFormalizations.HammingBound
