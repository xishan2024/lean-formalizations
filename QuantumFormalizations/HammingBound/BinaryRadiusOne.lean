module

public import QuantumFormalizations.HammingBound.BinaryAssembly
public import QuantumFormalizations.HammingBound.SingletonPhysical

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix

private theorem binaryVolume_one (n : ℕ) :
    alignedVolume 2 n 1 = 1+3*(n:ℤ) := by
  change alignedVolume 2 n ((1:ℕ):ℤ) = _
  rw [alignedVolume_eq_binomialVolume]
  norm_num [binomialVolume, binomialWeight, Finset.sum_range_succ] <;> ring

private theorem binary_shells_one (n s : ℕ) (hn : 5 ≤ n) (hs : 1 ≤ s) (hs' : s ≤ 2) :
    0 < lloydAt 2 n s 1 ∧ overlapRatio 2 n s 1 ≤ 1 := by
  have h₁ : s = 1 ∨ s = 2 := by omega
  rcases h₁ with rfl | rfl
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+1 := ⟨n-1, by omega⟩
    have hL : lloydAt 2 (m+1) 1 1 = 3*(m:ℤ) := by
      rw [lloydAt_one, show (1:ℤ)-1=0 by decide, binaryVolume_one, alignedVolume_zero]
      ring
    have hC : overlapAt 2 (m+1) 1 1 1 = 4 := by
      rw [overlapAt_one, show (1:ℤ)-1=0 by decide, alignedVolume_zero]
      norm_num
    have hm : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    refine ⟨by rw [hL]; omega, ?_⟩
    rw [overlapRatio,hL,hC,binaryVolume_one]
    push_cast
    apply (div_le_iff₀ (sq_pos_of_pos (show 0 < 3*(m:ℝ) by linarith))).2
    nlinarith only [hm, sq_nonneg ((m:ℝ)-4)]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+2 := ⟨n-2, by omega⟩
    have hL : lloydAt 2 (m+2) 2 1 = 3*(m:ℤ)-1 := by
      rw [lloydAt_two, show (1:ℤ)-1=0 by decide, show (1:ℤ)-2 = -1 by decide,
        binaryVolume_one, alignedVolume_zero, alignedVolume_neg _ _ _ (by decide)]
      ring
    have hC : overlapAt 2 (m+2) 2 1 1 = 2 := by
      rw [overlapAt_two, show (1:ℤ)-1=0 by decide, show (1:ℤ)-2 = -1 by decide,
        alignedVolume_zero, alignedVolume_neg _ _ _ (by decide)]
      norm_num
    have hm : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    refine ⟨by rw [hL]; omega, ?_⟩
    rw [overlapRatio,hL,hC,binaryVolume_one]
    push_cast
    apply (div_le_iff₀ (sq_pos_of_pos (show 0 < 3*(m:ℝ)-1 by linarith))).2
    nlinarith only [hm, sq_nonneg ((m:ℝ)-3)]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The binary Hamming bound for one correctable error, directly from
the two low-separation shells and the quantum Singleton length bound. -/
theorem physicalCode_hamming_binary_one {n d : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : Fintype.card ι = 2) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2 ≤ Fintype.card κ) (ht : 2 < d) :
    (Fintype.card κ:ℝ) * (binomialVolume 3 n 1:ℝ) ≤ (2:ℝ)^n := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have ht' : 2*1<d := by omega
  have hn := physicalCode_length_from_radius U hU hd hk ht'
  exact physicalCode_hamming_binary_of_shells (t:=1) U hq hU hd hk ht'
    (fun s hs hs' => binary_shells_one n s (by omega) hs (by omega))

#print axioms physicalCode_hamming_binary_one
end QuantumFormalizations.HammingBound
