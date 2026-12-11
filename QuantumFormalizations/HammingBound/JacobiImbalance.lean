module

public import QuantumFormalizations.HammingBound.JacobiVolumeTail

@[expose] public section

/-! Exact geometric sums of the imbalance multiplicities (S65), (S68). -/
namespace QuantumFormalizations.HammingBound

open scoped BigOperators

def imbalanceDepth (m p : ℕ) : ℕ := m/2-min p (m-p)

noncomputable def imbalanceSum (ζ : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (m+1), ζ ^ imbalanceDepth m p

theorem imbalanceSum_plus_two (ζ : ℝ) (m : ℕ) :
    imbalanceSum ζ (m+2) = imbalanceSum ζ m+2*ζ^((m+2)/2) := by
  unfold imbalanceSum
  rw [show m+2+1=(m+2)+1 by omega,Finset.sum_range_succ']
  rw [show m+2=(m+1)+1 by omega,Finset.sum_range_succ]
  have h (p : ℕ) (hp : p ∈ Finset.range (m+1)) :
      imbalanceDepth (m+1+1) (p+1) = imbalanceDepth m p := by
    have hp' := Finset.mem_range.mp hp
    unfold imbalanceDepth
    simp only [min_def]
    split <;> split <;> omega
  have hsum : (∑ p ∈ Finset.range (m+1), ζ^imbalanceDepth (m+1+1) (p+1)) =
      ∑ p ∈ Finset.range (m+1), ζ^imbalanceDepth m p := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [h p hp]
  rw [hsum]
  have hhi : imbalanceDepth (m+1+1) (m+1+1) = (m+2)/2 := by
    simp [imbalanceDepth]
    omega
  have hlo : imbalanceDepth (m+1+1) 0 = (m+2)/2 := by
    simp [imbalanceDepth]
    omega
  rw [hhi,hlo]
  ring

theorem imbalanceSum_even_exact (ζ : ℝ) (m : ℕ) :
    (1-ζ)*imbalanceSum ζ (2*m) = 1+ζ-2*ζ^(m+1) := by
  induction m with
  | zero => simp [imbalanceSum,imbalanceDepth]; ring
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,imbalanceSum_plus_two]
    rw [show (2*m+2)/2=m+1 by omega, pow_succ ζ (m+1)]
    linarith only [ih, show (1-ζ)*(imbalanceSum ζ (2*m)+2*ζ^(m+1)) =
      (1-ζ)*imbalanceSum ζ (2*m)+2*ζ^(m+1)-2*ζ^(m+1)*ζ by ring]

theorem imbalanceSum_odd_exact (ζ : ℝ) (m : ℕ) :
    (1-ζ)*imbalanceSum ζ (2*m+1) = 2-2*ζ^(m+1) := by
  induction m with
  | zero =>
    norm_num [imbalanceSum,imbalanceDepth,Finset.sum_range_succ]
    <;> ring
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega,imbalanceSum_plus_two]
    rw [show (2*m+1+2)/2=m+1 by omega, pow_succ ζ (m+1)]
    linarith only [ih, show (1-ζ)*(imbalanceSum ζ (2*m+1)+2*ζ^(m+1)) =
      (1-ζ)*imbalanceSum ζ (2*m+1)+2*ζ^(m+1)-2*ζ^(m+1)*ζ by ring]

theorem imbalanceSum_even_bound (ζ : ℝ) (m : ℕ) (hz : 0 ≤ ζ) (hz1 : ζ<1) :
    imbalanceSum ζ (2*m) ≤ (1+ζ)/(1-ζ) := by
  apply (le_div_iff₀ (sub_pos.mpr hz1)).2
  nlinarith only [imbalanceSum_even_exact ζ m,pow_nonneg hz (m+1)]

theorem imbalanceSum_odd_bound (ζ : ℝ) (m : ℕ) (hz : 0 ≤ ζ) (hz1 : ζ<1) :
    imbalanceSum ζ (2*m+1) ≤ 2/(1-ζ) := by
  apply (le_div_iff₀ (sub_pos.mpr hz1)).2
  nlinarith only [imbalanceSum_odd_exact ζ m,pow_nonneg hz (m+1)]

#print axioms QuantumFormalizations.HammingBound.imbalanceSum_even_bound
#print axioms QuantumFormalizations.HammingBound.imbalanceSum_odd_bound
end QuantumFormalizations.HammingBound
