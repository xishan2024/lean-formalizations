module

public import QuantumFormalizations.HammingBound.JacobiHighBound

@[expose] public section

/-! Li–Xing comparison from the quantum enumerator identities.
The interface makes the required enumerator input explicit. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

/-- Finite enumerator data required by the Li–Xing inequality. The proof
from quantum projectors to these data belongs to the code layer. -/
structure QuantumLPData (n d : ℕ) (dim K : ℝ) where
  A : ℕ → ℝ
  B : ℕ → ℝ
  transform : ℕ → ℕ → ℝ
  A0 : A 0=1
  A_nonneg : ∀ i≤n, 0≤A i
  B_nonneg : ∀ i≤n, 0≤B i
  distance_eq : ∀ i≤n, i<d → B i=A i
  macWilliams : ∀ i≤n, K*dim*A i =
    ∑ s ∈ Finset.range (n+1), transform i s * B s

noncomputable def QuantumLPData.dual {n d : ℕ} {dim K : ℝ}
    (D : QuantumLPData n d dim K) (f : ℕ → ℝ) (s : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), f j*D.transform j s

/-- The cancellation proof of the LP comparison, including zero
coefficients and zero exterior terms. -/
theorem QuantumLPData.compare {n d cut : ℕ} {dim K bound : ℝ}
    (D : QuantumLPData n d dim K) (f : ℕ → ℝ) (hcut : cut<d) (hf0 : 0<f 0)
    (hf : ∀ j≤n, 0≤f j) (hbound : 0≤bound)
    (hin : ∀ s≤n, s≤cut → D.dual f s≤bound*f s)
    (hout : ∀ s≤n, cut<s → D.dual f s≤0) :
    K*dim≤bound := by
  let S := ∑ j ∈ Finset.range (n+1), f j*D.A j
  have hS : 0<S := by
    have hp : f 0*D.A 0≤S := by
      exact Finset.single_le_sum (fun j hj => mul_nonneg
        (hf j (by have h := Finset.mem_range.mp hj; omega))
        (D.A_nonneg j (by have h := Finset.mem_range.mp hj; omega))) (by simp)
    rw [D.A0,mul_one] at hp
    exact hf0.trans_le hp
  have hfun (s : ℕ) (hs : s≤n) : D.dual f s*D.B s≤bound*(f s*D.A s) := by
    by_cases h : s≤cut
    · rw [D.distance_eq s hs (by omega)]
      exact (mul_le_mul_of_nonneg_right (hin s hs h) (D.A_nonneg s hs)).trans (by ring_nf; rfl)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (hout s hs (by omega)) (D.B_nonneg s hs))
        (mul_nonneg hbound (mul_nonneg (hf s hs) (D.A_nonneg s hs)))
  have he : K*dim*S = ∑ s ∈ Finset.range (n+1), D.dual f s * D.B s := by
    unfold S QuantumLPData.dual
    rw [Finset.mul_sum]
    calc
      _ = ∑ j ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1),
          (f j*D.transform j s)*D.B s := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [show K*dim*(f j*D.A j)=f j*(K*dim*D.A j) by ring,
          D.macWilliams j (by have h := Finset.mem_range.mp hj; omega),Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_mul]
  apply le_of_mul_le_mul_right _ hS
  rw [he]
  unfold S
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun s hs => hfun s (by have h := Finset.mem_range.mp hs; omega))

/-- Shell signs at normalization `dim² / V` imply the desired Hamming
bound for any enumerator data satisfying the comparison interface. -/
theorem QuantumLPData.hamming {n d t : ℕ} {dim K volume : ℝ}
    (D : QuantumLPData n d dim K) (f : ℕ → ℝ)
    (hcut : 2*t<d) (hdim : 0<dim) (hv : 0<volume) (hf0 : 0<f 0)
    (hf : ∀ j≤n, 0≤f j)
    (horigin : f 0=volume/dim^2*D.dual f 0)
    (hin : ∀ s≤n, 1≤s → s≤2*t → 0≤f s-volume/dim^2*D.dual f s)
    (hout : ∀ s≤n, 2*t<s → D.dual f s≤0) :
    K*volume≤dim := by
  have hcompare := D.compare (cut:=2*t) (bound:=dim^2/volume) f hcut hf0 hf
    (by positivity) (fun s hs hsc => by
      have h : volume/dim^2*D.dual f s≤f s := by
        by_cases hh : s=0
        · rw [hh,←horigin]
        · linarith only [hin s hs (by omega) hsc]
      have hm := mul_le_mul_of_nonneg_right h (sq_nonneg dim)
      have he : (volume/dim^2*D.dual f s)*dim^2=volume*D.dual f s := by field_simp
      rw [he] at hm
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hv).2
      nlinarith only [hm]) hout
  have hh := (le_div_iff₀ hv).mp hcompare
  apply le_of_mul_le_mul_right _ hdim
  nlinarith only [hh]

#print axioms QuantumFormalizations.HammingBound.QuantumLPData.compare
end QuantumFormalizations.HammingBound
