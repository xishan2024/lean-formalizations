module

public import QuantumFormalizations.Werner.TwoCopyTheorem

/-! Positive projections summing to the identity really are pairwise
orthogonal; thus the PVM predicate has the usual physical meaning. -/

@[expose] public section

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexOrder
namespace WernerThreshold

theorem physicalPVM_pairwise_orthogonal {J L : Type*}
    [Fintype J] [DecidableEq J] [Fintype L] (A : L → Matrix J J ℂ)
    (hp : IsPhysicalPVM A) {i j : L} (hij : i≠j) :
    A i*A j=0 := by
  classical
  have hVec : ∀ x : J → ℂ, (A i * A j) *ᵥ x = 0 := by
    intro x
    let v := A j *ᵥ x
    have hself : A j *ᵥ v=v := by
      unfold v
      rw [Matrix.mulVec_mulVec,hp.2.1 j]
    have hsum : (∑ a, (dotProduct (star v) (A a *ᵥ v)).re) = (dotProduct (star v) v).re := by
      rw [← Complex.re_sum]
      congr 1
      have he : (∑ a, dotProduct (star v) (A a *ᵥ v)) =
        dotProduct (star v) ((∑ a, A a) *ᵥ v) := by
        simp only [dotProduct,Matrix.mulVec,Matrix.sum_apply]
        simp_rw [Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      rw [he,hp.2.2,Matrix.one_mulVec]
    have hzero : (∑ a ∈ Finset.univ.erase j, (dotProduct (star v) (A a *ᵥ v)).re)=0 := by
      have he := Finset.sum_erase_add (Finset.univ : Finset L)
        (fun a => (dotProduct (star v) (A a *ᵥ v)).re) (Finset.mem_univ j)
      rw [hself,hsum] at he
      linarith
    have h0 : (dotProduct (star v) (A i *ᵥ v)).re=0 := by
      apply le_antisymm
      · rw [← hzero]
        exact Finset.single_le_sum
          (fun k _ => (hp.1 k).re_dotProduct_nonneg v) (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩)
      · exact (hp.1 i).re_dotProduct_nonneg v
    have h1 := (RCLike.nonneg_iff (K:=ℂ)).mp ((hp.1 i).dotProduct_mulVec_nonneg v)
    have hz : dotProduct (star v) (A i *ᵥ v)=0 := by
      apply Complex.ext
      · simpa using h0
      · exact h1.2
    change (A i * A j) *ᵥ x = 0
    rw [← Matrix.mulVec_mulVec]
    exact ((hp.1 i).dotProduct_mulVec_zero_iff (x := v)).mp hz
  ext a b
  have h := congrFun (hVec (Pi.single b 1)) a
  rw [Matrix.mulVec_single_one] at h
  exact h

#print axioms WernerThreshold.physicalPVM_pairwise_orthogonal
end WernerThreshold
