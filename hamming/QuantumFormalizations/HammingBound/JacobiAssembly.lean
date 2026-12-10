import QuantumFormalizations.HammingBound.JacobiEdge

/-! Assemble a nonnegative node/edge majorant using the already verified
finite-chain inequalities. This does not require a matrix eigenvalue API. -/
namespace QuantumFormalizations.HammingBound

open scoped BigOperators

noncomputable def jacobiEdgeScaled (odd : Bool) (j : ℕ) : ℝ :=
  if odd then oddEdgeScaled j else evenEdgeScaled j

theorem jacobi_node_edge_bound (odd : Bool) (A T delta : ℝ)
    (D edge : ℕ → ℝ) (n : ℕ) (hT : 0≤T) (hD : ∀ j, 0≤D j)
    (hδ : delta≤(if odd then T else 0))
    (hEdge : ∀ j<n, edge j ≤ 2*T*jacobiEdgeScaled odd j*
      Real.sqrt (D j)*Real.sqrt (D (j+1))) :
    A*(∑ j ∈ Finset.range (n+1), D j)+delta*D 0+(∑ j ∈ Finset.range n, edge j)
      ≤ (A+3*T)*(∑ j ∈ Finset.range (n+1), D j) := by
  let x (j : ℕ) := Real.sqrt (D j)
  have hx (j : ℕ) : x j ^ 2 = D j := Real.sq_sqrt (hD j)
  have he : (∑ j ∈ Finset.range n, edge j) ≤
      T*(∑ j ∈ Finset.range n, 2*jacobiEdgeScaled odd j*x j*x (j+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h := hEdge j (Finset.mem_range.mp hj)
    change edge j ≤ 2*T*jacobiEdgeScaled odd j*x j*x (j+1) at h
    convert h using 1 <;> ring
  have hchain :
      (if odd then (x 0)^2 else 0) +
        (∑ j ∈ Finset.range n, 2*jacobiEdgeScaled odd j*x j*x (j+1)) ≤
      3*(∑ j ∈ Finset.range (n+1), D j) := by
    cases odd
    · simpa only [Bool.false_eq_true,if_false,jacobiEdgeScaled,zero_add,hx] using jacobi_even_chain x n
    · simpa only [if_true,jacobiEdgeScaled,hx] using jacobi_odd_chain x n
  have hδ' := mul_le_mul_of_nonneg_right hδ (hD 0)
  have hchain' := mul_le_mul_of_nonneg_left hchain hT
  cases odd <;> simp_all only [Bool.false_eq_true,if_false,if_true,hx,mul_zero,zero_mul,zero_add] <;>
    nlinarith only [he,hδ',hchain']

#print axioms QuantumFormalizations.HammingBound.jacobi_node_edge_bound
end QuantumFormalizations.HammingBound
