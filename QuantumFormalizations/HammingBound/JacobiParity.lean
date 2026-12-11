module

public import QuantumFormalizations.HammingBound.JacobiSupport

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

theorem sum_range_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ c ∈ Finset.range (2*n), f c) =
      (∑ j ∈ Finset.range n, f (2*j)) + (∑ j ∈ Finset.range n, f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2*(n+1) = (2*n+1)+1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (fun j => f (2*j)), Finset.sum_range_succ (fun j => f (2*j+1))]
    ac_rfl

theorem sum_range_pairs_last {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ c ∈ Finset.range (2*n+1), f c) =
      (∑ j ∈ Finset.range (n+1), f (2*j)) + (∑ j ∈ Finset.range n, f (2*j+1)) := by
  rw [Finset.sum_range_succ, sum_range_pairs, Finset.sum_range_succ (fun j => f (2*j))]
  ac_rfl

theorem sum_range_parity (f : ℕ → ℝ) (n e : ℕ) (he : e≤1) :
    (∑ c ∈ Finset.range (2*n+e+1), f c) =
      (∑ j ∈ Finset.range (n+1), f (2*j+e)) +
      (∑ j ∈ Finset.range n, f (2*j+e+1)) + (if e=1 then f 0 else 0) := by
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · simpa using sum_range_pairs_last f n
  · rw [show 2*n+1+1=2*(n+1) by omega,sum_range_pairs]
    rw [Finset.sum_range_succ' (fun j => f (2*j))]
    have hs : (∑ j ∈ Finset.range n, f (2*(j+1))) =
        ∑ j ∈ Finset.range n, f (2*j+1+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
    change (∑ j ∈ Finset.range n, f (2*(j+1)))+f 0+
      (∑ j ∈ Finset.range (n+1), f (2*j+1)) = _
    rw [hs, if_pos rfl]
    ac_rfl

def jacobiCount (s t : ℕ) : ℕ := min s (2*t-s)/2

theorem jacobiCount_parity (s t : ℕ) (hs : s≤2*t) :
    min s (2*t-s)=2*jacobiCount s t+s%2 := by
  unfold jacobiCount
  simp only [min_def]
  split <;> omega

theorem overlap_jacobi_parity (k N s t : ℕ) (hs : s≤2*t) :
    let f := localContribution k N s t
    let n := jacobiCount s t
    let e := s%2
    (overlapAt k (N+s+1) s (t:ℤ) (t:ℤ):ℝ) =
      (∑ j ∈ Finset.range (n+1), f (2*j+e)) +
      (∑ j ∈ Finset.range n, f (2*j+e+1)) + (if e=1 then f 0 else 0) := by
  dsimp only
  rw [overlapAt_localContribution,jacobiCount_parity s t hs]
  exact sum_range_parity _ _ _ (by omega)

theorem balancedNode_wrong_parity (k N s t c : ℕ) (hc : c≤s) (he : c%2≠s%2) :
    balancedNode k (N+s+1) s t c = 0 := by
  unfold balancedNode
  rw [if_neg]
  rintro ⟨h,_⟩
  omega

theorem jacobiCount_node_le (s t j : ℕ) (hs : s≤2*t) (hj : j≤jacobiCount s t) :
    2*j+s%2 ≤ min s (2*t-s) := by rw [jacobiCount_parity s t hs]; omega

theorem increment_jacobi_parity (k N s t : ℕ) (hs : s≤2*t) :
    let n := jacobiCount s t
    let e := s%2
    (balancedCoefficient k (N+s+1) s (t:ℤ) (t:ℤ):ℝ) =
      ∑ j ∈ Finset.range (n+1), (balancedNode k (N+s+1) s t (2*j+e):ℝ) := by
  dsimp only
  rw [balancedCoefficient_nodes_support,jacobiCount_parity s t hs]
  push_cast
  rw [sum_range_parity _ _ _ (by omega)]
  have hE : (∑ j ∈ Finset.range (jacobiCount s t),
      (balancedNode k (N+s+1) s t (2*j+s%2+1):ℝ))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hb := jacobiCount_node_le s t (j+1) hs (by omega)
    rw [balancedNode_wrong_parity (hc := by omega) (he := by omega)]
    simp
  have hB : (if s%2=1 then (balancedNode k (N+s+1) s t 0:ℝ) else 0)=0 := by
    split
    · rename_i h
      rw [balancedNode_wrong_parity (hc := by omega) (he := by omega)]
      simp
    · rfl
  rw [hE,hB,add_zero,add_zero]

#print axioms QuantumFormalizations.HammingBound.overlap_jacobi_parity
#print axioms QuantumFormalizations.HammingBound.increment_jacobi_parity
end QuantumFormalizations.HammingBound
