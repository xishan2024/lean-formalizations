module

public import QuantumFormalizations.HammingBound.QutritFiniteCore
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

def coreNodeIndices (s r : ℕ) : Finset ℕ :=
  (Finset.range (min s r+1)).filter (fun c => (s-c)%2=0)

def coreCommonEdgeIndices (s r : ℕ) : Finset ℕ :=
  (Finset.range (min s (r-1)+1)).filter (fun e => (s-e)%2=1)

private theorem mem_coreNodeIndices (s r c : ℕ) :
    c ∈ coreNodeIndices s r ↔ c≤s ∧ c≤r ∧ (s-c)%2=0 := by
  simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range]
  omega

private theorem mem_coreCommonEdgeIndices (s r e : ℕ) :
    e ∈ coreCommonEdgeIndices s r ↔ e≤s ∧ e≤r-1 ∧ (s-e)%2=1 := by
  simp only [coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range]
  omega

/-- Common odd-parity edges account for all of I_(s−1) except its
possible one extra right endpoint. The edge set includes the left one-sided edge. -/
theorem qutrit_minus_one_support (s r : ℕ) (hs : 1≤s) (hr : 1≤r)
    (hpar : s%2=r%2) :
    coreNodeIndices (s-1) (r+1) =
      coreCommonEdgeIndices s r ∪ (if r+2≤s then {r+1} else ∅) := by
  ext c
  simp only [Finset.mem_union, mem_coreNodeIndices, mem_coreCommonEdgeIndices]
  by_cases he : r+2≤s
  · simp only [if_pos he,Finset.mem_singleton]
    omega
  · simp [he]
    omega

/-- Common odd-parity edges account for all of I_(s+1) except its
possible one additional right endpoint. -/
theorem qutrit_plus_one_support (s r : ℕ) (hs : 1≤s) (hr : 1≤r)
    (hpar : s%2=r%2) :
    coreNodeIndices (s+1) (r-1) =
      coreCommonEdgeIndices s r ∪ (if s+2≤r then {s+1} else ∅) := by
  ext c
  simp only [Finset.mem_union, mem_coreNodeIndices, mem_coreCommonEdgeIndices]
  by_cases he : s+2≤r
  · simp only [if_pos he,Finset.mem_singleton]
    omega
  · simp [he]
    omega

/-- The extra endpoint in I_(s−2) has a negative multiplier and can be
discarded after transporting all other nodes. -/
theorem qutrit_minus_two_support (s r : ℕ) (hs : 2≤s) (hpar : s%2=r%2) :
    coreNodeIndices (s-2) (r+2) =
      (coreNodeIndices s r).filter (fun c => c≤s-2) ∪
        (if r+4≤s then {r+2} else ∅) := by
  ext c
  simp only [Finset.mem_union,Finset.mem_filter,mem_coreNodeIndices]
  by_cases he : r+4≤s
  · simp only [if_pos he,Finset.mem_singleton]
    omega
  · simp [he]
    omega

#print axioms QuantumFormalizations.HammingBound.qutrit_minus_one_support
#print axioms QuantumFormalizations.HammingBound.qutrit_plus_one_support
#print axioms QuantumFormalizations.HammingBound.qutrit_minus_two_support
end QuantumFormalizations.HammingBound
