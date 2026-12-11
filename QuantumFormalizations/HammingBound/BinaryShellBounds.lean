module

public import QuantumFormalizations.HammingBound.BinaryLowCharges
public import QuantumFormalizations.HammingBound.BinaryMainCharges
public import QuantumFormalizations.HammingBound.BinarySpecial

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- The node--edge inequality for every critical binary shell, including
all small supports and the terminal boundary. -/
theorem binary_nodeEdge (t s : ℕ) (hs : 2≤s) (hst : s<2*t) :
    BinaryNodeEdge t s := by
  by_cases hterm : s+1=2*t
  · have htr := binary_nodeEdge_terminal (t-1) (by omega)
    rw [show t-1+1=t by omega,show 2*(t-1)+1=s by omega] at htr
    exact htr
  by_cases h₂ : s=2
  · subst s
    exact binary_small_nodeEdge_2 t (by omega)
  by_cases h₃ : s=3
  · subst s
    exact binary_small_nodeEdge_3 t (by omega)
  by_cases h₅ : s=5
  · subst s
    by_cases h₄ : t=4
    · subst t
      exact binary_nodeEdge_four_five
    · exact binary_small_nodeEdge_5 t (by omega)
  exact binary_main_nodeEdge t s (by omega) (by omega) (by omega) (by omega)

#print axioms binary_nodeEdge
end QuantumFormalizations.HammingBound
