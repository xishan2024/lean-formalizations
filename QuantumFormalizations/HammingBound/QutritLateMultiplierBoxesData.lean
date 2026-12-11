module

public import QuantumFormalizations.HammingBound.QutritSparseLateInteriorData

@[expose] public section
namespace QuantumFormalizations.HammingBound

def multLateInteriorBoxes := multLateInteriorTree.leafBoxes (fun _ => 1) (fun _ => 0)

def multLateInteriorTest (b : (Fin 4 → ℕ) × (Fin 4 → ℕ)) : Bool :=
  fastCheckAffine4 b.1 b.2 (fun _ => 1) multLateInteriorDegree multLateInteriorCoeff

end QuantumFormalizations.HammingBound
