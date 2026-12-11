module

public import QuantumFormalizations.HammingBound.AffineKernelLite

@[expose] public section
namespace HammingKernelLite

def vec4 (i j k l : Nat) : Fin 4 → Nat := Fin.cases i (vec3 j k l)

def multiplierGridCoeff (a : (Fin 4 → Nat) → Int) (w lam : Int) (i j : Nat) : Int :=
  affineRangeSum 9 fun k =>
    affineRangeSum 7 fun l => a (vec4 i j k l) * w^k * lam^l

def multiplierGridRow (a : (Fin 4 → Nat) → Int) (w lam : Int) (M i : Nat) : List Int :=
  (List.range M).map (multiplierGridCoeff a w lam i)

end HammingKernelLite
