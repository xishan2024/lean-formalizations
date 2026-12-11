module
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyData
@[expose] public section
namespace HammingKernelLite
def affineEarlyBox0D : Fin 4 → Nat := Fin.cases 1 (vec3 2 2 1)
def affineEarlyDegree : Fin 4 → Nat := Fin.cases 7 (vec3 11 8 6)
end HammingKernelLite
