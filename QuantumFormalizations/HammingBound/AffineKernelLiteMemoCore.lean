module

public import QuantumFormalizations.HammingBound.AffineKernelLite

@[expose] public section
namespace HammingKernelLite

set_option maxRecDepth 16000

def affineMemoTable3 (d : Fin 3 → Nat) (a : (Fin 3 → Nat) → Int) :
    Array (Array (Array Int)) :=
  Array.ofFn (fun u : Fin (d 0+1) =>
    Array.ofFn (fun v : Fin (d 1+1) =>
      Array.ofFn (fun w : Fin (d 2+1) => a (vec3 u v w))))

def affineMemoRead (A : Array (Array (Array Int))) (b : Fin 3 → Nat) : Int :=
  (((A[b 0]?.getD #[])[b 1]?.getD #[])[b 2]?.getD 0)

end HammingKernelLite
