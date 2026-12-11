module

public import QuantumFormalizations.HammingBound.KernelLite

@[expose] public section
namespace HammingKernelLite

def bivariateIntegerSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => bivariateIntegerSum f n + f n

def bivariateIntegerFact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * bivariateIntegerFact n

def bivariateIntegerWeight (d i k : Nat) : Int :=
  (fastChoose i k : Int) * (bivariateIntegerFact k : Int) *
    (bivariateIntegerFact (d-k) : Int)

def bivariateIntegerValue (d e : Nat) (a : Nat → Nat → Int) (i j : Nat) : Int :=
  bivariateIntegerSum (fun k =>
    bivariateIntegerSum (fun l =>
      a k l * bivariateIntegerWeight d i k * bivariateIntegerWeight e j l) (e+1)) (d+1)

def bivariateIntegerRowCheck (d e : Nat) (a : Nat → Nat → Int) (i : Nat) : Bool :=
  (List.range (e+1)).all (fun j => decide (0 ≤ bivariateIntegerValue d e a i j))

end HammingKernelLite
