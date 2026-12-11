module

public import QuantumFormalizations.HammingBound.KernelLite

@[expose] public section

namespace HammingKernelLite

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def bernsteinWeight (d i k : Nat) : Int :=
  (fastChoose i k : Int) * (factorial k : Int) * (factorial (d-k) : Int)

def affineRangeSum (n : Nat) (f : Nat → Int) : Int := ((List.range n).map f).sum


def affineWeight (D L W d i k : Nat) : Int :=
  (D : Int)^(d-k) * affineRangeSum (k+1) (fun l =>
    (fastChoose k l : Int)*(L : Int)^(k-l)*(W : Int)^l*bernsteinWeight d i l)

@[noinline] def bernWeightTable (D L W d : Nat) : Array (Array Int) :=
  Array.ofFn (fun i : Fin (d+1) =>
    Array.ofFn (fun k : Fin (d+1) => affineWeight D L W d i k))

def bernGetWeight (D L W d : Nat) (T : Array (Array Int)) (i k : Nat) : Int :=
  if i≤d ∧ k≤d then ((T[i]?.getD #[])[k]?.getD 0)
  else affineWeight D L W d i k

def affineTable2 (p q : Nat) (f : Nat → Nat → Int) : Array (Array Int) :=
  Array.ofFn (fun j : Fin (p+1) => Array.ofFn (fun k : Fin (q+1) => f j k))

def affineTableRead2 (A : Array (Array Int)) (j k : Nat) : Int :=
  ((A[j]?.getD #[])[k]?.getD 0)

def affineTimesWeight (weight : Int) (coefficient : Unit → Int) : Int :=
  if weight = 0 then 0 else coefficient () * weight


def vec3 (u v w : Nat) : Fin 3 → Nat :=
  Fin.cases u (Fin.cases v (Fin.cases w Fin.elim0))

def dropFin4 {R : Type} (f : Fin 4 → R) : Fin 3 → R := fun j => f j.succ

def affineSlab3Skip (D L W d : Fin 3 → Nat) (a : (Fin 3 → Nat) → Int)
    (i : Nat) : Array (Array Int) :=
  let T0 := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  let T1 := bernWeightTable (D 1) (L 1) (W 1) (d 1)
  let T2 := bernWeightTable (D 2) (L 2) (W 2) (d 2)
  let b := affineTable2 (d 1) (d 2) fun v w =>
    affineRangeSum (d 0+1) fun u => affineTimesWeight (bernGetWeight (D 0) (L 0) (W 0) (d 0) T0 i u) fun _ => a (vec3 u v w)
  let c := affineTable2 (d 1) (d 2) fun j w =>
    affineRangeSum (d 1+1) fun v => affineTimesWeight (bernGetWeight (D 1) (L 1) (W 1) (d 1) T1 j v) fun _ => affineTableRead2 b v w
  affineTable2 (d 1) (d 2) fun j k =>
    affineRangeSum (d 2+1) fun w => affineTimesWeight (bernGetWeight (D 2) (L 2) (W 2) (d 2) T2 k w) fun _ => affineTableRead2 c j w

def checkAffineSlab3Skip (D L W d : Fin 3 → Nat) (a : (Fin 3 → Nat) → Int)
    (i : Nat) : Bool :=
  let A := affineSlab3Skip D L W d a i
  (List.range (d 1+1)).all fun j =>
    (List.range (d 2+1)).all fun k => decide (0 ≤ affineTableRead2 A j k)

def affineFirstCoeff4Skip (D L W d : Fin 4 → Nat) (a : (Fin 4 → Nat) → Int)
    (i : Nat) : (Fin 3 → Nat) → Int :=
  let T := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  fun b => affineRangeSum (d 0+1) fun k =>
    affineTimesWeight (bernGetWeight (D 0) (L 0) (W 0) (d 0) T i k) fun _ =>
      a (Fin.cases k b)

def checkAffineSlab4Skip (D L W d : Fin 4 → Nat) (a : (Fin 4 → Nat) → Int)
    (i j : Nat) : Bool :=
  checkAffineSlab3Skip (dropFin4 D) (dropFin4 L) (dropFin4 W) (dropFin4 d)
    (affineFirstCoeff4Skip D L W d a i) j

end HammingKernelLite
