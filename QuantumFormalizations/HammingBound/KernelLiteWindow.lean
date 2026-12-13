module

public import QuantumFormalizations.HammingBound.KernelLite

@[expose] public section

namespace HammingKernelLiteWindow
open HammingKernelLite

def gammaStencil (n t : Nat) (s left2 left1 center right1 right2 : Int) : Int :=
  let h10 := 8*(n:Int)+7*(t:Int)-1
  let c0 := (n:Int)*(9*(n:Int)+7*(t:Int)-1)
  let b := (n:Int)-s
  (-s*(s-1)*left2+s*(h10-7*(2*s-1))*left1+
  (c0+7*s*h10-8*s*(b+1)-49*s^2-8*b*(s+1))*center+
  8*b*(h10-7*(2*s+1))*right1-64*b*(b-1)*right2)

def defect (n t s V : Nat) (L left2 left1 center right1 right2 : Int) : Int :=
  9*((n:Int)-(s:Int))*(9*(s:Int)+(n:Int)+7*(t:Int)-1)*L^2-
  (V:Int)*gammaStencil n t (s:Int) left2 left1 center right1 right2

def checkShells (n t V : Nat) : Nat → Nat → List Int → List Int → Bool
  | 0, _, _, _ => true
  | m+1, s, a::b::c::d::e::rest, L::ls =>
    (if finiteShellValid t s then decide (0 ≤ defect n t s V L a b c d e) else true) &&
      checkShells n t V m (s+1) (b::c::d::e::rest) ls
  | _+1, _, _, _ => false

def windowOverlaps (n t : Nat) : List Int :=
  let j := finiteBridgeStart t
  [0,0] ++ List.replicate j 0 ++ balancedSuffix n t (2*t+1-j) ++ [0,0]

def rowCheck (t n : Nat) (u : RowSeed) : Bool :=
  let overlaps := windowOverlaps n t
  let lloyds := (seededLloydRev n t u.vol u.prevEdge (2*t-1)).reverse
  checkShells n t u.vol (2*t+1) 0 overlaps lloyds

def rowBlockReference (t n w : Nat) : Bool :=
  checkRows 8 t (rowCheck t) w n (firstRowSeed n t)

def fromSeedIncrement (n t s seed : Nat) : Int :=
  let k := s-t
  (balancedForward s (n-s-1) t (s/2+1-k) k seed : Int)

def prevBalancedSeed (t s seed : Nat) : Nat :=
  seed * 7 * (s-t)^2 / (s*(2*t-s+1))

def suffixSeedAcc (n t : Nat) : Nat → Nat → Nat → Int → List Int → List Int
  | 0, _s, _seed, _v, out => out
  | m+1, s, seed, v, out =>
    let z := fromSeedIncrement n t s seed + v
    suffixSeedAcc n t m (s-1) (prevBalancedSeed t s seed) z (z::out)

def suffixSeed (n t : Nat) : List Int :=
  suffixSeedAcc n t (2*t+1-finiteBridgeStart t) (2*t) (fastChoose (2*t) t) 0 [0]

def rowCheckSeed (t n : Nat) (u : RowSeed) : Bool :=
  let j := finiteBridgeStart t
  let overlaps := [0,0] ++ List.replicate j 0 ++ suffixSeed n t ++ [0,0]
  let lloyds := (seededLloydRev n t u.vol u.prevEdge (2*t-1)).reverse
  checkShells n t u.vol (2*t+1) 0 overlaps lloyds

def rowBlockSeed (t n w : Nat) : Bool :=
  checkRows 8 t (rowCheckSeed t) w n (firstRowSeed n t)

/-- The same row check, using the exact descending seed recurrence in the large-t window. -/
def rowBlock (t n w : Nat) : Bool :=
  if 100 ≤ t then rowBlockSeed t n w else rowBlockReference t n w

end HammingKernelLiteWindow
