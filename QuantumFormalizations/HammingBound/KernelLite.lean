module

@[expose] public section

namespace HammingKernelLite

def volumeLoop (b n : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m + 1, j, w => w + volumeLoop b n m (j+1) (w*(n-j)*b/(j+1))

def step (b n t v w : Nat) : Nat × Nat :=
  ((b+1)*v-b*w, (n+1)*w/(n+1-t))

structure RowSeed where
  vol : Nat
  edge : Nat
  prevEdge : Nat

def nextRowSeed (b n t : Nat) (u : RowSeed) : RowSeed :=
  let vw := step b n t u.vol u.edge
  ⟨vw.1, vw.2, u.edge⟩

def checkRows (b t : Nat) (test : Nat → RowSeed → Bool) :
    Nat → Nat → RowSeed → Bool
  | 0, _, _ => true
  | m+1, n, u => test n u && checkRows b t test m (n+1) (nextRowSeed b n t u)

def firstBridge (t : Nat) : Nat := 72*t/17 + 1
def countBridge (t : Nat) : Nat := (83+373*t)/84 + 1 - firstBridge t

def fastChoose (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => fastChoose n j*(n-j)/(j+1)

def finiteShellValid (t s : Nat) : Prop :=
  1≤s ∧ s≤2*t ∧ (t<100 ∨ 200*(2*t-s)<29*t)
instance (t s : Nat) : Decidable (finiteShellValid t s) := by unfold finiteShellValid; infer_instance

def finiteBridgeStart (t : Nat) : Nat :=
  if t<100 then 0 else 2*t-((29*t-1)/200)-2

def nextBalanced (s N t k w : Nat) : Nat :=
  let j := t+k-s
  w*(8*(s-2*k)*(s-2*k-1)*(N-j))/(49*(k+1)^2*(j+1))

def balancedForward (s N t : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | m+1, k, w => w + balancedForward s N t m (k+1) (nextBalanced s N t k w)

def fastBalancedIncrement (n t s : Nat) : Int :=
  let k := s-t
  let N := n-s-1
  let c := s-2*k
  let j := t+k-s
  let seed := fastChoose s c*7^c*(fastChoose (2*k) k)*(fastChoose N j*8^j)
  (balancedForward s N t (s/2+1-k) k seed : Int)

def balancedSuffix (n t : Nat) : Nat → List Int
  | 0 => [0]
  | r+1 =>
    let L := balancedSuffix n t r
    (fastBalancedIncrement n t (2*t-r) + L.headD 0)::L

@[noinline] def sharedBalancedOverlapTable (n t start : Nat) : Array Int :=
  (balancedSuffix n t (2*t+1-start)).toArray

def sharedBalancedOverlapGet (n start : Nat) (O : Array Int) (r : Int) : Int :=
  if 0≤r ∧ r≤(n:Int) then O[r.toNat-start]?.getD 0 else 0

def fastGammaFive (n t : Nat) (C : Int → Int) (s : Int) : Int :=
  let h := 8*(n:Int)+7*(t:Int)-1
  let c := (n:Int)*(9*(n:Int)+7*(t:Int)-1)
  let b := (n:Int)-s
  (-s*(s-1)*C (s-2)+s*(h-7*(2*s-1))*C (s-1)+
    (c+7*s*h-8*s*(b+1)-49*s^2-8*b*(s+1))*C s+
    8*b*(h-7*(2*s+1))*C (s+1)-64*b*(b-1)*C (s+2))

def firstRowSeed (n t : Nat) : RowSeed :=
  ⟨volumeLoop 8 n (t+1) 0 1,
     fastChoose n t * 8^t, fastChoose (n-1) t * 8^t⟩

def lloydRadialUpdate (n t s : Nat) (L Lprev : Int) : Int :=
  ((8*((n:Int)-1)-9*(t:Int)-7*((s:Int)-1))*L-((s:Int)-1)*Lprev)/
    (8*((n:Int)-(s:Int)))

def seededLloydRev (n t : Nat) (zero one : Int) : Nat → List Int
  | 0 => [one, zero]
  | j+1 =>
    let L := seededLloydRev n t zero one j
    lloydRadialUpdate n t (j+1) (L[0]?.getD 0) (L[1]?.getD 0)::L

def seededLloydRow (n t : Nat) (u : RowSeed) : Array Int :=
  (seededLloydRev n t u.vol u.prevEdge (2*t-1)).reverse.toArray

def seededBalancedCheckLength (t n : Nat) (u : RowSeed) : Bool :=
  let j := finiteBridgeStart t
  let O := sharedBalancedOverlapTable n t j
  let L := seededLloydRow n t u
  (List.range (2*t+1)).all (fun s => if finiteShellValid t s then
    decide (0≤9*((n:Int)-(s:Int))*(9*(s:Int)+(n:Int)+7*(t:Int)-1)*(L[s]?.getD 0)^2-
      (u.vol:Int)*fastGammaFive n t (sharedBalancedOverlapGet n j O) (s:Int))
    else true)

def checkLengthBlock (t start len : Nat) : Bool :=
  checkRows 8 t (seededBalancedCheckLength t) len start (firstRowSeed start t)

end HammingKernelLite
