import QuantumFormalizations.CRSS.OriginalCertificate

namespace QuantumFormalizations.CRSS

/-- Quadratic dual coefficients (beta, gamma, h0, h1). -/
def d3dual : Nat → Int × Int × Int × Int
  | 0 => (4,0,0,0)
  | 1 => (2,-7,8,0)
  | 2 => (0,-12,0,4)
  | 3 => (2,-3,0,0)
  | 4 => (0,-8,8,0)
  | 5 => (6,5,0,0)
  | 6 => (4,-4,8,0)
  | _ => (2,-11,4,4)

def d3den (n : Nat) : Int := 3*n + (d3dual (n%8)).2.1
def d3num (n : Nat) : Int :=
  let Q : Int := 3*n
  let (beta,gamma,h0,h1) := d3dual (n%8)
  Q^2 + beta*Q + gamma - h0 - h1*Q

/-- Support rows (weight, coefficient of q, constant), times sixteen. -/
def d3support (n : Nat) : List (Nat × Int × Int) :=
  let Q : Int := 3*n
  let u := (3*n+1)/4
  match n%8 with
  | 0 | 3 | 5 =>
      let b := Q - 4*(u:Int)
      [(u,4*(4-b),4*(-(4-b)-Q)),(u+1,4*b,4*(Q-b))]
  | 1 | 4 | 6 =>
      let h := if u%2 = 1 then u else u+1
      let b := Q-4*(h:Int)
      [(h-1,2*(2-b),2*(b-4-Q)),(h,8,0),(h+1,2*(b+2),2*(Q-b-4))]
  | 2 => [(u-1,4,-4-2*Q),(u+1,12,2*Q-12)]
  | _ => [(u-1,3,-6-2*Q),(u,7,0),(u+1,5,2*Q-10),(u+2,1,0)]

def d3primal (n : Nat) : List (Nat × Int) :=
  (0,16*d3den n) :: (d3support n).map (fun (i,c,z) => (i,c*d3num n+z*d3den n))

def massAt : List (Nat × Int) → Nat → Int
  | [], _ => 0
  | (j,m)::xs, i => (if j = i then m else 0) + massAt xs i

def d3A (n i : Nat) : Int := massAt (d3primal n) i

def d3W (n i : Nat) : Int :=
  match i with
  | 0 => d3den n
  | 1 => (d3dual (n%8)).1 + 2
  | 2 => 2
  | _ => 0

def d3H (n i : Nat) : Int :=
  match i with
  | 0 => (d3dual (n%8)).2.2.1
  | 1 => (d3dual (n%8)).2.2.2
  | _ => 0

def d3F (n i : Nat) : Int :=
  let Q : Int := 3*n
  let x := Q-4*(i:Int)
  let (beta,gamma,h0,h1) := d3dual (n%8)
  x^2+beta*x+gamma-paritySign i*(h0+h1*x)

/-- Cleared-denominator dual slack. -/
def d3Slack (n i : Nat) : Int := d3den n*d3F n i-d3num n*d3W n i

def d3primalOrdinary (n j : Nat) : Int :=
  ((d3primal n).map fun (i,m) => m * kraw n j i).sum

def d3primalShadow (n j : Nat) : Int :=
  ((d3primal n).map fun (i,m) => paritySign i * m * kraw n j i).sum

def d3PrimalCheck (n : Nat) : Bool :=
  let a : List (Nat × Int × Array Int) := (d3primal n).map (fun (i,m) => (i,m,(krawColumn n i).toArray))
  (List.range (n+1)).all fun j =>
    let ordinary : Int := (a.map (fun (_,m,c) => m*c[j]!)).sum
    let shadow : Int := (a.map (fun (i,m,c) => paritySign i*m*c[j]!)).sum
    let defect := d3den n*ordinary-d3num n*d3A n j
    decide (0 ≤ defect ∧ (j < 3 → defect = 0) ∧ 0 ≤ shadow)

def d3LocalCheck (n : Nat) : Bool :=
  decide (0 < d3den n ∧ 0 < d3num n ∧ d3num n < (2 : Int)^n * d3den n ∧
    d3A n 0 = 16*d3den n ∧ 0 < d3W n 0 ∧
    (d3primal n).all (fun (i,m) => decide (i ≤ n ∧ 0 ≤ m)) = true) &&
  (List.range (n+1)).all (fun j => decide (
    0 ≤ d3W n j ∧ 0 ≤ d3H n j ∧ 0 ≤ d3Slack n j ∧
    ((0 < j ∧ j < 3) → 0 < d3Slack n j))) && d3PrimalCheck n

/- This proves only the finite range used beside the infinite-length argument. -/
set_option maxHeartbeats 0 in
theorem d3_small_certificates :
    (List.range 251).all (fun k => d3LocalCheck (k+5)) = true := by native_decide

end QuantumFormalizations.CRSS
