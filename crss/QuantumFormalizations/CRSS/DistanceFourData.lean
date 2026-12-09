import QuantumFormalizations.CRSS.DistanceThreeData
import Std.Tactic

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0

/-- Data for a pure witness and a cubic dual, each separately denominator-cleared. -/
structure D4Data where
  D : Int
  a : List (Nat × Int)
  G : Int
  w : List Int
  h : List Int

private def modeN (n : Nat) := 3*(n+1)/4

private def pattern4 (n : Nat) : List Int × List Nat × List Int :=
  let e : Int := -(n:Int)
  let f : Int := e+4
  match n%8 with
  | 0 => ([8,0,e],[1,2],[-4,f])
  | 1 => ([3,-1,f,e],[2],[])
  | 2 => ([6,2,-2,f,e],[0,1],[])
  | 3 => ([9,5,1,-3,f,e],[0,1,2],[])
  | 4 => ([4,0,f,e],[3],[])
  | 5 => ([7,3,-1,f,e],[0,2],[])
  | _ => ([5,1,-3,f,e],[0,2],[])

def weightOfX (n : Nat) (x : Int) : Nat := ((3*(n:Int)-x)/4).toNat

/-- Exactly six times the first four Krawtchouk rows. -/
def sixKraw (n j i : Nat) : Int :=
  let x : Int := 3*n - 4*(i:Int)
  match j with
  | 0 => 6
  | 1 => 6*x
  | 2 => 3*(x^2-2*x-3*(n:Int))
  | _ => x^3-6*x^2+(14-9*(n:Int))*x+12*(n:Int)

private def detZ : Nat → List (List Int) → Int
  | 0, _ => 1
  | k+1, row::rows =>
      ((row.zipIdx).map fun (v,i) =>
        paritySign i * v * detZ k (rows.map fun r => r.eraseIdx i)).sum
  | _, [] => 0

private def cramZ (M : List (List Int)) (b : List Int) : Int × List Int :=
  let m := M.length
  let D := detZ m M
  let s : Int := if D<0 then -1 else 1
  (s*D,(List.range m).map fun i => s*detZ m ((M.zip b).map fun (r,t) => r.set i t))

private def d4Regular (n : Nat) : D4Data :=
  let (X,J,Y) := pattern4 n
  let ix := X.map (weightOfX n)
  let aux := Y.map (weightOfX n)
  let primalRows : List (Nat × Bool) :=
    [(1,false),(2,false),(3,false)] ++ if n%8=0 then [] else J.map (·,true)
  let primalCoeff := fun (j,s) (i : Nat) =>
    sixKraw n j i * (if s then paritySign i else 1)
  let (D,U) := cramZ (primalRows.map fun js => ix.map (primalCoeff js))
    (primalRows.map fun js => -primalCoeff js 0)
  let W := [1,2,3]
  let dualMatrix := (ix++aux).map fun i =>
    (W.map fun j => sixKraw n j i) ++ (J.map fun j => -paritySign i*sixKraw n j i)
  let (G,V) := cramZ dualMatrix ((ix++aux).map fun _ => (-6:Int))
  {D := D, a := (0,D)::ix.zip U, G := G, w := G::V.take 3,
    h := (List.range 4).map fun j => match J.idxOf j with
      | s => if s < J.length then V[s+3]! else 0}

def d4data (n : Nat) : D4Data :=
  if n=12 then
    {D := 13,a := [(0,13),(8,1485),(10,792),(12,270)],G := 156,
      w := [156,57,18,5], h := [0,0,0,2]}
  else if n%8=6 then
    let u := (3*n-2)/4
    let N : Int := n
    {D := N+2, a := [(0,N+2),(u,12*N*(N-1)),(n,27*N-18)], G := 1,
      w := [N*(3*N+2),(N-1)*8+(3*N+2),(N-2)*2+16,6], h := [0,0,0,0]}
  else d4Regular n

def d4qnum (n : Nat) : Int := ((d4data n).a.map Prod.snd).sum

/-- Exact tabulated q* numerator and denominator, before common-factor reduction. -/
def d4formula (n : Nat) : Int × Int :=
  let N : Int := n
  if n=12 then (2560,13) else
  match n%8 with
  | 0 => (4*N*(3*N-8), N-6)
  | 1 => (4*(3*N^2-26*N-41), N-11)
  | 2 => (12*N*(N-2)*(3*N+2), (N-4)*(3*N-2))
  | 3 => (4*(N-3)*(N-1)*(3*N-1), N^2-7*N-6)
  | 4 => (4*N*(N-10)*(3*N-4), N^2-12*N+12)
  | 5 => (4*(3*N-7)*(3*N+1), 3*N-14)
  | 6 => (12*N-8,1)
  | _ => (12*(N-1)*(N+1)^2*(3*N-5),3*N^3-10*N^2+N+30)

def d4A (n i : Nat) : Int := massAt (d4data n).a i
def d4W (n i : Nat) : Int := ((d4data n).w[i]?).getD 0
def d4H (n i : Nat) : Int := ((d4data n).h[i]?).getD 0

/-- The dual polynomial multiplied by six and cleared of denominators. -/
def d4sixF (n i : Nat) : Int :=
  intSum 4 fun j => (d4W n j - paritySign i*d4H n j)*sixKraw n j i

def d4Slack (n i : Nat) : Int :=
  (d4data n).D*d4sixF n i-6*d4qnum n*d4W n i

/-- Values of the q=2^n short-length duals, scaled by their denominators. -/
def shortDual4 (n : Nat) : List Int × List Int :=
  match n with
  | 7 => ([13,7,3,1],[8,0,0,0])
  | 8 => ([8,5,2,1],[0,4,0,0])
  | _ => ([4,4,1,1],[8,0,2,0])

def d4rowCheck (n : Nat) (d : D4Data) (q : Int) : Bool :=
  let a : List (Nat × Int × Array Int) :=
    d.a.map fun (i,m) => (i,m,(krawColumn n i).toArray)
  (List.range (n+1)).all fun j =>
    let ordinary : Int := (a.map fun (_,m,c) => m*c[j]!).sum
    let shadow : Int := (a.map fun (i,m,c) => paritySign i*m*c[j]!).sum
    let defect := d.D*ordinary-q*(massAt d.a j)
    decide (0 ≤ defect ∧ (j<4 → defect=0) ∧ 0 ≤ shadow)

def d4CertW (d : D4Data) (j : Nat) : Int := (d.w[j]?).getD 0
def d4CertH (d : D4Data) (j : Nat) : Int := (d.h[j]?).getD 0

def d4CertSixF (n : Nat) (d : D4Data) (i : Nat) : Int :=
  intSum 4 fun j => (d4CertW d j - paritySign i*d4CertH d j)*sixKraw n j i

def d4CertSlack (n : Nat) (d : D4Data) (q : Int) (i : Nat) : Int :=
  d.D*d4CertSixF n d i-6*q*d4CertW d i

def d4LocalCheck (n : Nat) : Bool :=
  let d := d4data n
  let q := (d.a.map Prod.snd).sum
  let f := d4formula n
  decide (0<d.D ∧ 0<d.G ∧ 0<f.2 ∧ 0<q ∧
    q*f.2 = d.D*f.1 ∧ q < (2:Int)^n*d.D ∧
    massAt d.a 0 = d.D ∧ 0<d4CertW d 0 ∧ d.w.length=4 ∧ d.h.length=4 ∧
    (d.a.all fun (i,m) => decide (i≤n ∧ 0≤m))=true) &&
  (List.range (n+1)).all (fun j => decide (0≤d4CertW d j ∧ 0≤d4CertH d j ∧
    0≤d4CertSlack n d q j ∧ ((0<j ∧ j<4) → 0<d4CertSlack n d q j))) &&
  d4rowCheck n d q

/-- The finite range is separate from the analytic large-length theorem. -/
theorem d4_small_certificates :
    (List.range 502).all (fun k => d4LocalCheck (k+10)) = true := by native_decide

end QuantumFormalizations.CRSS
