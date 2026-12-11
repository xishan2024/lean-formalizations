module

public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound

set_option maxHeartbeats 0
set_option maxRecDepth 16000

structure RatMultiplierEdge where
  den : ℚ
  minusNum : ℚ
  plusNum : ℚ

def ratMultiplierEdge (x u lam v : ℚ) : RatMultiplierEdge :=
  let sig := 2-u
  let out := lam-2+u
  let nu := lam-2+(u+v-x)*(1/2)
  ⟨32*v*(v+x)*nu+(49/2)*(sig-v+x)^2*(u-v+x),
    56*(v+x)*(sig-v+x)^2*out,
    14*(v+x)*(u-v+x)*(sig+x)*nu⟩

def ratMultiplierNumerator (x u w lam : ℚ) : ℚ :=
  let sig := 2-u
  let out := lam-2+u
  let n0 := out-x
  let e := ((u-w)*(1/2)+x)*(lam-2+(u+w)*(1/2))
  let delta := lam*(lam+7-x)-2*(lam-sig)*(9*sig+lam+7-x)
  let a0 := (8/9)*(lam-sig)*(6*sig-7)
  let am1 := (1/9)*sig*(8*lam-15*sig+7+7*x)
  let ap1 := (64/9)*(lam-sig)*(lam-sig-x)
  let am2 := (-2/9)*(sig-w)^2*out*(out+x)
  let m := ratMultiplierEdge x u lam (w-x)
  let p := ratMultiplierEdge x u lam (w+x)
  let common := e*sig*n0*m.den*p.den
  let q0 := (delta+a0)*common+am2*sig*n0*m.den*p.den
  let q1 := am1*(m.minusNum*e*n0*p.den+p.minusNum*e*n0*m.den)
  let q2 := ap1*(m.plusNum*e*sig*p.den+p.plusNum*e*sig*m.den)
  0-(q0+q1+q2)


theorem ratMultiplierNumerator_cast (x u w lam : ℚ) :
    ((ratMultiplierNumerator x u w lam : ℚ) : ℝ) =
      coreMultiplierNumerator (x:ℝ) (u:ℝ) (w:ℝ) (lam:ℝ) := by
  unfold ratMultiplierNumerator ratMultiplierEdge coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  push_cast
  simp only [div_eq_mul_inv,one_mul]


def ratGridSum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => ratGridSum f n + f n

theorem ratGridSum_cast (f : ℕ → ℚ) (n : ℕ) :
    ((ratGridSum f n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, ((f i:ℚ):ℝ) := by
  induction n with
  | zero => simp [ratGridSum]
  | succ n ih => simp [ratGridSum,Finset.sum_range_succ,ih]

def ratDenseGridValue (A : List (List Int)) (N M : ℕ) (x y : ℚ) : ℚ :=
  ratGridSum (fun i => ratGridSum (fun j => (((A.getD i []).getD j 0 : ℤ) : ℚ)*x^i*y^j) M) N

theorem ratDenseGridValue_cast (A : List (List Int)) (N M : ℕ) (x y : ℚ) :
    ((ratDenseGridValue A N M x y : ℚ) : ℝ) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (((A.getD i []).getD j 0 : ℤ) : ℝ)*(x:ℝ)^i*(y:ℝ)^j := by
  simp only [ratDenseGridValue,ratGridSum_cast,Rat.cast_mul,Rat.cast_pow,Rat.cast_intCast]

def ratInteriorEarly (s x y wStep lamStep : ℚ) : ℚ :=
  let q := y/2
  let a := q*x
  let b := 2-x
  let w := x*(q+wStep*(1-q))
  let lam := 72/17+lamStep*(373/84+a-72/17)
  s * ratMultiplierNumerator a b w lam

def ratInteriorLate (s x y wStep lamStep : ℚ) : ℚ :=
  let a := x/100
  let b := 29/200+171/200*y
  let w := a+wStep*(b-a)
  let lam := 72/17+lamStep*(373/84+a-72/17)
  s * ratMultiplierNumerator a b w lam

theorem ratInteriorEarly_cast (s x y wStep lamStep : ℚ) :
    ((ratInteriorEarly s x y wStep lamStep : ℚ) : ℝ) =
      let q : ℝ := (y:ℝ)/2
      let a := q*(x:ℝ)
      let b := 2-(x:ℝ)
      let w := (x:ℝ)*(q+(wStep:ℝ)*(1-q))
      let lam := 72/17+(lamStep:ℝ)*(373/84+a-72/17)
      (s:ℝ) * coreMultiplierNumerator a b w lam := by
  simp only [ratInteriorEarly, Rat.cast_mul, ratMultiplierNumerator_cast, Rat.cast_div,
    Rat.cast_sub, Rat.cast_add] <;> norm_num

theorem ratInteriorLate_cast (s x y wStep lamStep : ℚ) :
    ((ratInteriorLate s x y wStep lamStep : ℚ) : ℝ) =
      let a : ℝ := (x:ℝ)/100
      let b : ℝ := 29/200+171/200*(y:ℝ)
      let w := a+(wStep:ℝ)*(b-a)
      let lam := 72/17+(lamStep:ℝ)*(373/84+a-72/17)
      (s:ℝ) * coreMultiplierNumerator a b w lam := by
  simp only [ratInteriorLate, Rat.cast_mul, ratMultiplierNumerator_cast, Rat.cast_div,
    Rat.cast_sub, Rat.cast_add] <;> norm_num

#print axioms ratMultiplierNumerator_cast
end QuantumFormalizations.HammingBound
