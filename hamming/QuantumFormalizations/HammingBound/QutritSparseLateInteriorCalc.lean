import QuantumFormalizations.HammingBound.QutritSparseLateInteriorData
import QuantumFormalizations.HammingBound.QutritMultiplierSparseFastExpr

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open QutritSparse
set_option maxHeartbeats 0
set_option maxRecDepth 16000

local infixl:65 " +ₚ " => QutritSparse.fastAdd
local infixl:65 " -ₚ " => QutritSparse.fastSub
local infixl:70 " *ₚ " => QutritSparse.fastMul
local infixr:80 " ^ₚ " => QutritSparse.fastPow
local notation "K(" q ")" => QutritSparse.rconst q

def multLateInteriorSparseExpr : Poly :=
  let x := var0 *ₚ K(1/100)
  let u := K(29/200) +ₚ K(171/200) *ₚ var1
  let w := x +ₚ var2 *ₚ (u -ₚ x)
  let lam := K(72/17)+ₚ var3*ₚ(K(373/84)+ₚ x -ₚ K(72/17))
  K(203507531464689156096000000000000000000000000) *ₚ fastSparseMultiplierNum x u w lam

def multLateInteriorSparseTable : Poly := fastPsum (fun i => fastPsum (fun j => fastPsum (fun k => fastPsum (fun l => term (i,j,k,l) (multLateInteriorCoeff ![i,j,k,l]:ℚ)) 7) 9) 13) 12

noncomputable def multLateInteriorExpr (r : Fin 4 → ℝ) : ℝ :=
  let x : ℝ := (r 0)/100
  let u : ℝ := 29/200+(171/200)*(r 1)
  let w : ℝ := x+(r 2)*(u-x)
  let lam : ℝ := 72/17+(r 3)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam

theorem multLateInteriorSparseExact :
    multLateInteriorSparseExpr=multLateInteriorSparseTable := by native_decide

#print axioms multLateInteriorSparseExact
end QuantumFormalizations.HammingBound
