import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorData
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

def multEarlyInteriorSparseExpr : Poly :=
  let sig := var0
  let q := var1 *ₚ K(1/2)
  let x := q *ₚ sig
  let u := K(2) -ₚ sig
  let w := sig *ₚ (q +ₚ var2 *ₚ (K(1) -ₚ q))
  let lam := K(72/17)+ₚ var3*ₚ(K(373/84)+ₚ x -ₚ K(72/17))
  K(1628060251717513248768) *ₚ fastSparseMultiplierNum x u w lam

def multEarlyInteriorSparseTable : Poly := fastPsum (fun i => fastPsum (fun j => fastPsum (fun k => fastPsum (fun l => term (i,j,k,l) (multEarlyInteriorCoeff ![i,j,k,l]:ℚ)) 7) 9) 12) 8

noncomputable def multEarlyInteriorExpr (r : Fin 4 → ℝ) : ℝ :=
  let sig : ℝ := r 0
  let q : ℝ := (r 1)/2
  let x : ℝ := q*sig
  let u : ℝ := 2-sig
  let w : ℝ := sig*(q+(r 2)*(1-q))
  let lam : ℝ := 72/17+(r 3)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam

theorem multEarlyInteriorSparseExact :
    multEarlyInteriorSparseExpr=var0 ^ₚ 5 *ₚ multEarlyInteriorSparseTable := by native_decide

#print axioms multEarlyInteriorSparseExact
end QuantumFormalizations.HammingBound
