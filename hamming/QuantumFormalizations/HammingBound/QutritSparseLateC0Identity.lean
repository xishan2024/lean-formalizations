import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
import QuantumFormalizations.HammingBound.QutritMultiplierSparseExpr

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open QutritSparse
set_option maxHeartbeats 0
set_option maxRecDepth 16000

local infixl:65 " +ₚ " => QutritSparse.add
local infixl:65 " -ₚ " => QutritSparse.sub
local infixl:70 " *ₚ " => QutritSparse.mul
local infixr:80 " ^ₚ " => QutritSparse.pow
local notation "K(" q ")" => QutritSparse.rconst q

def multLateC0SparseExpr : Poly :=
  let x := var0 *ₚ K(1/100)
  let u := K(29/200) +ₚ K(171/200) *ₚ var1
  let w := K(0)
  let lam := K(72/17)+ₚ var2*ₚ(K(373/84)+ₚ x -ₚ K(72/17))
  K(11633655260086272000000000000000000000000) *ₚ sparseMultiplierNum x u w lam

def multLateC0SparseTable : Poly := psum (fun i => psum (fun j => psum (fun k => term (i,j,k,0) (multLateC0Coeff ![i,j,k]:ℚ)) 6) 13) 12

noncomputable def multLateC0Expr (r : Fin 3 → ℝ) : ℝ :=
  let x : ℝ := (r 0)/100
  let u : ℝ := 29/200+(171/200)*(r 1)
  let w : ℝ := 0
  let lam : ℝ := 72/17+(r 2)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam

theorem multLateC0SparseExact :
    multLateC0SparseExpr=multLateC0SparseTable := by native_decide

private theorem multLateC0SparseExpr_eval (r : Fin 3 → ℝ) :
    QutritSparse.eval (![r 0,r 1,r 2,0] : Fin 4 → ℝ) multLateC0SparseExpr=(11633655260086272000000000000000000000000:ℝ)*multLateC0Expr r := by
  simp only [multLateC0SparseExpr,multLateC0Expr,sparseMultiplierNum_eval,eval_add,eval_sub,eval_mul,eval_rconst,
    eval_var0,eval_var1,eval_var2,eval_var3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  norm_num
  <;> ring_nf

private theorem multLateC0SparseTable_eval (r : Fin 3 → ℝ) :
    QutritSparse.eval (![r 0,r 1,r 2,0] : Fin 4 → ℝ) multLateC0SparseTable =
      ∑ i ∈ boxIndices 3 multLateC0Degree, (multLateC0Coeff i:ℝ)*∏ j,(r j)^(i j) := by
  rw [←ratBoxIndices_eq,ratBox_sum3]
  unfold multLateC0Degree multLateC0SparseTable
  simp only [eval_psum,eval_term,Rat.cast_intCast,mono,Fin.prod_univ_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,pow_zero,mul_one]
  rfl

theorem multLateC0Exact (r : Fin 3 → ℝ) :
    (11633655260086272000000000000000000000000:ℝ)*multLateC0Expr r=
      (∑ i ∈ boxIndices 3 multLateC0Degree, (multLateC0Coeff i:ℝ)*∏ j,(r j)^(i j)) := by
  rw [←multLateC0SparseExpr_eval r,multLateC0SparseExact]
  skip
  rw [multLateC0SparseTable_eval]

#print axioms multLateC0Exact
end QuantumFormalizations.HammingBound
