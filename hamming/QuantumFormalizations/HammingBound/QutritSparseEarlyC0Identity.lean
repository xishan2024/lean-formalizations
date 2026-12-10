import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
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

def multEarlyC0SparseExpr : Poly :=
  let sig := var0
  let q := var1 *ₚ K(1/2)
  let x := q *ₚ sig
  let u := K(2) -ₚ sig
  let w := K(0)
  let lam := K(72/17)+ₚ var2*ₚ(K(373/84)+ₚ x -ₚ K(72/17))
  K(727103453755392) *ₚ sparseMultiplierNum x u w lam

def multEarlyC0SparseTable : Poly := psum (fun i => psum (fun j => psum (fun k => term (i,j,k,0) (multEarlyC0Coeff ![i,j,k]:ℚ)) 6) 12) 8

noncomputable def multEarlyC0Expr (r : Fin 3 → ℝ) : ℝ :=
  let sig : ℝ := r 0
  let q : ℝ := (r 1)/2
  let x : ℝ := q*sig
  let u : ℝ := 2-sig
  let w : ℝ := 0
  let lam : ℝ := 72/17+(r 2)*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam

theorem multEarlyC0SparseExact :
    multEarlyC0SparseExpr=var0 ^ₚ 5 *ₚ multEarlyC0SparseTable := by native_decide

private theorem multEarlyC0SparseExpr_eval (r : Fin 3 → ℝ) :
    QutritSparse.eval (![r 0,r 1,r 2,0] : Fin 4 → ℝ) multEarlyC0SparseExpr=(727103453755392:ℝ)*multEarlyC0Expr r := by
  simp only [multEarlyC0SparseExpr,multEarlyC0Expr,sparseMultiplierNum_eval,eval_add,eval_sub,eval_mul,eval_rconst,
    eval_var0,eval_var1,eval_var2,eval_var3,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  norm_num
  <;> ring_nf

private theorem multEarlyC0SparseTable_eval (r : Fin 3 → ℝ) :
    QutritSparse.eval (![r 0,r 1,r 2,0] : Fin 4 → ℝ) multEarlyC0SparseTable =
      ∑ i ∈ boxIndices 3 multEarlyC0Degree, (multEarlyC0Coeff i:ℝ)*∏ j,(r j)^(i j) := by
  rw [←ratBoxIndices_eq,ratBox_sum3]
  unfold multEarlyC0Degree multEarlyC0SparseTable
  simp only [eval_psum,eval_term,Rat.cast_intCast,mono,Fin.prod_univ_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,pow_zero,mul_one]
  rfl

theorem multEarlyC0Exact (r : Fin 3 → ℝ) :
    (727103453755392:ℝ)*multEarlyC0Expr r=
      (r 0)^5*(∑ i ∈ boxIndices 3 multEarlyC0Degree, (multEarlyC0Coeff i:ℝ)*∏ j,(r j)^(i j)) := by
  rw [←multEarlyC0SparseExpr_eval r,multEarlyC0SparseExact]
  simp only [eval_mul,eval_pow,eval_var0, Matrix.cons_val_zero]
  rw [multEarlyC0SparseTable_eval]

#print axioms multEarlyC0Exact
end QuantumFormalizations.HammingBound
