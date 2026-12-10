import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorCalc

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open QutritSparse
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem multEarlyInteriorSparseExpr_eval (r : Fin 4 → ℝ) :
    QutritSparse.eval r multEarlyInteriorSparseExpr=(1628060251717513248768:ℝ)*multEarlyInteriorExpr r := by
  simp only [multEarlyInteriorSparseExpr,multEarlyInteriorExpr,fastSparseMultiplierNum_eval,eval_fastAdd,eval_fastSub,eval_fastMul,eval_rconst,
    eval_var0,eval_var1,eval_var2,eval_var3,id]
  norm_num
  <;> ring_nf

private theorem multEarlyInteriorSparseTable_eval (r : Fin 4 → ℝ) :
    QutritSparse.eval r multEarlyInteriorSparseTable =
      ∑ i ∈ boxIndices 4 multEarlyInteriorDegree, (multEarlyInteriorCoeff i:ℝ)*∏ j,(r j)^(i j) := by
  rw [←ratBoxIndices_eq,ratBox_sum4]
  simp_rw [ratBox_sum3]
  unfold multEarlyInteriorDegree multEarlyInteriorSparseTable
  simp only [eval_fastPsum,eval_term,Rat.cast_intCast,mono,Fin.prod_univ_four,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,pow_zero,mul_one]
  rfl

theorem multEarlyInteriorExact (r : Fin 4 → ℝ) :
    (1628060251717513248768:ℝ)*multEarlyInteriorExpr r=
      (r 0)^5*(∑ i ∈ boxIndices 4 multEarlyInteriorDegree, (multEarlyInteriorCoeff i:ℝ)*∏ j,(r j)^(i j)) := by
  rw [←multEarlyInteriorSparseExpr_eval r,multEarlyInteriorSparseExact]
  simp only [eval_fastMul,eval_fastPow,eval_var0, Matrix.cons_val_zero]
  rw [multEarlyInteriorSparseTable_eval]

#print axioms multEarlyInteriorExact
end QuantumFormalizations.HammingBound
