import QuantumFormalizations.HammingBound.QutritSparseLateInteriorCalc

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open QutritSparse
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem multLateInteriorSparseExpr_eval (r : Fin 4 → ℝ) :
    QutritSparse.eval r multLateInteriorSparseExpr=(203507531464689156096000000000000000000000000:ℝ)*multLateInteriorExpr r := by
  simp only [multLateInteriorSparseExpr,multLateInteriorExpr,fastSparseMultiplierNum_eval,eval_fastAdd,eval_fastSub,eval_fastMul,eval_rconst,
    eval_var0,eval_var1,eval_var2,eval_var3,id]
  norm_num
  <;> ring_nf

private theorem multLateInteriorSparseTable_eval (r : Fin 4 → ℝ) :
    QutritSparse.eval r multLateInteriorSparseTable =
      ∑ i ∈ boxIndices 4 multLateInteriorDegree, (multLateInteriorCoeff i:ℝ)*∏ j,(r j)^(i j) := by
  rw [←ratBoxIndices_eq,ratBox_sum4]
  simp_rw [ratBox_sum3]
  unfold multLateInteriorDegree multLateInteriorSparseTable
  simp only [eval_fastPsum,eval_term,Rat.cast_intCast,mono,Fin.prod_univ_four,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,pow_zero,mul_one]
  rfl

theorem multLateInteriorExact (r : Fin 4 → ℝ) :
    (203507531464689156096000000000000000000000000:ℝ)*multLateInteriorExpr r=
      (∑ i ∈ boxIndices 4 multLateInteriorDegree, (multLateInteriorCoeff i:ℝ)*∏ j,(r j)^(i j)) := by
  rw [←multLateInteriorSparseExpr_eval r,multLateInteriorSparseExact]
  skip
  rw [multLateInteriorSparseTable_eval]

#print axioms multLateInteriorExact
end QuantumFormalizations.HammingBound
