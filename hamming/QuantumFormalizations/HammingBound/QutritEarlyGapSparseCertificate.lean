import QuantumFormalizations.HammingBound.QutritEarlyGapChecks
import QuantumFormalizations.HammingBound.QutritSparsePolynomial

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

def earlySparseZ (x u v : Poly) : Poly × Poly :=
  let A := v +ₚ x
  let M := K(2) -ₚ u -ₚ v +ₚ x
  let R := u -ₚ v +ₚ x
  let N := K(38/17) +ₚ (u +ₚ v -ₚ x) *ₚ K(1/2)
  (K(7) *ₚ A *ₚ M *ₚ R, K(32) *ₚ v *ₚ A *ₚ N +ₚ K(49/2) *ₚ M ^ₚ 2 *ₚ R)

def earlySparseNum (x u w : Poly) : Poly :=
  let a := K(76/17)
  let Z₁ := earlySparseZ x u (w -ₚ x)
  let Z₂ := earlySparseZ x u (w +ₚ x)
  let kd := K(151/17) +ₚ K(9) *ₚ u +ₚ K(8) *ₚ x
  let om := kd -ₚ K(2) *ₚ (K(1) -ₚ x)
  let dn := (K(576/17) -ₚ K(8) *ₚ x) *ₚ om -ₚ K(9) *ₚ (K(2) -ₚ u -ₚ x) *ₚ kd
  let tn := dn ^ₚ 2
  let td := K(9) *ₚ om *ₚ (K(2) *ₚ dn -ₚ K(9) *ₚ om)
  let nc := K(64) *ₚ (a +ₚ K(2) *ₚ u) *ₚ (a +ₚ u)
  let dc := (K(8) *ₚ a +ₚ K(7) *ₚ u) ^ₚ 2
  let nb := K(8) *ₚ a +ₚ K(9) *ₚ u
  let db := K(8) *ₚ (a +ₚ u)
  let ln := nc *ₚ (nb *ₚ Z₁.2 *ₚ Z₂.2 +ₚ K(2) *ₚ db *ₚ (Z₁.1 *ₚ Z₂.2 +ₚ Z₂.1 *ₚ Z₁.2))
  let ld := dc *ₚ db *ₚ Z₁.2 *ₚ Z₂.2
  tn *ₚ ld -ₚ ln *ₚ td

private theorem earlySparseZ_eval (r : Fin 4 → ℝ) (x u v : Poly) :
    ((QutritSparse.eval r (earlySparseZ x u v).1, QutritSparse.eval r (earlySparseZ x u v).2):ℝ×ℝ) =
      coreHalfGapZ (QutritSparse.eval r x) (QutritSparse.eval r u) (QutritSparse.eval r v) := by
  simp only [earlySparseZ,coreHalfGapZ,eval_add,eval_sub,eval_mul,eval_pow,eval_rconst]
  apply Prod.ext <;> norm_num <;> ring <;> simp

private theorem earlySparseNum_eval (r : Fin 4 → ℝ) (x u w : Poly) :
    QutritSparse.eval r (earlySparseNum x u w)=
      coreHalfGapNumerator (QutritSparse.eval r x) (QutritSparse.eval r u) (QutritSparse.eval r w) := by
  unfold earlySparseNum coreHalfGapNumerator
  dsimp only
  simp only [eval_add,eval_sub,eval_mul,eval_pow,eval_rconst]
  have hz₁ := earlySparseZ_eval r x u (w -ₚ x)
  have hz₂ := earlySparseZ_eval r x u (w +ₚ x)
  rw [Prod.mk.injEq] at hz₁ hz₂
  simp only [eval_sub] at hz₁
  simp only [eval_add] at hz₂
  rw [hz₁.1,hz₁.2,hz₂.1,hz₂.2]
  norm_num

def earlySparseExpr : Poly :=
  let x := var0 *ₚ K(1/10)
  let u := K(2) -ₚ (K(2) *ₚ x +ₚ var1 *ₚ (K(1) -ₚ K(2) *ₚ x))
  let w := x +ₚ var2 *ₚ (K(2) -ₚ u -ₚ x)
  K(18529355702656250000000) *ₚ earlySparseNum x u w

def earlySparseTable : Poly :=
  psum (fun i => psum (fun j => psum (fun k =>
    term (i,j,k,0) (gapEarlyCoeff ![i,j,k]:ℚ)) 7) 14) 14

theorem earlySparse_checked : earlySparseExpr=earlySparseTable := by native_decide

private theorem earlySparseExpr_eval (r : Fin 3 → ℝ) :
    QutritSparse.eval (![r 0,r 1,r 2,0] : Fin 4 → ℝ) earlySparseExpr =
      (18529355702656250000000:ℝ)*gapEarlyExpr r := by
  simp only [earlySparseExpr,gapEarlyExpr,eval_mul,eval_rconst,earlySparseNum_eval,
    eval_var0,eval_var1,eval_var2,eval_add,eval_sub,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num
  ring_nf

private theorem earlySparseTable_eval (r : Fin 3 → ℝ) :
    QutritSparse.eval (![r 0,r 1,r 2,0] : Fin 4 → ℝ) earlySparseTable =
      ∑ k ∈ boxIndices 3 gapEarlyDegree, (gapEarlyCoeff k:ℝ)*∏ j, (r j)^(k j) := by
  rw [←ratBoxIndices_eq,ratBox_sum3]
  unfold gapEarlyDegree earlySparseTable
  simp only [eval_psum,eval_term,Rat.cast_intCast,mono,Fin.prod_univ_three,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,pow_zero,mul_one]
  rfl

theorem gapEarly_identity_sparse (r : Fin 3 → ℝ) :
    (18529355702656250000000:ℝ)*gapEarlyExpr r =
      ∑ k ∈ boxIndices 3 gapEarlyDegree, (gapEarlyCoeff k:ℝ)*∏ j, (r j)^(k j) := by
  rw [←earlySparseExpr_eval r, earlySparse_checked, earlySparseTable_eval]

theorem coreHalfGap_early_interior_nonneg (r : Fin 3 → ℝ) (hr : InUnitCube r) :
    0≤gapEarlyExpr r := by
  obtain ⟨i,y,hy,he⟩ := coreHalfGap_box_cover r hr
  have h := List.all_eq_true.mp gapEarly_checks i.val (List.mem_range.mpr i.isLt)
  have h' : (⟨i.val%7,Nat.mod_lt _ (by decide)⟩:Fin 7)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  dsimp only at h
  rw [h',fastCheckAffine3_eq] at h
  have hp := bernstein_affine_int_nonneg 3 (coreBoxD i) (coreBoxL i) (fun _ => 1)
    gapEarlyDegree gapEarlyCoeff (coreBoxD_pos i) h y (fun j => (hy j).1) (fun j => (hy j).2)
  rw [he,←gapEarly_identity_sparse] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

#print axioms gapEarly_identity_sparse
#print axioms coreHalfGap_early_interior_nonneg
end QuantumFormalizations.HammingBound
