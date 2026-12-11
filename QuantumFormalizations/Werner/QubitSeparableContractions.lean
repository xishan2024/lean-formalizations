module

public import QuantumFormalizations.Werner.QubitSeparabilityBase

/-! Rank-one effect contractions preserve matrix positivity and factor on
product inputs; all constructions are explicit. -/

@[expose] public section

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
namespace WernerThreshold

def liftLeft (v : Fin 2 → ℂ) : Matrix (Twin 2) (Fin 2) ℂ :=
  fun p j => if p.2=j then v p.1 else 0

def liftRight (v : Fin 2 → ℂ) : Matrix (Twin 2) (Fin 2) ℂ :=
  fun p j => if p.1=j then v p.2 else 0

def compressLeft (v : Fin 2 → ℂ) (A : Bipartite 2) : Local 2 :=
  (liftLeft v)ᴴ * A * liftLeft v

def compressRight (v : Fin 2 → ℂ) (A : Bipartite 2) : Local 2 :=
  (liftRight v)ᴴ * A * liftRight v

theorem compressLeft_posSemidef (v : Fin 2 → ℂ) (A : Bipartite 2) (ha : A.PosSemidef) :
    (compressLeft v A).PosSemidef := ha.conjTranspose_mul_mul_same (liftLeft v)

theorem compressRight_posSemidef (v : Fin 2 → ℂ) (A : Bipartite 2) (ha : A.PosSemidef) :
    (compressRight v A).PosSemidef := ha.conjTranspose_mul_mul_same (liftRight v)

theorem compressLeft_tensor (v : Fin 2 → ℂ) (A B : Local 2) :
    compressLeft v (localTensor A B)=sesqMatrix A v v • B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compressLeft,liftLeft,localTensor,Matrix.conjTranspose_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      sesqMatrix_expand,Complex.star_def] <;> ring

theorem compressRight_tensor (v : Fin 2 → ℂ) (A B : Local 2) :
    compressRight v (localTensor A B)=sesqMatrix B v v • A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compressRight,liftRight,localTensor,Matrix.conjTranspose_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      sesqMatrix_expand,Complex.star_def] <;> ring

theorem qubitDepol_add (s : ℂ) (A B : Local 2) :
    qubitDepol s (A+B)=qubitDepol s A+qubitDepol s B := by
  ext i j
  simp [qubitDepol,Matrix.trace_add,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem qubitDepol_smul (s c : ℂ) (A : Local 2) :
    qubitDepol s (c • A)=c • qubitDepol s A := by
  ext i j
  simp [qubitDepol,Matrix.trace_smul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem localTensor_smul_left {d : ℕ} (c : ℂ) (A B : Local d) :
    localTensor (c • A) B=c • localTensor A B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [localTensor,Matrix.smul_apply,smul_eq_mul]
  ring

theorem localTensor_smul_right {d : ℕ} (c : ℂ) (A B : Local d) :
    localTensor A (c • B)=c • localTensor A B := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [localTensor,Matrix.smul_apply,smul_eq_mul]
  ring

def leftMeasurePrepare (T : Bipartite 2) : Bipartite 2 :=
  ∑ k : Fin 3, ∑ a : Fin 2, localTensor (spinEffect (pauliAxis k) (oppositeQubit a))
    (qubitDepol (-1) (compressLeft (pauliRay k a) T))

def rightMeasurePrepare (T : Bipartite 2) : Bipartite 2 :=
  ∑ k : Fin 3, ∑ a : Fin 2, localTensor
    (qubitDepol (-1) (compressRight (pauliRay k a) T))
    (spinEffect (pauliAxis k) (oppositeQubit a))

theorem leftMeasurePrepare_separable (T : Bipartite 2) (hT : T.PosSemidef) :
    ProductSeparable (leftMeasurePrepare T) := by
  unfold leftMeasurePrepare
  apply productSeparable_finset_sum
  intro k _
  apply productSeparable_finset_sum
  intro a _
  exact ProductSeparable.tensor (spinEffect_posSemidef _ (pauliAxis_unit k) _)
    (qubitDepol_negOne_posSemidef _ (compressLeft_posSemidef _ _ hT))

theorem rightMeasurePrepare_separable (T : Bipartite 2) (hT : T.PosSemidef) :
    ProductSeparable (rightMeasurePrepare T) := by
  unfold rightMeasurePrepare
  apply productSeparable_finset_sum
  intro k _
  apply productSeparable_finset_sum
  intro a _
  exact ProductSeparable.tensor (qubitDepol_negOne_posSemidef _ (compressRight_posSemidef _ _ hT))
    (spinEffect_posSemidef _ (pauliAxis_unit k) _)

theorem leftMeasurePrepare_product (A B : Local 2) :
    (1/3 : ℂ) • leftMeasurePrepare (localTensor A B) =
      localTensor (qubitDepol (-(1:ℂ)/3) A) (qubitDepol (-1) B) := by
  simp_rw [leftMeasurePrepare,compressLeft_tensor, qubitDepol_smul, localTensor_smul_right,
    qubitDepol_negThird_measure_prepare A, localTensor_smul_left]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,localTensor,Finset.sum_mul]
  apply congrArg (fun z : ℂ => (1/3:ℂ)*z)
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  rw [show sesqMatrix A (pauliRay q a) (pauliRay q a) =
    trace (spinEffect (pauliAxis q) a * A) by rw [← pauliRay_outer, trace_outer_mul]]
  ring

theorem rightMeasurePrepare_product (A B : Local 2) :
    (1/3 : ℂ) • rightMeasurePrepare (localTensor A B) =
      localTensor (qubitDepol (-1) A) (qubitDepol (-(1:ℂ)/3) B) := by
  simp_rw [rightMeasurePrepare,compressRight_tensor, qubitDepol_smul, localTensor_smul_left,
    qubitDepol_negThird_measure_prepare B, localTensor_smul_right]
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,localTensor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro a _
  rw [show sesqMatrix B (pauliRay q a) (pauliRay q a) =
    trace (spinEffect (pauliAxis q) a * B) by rw [← pauliRay_outer, trace_outer_mul]]
  ring

#print axioms WernerThreshold.leftMeasurePrepare_separable
#print axioms WernerThreshold.leftMeasurePrepare_product
end WernerThreshold
