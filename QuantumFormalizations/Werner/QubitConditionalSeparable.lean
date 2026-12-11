module

public import QuantumFormalizations.Werner.QubitSeparableContractions

/-! Every physical conditional operator of two critical Werner qubit pairs
is separable across Bob's two qubits. No separability criterion is assumed. -/

@[expose] public section

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
namespace WernerThreshold

private theorem localTensor_add_left₂ (A B C : Local 2) :
    localTensor (A+B) C=localTensor A C+localTensor B C := by
  ext i j
  simp [localTensor,Matrix.add_apply,add_mul]

private theorem localTensor_add_right₂ (A B C : Local 2) :
    localTensor A (B+C)=localTensor A B+localTensor A C := by
  ext i j
  simp [localTensor,Matrix.add_apply,mul_add]

def leftPrepareLinear : Bipartite 2 →ₗ[ℂ] Bipartite 2 where
  toFun := leftMeasurePrepare
  map_add' A B := by
    unfold leftMeasurePrepare compressLeft
    simp_rw [Matrix.mul_add,Matrix.add_mul,qubitDepol_add,localTensor_add_right₂,Finset.sum_add_distrib]
  map_smul' c A := by
    unfold leftMeasurePrepare compressLeft
    simp_rw [Matrix.mul_smul,Matrix.smul_mul,qubitDepol_smul,localTensor_smul_right,Finset.smul_sum,RingHom.id_apply]

def rightPrepareLinear : Bipartite 2 →ₗ[ℂ] Bipartite 2 where
  toFun := rightMeasurePrepare
  map_add' A B := by
    unfold rightMeasurePrepare compressRight
    simp_rw [Matrix.mul_add,Matrix.add_mul,qubitDepol_add,localTensor_add_left₂,Finset.sum_add_distrib]
  map_smul' c A := by
    unfold rightMeasurePrepare compressRight
    simp_rw [Matrix.mul_smul,Matrix.smul_mul,qubitDepol_smul,localTensor_smul_left,Finset.smul_sum,RingHom.id_apply]

def traceIdentityLinear : Bipartite 2 →ₗ[ℂ] Bipartite 2 where
  toFun A := A.trace • (1:Bipartite 2)
  map_add' A B := by rw [Matrix.trace_add,add_smul]
  map_smul' c A := by simp [Matrix.trace_smul,smul_eq_mul,smul_smul]

def separableTwinConditional : Bipartite 2 →ₗ[ℂ] Bipartite 2 :=
  (1/4 : ℂ) • ((1/8 : ℂ) • (leftPrepareLinear + rightPrepareLinear) + (1/16 : ℂ) • traceIdentityLinear)

def criticalTwinConditional : Bipartite 2 →ₗ[ℂ] Bipartite 2 where
  toFun A := twinConditional A (twinState (state 2 (critical 2)))
  map_add' A B := twinConditional_add A B _
  map_smul' c A := twinConditional_smul c A _

theorem conditional_qubit_critical_depol (A : Local 2) :
    conditional A (state 2 (critical 2)) = (1/2 : ℂ) • qubitDepol (-(1:ℂ)/2) A := by
  rw [conditional_critical (by decide : 2≤2)]
  ext i j
  simp [qubitDepol,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem qubit_conditional_separable_formula_of_tensor (A B : Local 2) :
    criticalTwinConditional (localTensor A B) = separableTwinConditional (localTensor A B) := by
  change twinConditional (localTensor A B) _ =
    (1/4 : ℂ) • ((1/8 : ℂ) • (leftMeasurePrepare (localTensor A B) + rightMeasurePrepare (localTensor A B)) +
      (1/16 : ℂ) • ((localTensor A B).trace • (1:Bipartite 2)))
  rw [twinConditional_tensor, conditional_qubit_critical_depol, conditional_qubit_critical_depol]
  have hl := leftMeasurePrepare_product A B
  have hr := rightMeasurePrepare_product A B
  have hL : leftMeasurePrepare (localTensor A B) =
      (3:ℂ) • localTensor (qubitDepol (-(1:ℂ)/3) A) (qubitDepol (-1) B) := by
    rw [← hl,smul_smul]
    norm_num
  have hR : rightMeasurePrepare (localTensor A B) =
      (3:ℂ) • localTensor (qubitDepol (-1) A) (qubitDepol (-(1:ℂ)/3) B) := by
    rw [← hr,smul_smul]
    norm_num
  rw [hL,hR,localTensor_trace]
  ext ⟨i,k⟩ ⟨j,l⟩
  have hid : (1 : Bipartite 2) (i,k) (j,l) =
      (1 : Local 2) i j * (1 : Local 2) k l := by
    simp only [Matrix.one_apply,Prod.mk.injEq]
    by_cases h : i=j <;> by_cases h' : k=l <;> simp [h,h']
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,localTensor,qubitDepol,hid]
  ring

theorem twin_matrix_unit_expansion (A : Bipartite 2) :
    A = ∑ p : Twin 2, ∑ q : Twin 2, A p q •
      localTensor (matrixUnit p.1 q.1) (matrixUnit p.2 q.2) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,localTensor,matrixUnit,
      Fintype.sum_prod_type,Fin.sum_univ_two]

theorem qubit_conditional_separable_formula (A : Bipartite 2) :
    criticalTwinConditional A=separableTwinConditional A := by
  let T := ∑ p : Twin 2, ∑ q : Twin 2, A p q •
      localTensor (matrixUnit p.1 q.1) (matrixUnit p.2 q.2)
  have he : A=T := twin_matrix_unit_expansion A
  calc
    _ = criticalTwinConditional T := congrArg criticalTwinConditional he
    _ = separableTwinConditional T := by
      dsimp only [T]
      simp_rw [map_sum,map_smul,qubit_conditional_separable_formula_of_tensor]
    _ = _ := congrArg separableTwinConditional he.symm

theorem positive_qubit_indexed_trace (A : Bipartite 2) (hA : A.PosSemidef) :
    0 ≤ A.trace := by
  change 0 ≤ ∑ i, A i i
  apply Finset.sum_nonneg
  intro i _
  have h := hA.dotProduct_mulVec_nonneg (Pi.single i 1)
  have hs : star (Pi.single i (1:ℂ) : Twin 2 → ℂ) = Pi.single i 1 := by
    ext j
    by_cases he : j=i <;> simp [Pi.single_apply,he]
  rw [hs, Matrix.mulVec_single_one, single_dotProduct, one_mul] at h
  exact h

theorem critical_qubit_twin_conditionals_separable (A : Bipartite 2) (hA : A.PosSemidef) :
    ProductSeparable (twinConditional A (twinState (state 2 (critical 2)))) := by
  change ProductSeparable (criticalTwinConditional A)
  rw [qubit_conditional_separable_formula]
  have ht := (RCLike.nonneg_iff (K:=ℂ)).mp (positive_qubit_indexed_trace A hA)
  have ht' : ((A.trace.re : ℝ):ℂ)=A.trace := by
    apply Complex.ext
    · simp
    · exact ht.2.symm
  have hI : ProductSeparable (1:Bipartite 2) := by
    have he : localTensor (1 : Local 2) 1 = 1 := by
      ext ⟨a,b⟩ ⟨c,e⟩
      simp only [localTensor,Matrix.one_apply,Prod.mk.injEq]
      by_cases h : a=c <;> by_cases h' : b=e <;> simp [h,h']
    rw [← he]
    exact ProductSeparable.tensor Matrix.PosSemidef.one Matrix.PosSemidef.one
  have hA' := ((leftMeasurePrepare_separable A hA).add (rightMeasurePrepare_separable A hA)).scale (1/8) (by norm_num)
  have hB := (hI.scale A.trace.re ht.1).scale (1/16) (by norm_num)
  rw [ht'] at hB
  have h := (hA'.add hB).scale (1/4) (by norm_num)
  change ProductSeparable ((1/4 : ℂ) • ((1/8 : ℂ) • (leftMeasurePrepare A + rightMeasurePrepare A) +
      (1/16 : ℂ) • (A.trace • (1:Bipartite 2))))
  push_cast at h
  exact h

#print axioms WernerThreshold.critical_qubit_twin_conditionals_separable
end WernerThreshold
