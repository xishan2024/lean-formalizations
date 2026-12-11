module

public import QuantumFormalizations.Werner.SpinScores
public import QuantumFormalizations.Werner.TraceLeft

/-! Finite, positive product decompositions for critical two-qubit
conditional states. The three opposite-spin measure-and-prepare
channels implement qubit depolarization with parameter −1/3. -/

@[expose] public section

noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
namespace WernerThreshold

inductive ProductSeparable : Bipartite 2 → Prop
  | zero : ProductSeparable 0
  | tensor {A B : Local 2} (hA : A.PosSemidef) (hB : B.PosSemidef) :
      ProductSeparable (localTensor A B)
  | add {A B : Bipartite 2} (hA : ProductSeparable A) (hB : ProductSeparable B) :
      ProductSeparable (A+B)
  | scale {A : Bipartite 2} (r : ℝ) (hr : 0≤r) (hA : ProductSeparable A) :
      ProductSeparable ((r:ℂ) • A)

theorem productSeparable_finset_sum {J : Type*} (t : Finset J) (A : J → Bipartite 2)
    (h : ∀ j ∈ t, ProductSeparable (A j)) : ProductSeparable (∑ j ∈ t, A j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using ProductSeparable.zero
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

def qubitDepol (s : ℂ) (A : Local 2) : Local 2 :=
  s • A + ((1-s)/2 * A.trace) • (1 : Local 2)

def qubitSpinFlip : Local 2 := !![(0:ℂ),-1;1,0]

theorem qubitDepol_negOne (A : Local 2) :
    qubitDepol (-1) A = qubitSpinFlip * Aᵀ * qubitSpinFlipᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDepol,qubitSpinFlip,Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.vecMul,dotProduct,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem qubitDepol_negOne_posSemidef (A : Local 2) (hA : A.PosSemidef) :
    (qubitDepol (-1) A).PosSemidef := by
  rw [qubitDepol_negOne]
  exact hA.transpose.mul_mul_conjTranspose_same _

def pauliAxis (k : Fin 3) : Fin 3 → ℝ := Pi.single k 1

theorem pauliAxis_unit (k : Fin 3) : dotProduct (pauliAxis k) (pauliAxis k)=1 := by
  rw [pauliAxis, dotProduct_single_one]
  simp

def oppositeQubit (a : Fin 2) : Fin 2 := if a=0 then 1 else 0

def pauliRay (k : Fin 3) (a : Fin 2) : Fin 2 → ℂ :=
  if k=0 then ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹*(qubitOutcomeSign a:ℂ)]
  else if k=1 then ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹*(qubitOutcomeSign a:ℂ)*Complex.I]
  else Pi.single a 1

private theorem realSqrt2_sq_complex : (((Real.sqrt 2)⁻¹ : ℝ):ℂ)^2=1/2 := by
  have hr : ((Real.sqrt 2)⁻¹ : ℝ)^2=1/2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← Complex.ofReal_pow, hr]
  norm_num

theorem pauliRay_outer (k : Fin 3) (a : Fin 2) :
    outer (pauliRay k a) = spinEffect (pauliAxis k) a := by
  ext i j
  fin_cases k <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [outer,pauliRay,qubitOutcomeSign,spinEffect,spin,pauliAxis,Matrix.one_apply,
      Complex.conj_ofReal, Complex.conj_I, map_mul, Complex.ofReal_inv,Complex.I_mul_I,
      Pi.single_apply, Matrix.vecHead,Matrix.vecTail] <;>
    first
    | rfl
    | ring_nf <;> simp [_root_.inv_pow, ← Complex.ofReal_pow,
        Real.sq_sqrt (by norm_num : (0:ℝ)≤2), realSqrt2_sq_complex, Complex.I_sq] <;> ring

theorem qubitDepol_negThird_measure_prepare (A : Local 2) :
    qubitDepol (-(1:ℂ)/3) A =
      (1/3 : ℂ) • ∑ k : Fin 3, ∑ a : Fin 2,
        (trace (spinEffect (pauliAxis k) a * A)) • spinEffect (pauliAxis k) (oppositeQubit a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitDepol, spinEffect,spin,pauliAxis,oppositeQubit,Matrix.one_apply,
      Matrix.trace,Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three,Fin.sum_univ_two,Pi.single_apply,Matrix.vecHead,Matrix.vecTail,
      Matrix.smul_apply,smul_eq_mul,Matrix.add_apply, Matrix.neg_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

#print axioms WernerThreshold.qubitDepol_negThird_measure_prepare
end WernerThreshold
