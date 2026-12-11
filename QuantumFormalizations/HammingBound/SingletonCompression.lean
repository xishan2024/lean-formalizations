module

public import QuantumFormalizations.HammingBound.SingletonFiberRank
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators

variable {A B C K : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq K] [Nonempty K]

def codeLeftUnit (a a' : A) : Matrix (A×B×C) (A×B×C) ℂ :=
  Matrix.of (fun x y => if x.1=a' ∧ y.1=a ∧ x.2=y.2 then 1 else 0)

def codeMiddleUnit (b b' : B) : Matrix (A×B×C) (A×B×C) ℂ :=
  Matrix.of (fun x y => if x.2.1=b' ∧ y.2.1=b ∧ x.1=y.1 ∧ x.2.2=y.2.2 then 1 else 0)

private theorem sum_ite_const {ι : Type*} [Fintype ι] (p : Prop) [Decidable p]
    (f : ι → ℂ) : (∑ i, if p then f i else 0) = if p then ∑ i, f i else 0 := by
  split_ifs <;> simp_all

theorem compLeftUnit (U : Matrix (A×B×C) K ℂ) (a a' : A) (r r' : K) :
    (Uᴴ*codeLeftUnit (B:=B) (C:=C) a a'*U) r' r =
      ∑ b, ∑ c, U (a,b,c) r*star (U (a',b,c) r') := by
  classical
  have hv (x : A×B×C) : (codeLeftUnit (B:=B) (C:=C) a a' * U) x r =
      if x.1=a' then U (a,x.2) r else 0 := by
    rw [Matrix.mul_apply]
    by_cases hx : x.1 = a'
    · simp only [codeLeftUnit,Matrix.of_apply,hx,true_and,if_true,ite_mul,one_mul,zero_mul]
      have h (y : A×B×C) : (y.1=a ∧ x.2=y.2) ↔ y=(a,x.2) := by
        rcases y with ⟨y,z⟩
        simp [eq_comm]
      simp [h]
    · simp [codeLeftUnit,hx]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hv, Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  simp_rw [sum_ite_const]
  simp [mul_comm]

theorem compMiddleUnit (U : Matrix (A×B×C) K ℂ) (b b' : B) (r r' : K) :
    (Uᴴ*codeMiddleUnit (A:=A) (C:=C) b b'*U) r' r =
      ∑ a, ∑ c, U (a,b,c) r*star (U (a,b',c) r') := by
  classical
  have hv (x : A×B×C) : (codeMiddleUnit (A:=A) (C:=C) b b' * U) x r =
      if x.2.1=b' then U (x.1,b,x.2.2) r else 0 := by
    rw [Matrix.mul_apply]
    by_cases hx : x.2.1 = b'
    · simp only [codeMiddleUnit,Matrix.of_apply,hx,true_and,if_true,ite_mul,one_mul,zero_mul]
      have h (y : A×B×C) : (y.2.1=b ∧ x.1=y.1 ∧ x.2.2=y.2.2) ↔
          y=(x.1,b,x.2.2) := by
        rcases y with ⟨y,z,w⟩
        simp [Prod.mk.injEq,eq_comm,and_left_comm,and_comm]
      simp [h]
    · simp [codeMiddleUnit,hx]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hv, Matrix.conjTranspose_apply, Fintype.sum_prod_type, mul_ite, mul_zero]
  simp_rw [sum_ite_const]
  simp [mul_comm]

theorem projector_KL_to_code_KL {X : Type*} [Fintype X] (U : Matrix X K ℂ) (hU : Uᴴ*U=1)
    (E : Matrix X X ℂ) (lam : ℂ)
    (hP : (U*Uᴴ)*E*(U*Uᴴ)=lam • (U*Uᴴ)) :
    Uᴴ*E*U=lam • (1 : Matrix K K ℂ) := by
  have h := congrArg (fun M : Matrix X X ℂ => Uᴴ*M*U) hP
  change Uᴴ*((U*Uᴴ)*E*(U*Uᴴ))*U = Uᴴ*(lam • (U*Uᴴ))*U at h
  calc
    Uᴴ*E*U = Uᴴ*((U*Uᴴ)*E*(U*Uᴴ))*U := by
      symm
      simp only [←Matrix.mul_assoc]
      rw [hU,Matrix.one_mul]
      rw [Matrix.mul_assoc (Uᴴ*E*U) Uᴴ U,hU,Matrix.mul_one]
    _ = _ := by rw [h,Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc,hU,Matrix.one_mul,hU]

private theorem complex_rank_pos_of_nonzero {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℂ) (hG : G ≠ 0) : 0 < G.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_pos_iff_exists_ne_zero]
  classical
  have hx : ∃ j, G.col j ≠ 0 := by
    by_contra! hn
    apply hG
    ext i j
    exact congrFun (hn j) i
  obtain ⟨j,hj⟩ := hx
  exact ⟨⟨G.col j, Submodule.subset_span ⟨j,rfl⟩⟩,
    fun h => hj (congrArg Subtype.val h)⟩

theorem singleton_from_erasure_compressions (U : Matrix (A×B×C) K ℂ)
    (hU : Uᴴ*U=1)
    (hL : ∀ a a', ∃ lam : ℂ, Uᴴ*codeLeftUnit (B:=B) (C:=C) a a'*U =
      lam • (1 : Matrix K K ℂ))
    (hM : ∀ b b', ∃ lam : ℂ, Uᴴ*codeMiddleUnit (A:=A) (C:=C) b b'*U =
      lam • (1 : Matrix K K ℂ)) :
    Fintype.card K ≤ Fintype.card C := by
  classical
  let r0 : K := Classical.choice inferInstance
  let GA : Matrix A A ℂ := Matrix.of (fun a a' =>
    ∑ b, ∑ c, U (a,b,c) r0 * star (U (a',b,c) r0))
  let GB : Matrix B B ℂ := Matrix.of (fun b b' =>
    ∑ a, ∑ c, U (a,b,c) r0 * star (U (a,b',c) r0))
  have hn : (∑ a, ∑ b, ∑ c, U (a,b,c) r0 * star (U (a,b,c) r0)) = 1 := by
    have h := congrArg (fun G : Matrix K K ℂ => G r0 r0) hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      mul_comm] using h
  have htA : (∑ a, GA a a) = 1 := hn
  have htB : (∑ b, GB b b) = 1 := by
    change (∑ b, ∑ a, ∑ c, _) = 1
    rw [Finset.sum_comm]
    exact hn
  have hA0 : GA ≠ 0 := by
    intro heq
    rw [heq] at htA
    simpa using htA
  have hB0 : GB ≠ 0 := by
    intro heq
    rw [heq] at htB
    simpa using htB
  apply singleton_from_gram (fun r a b c => U (a,b,c) r) GA GB
    (complex_rank_pos_of_nonzero GA hA0) (complex_rank_pos_of_nonzero GB hB0)
  · intro r r' a a'
    obtain ⟨lam, hl⟩ := hL a a'
    have hGa : GA a a' = lam := by
      change (∑ b, ∑ c, _) = lam
      rw [← compLeftUnit U, hl]
      simp
    rw [← compLeftUnit U, hl, hGa]
    by_cases he : r=r'
    · subst r'
      simp
    · simp [he,Ne.symm he,Matrix.one_apply]
  · intro r r' b b'
    obtain ⟨lam, hl⟩ := hM b b'
    have hGb : GB b b' = lam := by
      change (∑ a, ∑ c, _) = lam
      rw [← compMiddleUnit U, hl]
      simp
    rw [← compMiddleUnit U, hl, hGb]
    by_cases he : r=r'
    · subst r'
      simp
    · simp [he,Ne.symm he,Matrix.one_apply]

#print axioms QuantumFormalizations.HammingBound.singleton_from_erasure_compressions
#print axioms QuantumFormalizations.HammingBound.compLeftUnit
#print axioms QuantumFormalizations.HammingBound.compMiddleUnit
#print axioms QuantumFormalizations.HammingBound.projector_KL_to_code_KL
end QuantumFormalizations.HammingBound
