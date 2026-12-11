module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound

open Matrix
open scoped Matrix BigOperators ComplexOrder

variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def matrixSlice (c : C) : ((B×C)→ℂ) →ₗ[ℂ] (B→ℂ) where
  toFun v b := v (b,c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A matrix whose columns, restricted to each C-fibre, lie in the same
column space has rank at most dim(C) times that column-space dimension. -/
theorem rank_le_fibre_product (F : Matrix (B×C) D ℂ) (G : Matrix B A ℂ)
    (h : ∀ j c, (fun b => F (b,c) j) ∈ Submodule.span ℂ (Set.range G.col)) :
    F.rank≤Fintype.card C*G.rank := by
  let R := Submodule.span ℂ (Set.range F.col)
  let S := Submodule.span ℂ (Set.range G.col)
  have hR (c : C) : R≤S.comap (matrixSlice c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j c
  let T : R →ₗ[ℂ] (C→S) :=
    { toFun := fun v c => ⟨matrixSlice c v, hR c v.property⟩
      map_add' := by intro v w; ext c b; rfl
      map_smul' := by intro a v; ext c b; rfl }
  have hi : Function.Injective T := by
    intro v w he
    apply Subtype.ext
    funext bc
    rcases bc with ⟨b,c⟩
    exact congrArg (fun f : C→S => (f c:B→ℂ) b) he
  have hl := LinearMap.finrank_le_finrank_of_injective hi
  rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
  change Module.finrank ℂ R ≤ Fintype.card C*Module.finrank ℂ S
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hl
  exact hl

variable [DecidableEq C]

noncomputable def repeatedMatrix (G : Matrix B A ℂ) : Matrix (B×C) (A×C) ℂ :=
  Matrix.of (fun bc ad => if bc.2=ad.2 then G bc.1 ad.1 else 0)

theorem repeatedMatrix_mulVec (G : Matrix B A ℂ) (v : A×C→ℂ) (b : B) (c : C) :
    (repeatedMatrix G).mulVec v (b,c)=G.mulVec (fun a => v (a,c)) b := by
  classical
  simp [Matrix.mulVec,dotProduct,repeatedMatrix,Fintype.sum_prod_type,ite_mul]

noncomputable def repeatedRangeEquiv (G : Matrix B A ℂ) :
    LinearMap.range (repeatedMatrix (C:=C) G).mulVecLin ≃ₗ[ℂ]
      (C → LinearMap.range G.mulVecLin) where
  toFun f c := ⟨fun b => (f:(B×C)→ℂ) (b,c), by
    obtain ⟨u,hu⟩ := f.property
    refine ⟨fun a => u (a,c),?_⟩
    funext b
    rw [←hu]
    exact (repeatedMatrix_mulVec G u b c).symm⟩
  invFun f := ⟨fun bc => (f bc.2:B→ℂ) bc.1, by
    let u : A×C→ℂ := fun ac => (Classical.choose (f ac.2).property) ac.1
    refine ⟨u,?_⟩
    funext bc
    rcases bc with ⟨b,c⟩
    change (repeatedMatrix G).mulVec u (b,c)=(f c:B→ℂ) b
    rw [repeatedMatrix_mulVec]
    exact congrFun (Classical.choose_spec (f c).property) b⟩
  map_add' := by intro a b; ext c j; rfl
  map_smul' := by intro a b; ext c j; rfl
  left_inv := by intro v; ext bc; rcases bc; rfl
  right_inv := by intro v; ext c b; rfl

theorem repeatedMatrix_rank (G : Matrix B A ℂ) :
    (repeatedMatrix (C:=C) G).rank=Fintype.card C*G.rank := by
  unfold Matrix.rank
  rw [(repeatedRangeEquiv (C:=C) G).finrank_eq,Module.finrank_pi_fintype,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] <;> rfl

section Singleton

variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

noncomputable def leftFlatten (psi : K→A→B→C→ℂ) : Matrix (A×K) (B×C) ℂ :=
  Matrix.of (fun ar bc => psi ar.2 ar.1 bc.1 bc.2)

noncomputable def marginalFlatten (psi : K→A→B→C→ℂ) : Matrix B (K×A×C) ℂ :=
  Matrix.of (fun b rac => psi rac.1 rac.2.1 b rac.2.2)

theorem flattenGram_left (psi : K→A→B→C→ℂ) (GA : Matrix A A ℂ)
    (hA : ∀ r r' a a', (∑ b, ∑ c, psi r a b c * star (psi r' a' b c)) =
      if r=r' then GA a a' else 0) :
    leftFlatten psi * (leftFlatten psi)ᴴ = repeatedMatrix (C:=K) GA := by
  ext ar ar'
  simpa only [leftFlatten,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Fintype.sum_prod_type,repeatedMatrix] using hA ar.2 ar'.2 ar.1 ar'.1

theorem flattenGram_marginal (psi : K→A→B→C→ℂ) (GB : Matrix B B ℂ)
    (hB : ∀ r r' b b', (∑ a, ∑ c, psi r a b c * star (psi r' a b' c)) =
      if r=r' then GB b b' else 0) :
    marginalFlatten psi * (marginalFlatten psi)ᴴ = (Fintype.card K:ℂ) • GB := by
  ext b b'
  simp only [marginalFlatten,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Fintype.sum_prod_type,Matrix.smul_apply]
  simp only [hB,if_pos rfl,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]

theorem rank_complex_smul (G : Matrix B B ℂ) (c : ℂ) (hc : c≠0) :
    (c • G).rank=G.rank := by
  unfold Matrix.rank
  have h : (c • G).mulVecLin = c • G.mulVecLin := by
    ext v j
    simp [Matrix.mulVec, dotProduct,Finset.mul_sum,mul_assoc,Matrix.smul_apply]
  rw [h,LinearMap.range_smul _ _ hc]

theorem singleton_one_side (psi : K→A→B→C→ℂ) (GA : Matrix A A ℂ) (GB : Matrix B B ℂ)
    (hA : ∀ r r' a a', (∑ b, ∑ c, psi r a b c * star (psi r' a' b c)) =
      if r=r' then GA a a' else 0)
    (hB : ∀ r r' b b', (∑ a, ∑ c, psi r a b c * star (psi r' a b' c)) =
      if r=r' then GB b b' else 0) :
    Fintype.card K*GA.rank≤Fintype.card C*GB.rank := by
  have hleft : (leftFlatten psi).rank=Fintype.card K*GA.rank := by
    rw [←Matrix.rank_self_mul_conjTranspose,flattenGram_left psi GA hA,repeatedMatrix_rank]
  have hright : (marginalFlatten psi).rank=GB.rank := by
    rw [←Matrix.rank_self_mul_conjTranspose,flattenGram_marginal psi GB hB,
      rank_complex_smul _ _ (by exact_mod_cast Fintype.card_ne_zero)]
  have h := rank_le_fibre_product (leftFlatten psi)ᵀ (marginalFlatten psi) (by
    intro ar c
    exact Submodule.subset_span ⟨(ar.2,ar.1,c),rfl⟩)
  rwa [Matrix.rank_transpose,hleft,hright] at h

/-- Purely algebraic bipartite-erasure rank argument for the Singleton
bound. The following layer derives both Gram assumptions from code distance. -/
theorem singleton_from_gram (psi : K→A→B→C→ℂ) (GA : Matrix A A ℂ) (GB : Matrix B B ℂ)
    (hA0 : 0<GA.rank) (hB0 : 0<GB.rank)
    (hA : ∀ r r' a a', (∑ b, ∑ c, psi r a b c * star (psi r' a' b c)) =
      if r=r' then GA a a' else 0)
    (hB : ∀ r r' b b', (∑ a, ∑ c, psi r a b c * star (psi r' a b' c)) =
      if r=r' then GB b b' else 0) :
    Fintype.card K≤Fintype.card C := by
  have h1 := singleton_one_side psi GA GB hA hB
  have h2 := singleton_one_side (fun r b a c => psi r a b c) GB GA hB hA
  have h := Nat.mul_le_mul h1 h2
  have h' : (Fintype.card K)^2*(GA.rank*GB.rank)≤
      (Fintype.card C)^2*(GA.rank*GB.rank) := by
    convert h using 1 <;> ring
  have hs := Nat.le_of_mul_le_mul_right h' (Nat.mul_pos hA0 hB0)
  by_contra hn
  have hlt := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hn) (by decide : 2≠0)
  exact (Nat.not_lt_of_ge hs) hlt

end Singleton

#print axioms QuantumFormalizations.HammingBound.singleton_from_gram
#print axioms QuantumFormalizations.HammingBound.repeatedMatrix_rank
#print axioms QuantumFormalizations.HammingBound.rank_le_fibre_product
end QuantumFormalizations.HammingBound
