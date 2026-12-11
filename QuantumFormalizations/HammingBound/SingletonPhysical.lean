module

public import QuantumFormalizations.HammingBound.PhysicalFramePolynomial
public import QuantumFormalizations.HammingBound.SingletonCompression

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators

variable {ι κ A B C : Type*} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Read a configuration in the three disjoint pieces of its site set. -/
def splitSites {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n) :
    (Fin n → ι) ≃ ((A → ι) × (B → ι) × (C → ι)) where
  toFun x := (fun a => x (f (.inl a)),fun b => x (f (.inr (.inl b))),
    fun c => x (f (.inr (.inr c))))
  invFun x i := Sum.elim x.1 (Sum.elim x.2.1 x.2.2) (f.symm i)
  left_inv x := by
    funext i
    obtain ⟨j,rfl⟩ := f.surjective i
    rcases j with a | b
    · simp
    · rcases b with b | c <;> simp
  right_inv x := by
    rcases x with ⟨a,b,c⟩
    simp

theorem reindexCodeIsometry {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n)
    (U : Matrix (Fin n → ι) κ ℂ) (hU : Uᴴ * U = 1) :
    (U.submatrix (splitSites f).symm id)ᴴ * U.submatrix (splitSites f).symm id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU]
  rfl

theorem reindexCodeCompression {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n)
    (U : Matrix (Fin n → ι) κ ℂ)
    (M : Matrix ((A → ι) × (B → ι) × (C → ι)) ((A → ι) × (B → ι) × (C → ι)) ℂ)
    (lam : ℂ)
    (h : Uᴴ * M.submatrix (splitSites f) (splitSites f) * U = lam • (1 : Matrix κ κ ℂ)) :
    (U.submatrix (splitSites f).symm id)ᴴ * M * U.submatrix (splitSites f).symm id =
      lam • (1 : Matrix κ κ ℂ) := by
  let e : (Fin n → ι) ≃ ((A → ι) × (B → ι) × (C → ι)) := splitSites f
  have he : M = (M.submatrix e e).submatrix e.symm e.symm := by
    ext i j
    simp
  change (U.submatrix e.symm id)ᴴ * M * U.submatrix e.symm id = _
  rw [he, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, h]
  rfl

private theorem complement_delta {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → ι) :
    (∏ j ∈ Sᶜ, localDelta (x j) (y j)) =
      if ∀ j ∉ S, x j = y j then 1 else 0 := by
  classical
  split_ifs with h
  · apply Finset.prod_eq_one
    intro j hj
    simp [localDelta, h j (Finset.mem_compl.mp hj)]
  · push_neg at h
    obtain ⟨j,hj,he⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_compl.mpr hj) (by simp [localDelta,he])

def leftSites {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n) : Finset (Fin n) :=
  Finset.univ.map (Function.Embedding.inl.trans f.toEmbedding)

def middleSites {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n) : Finset (Fin n) :=
  Finset.univ.map (Function.Embedding.inl.trans
    (Function.Embedding.inr.trans f.toEmbedding))

private theorem mem_leftSites {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n) (i : A ⊕ (B ⊕ C)) :
    f i ∈ leftSites f ↔ ∃ a : A, Sum.inl a = i := by
  simp [leftSites, Finset.mem_map]

private theorem mem_middleSites {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n) (i : A ⊕ (B ⊕ C)) :
    f i ∈ middleSites f ↔ ∃ b : B, Sum.inr (Sum.inl b) = i := by
  simp [middleSites, Finset.mem_map]

private theorem equiv_left_outside {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n)
    (x y : Fin n → ι) :
    (∀ j ∉ leftSites f, x j = y j) ↔ (splitSites f x).2 = (splitSites f y).2 := by
  constructor
  · intro h
    apply Prod.ext
    · funext b
      exact h _ (by simp [mem_leftSites])
    · funext c
      exact h _ (by simp [mem_leftSites])
  · intro h j hj
    obtain ⟨i,rfl⟩ := f.surjective j
    rcases i with a | i
    · exact (hj (by simp [mem_leftSites])).elim
    · rcases i with b | c
      · exact congrFun (congrArg Prod.fst h) b
      · exact congrFun (congrArg Prod.snd h) c

private theorem equiv_middle_outside {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n)
    (x y : Fin n → ι) :
    (∀ j ∉ middleSites f, x j = y j) ↔
      ((splitSites f x).1 = (splitSites f y).1 ∧
        (splitSites f x).2.2 = (splitSites f y).2.2) := by
  constructor
  · intro h
    constructor
    · funext a
      exact h _ (by simp [mem_middleSites])
    · funext c
      exact h _ (by simp [mem_middleSites])
  · rintro ⟨hA,hC⟩ j hj
    obtain ⟨i,rfl⟩ := f.surjective j
    rcases i with a | i
    · exact congrFun hA a
    · rcases i with b | c
      · exact (hj (by simp [mem_middleSites])).elim
      · exact congrFun hC c

private theorem leftUnit_physical_support {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n)
    (a a' : A → ι) :
    supportedCodeOperator n (leftSites f)
      ((codeLeftUnit (B:=B→ι) (C:=C→ι) a a').submatrix (splitSites f) (splitSites f)) := by
  classical
  let i (k : A) : leftSites f := ⟨f (.inl k), (mem_leftSites f _).2 ⟨k,rfl⟩⟩
  refine ⟨Matrix.of (fun x y => if (fun k => x (i k)) = a' ∧
    (fun k => y (i k)) = a then 1 else 0), ?_⟩
  intro x y
  rw [complement_delta]
  simp only [equiv_left_outside f]
  change (if (splitSites f x).1=a' ∧ (splitSites f y).1=a ∧
    (splitSites f x).2=(splitSites f y).2 then (1:ℂ) else 0) = _
  change _ = (if (splitSites f x).1=a' ∧ (splitSites f y).1=a then 1 else 0) *
    (if (splitSites f x).2=(splitSites f y).2 then 1 else 0)
  split_ifs <;> simp_all

private theorem middleUnit_physical_support {n : ℕ} (f : A ⊕ (B ⊕ C) ≃ Fin n)
    (b b' : B → ι) :
    supportedCodeOperator n (middleSites f)
      ((codeMiddleUnit (A:=A→ι) (C:=C→ι) b b').submatrix (splitSites f) (splitSites f)) := by
  classical
  let i (k : B) : middleSites f := ⟨f (.inr (.inl k)), (mem_middleSites f _).2 ⟨k,rfl⟩⟩
  refine ⟨Matrix.of (fun x y => if (fun k => x (i k)) = b' ∧
    (fun k => y (i k)) = b then 1 else 0), ?_⟩
  intro x y
  rw [complement_delta]
  simp only [equiv_middle_outside f]
  change (if (splitSites f x).2.1=b' ∧ (splitSites f y).2.1=b ∧
    (splitSites f x).1=(splitSites f y).1 ∧ (splitSites f x).2.2=(splitSites f y).2.2
    then (1:ℂ) else 0) = _
  change _ = (if (splitSites f x).2.1=b' ∧ (splitSites f y).2.1=b then 1 else 0) *
    (if (splitSites f x).1=(splitSites f y).1 ∧ (splitSites f x).2.2=(splitSites f y).2.2
    then 1 else 0)
  split_ifs <;> simp_all

theorem physicalCode_singleton_split {n d : ℕ} [Nonempty κ] (f : A ⊕ (B ⊕ C) ≃ Fin n)
    (U : Matrix (Fin n → ι) κ ℂ) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U)
    (ha : Fintype.card A < d) (hb : Fintype.card B < d) :
    Fintype.card κ ≤ (Fintype.card ι)^(Fintype.card C) := by
  classical
  have hsa : (leftSites f).card < d := by simpa [leftSites] using ha
  have hsb : (middleSites f).card < d := by simpa [middleSites] using hb
  rw [← Fintype.card_fun]
  apply singleton_from_erasure_compressions _ (reindexCodeIsometry f U hU)
  · intro a a'
    obtain ⟨lam,hl⟩ := hd (leftSites f) hsa _ (leftUnit_physical_support f a a')
    exact ⟨lam, reindexCodeCompression f U _ lam (projector_KL_to_code_KL U hU _ lam hl)⟩
  · intro b b'
    obtain ⟨lam,hl⟩ := hd (middleSites f) hsb _ (middleUnit_physical_support f b b')
    exact ⟨lam, reindexCodeCompression f U _ lam (projector_KL_to_code_KL U hU _ lam hl)⟩

theorem physicalCode_length_from_radius {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ)
    (ht : 2*t<d) : 4*t+1≤n := by
  classical
  by_contra! hn
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let f : Fin (n/2) ⊕ (Fin (n-n/2) ⊕ Fin 0) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp; omega)
  have hh := physicalCode_singleton_split f U hU hd (by simp; omega) (by simp; omega)
  simp at hh
  omega

/-- Nontrivial physical-code Hamming inequality in all local dimensions at least four,
with no separate code-length or enumerator hypotheses. -/
theorem physicalCode_hamming_high_unconditional {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 4≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d) :
    (Fintype.card κ:ℝ)*
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ)≤(Fintype.card ι:ℝ)^n := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  by_cases hz : t=0
  · subst t
    have hr : Fintype.card κ ≤ (Fintype.card ι)^n := by
      have h := (Matrix.rank_mul_le_right Uᴴ U).trans U.rank_le_card_height
      rw [hU, Matrix.rank_one] at h
      simpa [Fintype.card_fun] using h
    simpa [binomialVolume, binomialWeight] using (show (Fintype.card κ:ℝ)≤(Fintype.card ι:ℝ)^n by exact_mod_cast hr)
  · exact physicalCode_hamming_high n d t U hq hU hd (by omega)
      (physicalCode_length_from_radius U hU hd hk ht) ht

#print axioms QuantumFormalizations.HammingBound.physicalCode_hamming_high_unconditional
#print axioms QuantumFormalizations.HammingBound.physicalCode_length_from_radius
#print axioms QuantumFormalizations.HammingBound.reindexCodeCompression
end QuantumFormalizations.HammingBound
