module

public import QuantumFormalizations.HammingBound.PhysicalFramePolynomial

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
variable [DecidableEq A] [DecidableEq B] [DecidableEq K]

private def rainsInsertion (f : A ↪ B) : Matrix B A ℂ :=
  Matrix.of fun b a => if b = f a then 1 else 0

private theorem rainsInsertion_pull (f : A ↪ B) (E : Matrix B B ℂ) :
    (rainsInsertion f)ᴴ * E * rainsInsertion f = E.submatrix f f := by
  ext a b
  have h₁ (j : B) : ((rainsInsertion f)ᴴ * E) a j = E (f a) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (f a)]
    · simp [rainsInsertion]
    · intro x _ hx
      simp [rainsInsertion, hx]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (f b)]
  · rw [h₁]
    simp [rainsInsertion]
  · intro x _ hx
    simp [rainsInsertion, hx]
  · simp

private theorem rainsInsertion_iso (f : A ↪ B) :
    (rainsInsertion f)ᴴ * rainsInsertion f = 1 := by
  have h := rainsInsertion_pull f (1 : Matrix B B ℂ)
  rw [Matrix.mul_one] at h
  rw [h]
  ext a b
  simp [Matrix.one_apply, f.injective.eq_iff]

private theorem rainsInsertion_code_iso (f : A ↪ B) (U : Matrix A K ℂ)
    (hU : Uᴴ * U = 1) :
    (rainsInsertion f * U)ᴴ * (rainsInsertion f * U) = 1 := by
  calc
    _ = Uᴴ * ((rainsInsertion f)ᴴ * rainsInsertion f) * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [rainsInsertion_iso, Matrix.mul_one,hU]

private theorem rainsInsertion_compress (f : A ↪ B) (U : Matrix A K ℂ)
    (E : Matrix B B ℂ) (c : ℂ)
    (h : (U * Uᴴ) * E.submatrix f f * (U * Uᴴ) = c • (U * Uᴴ)) :
    let V := rainsInsertion f * U
    (V * Vᴴ) * E * (V * Vᴴ) = c • (V * Vᴴ) := by
  let J := rainsInsertion f
  let P := U * Uᴴ
  change P * E.submatrix f f * P = c • P at h
  change (J * U * (J * U)ᴴ) * E * (J * U * (J * U)ᴴ) =
    c • (J * U * (J * U)ᴴ)
  have hv : J * U * (J * U)ᴴ = J * P * Jᴴ := by
    simp only [P,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hv]
  calc
    _ = J * (P * (Jᴴ * E * J) * P) * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = J * (c • P) * Jᴴ := by unfold J; rw [rainsInsertion_pull,h]
    _ = _ := by rw [Matrix.mul_smul, Matrix.smul_mul]

variable {ι υ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable [Fintype υ] [DecidableEq υ] [Nonempty υ]

private def rainsAncillaIndex {n N : ℕ} (h : n ≤ N) (zero : ι) :
    (Fin n → ι) ↪ (Fin N → ι) where
  toFun a j := if hj : j.val < n then a ⟨j.val,hj⟩ else zero
  inj' a b hab := by
    funext j
    have hh := congrFun hab (Fin.castLE h j)
    simpa [j.isLt] using hh

private theorem rainsAncillaIndex_apply_in {n N : ℕ} (h : n ≤ N) (zero : ι)
    (a : Fin n → ι) (j : Fin n) :
    rainsAncillaIndex h zero a (Fin.castLE h j) = a j := by
  change (if hj : j.val < n then a ⟨j.val,hj⟩ else zero) = a j
  rw [dif_pos j.isLt]

private theorem rainsAncillaIndex_apply_out {n N : ℕ} (h : n ≤ N) (zero : ι)
    (a : Fin n → ι) (j : Fin N) (hj : ¬ j.val < n) :
    rainsAncillaIndex h zero a j = zero := by
  change (if hlt : j.val < n then a ⟨j.val,hlt⟩ else zero) = zero
  exact dif_neg hj

private theorem rainsAncilla_supported {n N : ℕ} (h : n ≤ N) (zero : ι)
    (S : Finset (Fin N)) (E : Matrix (Fin N → ι) (Fin N → ι) ℂ)
    (hE : supportedCodeOperator N S E) :
    ∃ T : Finset (Fin n), T.card ≤ S.card ∧
      supportedCodeOperator n T (E.submatrix (rainsAncillaIndex h zero) (rainsAncillaIndex h zero)) := by
  classical
  let f : Fin n ↪ Fin N := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  let T : Finset (Fin n) := Finset.univ.filter fun j => f j ∈ S
  have hm (j : Fin n) : j ∈ T ↔ f j ∈ S := by simp [T]
  have hc : T.card ≤ S.card := by
    have hs : T.map f ⊆ S := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
      exact (hm k).1 hk
    exact (Finset.card_map f).symm.trans_le (Finset.card_le_card hs)
  obtain ⟨M,hM⟩ := hE
  let extend (a : T → ι) (j : S) : ι :=
    if hj : j.val.val < n then a ⟨⟨j.val.val,hj⟩,(hm _).2 (by simp [f,Fin.castLE,j.property])⟩
    else zero
  refine ⟨T,hc,Matrix.of (fun a b => M (extend a) (extend b)),?_⟩
  intro a b
  let g := rainsAncillaIndex h zero
  change E (g a) (g b) = M (extend (fun j => a j)) (extend (fun j => b j)) *
    ∏ j ∈ Tᶜ, localDelta (a j) (b j)
  rw [hM]
  have hex (a : Fin n → ι) : extend (fun j => a j) = fun j : S => g a j := by
    funext j
    change (if hj : j.val.val < n then a ⟨j.val.val,hj⟩ else zero) =
      (if hj : j.val.val < n then a ⟨j.val.val,hj⟩ else zero)
    rfl
  rw [hex,hex]
  congr 1
  symm
  apply Finset.prod_bij_ne_one (fun j _ _ => f j)
  · intro j hj _
    simpa [hm] using hj
  · intro j _ _ k _ _ he
    exact f.injective he
  · intro j hj hne
    have hin : j.val < n := by
      by_contra hn
      exact hne (by simp [g,rainsAncillaIndex_apply_out h zero _ _ hn,localDelta])
    let i : Fin n := ⟨j.val,hin⟩
    have hi : f i = j := Fin.ext rfl
    have hiT : i ∈ Tᶜ := by simpa [hm,hi] using hj
    have hiA : g a j = a i := by rw [←hi]; exact rainsAncillaIndex_apply_in h zero a i
    have hiB : g b j = b i := by rw [←hi]; exact rainsAncillaIndex_apply_in h zero b i
    exact ⟨i, hiT, by simpa [hiA,hiB] using hne,hi⟩
  · intro j _ _
    simp [g,f,rainsAncillaIndex_apply_in]

/-- Padding by computational-basis product ancillas preserves the design
distance and the code dimension. -/
theorem rains_pad_physical_code {n N d : ℕ} (h : n ≤ N) (zero : ι)
    (U : Matrix (Fin n → ι) K ℂ) (hU : Uᴴ * U = 1)
    (hd : quantumCodeDistanceAtLeast n d U) :
    ∃ V : Matrix (Fin N → ι) K ℂ, Vᴴ * V = 1 ∧ quantumCodeDistanceAtLeast N d V := by
  let f := rainsAncillaIndex h zero
  refine ⟨rainsInsertion f * U,rainsInsertion_code_iso f U hU,?_⟩
  intro S hS E hE
  obtain ⟨T,hTS,hT⟩ := rainsAncilla_supported h zero S E hE
  obtain ⟨c,hc⟩ := hd T (hTS.trans_lt hS) _ hT
  exact ⟨c,rainsInsertion_compress f U E c hc⟩

private theorem rainsRelabel_supported {n : ℕ} (e : ι ≃ υ)
    (S : Finset (Fin n)) (E : Matrix (Fin n → υ) (Fin n → υ) ℂ)
    (hE : supportedCodeOperator n S E) :
    supportedCodeOperator n S
      (E.submatrix (fun a j => e (a j)) (fun b j => e (b j))) := by
  obtain ⟨M,hM⟩ := hE
  refine ⟨M.submatrix (fun a j => e (a j)) (fun b j => e (b j)),?_⟩
  intro a b
  change E (fun j => e (a j)) (fun j => e (b j)) =
    M (fun j => e (a j)) (fun j => e (b j)) * ∏ j ∈ Sᶜ, localDelta (a j) (b j)
  rw [hM]
  simp [localDelta,e.injective.eq_iff]

/-- A sitewise basis relabeling preserves isometry and exact distance. -/
theorem rains_relabel_physical_code {n d : ℕ} (e : ι ≃ υ)
    (U : Matrix (Fin n → ι) K ℂ) (hU : Uᴴ * U = 1)
    (hd : quantumCodeDistanceAtLeast n d U) :
    ∃ V : Matrix (Fin n → υ) K ℂ, Vᴴ * V = 1 ∧ quantumCodeDistanceAtLeast n d V := by
  let f : (Fin n → ι) ↪ (Fin n → υ) :=
    ⟨fun a j => e (a j),fun a b hab => funext fun j => e.injective (congrFun hab j)⟩
  refine ⟨rainsInsertion f * U,rainsInsertion_code_iso f U hU,?_⟩
  intro S hS E hE
  obtain ⟨c,hc⟩ := hd S hS _ (rainsRelabel_supported e S E hE)
  exact ⟨c,rainsInsertion_compress f U E c hc⟩

theorem rains_pad_relabel_binary {n N d : ℕ} (h : n ≤ N) (hcard : Fintype.card ι = 2)
    (U : Matrix (Fin n → ι) K ℂ) (hU : Uᴴ * U = 1)
    (hd : quantumCodeDistanceAtLeast n d U) :
    ∃ V : Matrix (Fin N → Fin 2) K ℂ, Vᴴ * V = 1 ∧ quantumCodeDistanceAtLeast N d V := by
  let e : ι ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  obtain ⟨W,hW,hWd⟩ := rains_relabel_physical_code e U hU hd
  exact rains_pad_physical_code h 0 W hW hWd

#print axioms rains_pad_relabel_binary
end
end QuantumFormalizations.HammingBound
