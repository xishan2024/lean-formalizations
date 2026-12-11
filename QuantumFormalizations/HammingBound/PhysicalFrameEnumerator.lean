module

public import QuantumFormalizations.HammingBound.PhysicalProjectorTrace
public import QuantumFormalizations.HammingBound.PhysicalFrameWeight

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]

noncomputable def rawFrameA (P : Matrix ι ι ℂ) (E : η → Matrix ι ι ℂ)
    (weights : η → ℝ) (shell : Finset η) : ℝ :=
  ∑ j ∈ shell, weights j * Complex.normSq (P*E j).trace

noncomputable def rawFrameB (P : Matrix ι ι ℂ) (E : η → Matrix ι ι ℂ)
    (weights : η → ℝ) (shell : Finset η) : ℝ :=
  ∑ j ∈ shell, weights j * (P*E j*P*(E j)ᴴ).trace.re

noncomputable def normFrameA (U : Matrix ι κ ℂ) (E : η → Matrix ι ι ℂ)
    (weights : η → ℝ) (shell : Finset η) : ℝ :=
  rawFrameA (U*Uᴴ) E weights shell/(Fintype.card κ:ℝ)^2

noncomputable def normFrameB (U : Matrix ι κ ℂ) (E : η → Matrix ι ι ℂ)
    (weights : η → ℝ) (shell : Finset η) : ℝ :=
  rawFrameB (U*Uᴴ) E weights shell/(Fintype.card κ:ℝ)

theorem normalized_frame_nonneg_le (U : Matrix ι κ ℂ) (E : η → Matrix ι ι ℂ)
    (weights : η → ℝ) (shell : Finset η) (hw : ∀ j ∈ shell, 0≤weights j) :
    0≤normFrameA U E weights shell ∧ normFrameA U E weights shell≤normFrameB U E weights shell := by
  have hK : 0<(Fintype.card κ:ℝ) := by exact_mod_cast Fintype.card_pos
  have hA : 0≤rawFrameA (U*Uᴴ) E weights shell := by
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (hw j hj) (Complex.normSq_nonneg _)
  have hB : rawFrameA (U*Uᴴ) E weights shell≤(Fintype.card κ:ℝ)*rawFrameB (U*Uᴴ) E weights shell := by
    unfold rawFrameA rawFrameB
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_le_mul_of_nonneg_left (exact_projector_error_bound U (E j)) (hw j hj)
    simpa only [mul_left_comm] using h
  refine ⟨div_nonneg hA (sq_nonneg _),?_⟩
  unfold normFrameA normFrameB
  apply (div_le_div_iff₀ (by positivity : 0<(Fintype.card κ:ℝ)^2) hK).mpr
  have h := mul_le_mul_of_nonneg_right hB hK.le
  convert h using 1 <;> ring

/-- Normalized shell equality is obtained from pointwise exact
Knill--Laflamme compression without a nondegeneracy assumption. -/
theorem normalized_frame_eq_of_KL (U : Matrix ι κ ℂ) (hU : Uᴴ*U=1)
    (E : η → Matrix ι ι ℂ) (weights : η → ℝ) (shell : Finset η)
    (hKL : ∀ j ∈ shell, ∃ c : ℂ, (U*Uᴴ)*E j*(U*Uᴴ)=c • (U*Uᴴ)) :
    normFrameA U E weights shell=normFrameB U E weights shell := by
  let P := U*Uᴴ
  have hP : P*P=P := by
    dsimp [P]
    calc
      _ = U*(Uᴴ*U)*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]
  have hH : Pᴴ=P := by simp [P, Matrix.conjTranspose_mul]
  have hTr : P.trace=(Fintype.card κ:ℂ) := trace_projector_of_isometry U hU
  classical
  have hb (j : η) (hj : j∈shell) :
      Complex.normSq (P*E j).trace=(Fintype.card κ:ℝ)*(P*E j*P*(E j)ᴴ).trace.re := by
    obtain ⟨c,hc⟩ := hKL j hj
    have he := projector_trace_eq_of_KL P (E j) c hP hH hc
    have h := congrArg Complex.re he
    rw [hTr] at h
    have hh (z : ℂ) : (z*star z).re=Complex.normSq z :=
      congrArg Complex.re (Complex.mul_conj z)
    rw [hh] at h
    simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using h
  have hraw : rawFrameA P E weights shell=(Fintype.card κ:ℝ)*rawFrameB P E weights shell := by
    unfold rawFrameA rawFrameB
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hb j hj]
    ring
  change rawFrameA P E weights shell/(Fintype.card κ:ℝ)^2 =
    rawFrameB P E weights shell/(Fintype.card κ:ℝ)
  rw [hraw]
  have hK : (Fintype.card κ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hK]

theorem normalized_frame_zero_exact (U : Matrix ι κ ℂ) (hU : Uᴴ*U=1)
    (E : η → Matrix ι ι ℂ) (weights : η → ℝ) [DecidableEq η] (o : η)
    (hE : E o=1) (hw : weights o=1) :
    normFrameA U E weights {o}=1 ∧ normFrameB U E weights {o}=1 := by
  let P := U*Uᴴ
  have hP : P*P=P := by
    dsimp [P]
    calc
      _ = U*(Uᴴ*U)*Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU,Matrix.mul_one]
  have ht : P.trace=(Fintype.card κ:ℂ) := trace_projector_of_isometry U hU
  have hK : (Fintype.card κ:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · change rawFrameA P E weights {o}/(Fintype.card κ:ℝ)^2=1
    simp only [rawFrameA,Finset.sum_singleton,hw,one_mul,hE,Matrix.mul_one,ht]
    rw [Complex.normSq_apply]
    simp only [Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
    rw [←pow_two,div_self (pow_ne_zero _ hK)]
  · change rawFrameB P E weights {o}/(Fintype.card κ:ℝ)=1
    simp only [rawFrameB,Finset.sum_singleton,hw,one_mul,hE,Matrix.mul_one,
      Matrix.conjTranspose_one,hP,ht,Complex.natCast_re,div_self hK]

section CanonicalFrame

def frameShell (ι : Type*) [Fintype ι] [DecidableEq ι] (n i : ℕ) :
    Finset (Fin n → Option (ι×ι)) :=
  Finset.univ.filter (fun o => (frameSupport o).card=i)

theorem frameShell_zero (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    frameShell ι n 0={fun _ => none} := by
  ext o
  simp only [frameShell,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro h
    funext j
    cases hj : o j with
    | none => rfl
    | some v =>
      have hmem : j∈frameSupport o := by simp [frameSupport,hj]
      rw [Finset.card_eq_zero.mp h] at hmem
      simp at hmem
  · rintro rfl
    simp [frameSupport]

theorem globalFrameMatrix_none (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    globalFrameMatrix n (fun _ => (none : Option (ι×ι)))=1 := by
  classical
  ext a b
  by_cases h : a=b
  · subst b
    simp [globalFrameMatrix,globalFrameEntry,frameEntry,localDelta]
  · have hj : ∃ j, a j≠b j := by
      by_contra hn
      apply h
      funext j
      by_contra hj
      exact hn ⟨j,hj⟩
    obtain ⟨j,hj⟩ := hj
    rw [Matrix.one_apply_ne h]
    unfold globalFrameMatrix globalFrameEntry
    simp only [Matrix.of_apply,frameEntry]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

noncomputable def canonicalFrameWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (o : Fin n → Option (ι×ι)) : ℝ :=
  (1/(Fintype.card ι:ℝ))^(frameSupport o).card

theorem canonicalFrame_normalized_zero (ι : Type*) [Fintype ι] [DecidableEq ι]
    (n : ℕ) (U : Matrix (Fin n → ι) κ ℂ) (hU : Uᴴ*U=1) :
    normFrameA U (globalFrameMatrix n) canonicalFrameWeight (frameShell ι n 0)=1 ∧
      normFrameB U (globalFrameMatrix n) canonicalFrameWeight (frameShell ι n 0)=1 := by
  rw [frameShell_zero]
  apply normalized_frame_zero_exact U hU
  · exact globalFrameMatrix_none ι n
  · simp [canonicalFrameWeight,frameSupport]

#print axioms QuantumFormalizations.HammingBound.canonicalFrame_normalized_zero
end CanonicalFrame

#print axioms QuantumFormalizations.HammingBound.normalized_frame_zero_exact
#print axioms QuantumFormalizations.HammingBound.normalized_frame_nonneg_le
#print axioms QuantumFormalizations.HammingBound.normalized_frame_eq_of_KL
end QuantumFormalizations.HammingBound
