module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic

@[expose] public section


namespace WernerThreshold
open scoped ComplexConjugate BigOperators ComplexOrder ENNReal Matrix

noncomputable def spectralVector {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (k : Fin d) : Fin d → ℂ :=
  fun i => (hA.1.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) i k

theorem spectralVector_normalized {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (k : Fin d) :
    (∑ i, conj (spectralVector hA k i) * spectralVector hA k i) = 1 := by
  let U := hA.1.eigenvectorUnitary
  have H := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M k k)
    (Unitary.coe_star_mul_self U)
  have H' : ((star (U : Matrix (Fin d) (Fin d) ℂ)) * (U : Matrix (Fin d) (Fin d) ℂ)) k k =
      (1 : Matrix (Fin d) (Fin d) ℂ) k k := H
  rw [Matrix.mul_apply] at H'
  simpa [spectralVector, U] using H'

theorem spectralVector_entries {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (i j : Fin d) :
    A i j = ∑ k, (hA.1.eigenvalues k : ℂ) *
      (spectralVector hA k i * conj (spectralVector hA k j)) := by
  let U := hA.1.eigenvectorUnitary
  calc
    _ = ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) *
        (star U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j :=
      congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hA.1.spectral_theorem
    _ = _ := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mul_diagonal]
      change (spectralVector hA k i * (hA.1.eigenvalues k : ℂ)) * conj (spectralVector hA k j) = _
      ring

theorem spectralVector_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) : A.trace = ∑ k, (hA.1.eigenvalues k : ℂ) := by
  let U := hA.1.eigenvectorUnitary
  calc
    _ = ((U : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) *
        (star U : Matrix (Fin d) (Fin d) ℂ)).trace := congrArg Matrix.trace hA.1.spectral_theorem
    _ = _ := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul,
        Matrix.trace_diagonal]
      rfl

noncomputable section
variable {L : Type*} {d : ℕ} (A : L → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ a, (A a).PosSemidef)

abbrev PositiveAtom := {ak : L × Fin d // 0 < (hA ak.1).1.eigenvalues ak.2}

def atomRay (ak : PositiveAtom A hA) : Fin d → ℂ :=
  spectralVector (hA ak.val.1) ak.val.2

def atomWeight (ak : PositiveAtom A hA) : ℝ≥0∞ :=
  ENNReal.ofReal ((hA ak.val.1).1.eigenvalues ak.val.2 / (d : ℝ))

theorem atomWeight_pos (hd : 0 < d) (ak : PositiveAtom A hA) :
    atomWeight A hA ak ≠ 0 :=
  ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos ak.property (by exact_mod_cast hd)))

theorem atomWeight_real (ak : PositiveAtom A hA) :
    (atomWeight A hA ak).toReal =
      (hA ak.val.1).1.eigenvalues ak.val.2 / (d : ℝ) :=
  ENNReal.toReal_ofReal (div_nonneg ak.property.le (by positivity))

theorem atomRay_unit (ak : PositiveAtom A hA) :
    (∑ i, conj (atomRay A hA ak i) * atomRay A hA ak i) = 1 :=
  spectralVector_normalized _ _

variable [Fintype L]

noncomputable instance positiveAtomFintype : Fintype (PositiveAtom A hA) :=
  Fintype.ofFinite _

private theorem sum_positive_atoms {E : Type*} [AddCommMonoid E]
    (f : L × Fin d → E)
    (hf : ∀ ak, (hA ak.1).1.eigenvalues ak.2 = 0 → f ak = 0) :
    (∑ ak : PositiveAtom A hA, f ak.val) = ∑ ak : L × Fin d, f ak := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun ak : L × Fin d =>
    0 < (hA ak.1).1.eigenvalues ak.2)) (by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun ak _ => ?_)
  by_cases hk : 0 < (hA ak.1).1.eigenvalues ak.2
  · rw [if_pos hk]
  · rw [if_neg hk, hf ak (le_antisymm (le_of_not_gt hk) ((hA ak.1).eigenvalues_nonneg ak.2))]

private theorem sum_trace_total (hM : ∑ a, A a = 1) :
    (∑ (ak : L × Fin d), (hA ak.1).1.eigenvalues ak.2) = (d : ℝ) := by
  have h := congrArg Matrix.trace hM
  rw [Matrix.trace_sum, Matrix.trace_one] at h
  simp_rw [spectralVector_trace (hA _)] at h
  apply Complex.ofReal_injective
  rw [Fintype.sum_prod_type, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum]
  simpa using h

theorem atomWeight_total (hd : 0 < d) (hM : ∑ a, A a = 1) :
    (∑ ak, atomWeight A hA ak) = 1 := by
  unfold atomWeight
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ak _ => div_nonneg ak.property.le (by positivity))]
  rw [sum_positive_atoms A hA (fun ak => (hA ak.1).1.eigenvalues ak.2 / (d : ℝ))
    (fun ak he => by rw [he, zero_div])]
  rw [← Finset.sum_div, sum_trace_total A hA hM, div_self (by exact_mod_cast hd.ne'),
    ENNReal.ofReal_one]

theorem nonempty_positiveAtom (hd : 0 < d) (hM : ∑ a, A a = 1) :
    Nonempty (PositiveAtom A hA) := by
  by_contra h
  letI : IsEmpty (PositiveAtom A hA) := not_nonempty_iff.mp h
  have H := atomWeight_total A hA hd hM
  rw [Fintype.sum_empty] at H
  exact zero_ne_one H

theorem atomWeight_effect (hd : 0 < d) (hM : ∑ a, A a = 1) (i j : Fin d) :
    (∑ ak : PositiveAtom A hA, ((atomWeight A hA ak).toReal : ℂ) *
      (atomRay A hA ak i * conj (atomRay A hA ak j))) =
      (if i=j then 1 else 0) / (d : ℂ) := by
  simp_rw [atomWeight_real, Complex.ofReal_div, Complex.ofReal_natCast, atomRay, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  rw [sum_positive_atoms A hA (fun ak => ((hA ak.1).1.eigenvalues ak.2 : ℂ) *
    (spectralVector (hA ak.1) ak.2 i * conj (spectralVector (hA ak.1) ak.2 j)))
    (fun ak he => by rw [he]; simp)]
  rw [Fintype.sum_prod_type]
  change (∑ a : L, ∑ k : Fin d, ((hA a).1.eigenvalues k : ℂ) *
    (spectralVector (hA a) k i * conj (spectralVector (hA a) k j))) / (d : ℂ) = _
  simp_rw [← spectralVector_entries (hA _) i j]
  have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℂ => B i j) hM
  change (∑ a, A a) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j at h
  rw [Matrix.sum_apply] at h
  rw [h]
  change (1 : Matrix (Fin d) (Fin d) ℂ) i j / (d : ℂ) = _
  rw [Matrix.one_apply]

theorem atomWeight_trace_label [DecidableEq L] (a : L) :
    (∑ ak : PositiveAtom A hA, if ak.val.1 = a then ((atomWeight A hA ak).toReal : ℂ) else 0) =
      (A a).trace / (d : ℂ) := by
  have key (ak : PositiveAtom A hA) :
      (if ak.val.1 = a then ((atomWeight A hA ak).toReal : ℂ) else 0) =
      (if ak.val.1 = a then ((hA ak.val.1).1.eigenvalues ak.val.2 : ℂ) else 0) / (d:ℂ) := by
    by_cases he : ak.val.1 = a <;> simp [he, atomWeight_real, Complex.ofReal_div]
  simp_rw [key]
  rw [← Finset.sum_div]
  rw [sum_positive_atoms A hA (fun ak => if ak.1 = a then ((hA ak.1).1.eigenvalues ak.2 : ℂ) else 0)
    (fun ak he => by rw [he]; simp), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simpa using congrArg (fun z : ℂ => z / (d : ℂ)) (spectralVector_trace (hA a)).symm
  · intro b _ hb
    simp [hb]
  · simp

theorem atomWeight_effect_label [DecidableEq L] (a : L) (i j : Fin d) :
    (∑ ak : PositiveAtom A hA, if ak.val.1 = a then ((atomWeight A hA ak).toReal : ℂ) *
      (atomRay A hA ak i * conj (atomRay A hA ak j)) else 0) = A a i j / (d : ℂ) := by
  have key (ak : PositiveAtom A hA) :
      (if ak.val.1 = a then ((atomWeight A hA ak).toReal : ℂ) *
         (atomRay A hA ak i * conj (atomRay A hA ak j)) else 0) =
      (if ak.val.1 = a then ((hA ak.val.1).1.eigenvalues ak.val.2 : ℂ) *
        (spectralVector (hA ak.val.1) ak.val.2 i * conj (spectralVector (hA ak.val.1) ak.val.2 j))
        else 0) / (d:ℂ) := by
    by_cases he : ak.val.1 = a <;> simp [he, atomWeight_real, atomRay, Complex.ofReal_div, div_mul_eq_mul_div]
  simp_rw [key]
  rw [← Finset.sum_div]
  rw [sum_positive_atoms A hA (fun ak => if ak.1=a then
    ((hA ak.1).1.eigenvalues ak.2 : ℂ) *
      (spectralVector (hA ak.1) ak.2 i * conj (spectralVector (hA ak.1) ak.2 j)) else 0)
    (fun ak he => by rw [he]; simp), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simpa using congrArg (fun z : ℂ => z / (d : ℂ)) (spectralVector_entries (hA a) i j).symm
  · intro b _ hb
    simp [hb]
  · simp

end
end WernerThreshold
