module

public import QuantumFormalizations.Werner.FiniteResponse
public import QuantumFormalizations.Werner.SpinScores

/-! Finite Markov kernels as probability vectors, and the precise
positive-slack alternative to a deterministic response. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal MeasureTheory
namespace WernerLHS
open WernerThreshold

variable {X L : Type*} [MeasurableSpace X] [Fintype L]
    [MeasurableSpace L] [MeasurableSingletonClass L]

def kernelFromFiniteWeights (p : X → L → ℝ) (hm : ∀ a, Measurable (fun x => p x a)) :
    Kernel X L :=
  ⟨fun x => ∑ a, ENNReal.ofReal (p x a) • Measure.dirac a, by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS]
    exact Finset.measurable_sum _ (fun a _ => (hm a).ennreal_ofReal.mul measurable_const)⟩

theorem kernelFromFiniteWeights_singleton (p : X → L → ℝ) (hm : ∀ a, Measurable (fun x => p x a))
    (x : X) (a : L) :
    kernelFromFiniteWeights p hm x {a}=ENNReal.ofReal (p x a) := by
  classical
  change (∑ b, ENNReal.ofReal (p x b) • Measure.dirac b) {a} = _
  rw [Measure.finset_sum_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ h
    simp [Measure.dirac_apply' _ (measurableSet_singleton a),h]
  · simp

theorem kernelFromFiniteWeights_markov (p : X → L → ℝ) (hm : ∀ a, Measurable (fun x => p x a))
    (hp : ∀ x a, 0≤p x a) (hs : ∀ x, (∑ a,p x a)=1) :
    IsMarkovKernel (kernelFromFiniteWeights p hm) := by
  constructor
  intro x
  constructor
  change (∑ b, ENNReal.ofReal (p x b) • Measure.dirac b) univ = _
  simp only [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp x a),hs,ENNReal.ofReal_one]

theorem unique_if_probabilityOne (p : L → ℝ) (hp : ∀ a, 0≤p a) (hs : (∑ a,p a)=1)
    {a b : L} (ha : p a=1) (hb : p b=1) : a=b := by
  classical
  by_contra hab
  have he : (∑ x ∈ ({a,b} : Finset L), p x) ≤ ∑ x, p x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hp x)
  simp [ha,hb,hab,hs] at he
  norm_num at he

theorem deterministic_or_positive_slack (μ : Measure X)
    (p : X → L → ℝ) (hm : ∀ a, Measurable (fun x => p x a))
    (hp : ∀ x a, 0≤p x a) (hs : ∀ x, (∑ a,p x a)=1) :
    (∀ᵐ x ∂μ, ∃ a, p x a=1) ∨
    ∃ a b, a≠b ∧ ∃ ε>0, μ {x | ε≤p x a ∧ ε≤p x b} ≠0 := by
  classical
  by_cases he : ∀ᵐ x ∂μ, ∃ a, p x a=1
  · exact Or.inl he
  right
  by_contra! hn
  apply he
  have hb (a b : L) (hab : a≠b) : μ {x | 0<p x a ∧ 0<p x b}=0 := by
    have heq : {x | 0<p x a ∧ 0<p x b} =
        ⋃ n : ℕ, {x | (1:ℝ)/(n+1) ≤ p x a ∧ (1:ℝ)/(n+1) ≤ p x b} := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        have hh := lt_min hx.1 hx.2
        obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hh
        exact ⟨n, (hn'.trans_le (min_le_left _ _)).le,
          (hn'.trans_le (min_le_right _ _)).le⟩
      · rintro ⟨n,hna,hnb⟩
        exact ⟨lt_of_lt_of_le (by positivity) hna,lt_of_lt_of_le (by positivity) hnb⟩
    rw [heq]
    exact measure_iUnion_null (fun n => hn a b hab _ (by positivity))
  have ha : ∀ᵐ x ∂μ, ∀ a b, 0<p x a → 0<p x b → a=b := by
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    by_cases hab : a=b
    · exact Eventually.of_forall fun _ _ _ => hab
    · have hh : ∀ᵐ x ∂μ, x∉{x | 0<p x a ∧ 0<p x b} := by
        rw [ae_iff]
        simpa using hb a b hab
      filter_upwards [hh] with x hx ha hb'
      exact (hx ⟨ha,hb'⟩).elim
  filter_upwards [ha] with x hx
  have hpos : ∃ a, 0<p x a := by
    by_contra! n
    have hz a : p x a=0 := le_antisymm (n a) (hp x a)
    have h := hs x
    simp [hz] at h
  obtain ⟨a,ha⟩ := hpos
  refine ⟨a,?_⟩
  rw [← hs x, Finset.sum_eq_single a]
  · intro b _ hb
    exact le_antisymm (le_of_not_gt (fun h => hb (hx b a h ha))) (hp x b)
  · simp

#print axioms WernerLHS.deterministic_or_positive_slack
end WernerLHS
