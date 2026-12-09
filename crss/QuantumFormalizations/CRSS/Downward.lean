import QuantumFormalizations.CRSS.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace QuantumFormalizations.CRSS

set_option maxHeartbeats 0
set_option maxRecDepth 4096

attribute [local irreducible] kraw paritySign

private theorem exactSum_fin (f : Nat → Int) :
    intSum 122 f = ∑ i : Fin 122, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  have h (n : Nat) : intSum n f = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [intSum]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp [intSum, List.range_succ, List.sum_append]
  exact h 122

private theorem matrixAt {test : Nat → Nat → Bool}
    (h : (List.range 122).all (fun i => (List.range 122).all (test i)) = true)
    (i j : Fin 122) : test i j = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)) j
    (List.mem_range.mpr j.isLt)

private noncomputable def F (a : Coefficients 121) : Coefficients 121 :=
  fun i => transform 121 a i / (2 : ℝ)^121

private noncomputable def E := alternate 121

private noncomputable def Q : ℝ := (2 : ℝ)^121
private theorem Qpos : 0 < Q := by unfold Q; positivity
private theorem Qne : Q ≠ 0 := ne_of_gt Qpos
private theorem Qcalc : (2 : ℝ)^242 = Q^2 := by unfold Q; rw [← pow_mul]

private theorem F_add (a b : Coefficients 121) : F (a+b) = F a + F b := by
  ext i
  simp only [F, transform, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

private theorem F_smul (c : ℝ) (a : Coefficients 121) : F (c • a) = c • F a := by
  ext i
  simp only [F, transform, Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem E_add (a b : Coefficients 121) : E (a+b) = E a + E b := by
  ext i
  simp [E, alternate, mul_add]

private theorem E_smul (c : ℝ) (a : Coefficients 121) : E (c • a) = c • E a := by
  ext i
  simp only [E, alternate, Pi.smul_apply, smul_eq_mul]
  ring

private theorem F_sub (a b : Coefficients 121) : F (a-b) = F a - F b := by
  rw [sub_eq_add_neg, sub_eq_add_neg, F_add]
  have hb : -b = (-1 : ℝ) • b := by ext i; simp
  rw [hb, F_smul]
  ext i
  simp

private theorem kernel_comp (b : Fin 122 → ℝ) (c : Fin 122 → Fin 122 → ℝ)
    (a : Coefficients 121) :
    (∑ l, b l * ∑ j, c l j * a j) =
      ∑ j, (∑ l, b l * c l j) * a j := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem F_involution (a : Coefficients 121) : F (F a) = a := by
  ext i
  have hc (j : Fin 122) :
      (∑ l : Fin 122, (kraw 121 i l : ℝ) * (kraw 121 l j : ℝ)) =
        if i = j then Q^2 else 0 := by
    have hz : (intSum 122 fun l =>
      (table121[l]!)[i.val]! * (table121[j.val]!)[l]!) =
        if i.val = j.val then (2 : Int)^242 else 0 :=
      of_decide_eq_true (matrixAt involutionCheck i j)
    rw [exactSum_fin] at hz
    simp only [table121_get j.isLt, table121_get (Fin.isLt _)] at hz
    by_cases h : i = j
    · subst j
      simp only [if_pos rfl] at hz ⊢
      rw [← Qcalc]
      exact_mod_cast hz
    · have h' : i.val ≠ j.val := fun h' => h (Fin.ext h')
      simp only [if_neg h, if_neg h'] at hz ⊢
      exact_mod_cast hz
  change (∑ l : Fin 122, (kraw 121 i l : ℝ) *
    ((∑ j : Fin 122, (kraw 121 l j : ℝ) * a j) / Q)) / Q = a i
  have hf (l : Fin 122) :
      (kraw 121 i l : ℝ) * ((∑ j : Fin 122, (kraw 121 l j : ℝ) * a j)/Q) =
        (kraw 121 i l : ℝ) * (∑ j : Fin 122, (kraw 121 l j : ℝ) * a j) * Q⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc]
  simp only [hf, ← Finset.sum_mul]
  rw [kernel_comp, div_eq_mul_inv]
  simp only [hc]
  rw [Finset.sum_eq_single i]
  · simp only [if_pos rfl]
    field_simp [Qne] <;> ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem FEF (a : Coefficients 121) : F (E (F a)) = -E (F (E a)) := by
  ext i
  have hc (j : Fin 122) :
      (∑ l : Fin 122, (kraw 121 i l : ℝ) * (paritySign l : ℝ) * (kraw 121 l j : ℝ)) =
        -Q * (paritySign i : ℝ) * (paritySign j : ℝ) * (kraw 121 i j : ℝ) := by
    have hz : (intSum 122 fun l =>
      (table121[l]!)[i.val]! * paritySign l * (table121[j.val]!)[l]!) =
        -(2 : Int)^121 * paritySign i * paritySign j * (table121[j.val]!)[i.val]! :=
      of_decide_eq_true (matrixAt conjugacyCheck i j)
    rw [exactSum_fin] at hz
    simp only [table121_get j.isLt, table121_get (Fin.isLt _)] at hz
    unfold Q
    exact_mod_cast hz
  change (∑ l : Fin 122, (kraw 121 i l : ℝ) *
    ((paritySign l : ℝ) * ((∑ j : Fin 122, (kraw 121 l j : ℝ) * a j) / Q))) / Q =
      -((paritySign i : ℝ) *
        ((∑ j : Fin 122, (kraw 121 i j : ℝ) * ((paritySign j : ℝ) * a j)) / Q))
  have hf (l : Fin 122) :
      (kraw 121 i l : ℝ) * ((paritySign l : ℝ) *
        ((∑ j : Fin 122, (kraw 121 l j : ℝ) * a j)/Q)) =
        ((kraw 121 i l : ℝ) * (paritySign l : ℝ)) *
          (∑ j : Fin 122, (kraw 121 l j : ℝ) * a j) * Q⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  simp only [hf, ← Finset.sum_mul]
  rw [kernel_comp]
  simp only [hc, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [Qne]
  ring

private theorem parity_cases (i : Fin 122) :
    (paritySign i : ℝ) = 1 ∨ (paritySign i : ℝ) = -1 := by
  unfold paritySign
  split <;> simp

/-- Dimension reduction for the length-121 real CRSS program. -/
theorem dimension_down_121 {d : Nat} {K L : ℝ} {a : Coefficients 121}
    (hd : 0 < d) (hL : 1 < L) (hle : L ≤ K) (ha : Feasible 121 d K a) :
    ∃ b, Feasible 121 d L b := by
  have hK : 1 < K := hL.trans_le hle
  have hKpos : 0 < K := by linarith
  have hLpos : 0 < L := by linarith
  have hKin : 1/K < 1 := (div_lt_iff₀ hKpos).mpr (by simpa using hK)
  have hLin : 1/L < 1 := (div_lt_iff₀ hLpos).mpr (by simpa using hL)
  have hKdiff : 0 < K-1/K := by linarith
  have hiLK : 1/K ≤ 1/L := one_div_le_one_div_of_le hLpos hle
  let p : Coefficients 121 := (1/(K-1/K)) • (K • F a-a)
  let g : Coefficients 121 := F p
  have hp i : 0 ≤ p i := by
    have he := ha.2.gap i
    have hscaled : a i ≤ K * F a i := by
      change Q / K * a i ≤ transform 121 a i at he
      change a i ≤ K * (transform 121 a i / Q)
      apply (mul_le_mul_left Qpos).mp
      field_simp [Qne]
      have ht := mul_le_mul_of_nonneg_left he hKpos.le
      field_simp [ne_of_gt hKpos] at ht
      nlinarith
    simp only [p, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hscaled)
  have hp0 i (hi : i.val < d) : p i = 0 := by
    have he := ha.2.low i hi
    change transform 121 a i = Q / K * a i at he
    change (1/(K-1/K)) * (K*(transform 121 a i / Q) - a i) = 0
    rw [he]
    have hx : K * (Q / K * a i / Q) - a i = 0 := by
      field_simp [Qne, ne_of_gt hKpos]
      <;> ring
    rw [hx, mul_zero]
  have hpa : (K-1/K) • p = K • F a - a := by
    ext i
    simp only [p, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hKdiff), one_mul]
  have hga : a = g + (1/K) • p := by
    have hf := congrArg F hpa
    simp only [F_smul, F_sub, F_involution] at hf
    ext i
    have hfi : (K-1/K) * g i = K * a i-F a i := congrFun hf i
    have hpi : (K-1/K) * p i = K * F a i-a i := congrFun hpa i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ (ne_of_gt hKdiff)
    calc
      (K-1/K) * a i = (K-1/K) * g i + (1/K) * ((K-1/K) * p i) := by
        rw [hfi, hpi]
        field_simp [ne_of_gt hKpos]
        <;> ring
      _ = (K-1/K) * (g i + 1/K * p i) := by ring
  let v : Coefficients 121 := F (E g)
  have hvs (c : ℝ) :
      F (E (g + c • p)) = v - c • E v := by
    have he : F (E p) = - E v := by
      have hg : F g = p := F_involution p
      have h := FEF g
      rw [hg] at h
      exact h
    rw [E_add, E_smul, F_add, F_smul, he]
    ext i
    simp [v, sub_eq_add_neg]
  have hv i : 0 ≤ v i := by
    have hh := ha.2.shadowNonnegative i
    have hs : 0 ≤ F (E a) i := div_nonneg hh Qpos.le
    rw [hga, hvs] at hs
    simp only [Pi.sub_apply, Pi.smul_apply, E, alternate, smul_eq_mul, ← mul_assoc] at hs
    have hx : 0 < 1 - (1/K) * (paritySign i : ℝ) := by
      rcases parity_cases i with h | h <;> rw [h] <;> linarith [one_div_pos.mpr hKpos]
    apply nonneg_of_mul_nonneg_right _ hx
    linarith only [hs, show (1 - (1/K)*(paritySign i : ℝ)) * v i =
      v i-(1/K)*(paritySign i : ℝ)*v i by ring]
  let b : Coefficients 121 := g + (1/L) • p
  have hb i : b i = a i + (1/L-1/K) * p i := by
    have hi : a i = g i + (1/K) * p i := congrFun hga i
    change g i + (1/L) * p i = _
    rw [hi]
    ring
  have hbdiag : L • F b - b = (L-1/L) • p := by
    change L • F (g+(1/L) • p) - (g+(1/L) • p) = _
    rw [F_add, F_smul, show F g = p from F_involution p]
    ext i
    change L * (p i + 1/L * g i) - (g i+1/L*p i) = _
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt hLpos]
    <;> ring
  refine ⟨b, hLpos, ⟨div_pos Qpos hLpos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hb, hp0 _ (by simpa using hd), mul_zero, add_zero, ha.2.normalized]
  · intro i
    rw [hb]
    exact add_nonneg (ha.2.nonnegative i) (mul_nonneg (sub_nonneg.mpr hiLK) (hp i))
  · intro i
    have hi : L * F b i - b i = (L-1/L) * p i := congrFun hbdiag i
    have hh : 0 ≤ L * F b i - b i := hi ▸ mul_nonneg (by linarith) (hp i)
    change Q / L * b i ≤ transform 121 b i
    change 0 ≤ L * (transform 121 b i / Q) - b i at hh
    apply (mul_le_mul_left hLpos).mp
    have hqh : (0 : ℝ) ≤ (L * (transform 121 b i / Q) - b i) * Q :=
      mul_nonneg hh Qpos.le
    have hcomm : L * (Q / L * b i) = b i * Q := by
      field_simp [ne_of_gt hLpos]
      <;> ring
    rw [hcomm]
    have haux : L * (transform 121 b i / Q) * Q = L * transform 121 b i := by
      field_simp [Qne]
    rwa [sub_mul, haux, sub_nonneg] at hqh
  · intro i hi
    have hrow : L * F b i - b i = (L-1/L) * p i := congrFun hbdiag i
    rw [hp0 i hi, mul_zero] at hrow
    change transform 121 b i = Q / L * b i
    change L * (transform 121 b i / Q) - b i = 0 at hrow
    apply mul_left_cancel₀ (ne_of_gt hLpos)
    have ha' := congrArg (· * Q) hrow
    have hz : L * (transform 121 b i / Q) * Q = L * transform 121 b i := by
      field_simp [Qne]
    simp only [] at ha'
    rw [sub_mul, hz, zero_mul] at ha'
    have haux : L * (Q / L * b i) = b i * Q := by field_simp [ne_of_gt hLpos]; ring
    rw [haux]
    exact sub_eq_zero.mp ha'
  · intro i
    have hf : F (E b) i = v i - (1/L) * (paritySign i : ℝ) * v i := by
      have hh := congrFun (hvs (1/L)) i
      change F (E b) i = v i - (1/L) * ((paritySign i : ℝ) * v i) at hh
      rw [hh, mul_assoc]
    have hh : 0 ≤ F (E b) i := by
      have he : v i - (1/L) * (paritySign i : ℝ) * v i =
          (1 - (1/L) * (paritySign i : ℝ)) * v i := by ring
      rw [hf, he]
      apply mul_nonneg _ (hv i)
      rcases parity_cases i with h | h <;> rw [h] <;> linarith [one_div_pos.mpr hLpos]
    change 0 ≤ shadow 121 b i / Q at hh
    have hz := mul_nonneg hh Qpos.le
    rwa [div_mul_cancel₀ _ Qne] at hz

end QuantumFormalizations.CRSS
