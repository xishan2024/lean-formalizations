import QuantumFormalizations.Werner.BorelPOVM

namespace WernerThreshold
open MeasureTheory Set Function
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

theorem matrixPSD_finset_sum {d : ℕ} {L : Type*} (s : Finset L)
    (A : L → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ a ∈ s, (A a).PosSemidef) :
    (∑ a ∈ s, A a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef]
  | insert a s ha ih =>
    have h := hA a (Finset.mem_insert_self _ _)
    have hs := ih (fun b hb => hA b (Finset.mem_insert_of_mem hb))
    rw [Finset.sum_insert ha]
    exact ⟨h.1.add hs.1, fun v => by
      rw [Matrix.add_mulVec, dotProduct_add]
      exact add_nonneg (h.2 v) (hs.2 v)⟩

open Classical in
private theorem finite_povm_atom_hasSum {L : Type*} (a : L) (S : ℕ → Set L)
    (hd : Pairwise (Disjoint on S)) (z : ℂ) :
    HasSum (fun k => if a ∈ S k then z else 0)
      (if a ∈ ⋃ k, S k then z else 0) := by
  classical
  by_cases ha : a ∈ ⋃ k, S k
  · rw [if_pos ha]
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp ha
    have H := hasSum_single (f := fun j => if a ∈ S j then z else 0) k (fun j hj => by
      have hn : a ∉ S j := fun h => Set.disjoint_left.mp (hd hj) h hk
      simp [hn])
    simpa [hk] using H
  · rw [if_neg ha]
    have hn (j : ℕ) : a ∉ S j := fun h => ha (mem_iUnion.mpr ⟨j,h⟩)
    simp_rw [if_neg (hn _)]
    exact hasSum_zero

open Classical in
noncomputable def fromFiniteEffects {d : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    (A : L → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ a, (A a).PosSemidef)
    (hM : ∑ a, A a = 1) : BorelPOVM d L where
  effect S := ∑ a ∈ (Finset.univ : Finset L).filter (· ∈ S), A a
  effect_empty := by simp
  effect_univ := by simpa using hM
  positive S _ := matrixPSD_finset_sum _ A (fun a _ => hA a)
  additive := by
    intro S _ hd i j
    simp only [Matrix.sum_apply, Finset.sum_filter]
    exact hasSum_sum (fun a _ => finite_povm_atom_hasSum a S hd (A a i j))

theorem fromFiniteEffects_singleton {d : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L]
    (A : L → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ a, (A a).PosSemidef)
    (hM : ∑ a, A a = 1) (a : L) :
    (fromFiniteEffects A hA hM).effect {a} = A a := by
  classical
  change (∑ b ∈ (Finset.univ : Finset L).filter (· ∈ ({a} : Set L)), A b) = _
  simp [Finset.sum_filter]

end WernerThreshold
