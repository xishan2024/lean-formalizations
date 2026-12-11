module

public import QuantumFormalizations.HammingBound.SingletonPhysical

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The physical qutrit Hamming bound, with only the analytic middle-window
filtered defect left as a hypothesis. -/
theorem physicalCode_hamming_qutrit_of_bridge {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : Fintype.card ι=3) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d)
    (hbridge : 2≤t → 72*t<17*n → (n:ℝ)<1+373/84*(t:ℝ) →
      ∀ s : ℕ, 1≤s → s≤2*t →
      0≤qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
        (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)) :
    (Fintype.card κ:ℝ)*(binomialVolume 8 n t:ℝ)≤(3:ℝ)^n := by
  classical
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hn := physicalCode_length_from_radius U hU hd hk ht
  let f : Fin (2*t) ⊕ (Fin (2*t) ⊕ Fin (n-4*t)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp; omega)
  have hk' : Fintype.card κ ≤ 3^(n-4*t) := by
    simpa [hq] using physicalCode_singleton_split f U hU hd (by simpa using ht) (by simpa using ht)
  have hshort (hv : binomialVolume 8 n t≤3^(4*t)) :
      (Fintype.card κ:ℝ)*(binomialVolume 8 n t:ℝ)≤(3:ℝ)^n := by
    have hh : Fintype.card κ*binomialVolume 8 n t≤3^n := by
      calc
        _ ≤ 3^(n-4*t)*3^(4*t) := Nat.mul_le_mul hk' hv
        _ = _ := by rw [←pow_add]; congr 1; omega
    exact_mod_cast hh
  by_cases hz : t=0
  · exact hshort (by simp [hz,binomialVolume,binomialWeight])
  by_cases hS : 17*n≤72*t
  · exact hshort (qutrit_short_volume n t (by omega) hS)
  let D0 := physicalCodeLPData n d U (by omega) hU hd
  let D : QuantumLPData n d ((3:ℝ)^n) (Fintype.card κ:ℝ) := {
    A := D0.A
    B := D0.B
    transform := D0.transform
    A0 := D0.A0
    A_nonneg := D0.A_nonneg
    B_nonneg := D0.B_nonneg
    distance_eq := D0.distance_eq
    macWilliams := by
      intro i hi
      simpa [hq] using D0.macWilliams i hi }
  have hD (i s : ℕ) : D.transform i s=(krawtchoukAt 7 n s (i:ℤ):ℝ) := by
    change (krawtchoukAt (Fintype.card ι^2-2) n s (i:ℤ):ℝ) = _
    rw [hq]
    rfl
  by_cases hL : 373*t≤84*(n-1)
  · have hh := hamming_of_raw (q:=3) (k:=7) (n:=n) (d:=d) (t:=t) D
        hD (by decide) (by decide) ht (fun s hs hs' => by
          have hh := qutrit_long_raw n t s (by omega) hs hs' hL
          exact ⟨hh.1,hh.2.le⟩)
    rw [alignedVolume_eq_binomialVolume] at hh
    exact hh
  have hmax : (n:ℝ)<1+373/84*(t:ℝ) := by
    have hi : 84*n<84+373*t := by omega
    have hr : (84:ℝ)*n<84+373*(t:ℝ) := by exact_mod_cast hi
    linarith
  by_cases h1 : t=1
  · have hn5 : n=5 := by omega
    subst n
    subst t
    exact hshort (by decide)
  have hh := qutrit_hamming_of_filtered D hD (by omega)
    (by omega) hmax ht (hbridge (by omega) (by omega) hmax)
  rw [alignedVolume_eq_binomialVolume] at hh
  exact hh

/-- Physical-code theorem over all nonbinary alphabets. Its only outstanding
ingredient is the exact qutrit middle-window inequality. -/
theorem physicalCode_hamming_nonbinary_of_bridge {n d t : ℕ}
    (U : Matrix (Fin n → ι) κ ℂ) (hq : 3≤Fintype.card ι) (hU : Uᴴ*U=1)
    (hd : quantumCodeDistanceAtLeast n d U) (hk : 2≤Fintype.card κ) (ht : 2*t<d)
    (hbridge : Fintype.card ι=3 → 2≤t → 72*t<17*n → (n:ℝ)<1+373/84*(t:ℝ) →
      ∀ s : ℕ, 1≤s → s≤2*t →
      0≤qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
        (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)) :
    (Fintype.card κ:ℝ)*
      (binomialVolume ((Fintype.card ι)^2-1) n t:ℝ)≤(Fintype.card ι:ℝ)^n := by
  by_cases h3 : Fintype.card ι=3
  · simpa [h3] using physicalCode_hamming_qutrit_of_bridge U h3 hU hd hk ht (hbridge h3)
  · exact physicalCode_hamming_high_unconditional U (by omega) hU hd hk ht

#print axioms QuantumFormalizations.HammingBound.physicalCode_hamming_nonbinary_of_bridge
#print axioms QuantumFormalizations.HammingBound.physicalCode_hamming_qutrit_of_bridge
end QuantumFormalizations.HammingBound
