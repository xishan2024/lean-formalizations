module

import QuantumFormalizations.HammingBound.QutritBoundarySOneRow00
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow01
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow02
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow03
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow04
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow05
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow06
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow07
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow08
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow09
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow10
import QuantumFormalizations.HammingBound.QutritBoundarySOneRow11
public import QuantumFormalizations.HammingBound.BivariateKernelLiteEquivalence
public import QuantumFormalizations.HammingBound.BernsteinRational
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 8000
set_option Elab.async false

private def multSOneTable : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0],
  [79944468635077200000000000000, 14255901569479185000000000000, 679480676456962078125000000, -12781123371336058593750000, -1740721070876422851562500, -34268217164317626953125],
  [1504609444906722000000000000, 1062555574107318637500000000, 98031971904367262343750000, -821467123904291484375000, -336686831388133447265625, -8688095140049931640625],
  [-12704552850948997500000000, 15885885586203127687500000, 4624836950116183500000000, 62406451837871711718750, -24223312720610160937500, -896200162190238281250],
  [13910368774440600000000, -98550813347814712500000, 66805986498022532250000, 6031777962994061906250, -755266872198267843750, -47685564238045781250],
  [19423102190184000000, 39897238048668000000, -217784322414099000000, 123214434174378776250, -7649990186574645000, -1357333913478965625],
  [0, 120070086266592000, -159664626618789600, 13042515661222950, 45493681799690775, -18941657108716125],
  [0, 0, 185562860593824, -463907151484560, 371125721187648, -92781430296912]
]
private def multSOneCoeff (i j : ℕ) : ℚ :=
  ((multSOneTable.getD i []).getD j 0:ℤ)

private theorem multSOne_check : checkBivariateControls 11 5 multSOneCoeff = true := by
  refine checkBivariateControls_of_integer_rows 11 5 (fun k l => (multSOneTable.getD k []).getD l 0) ?_
  intro i hi
  interval_cases i
  · exact HammingKernelLite.boundarySOneRow00
  · exact HammingKernelLite.boundarySOneRow01
  · exact HammingKernelLite.boundarySOneRow02
  · exact HammingKernelLite.boundarySOneRow03
  · exact HammingKernelLite.boundarySOneRow04
  · exact HammingKernelLite.boundarySOneRow05
  · exact HammingKernelLite.boundarySOneRow06
  · exact HammingKernelLite.boundarySOneRow07
  · exact HammingKernelLite.boundarySOneRow08
  · exact HammingKernelLite.boundarySOneRow09
  · exact HammingKernelLite.boundarySOneRow10
  · exact HammingKernelLite.boundarySOneRow11

private noncomputable def multSOneRow (i : ℕ) (L : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (5+1), (multSOneCoeff i j:ℝ)*L^j
private theorem multSOne_row0 (L : ℝ) : multSOneRow 0 L = 0 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row1 (L : ℝ) : multSOneRow 1 L = 0 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row2 (L : ℝ) : multSOneRow 2 L = 0 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row3 (L : ℝ) : multSOneRow 3 L = 0 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row4 (L : ℝ) : multSOneRow 4 L = 0 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row5 (L : ℝ) : multSOneRow 5 L = (79944468635077200000000000000:ℝ)*L^0 + (14255901569479185000000000000:ℝ)*L^1 + (679480676456962078125000000:ℝ)*L^2 + (-12781123371336058593750000:ℝ)*L^3 + (-1740721070876422851562500:ℝ)*L^4 + (-34268217164317626953125:ℝ)*L^5 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row6 (L : ℝ) : multSOneRow 6 L = (1504609444906722000000000000:ℝ)*L^0 + (1062555574107318637500000000:ℝ)*L^1 + (98031971904367262343750000:ℝ)*L^2 + (-821467123904291484375000:ℝ)*L^3 + (-336686831388133447265625:ℝ)*L^4 + (-8688095140049931640625:ℝ)*L^5 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row7 (L : ℝ) : multSOneRow 7 L = (-12704552850948997500000000:ℝ)*L^0 + (15885885586203127687500000:ℝ)*L^1 + (4624836950116183500000000:ℝ)*L^2 + (62406451837871711718750:ℝ)*L^3 + (-24223312720610160937500:ℝ)*L^4 + (-896200162190238281250:ℝ)*L^5 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row8 (L : ℝ) : multSOneRow 8 L = (13910368774440600000000:ℝ)*L^0 + (-98550813347814712500000:ℝ)*L^1 + (66805986498022532250000:ℝ)*L^2 + (6031777962994061906250:ℝ)*L^3 + (-755266872198267843750:ℝ)*L^4 + (-47685564238045781250:ℝ)*L^5 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row9 (L : ℝ) : multSOneRow 9 L = (19423102190184000000:ℝ)*L^0 + (39897238048668000000:ℝ)*L^1 + (-217784322414099000000:ℝ)*L^2 + (123214434174378776250:ℝ)*L^3 + (-7649990186574645000:ℝ)*L^4 + (-1357333913478965625:ℝ)*L^5 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row10 (L : ℝ) : multSOneRow 10 L = (120070086266592000:ℝ)*L^1 + (-159664626618789600:ℝ)*L^2 + (13042515661222950:ℝ)*L^3 + (45493681799690775:ℝ)*L^4 + (-18941657108716125:ℝ)*L^5 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring
private theorem multSOne_row11 (L : ℝ) : multSOneRow 11 L = (185562860593824:ℝ)*L^2 + (-463907151484560:ℝ)*L^3 + (371125721187648:ℝ)*L^4 + (-92781430296912:ℝ)*L^5 := by
  norm_num [multSOneRow,Finset.sum_range_succ,multSOneCoeff,multSOneTable,List.getD]
  <;> ring

private theorem multSOne_sum (X L : ℝ) :
  (∑ i ∈ Finset.range (11+1), ∑ j ∈ Finset.range (5+1),
    (multSOneCoeff i j:ℝ)*X^i*L^j) =
  ∑ i ∈ Finset.range (11+1), X^i*multSOneRow i L := by
  apply Finset.sum_congr rfl
  intro i _
  unfold multSOneRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def multSOneArg (X L : ℝ) : ℝ :=
  let x := X/100
  coreMultiplierNumerator x (2-x) x (72/17+L*(373/84+x-72/17))

private theorem multSOne_identity (X L : ℝ) :
    (24269696122587890625000000000000:ℝ)*multSOneArg X L =
      ∑ i ∈ Finset.range (11+1), ∑ j ∈ Finset.range (5+1), (multSOneCoeff i j:ℝ)*X^i*L^j := by
  rw [multSOne_sum]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [multSOne_row0,multSOne_row1,multSOne_row2,multSOne_row3,multSOne_row4,multSOne_row5,multSOne_row6,multSOne_row7,multSOne_row8,multSOne_row9,multSOne_row10,multSOne_row11]
  unfold multSOneArg coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  ring

theorem coreMultiplier_sone_nonneg (X L : ℝ) (hX : 0≤X) (hX' : X≤1)
    (hL : 0≤L) (hL' : L≤1) : 0≤multSOneArg X L := by
  have h := bivariate_bernstein_nonneg 11 5 multSOneCoeff multSOne_check X L hX hX' hL hL'
  rw [←multSOne_identity] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

/-- The multiplier's single-node s=1 specialization on the
physical normalized bridge interval. -/
theorem coreMultiplier_sone_residual (x lam : ℝ)
    (hx : 0<x) (hx' : x≤1/100) (hl : 72/17≤lam) (hh : lam≤373/84+x) :
    coreMultiplierResidual x (2-x) x lam≤0 := by
  apply coreMultiplier_of_cert x (2-x) x lam hx hx' (by linarith) (by linarith) hl
    (Or.inr ⟨le_rfl,by linarith,by linarith⟩)
  have hd : 0<(373/84:ℝ)+x-72/17 := by linarith
  let L := (lam-72/17)/(373/84+x-72/17)
  have hL : 0≤L := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hL' : L≤1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : lam=72/17+L*(373/84+x-72/17) := by
    dsimp [L]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  have h := coreMultiplier_sone_nonneg (100*x) L (by linarith) (by linarith) hL hL'
  unfold multSOneArg at h
  rw [show 100*x/100=x by ring] at h
  dsimp only at h
  rw [←he] at h
  exact h

#print axioms QuantumFormalizations.HammingBound.coreMultiplier_sone_residual
#print axioms QuantumFormalizations.HammingBound.multSOne_identity
#print axioms QuantumFormalizations.HammingBound.coreMultiplier_sone_nonneg
end QuantumFormalizations.HammingBound
