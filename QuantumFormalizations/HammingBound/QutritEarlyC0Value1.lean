module

import QuantumFormalizations.HammingBound.QutritEarlyC0Value0
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowEarlyC0Value1I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 j:ℝ)*Y^j) = (2091814019286171916344:ℝ)*Y^0 + (2527919119197691340912:ℝ)*Y^1 + (302529093342072013720:ℝ)*Y^2 + (1388556906235757670080:ℝ)*Y^3 + (1522132912805205080928:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 0 = 2091814019286171916344 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 1 = 2527919119197691340912 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 2 = 302529093342072013720 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 3 = 1388556906235757670080 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 4 = 1522132912805205080928 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 0 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value1I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 j:ℝ)*Y^j) = (-3188878015988054309220:ℝ)*Y^0 + (-675370045477457388016:ℝ)*Y^1 + (4998799529909166082540:ℝ)*Y^2 + (1404142282175616854456:ℝ)*Y^3 + (1054795872654177455328:ℝ)*Y^4 + (2135945149877129762208:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 0 = -3188878015988054309220 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 1 = -675370045477457388016 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 2 = 4998799529909166082540 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 3 = 1404142282175616854456 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 4 = 1054795872654177455328 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 5 = 2135945149877129762208 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 1 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value1I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 j:ℝ)*Y^j) = (1141959547116329887554:ℝ)*Y^0 + (-2721848919960015605396:ℝ)*Y^1 + (-5702959388910501554952:ℝ)*Y^2 + (-194840511037541124924:ℝ)*Y^3 + (1198313951785661848990:ℝ)*Y^4 + (630313763539998205248:ℝ)*Y^5 + (1076310222550951293336:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 0 = 1141959547116329887554 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 1 = -2721848919960015605396 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 2 = -5702959388910501554952 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 3 = -194840511037541124924 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 4 = 1198313951785661848990 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 5 = 630313763539998205248 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 6 = 1076310222550951293336 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 2 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value1I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 j:ℝ)*Y^j) = (598514282752391598285:ℝ)*Y^0 + (2057177178290944218208:ℝ)*Y^1 + (1399066343697866918718:ℝ)*Y^2 + (-1524197896613468890968:ℝ)*Y^3 + (-2033466041408299245643:ℝ)*Y^4 + (-353835501936208833688:ℝ)*Y^5 + (454066905888194033344:ℝ)*Y^6 + (239037711188886811152:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 0 = 598514282752391598285 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 1 = 2057177178290944218208 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 2 = 1399066343697866918718 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 3 = -1524197896613468890968 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 4 = -2033466041408299245643 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 5 = -353835501936208833688 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 6 = 454066905888194033344 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 7 = 239037711188886811152 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 3 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value1I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 j:ℝ)*Y^j) = (-594559803376330698270:ℝ)*Y^0 + (-398520591079940736876:ℝ)*Y^1 + (445988444322126045732:ℝ)*Y^2 + (635708616114894771624:ℝ)*Y^3 + (592728790054034210178:ℝ)*Y^4 + (-407533937313495592572:ℝ)*Y^5 + (-485455840822862856744:ℝ)*Y^6 + (153158586418119893184:ℝ)*Y^7 + (24111083962611634464:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 0 = -594559803376330698270 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 1 = -398520591079940736876 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 2 = 445988444322126045732 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 3 = 635708616114894771624 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 4 = 592728790054034210178 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 5 = -407533937313495592572 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 6 = -485455840822862856744 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 7 = 153158586418119893184 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 8 = 24111083962611634464 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 4 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value1I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 j:ℝ)*Y^j) = (184143907789578176328:ℝ)*Y^0 + (-54539015624329064724:ℝ)*Y^1 + (-242489965846120298460:ℝ)*Y^2 + (-459285647428738872:ℝ)*Y^3 + (-35747150658256658880:ℝ)*Y^4 + (175306582992962715084:ℝ)*Y^5 + (71823888079541832276:ℝ)*Y^6 + (-122074596944685274176:ℝ)*Y^7 + (21407979072571660800:ℝ)*Y^8 + (904973660795074752:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 0 = 184143907789578176328 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 1 = -54539015624329064724 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 2 = -242489965846120298460 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 3 = -459285647428738872 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 4 = -35747150658256658880 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 5 = 175306582992962715084 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 6 = 71823888079541832276 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 7 = -122074596944685274176 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 8 = 21407979072571660800 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 9 = 904973660795074752 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 5 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value1I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 j:ℝ)*Y^j) = (-25221085469043912000:ℝ)*Y^0 + (25911822599508800304:ℝ)*Y^1 + (32503165625355242832:ℝ)*Y^2 + (-28557432066465076320:ℝ)*Y^3 + (34152402675958560:ℝ)*Y^4 + (-19264015446081665616:ℝ)*Y^5 + (3618863107233029712:ℝ)*Y^6 + (20865359605998386304:ℝ)*Y^7 + (-10935095666220319104:ℝ)*Y^8 + (1044265307039555328:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 0 = -25221085469043912000 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 1 = 25911822599508800304 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 2 = 32503165625355242832 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 3 = -28557432066465076320 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 4 = 34152402675958560 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 5 = -19264015446081665616 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 6 = 3618863107233029712 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 7 = 20865359605998386304 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 8 = -10935095666220319104 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 9 = 1044265307039555328 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 6 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value1I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 j:ℝ)*Y^j) = (1285084663899095808:ℝ)*Y^0 + (-2218589561259759744:ℝ)*Y^1 + (-1071563665642468992:ℝ)*Y^2 + (3003149335850447616:ℝ)*Y^3 + (-610625519927410176:ℝ)*Y^4 + (368404132565605248:ℝ)*Y^5 + (-704396618814155904:ℝ)*Y^6 + (-871898027643514368:ℝ)*Y^7 + (1101501140484939264:ℝ)*Y^8 + (-281065879512778752:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 0 = 1285084663899095808 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 1 = -2218589561259759744 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 2 = -1071563665642468992 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 3 = 3003149335850447616 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 4 = -610625519927410176 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 5 = 368404132565605248 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 6 = -704396618814155904 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 7 = -871898027643514368 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 8 = 1101501140484939264 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 9 = -281065879512778752 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 7 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

theorem multiplierEarlyC0Value1 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let lam := (72/17:ℝ)+(1:ℝ)*(373/84+x-72/17)
    (727103453755392:ℝ)*coreMultiplierNumerator x u 0 lam =
    X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12,
      (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 12,
    (multiplierC0GridCoefficient 5 multEarlyC0Coeff 1 i j:ℝ)*Y^j
  change _ = X^5 * (∑ i ∈ Finset.range 8,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowEarlyC0Value1I0,rowEarlyC0Value1I1,rowEarlyC0Value1I2,rowEarlyC0Value1I3,rowEarlyC0Value1I4,rowEarlyC0Value1I5,rowEarlyC0Value1I6,rowEarlyC0Value1I7]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierEarlyC0Value1
end QuantumFormalizations.HammingBound
