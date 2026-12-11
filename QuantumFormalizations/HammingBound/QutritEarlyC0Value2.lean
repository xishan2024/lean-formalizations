module

import QuantumFormalizations.HammingBound.QutritEarlyC0Value1
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowEarlyC0Value2I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 j:ℝ)*Y^j) = (2454323932853677524864:ℝ)*Y^0 + (2873789361094704598784:ℝ)*Y^1 + (288851573897080310656:ℝ)*Y^2 + (1773630795924756924416:ℝ)*Y^3 + (1904244650268703687680:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 0 = 2454323932853677524864 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 1 = 2873789361094704598784 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 2 = 288851573897080310656 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 3 = 1773630795924756924416 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 4 = 1904244650268703687680 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 0 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value2I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 j:ℝ)*Y^j) = (-3679147855547962160832:ℝ)*Y^0 + (346504868547174310400:ℝ)*Y^1 + (6845896469773012018240:ℝ)*Y^2 + (1581200196105963357056:ℝ)*Y^3 + (2406469734821398705152:ℝ)*Y^4 + (3645513284393310895104:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 0 = -3679147855547962160832 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 1 = 346504868547174310400 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 2 = 6845896469773012018240 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 3 = 1581200196105963357056 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 4 = 2406469734821398705152 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 5 = 3645513284393310895104 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 1 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value2I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 j:ℝ)*Y^j) = (1268447410660015328736:ℝ)*Y^0 + (-4512956371804010494784:ℝ)*Y^1 + (-6288942691754891002560:ℝ)*Y^2 + (2336648752419434271168:ℝ)*Y^3 + (1959337834583843290720:ℝ)*Y^4 + (1928424967869964204032:ℝ)*Y^5 + (2813274794996420363520:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 0 = 1268447410660015328736 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 1 = -4512956371804010494784 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 2 = -6288942691754891002560 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 3 = 2336648752419434271168 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 4 = 1959337834583843290720 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 5 = 1928424967869964204032 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 6 = 2813274794996420363520 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 2 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value2I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 j:ℝ)*Y^j) = (700061101932677620464:ℝ)*Y^0 + (2671437922834882696768:ℝ)*Y^1 + (85438135840428242592:ℝ)*Y^2 + (-4121777401019640210240:ℝ)*Y^3 + (-2229984861108696680464:ℝ)*Y^4 + (214544700760030992512:ℝ)*Y^5 + (1332943525046002809856:ℝ)*Y^6 + (1124252679135138513408:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 0 = 700061101932677620464 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 1 = 2671437922834882696768 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 2 = 85438135840428242592 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 3 = -4121777401019640210240 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 4 = -2229984861108696680464 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 5 = 214544700760030992512 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 6 = 1332943525046002809856 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 7 = 1124252679135138513408 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 3 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value2I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 j:ℝ)*Y^j) = (-663241269282057065040:ℝ)*Y^0 + (-180140028217559206272:ℝ)*Y^1 + (1263699245567795515584:ℝ)*Y^2 + (1082050876170922236096:ℝ)*Y^3 + (-185328585180622546320:ℝ)*Y^4 + (-1516731613168553444544:ℝ)*Y^5 + (-657600115723949055840:ℝ)*Y^6 + (620671403153891873280:ℝ)*Y^7 + (248321362557534610176:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 0 = -663241269282057065040 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 1 = -180140028217559206272 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 2 = 1263699245567795515584 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 3 = 1082050876170922236096 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 4 = -185328585180622546320 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 5 = -1516731613168553444544 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 6 = -657600115723949055840 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 7 = 620671403153891873280 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 8 = 248321362557534610176 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 4 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value2I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 j:ℝ)*Y^j) = (198660043606811207904:ℝ)*Y^0 + (-232093049117796643392:ℝ)*Y^1 + (-332911576058685689520:ℝ)*Y^2 + (175309229503808035776:ℝ)*Y^3 + (225534569076208715904:ℝ)*Y^4 + (371577757448860131456:ℝ)*Y^5 + (-250714008879057598896:ℝ)*Y^6 + (-344372191458149627136:ℝ)*Y^7 + (159587452165244511744:ℝ)*Y^8 + (29734733533799250432:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 0 = 198660043606811207904 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 1 = -232093049117796643392 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 2 = -332911576058685689520 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 3 = 175309229503808035776 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 4 = 225534569076208715904 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 5 = 371577757448860131456 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 6 = -250714008879057598896 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 7 = -344372191458149627136 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 8 = 159587452165244511744 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 9 = 29734733533799250432 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 5 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value2I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 j:ℝ)*Y^j) = (-26250915683490083712:ℝ)*Y^0 + (62936611963335756576:ℝ)*Y^1 + (8559184231114430256:ℝ)*Y^2 + (-77836189881187874304:ℝ)*Y^3 + (801731183017272480:ℝ)*Y^4 + (-13073793918695397216:ℝ)*Y^5 + (79416270027327789360:ℝ)*Y^6 + (7874672032914168384:ℝ)*Y^7 + (-64254929705411921280:ℝ)*Y^8 + (20098699803633346560:ℝ)*Y^9 + (1728659947442512896:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 0 = -26250915683490083712 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 1 = 62936611963335756576 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 2 = 8559184231114430256 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 3 = -77836189881187874304 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 4 = 801731183017272480 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 5 = -13073793918695397216 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 6 = 79416270027327789360 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 7 = 7874672032914168384 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 8 = -64254929705411921280 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 9 = 20098699803633346560 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 10 = 1728659947442512896 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 6 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value2I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 j:ℝ)*Y^j) = (1285084663899095808:ℝ)*Y^0 + (-4728141687930635520:ℝ)*Y^1 + (2951686569179093760:ℝ)*Y^2 + (5147823024307000800:ℝ)*Y^3 + (-4481837917635766464:ℝ)*Y^4 + (-142141151214869184:ℝ)*Y^5 + (-4085599355981087616:ℝ)*Y^6 + (3789008050465292256:ℝ)*Y^7 + (3384542868657620544:ℝ)*Y^8 + (-4102176304860802560:ℝ)*Y^9 + (946123171881043968:ℝ)*Y^10 + (35628069234014208:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 0 = 1285084663899095808 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 1 = -4728141687930635520 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 2 = 2951686569179093760 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 3 = 5147823024307000800 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 4 = -4481837917635766464 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 5 = -142141151214869184 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 6 = -4085599355981087616 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 7 = 3789008050465292256 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 8 = 3384542868657620544 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 9 = -4102176304860802560 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 10 = 946123171881043968 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 7 11 = 35628069234014208 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

theorem multiplierEarlyC0Value2 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let lam := (72/17:ℝ)+(2:ℝ)*(373/84+x-72/17)
    (727103453755392:ℝ)*coreMultiplierNumerator x u 0 lam =
    X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12,
      (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 12,
    (multiplierC0GridCoefficient 5 multEarlyC0Coeff 2 i j:ℝ)*Y^j
  change _ = X^5 * (∑ i ∈ Finset.range 8,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowEarlyC0Value2I0,rowEarlyC0Value2I1,rowEarlyC0Value2I2,rowEarlyC0Value2I3,rowEarlyC0Value2I4,rowEarlyC0Value2I5,rowEarlyC0Value2I6,rowEarlyC0Value2I7]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierEarlyC0Value2
end QuantumFormalizations.HammingBound
