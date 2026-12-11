module

import QuantumFormalizations.HammingBound.QutritEarlyC0Value5
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowEarlyC0Value6I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 j:ℝ)*Y^j) = (4354339897097529623424:ℝ)*Y^0 + (4480036251806993778432:ℝ)*Y^1 + (133152321339575164800:ℝ)*Y^2 + (4243555475648287488000:ℝ)*Y^3 + (4236099509018176478208:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 0 = 4354339897097529623424 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 1 = 4480036251806993778432 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 2 = 133152321339575164800 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 3 = 4243555475648287488000 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 4 = 4236099509018176478208 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 0 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value6I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 j:ℝ)*Y^j) = (-6192193830467433163200:ℝ)*Y^0 + (7194213667640642840064:ℝ)*Y^1 + (16653064203017001979200:ℝ)*Y^2 + (1993103441872754783616:ℝ)*Y^3 + (13764838097594240805888:ℝ)*Y^4 + (15038391360630411998208:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 0 = -6192193830467433163200 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 1 = 7194213667640642840064 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 2 = 16653064203017001979200 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 3 = 1993103441872754783616 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 4 = 13764838097594240805888 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 5 = 15038391360630411998208 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 1 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value6I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 j:ℝ)*Y^j) = (1890734848524003422304:ℝ)*Y^0 + (-15252450965324286912576:ℝ)*Y^1 + (-4190913065977693998912:ℝ)*Y^2 + (20520639525731209776576:ℝ)*Y^3 + (5707798194211361220960:ℝ)*Y^4 + (20696689465083772213248:ℝ)*Y^5 + (22557258048733024432896:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 0 = 1890734848524003422304 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 1 = -15252450965324286912576 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 2 = -4190913065977693998912 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 3 = 20520639525731209776576 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 4 = 5707798194211361220960 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 5 = 20696689465083772213248 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 6 = 22557258048733024432896 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 2 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value6I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 j:ℝ)*Y^j) = (1198620787640006147760:ℝ)*Y^0 + (6017397412358702680128:ℝ)*Y^1 + (-12706180484947611695712:ℝ)*Y^2 + (-16599480975591974324928:ℝ)*Y^3 + (5385440032255853447472:ℝ)*Y^4 + (5341762839924306012672:ℝ)*Y^5 + (19374223066123385908224:ℝ)*Y^6 + (18492424124380599439872:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 0 = 1198620787640006147760 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 1 = 6017397412358702680128 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 2 = -12706180484947611695712 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 3 = -16599480975591974324928 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 4 = 5385440032255853447472 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 5 = 5341762839924306012672 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 6 = 19374223066123385908224 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 7 = 18492424124380599439872 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 3 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value6I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 j:ℝ)*Y^j) = (-982225818184983689520:ℝ)*Y^0 + (1132861289183762330304:ℝ)*Y^1 + (6872591809310358402432:ℝ)*Y^2 + (-1965312829361601268416:ℝ)*Y^3 + (-12161146391542550434032:ℝ)*Y^4 + (-8145584834030248735872:ℝ)*Y^5 + (562438496664040209696:ℝ)*Y^6 + (12191325362152575819264:ℝ)*Y^7 + (8921630891697623656704:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 0 = -982225818184983689520 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 1 = 1132861289183762330304 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 2 = 6872591809310358402432 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 3 = -1965312829361601268416 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 4 = -12161146391542550434032 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 5 = -8145584834030248735872 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 6 = 562438496664040209696 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 7 = 12191325362152575819264 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 8 = 8921630891697623656704 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 4 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value6I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 j:ℝ)*Y^j) = (261654983163859809888:ℝ)*Y^0 + (-1164927995512181659584:ℝ)*Y^1 + (-206682945659935118640:ℝ)*Y^2 + (3168814905453374549568:ℝ)*Y^3 + (2395618691781160702080:ℝ)*Y^4 + (-2377810164916906263936:ℝ)*Y^5 + (-7123031399141392788144:ℝ)*Y^6 + (-1844684936283328344576:ℝ)*Y^7 + (4975741446051694671360:ℝ)*Y^8 + (2521908967454428995072:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 0 = 261654983163859809888 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 1 = -1164927995512181659584 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 2 = -206682945659935118640 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 3 = 3168814905453374549568 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 4 = 2395618691781160702080 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 5 = -2377810164916906263936 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 6 = -7123031399141392788144 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 7 = -1844684936283328344576 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 8 = 4975741446051694671360 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 9 = 2521908967454428995072 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 5 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value6I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 j:ℝ)*Y^j) = (-30370236541274770560:ℝ)*Y^0 + (235065141089054254944:ℝ)*Y^1 + (-383736204926694669168:ℝ)*Y^2 + (-379446993993061411200:ℝ)*Y^3 + (456086012171160803040:ℝ)*Y^4 + (1071618308966966602464:ℝ)*Y^5 + (595153480151472841872:ℝ)*Y^6 + (-2093729581935589300416:ℝ)*Y^7 + (-1019421984239353505664:ℝ)*Y^8 + (1168333909449720588288:ℝ)*Y^9 + (384129716961780034560:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 0 = -30370236541274770560 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 1 = 235065141089054254944 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 2 = -383736204926694669168 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 3 = -379446993993061411200 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 4 = 456086012171160803040 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 5 = 1071618308966966602464 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 6 = 595153480151472841872 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 7 = -2093729581935589300416 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 8 = -1019421984239353505664 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 9 = 1168333909449720588288 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 10 = 384129716961780034560 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 6 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value6I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 j:ℝ)*Y^j) = (1285084663899095808:ℝ)*Y^0 + (-14766350194614138624:ℝ)*Y^1 + (48322795652958895488:ℝ)*Y^2 + (-27332976385462222944:ℝ)*Y^3 + (-69737120891207372736:ℝ)*Y^4 + (-17206254394275465792:ℝ)*Y^5 + (107012369784426091776:ℝ)*Y^6 + (199065589562081061792:ℝ)*Y^7 + (-204990178720833809856:ℝ)*Y^8 + (-163808955320688824832:ℝ)*Y^9 + (118107049510757099520:ℝ)*Y^10 + (24048946732959590400:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 0 = 1285084663899095808 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 1 = -14766350194614138624 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 2 = 48322795652958895488 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 3 = -27332976385462222944 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 4 = -69737120891207372736 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 5 = -17206254394275465792 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 6 = 107012369784426091776 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 7 = 199065589562081061792 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 8 = -204990178720833809856 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 9 = -163808955320688824832 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 10 = 118107049510757099520 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 7 11 = 24048946732959590400 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

theorem multiplierEarlyC0Value6 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let lam := (72/17:ℝ)+(6:ℝ)*(373/84+x-72/17)
    (727103453755392:ℝ)*coreMultiplierNumerator x u 0 lam =
    X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12,
      (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 12,
    (multiplierC0GridCoefficient 5 multEarlyC0Coeff 6 i j:ℝ)*Y^j
  change _ = X^5 * (∑ i ∈ Finset.range 8,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowEarlyC0Value6I0,rowEarlyC0Value6I1,rowEarlyC0Value6I2,rowEarlyC0Value6I3,rowEarlyC0Value6I4,rowEarlyC0Value6I5,rowEarlyC0Value6I6,rowEarlyC0Value6I7]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierEarlyC0Value6
end QuantumFormalizations.HammingBound
