module

import QuantumFormalizations.HammingBound.QutritEarlyC0Value2
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowEarlyC0Value3I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 j:ℝ)*Y^j) = (2858969959928342278200:ℝ)*Y^0 + (3242611840597577111664:ℝ)*Y^1 + (265567914103435196760:ℝ)*Y^2 + (2239180146127508171328:ℝ)*Y^3 + (2357254112693307808032:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 0 = 2858969959928342278200 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 1 = 3242611840597577111664 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 2 = 265567914103435196760 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 3 = 2239180146127508171328 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 4 = 2357254112693307808032 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 0 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value3I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 j:ℝ)*Y^j) = (-4221151490595145276548:ℝ)*Y^0 + (1618164140085494442000:ℝ)*Y^1 + (8931452593915991043468:ℝ)*Y^2 + (1731260707620459512760:ℝ)*Y^3 + (4246577646810650045856:ℝ)*Y^4 + (5607453902425541858016:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 0 = -4221151490595145276548 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 1 = 1618164140085494442000 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 2 = 8931452593915991043468 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 3 = 1731260707620459512760 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 4 = 4246577646810650045856 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 5 = 5607453902425541858016 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 1 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value3I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 j:ℝ)*Y^j) = (1405646742626482891122:ℝ)*Y^0 + (-6631108917072310259316:ℝ)*Y^1 + (-6512945177767506202152:ℝ)*Y^2 + (5626813497673956948612:ℝ)*Y^3 + (2791158762796390857726:ℝ)*Y^4 + (4239521362621334704320:ℝ)*Y^5 + (5551365615567613846920:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 0 = 1405646742626482891122 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 1 = -6631108917072310259316 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 2 = -6512945177767506202152 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 3 = 5626813497673956948612 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 4 = 2791158762796390857726 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 5 = 4239521362621334704320 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 6 = 5551365615567613846920 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 2 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value3I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 j:ℝ)*Y^j) = (810600901067304987381:ℝ)*Y^0 + (3366343215993171433824:ℝ)*Y^1 + (-1884341597535916327746:ℝ)*Y^2 + (-7006054701692144346696:ℝ)*Y^3 + (-1706022515886701710131:ℝ)*Y^4 + (1049165573320512229176:ℝ)*Y^5 + (3137740863700027531968:ℝ)*Y^6 + (2948523563723175165168:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 0 = 810600901067304987381 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 1 = 3366343215993171433824 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 2 = -1884341597535916327746 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 3 = -7006054701692144346696 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 4 = -1706022515886701710131 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 5 = 1049165573320512229176 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 6 = 3137740863700027531968 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 7 = 2948523563723175165168 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 3 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value3I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 j:ℝ)*Y^j) = (-736249954186560968154:ℝ)*Y^0 + (80491617378965038428:ℝ)*Y^1 + (2287759799976069448764:ℝ)*Y^2 + (1173441923796601156824:ℝ)*Y^3 + (-1773785388117453782778:ℝ)*Y^4 + (-2891876382644826206196:ℝ)*Y^5 + (-670411507549118738760:ℝ)*Y^6 + (1645572806094593904192:ℝ)*Y^7 + (900317014502397934176:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 0 = -736249954186560968154 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 1 = 80491617378965038428 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 2 = 2287759799976069448764 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 3 = 1173441923796601156824 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 4 = -1773785388117453782778 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 5 = -2891876382644826206196 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 6 = -670411507549118738760 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 7 = 1645572806094593904192 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 8 = 900317014502397934176 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 4 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value3I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 j:ℝ)*Y^j) = (213669219052855887048:ℝ)*Y^0 + (-431187778557755797788:ℝ)*Y^1 + (-378243496547108768268:ℝ)*Y^2 + (539810216054427921624:ℝ)*Y^3 + (637738274522353392864:ℝ)*Y^4 + (364164127616420812548:ℝ)*Y^5 + (-1001551803043977406620:ℝ)*Y^6 + (-629299881220984581888:ℝ)*Y^7 + (528061356762458883840:ℝ)*Y^8 + (156186866854473634368:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 0 = 213669219052855887048 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 1 = -431187778557755797788 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 2 = -378243496547108768268 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 3 = 539810216054427921624 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 4 = 637738274522353392864 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 5 = 364164127616420812548 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 6 = -1001551803043977406620 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 7 = -629299881220984581888 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 8 = 528061356762458883840 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 9 = 156186866854473634368 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 5 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value3I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 j:ℝ)*Y^j) = (-27280745897936255424:ℝ)*Y^0 + (102364338494203780176:ℝ)*Y^1 + (-43279315872645217680:ℝ)*Y^2 + (-139516045924224602304:ℝ)*Y^3 + (24656611043876347872:ℝ)*Y^4 + (61949382632823102480:ℝ)*Y^5 + (203745041270678824560:ℝ)*Y^6 + (-114692720424378669216:ℝ)*Y^7 + (-171823661647315695360:ℝ)*Y^8 + (89895045221576388864:ℝ)*Y^9 + (13982071103341996032:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 0 = -27280745897936255424 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 1 = 102364338494203780176 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 2 = -43279315872645217680 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 3 = -139516045924224602304 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 4 = 24656611043876347872 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 5 = 61949382632823102480 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 6 = 203745041270678824560 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 7 = -114692720424378669216 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 8 = -171823661647315695360 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 9 = 89895045221576388864 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 10 = 13982071103341996032 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 6 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value3I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 j:ℝ)*Y^j) = (1285084663899095808:ℝ)*Y^0 + (-7237693814601511296:ℝ)*Y^1 + (9902747618450011584:ℝ)*Y^2 + (4614082382952298368:ℝ)*Y^3 + (-12044143029702740544:ℝ)*Y^4 + (-2434337313843512448:ℝ)*Y^5 + (-4614453508673486016:ℝ)*Y^6 + (20458181671895366784:ℝ)*Y^7 + (-675077686840331712:ℝ)*Y^8 + (-15881211861061833216:ℝ)*Y^9 + (6145841942867450880:ℝ)*Y^10 + (480978934659191808:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 0 = 1285084663899095808 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 1 = -7237693814601511296 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 2 = 9902747618450011584 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 3 = 4614082382952298368 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 4 = -12044143029702740544 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 5 = -2434337313843512448 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 6 = -4614453508673486016 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 7 = 20458181671895366784 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 8 = -675077686840331712 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 9 = -15881211861061833216 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 10 = 6145841942867450880 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 7 11 = 480978934659191808 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

theorem multiplierEarlyC0Value3 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let lam := (72/17:ℝ)+(3:ℝ)*(373/84+x-72/17)
    (727103453755392:ℝ)*coreMultiplierNumerator x u 0 lam =
    X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12,
      (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 12,
    (multiplierC0GridCoefficient 5 multEarlyC0Coeff 3 i j:ℝ)*Y^j
  change _ = X^5 * (∑ i ∈ Finset.range 8,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowEarlyC0Value3I0,rowEarlyC0Value3I1,rowEarlyC0Value3I2,rowEarlyC0Value3I3,rowEarlyC0Value3I4,rowEarlyC0Value3I5,rowEarlyC0Value3I6,rowEarlyC0Value3I7]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierEarlyC0Value3
end QuantumFormalizations.HammingBound
