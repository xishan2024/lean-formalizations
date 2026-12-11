module

import QuantumFormalizations.HammingBound.QutritEarlyC0Value3
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowEarlyC0Value4I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 j:ℝ)*Y^j) = (3308576487802375372800:ℝ)*Y^0 + (3633787530281792307200:ℝ)*Y^1 + (232092793285663129600:ℝ)*Y^2 + (2797128946935450828800:ℝ)*Y^3 + (2890247196129204633600:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 0 = 3308576487802375372800 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 1 = 3633787530281792307200 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 2 = 232092793285663129600 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 3 = 2797128946935450828800 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 4 = 2890247196129204633600 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 0 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value4I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 j:ℝ)*Y^j) = (-4818296092013290414080:ℝ)*Y^0 + (3165368064100678983680:ℝ)*Y^1 + (11259603035420037406720:ℝ)*Y^2 + (1850849053801978142720:ℝ)*Y^3 + (6675841717813012070400:ℝ)*Y^4 + (8100931543317101936640:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 0 = -4818296092013290414080 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 1 = 3165368064100678983680 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 2 = 11259603035420037406720 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 3 = 1850849053801978142720 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 4 = 6675841717813012070400 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 5 = 8100931543317101936640 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 1 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value4I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 j:ℝ)*Y^j) = (1554451825313364117504:ℝ)*Y^0 + (-9106168180340362439168:ℝ)*Y^1 + (-6295063157475436950528:ℝ)*Y^2 + (9725341794591651067392:ℝ)*Y^3 + (3690801373471154796544:ℝ)*Y^4 + (7882876586847605489664:ℝ)*Y^5 + (9551860159789812154368:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 0 = 1554451825313364117504 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 1 = -9106168180340362439168 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 2 = -6295063157475436950528 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 3 = 9725341794591651067392 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 4 = 3690801373471154796544 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 5 = 7882876586847605489664 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 6 = 9551860159789812154368 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 2 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value4I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 j:ℝ)*Y^j) = (930382582375302626304:ℝ)*Y^0 + (4149859287104102295808:ℝ)*Y^1 + (-4605336759954092999424:ℝ)*Y^2 + (-10104069741190387463424:ℝ)*Y^3 + (-337243001026477025536:ℝ)*Y^4 + (2166758177908839603200:ℝ)*Y^5 + (6342127839903520817152:ℝ)*Y^6 + (6117382937475698982912:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 0 = 930382582375302626304 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 1 = 4149859287104102295808 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 2 = -4605336759954092999424 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 3 = -10104069741190387463424 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 4 = -337243001026477025536 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 5 = 2166758177908839603200 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 6 = 6342127839903520817152 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 7 = 6117382937475698982912 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 3 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value4I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 j:ℝ)*Y^j) = (-813684507619066987008:ℝ)*Y^0 + (385116410119103026560:ℝ)*Y^1 + (3544541168982067524480:ℝ)*Y^2 + (786384596461859388672:ℝ)*Y^3 + (-4252061227496183832192:ℝ)*Y^4 + (-4480014169266806873472:ℝ)*Y^5 + (-489156285236051811840:ℝ)*Y^6 + (3583518127140432789504:ℝ)*Y^7 + (2285365815823823437824:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 0 = -813684507619066987008 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 1 = 385116410119103026560 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 2 = 3544541168982067524480 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 3 = 786384596461859388672 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 4 = -4252061227496183832192 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 5 = -4480014169266806873472 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 6 = -489156285236051811840 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 7 = 3583518127140432789504 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 8 = 2285365815823823437824 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 4 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value4I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 j:ℝ)*Y^j) = (229171434127712213760:ℝ)*Y^0 + (-652544389239766422336:ℝ)*Y^1 + (-374618542581712441152:ℝ)*Y^2 + (1131406471563457936896:ℝ)*Y^3 + (1166139069020720782848:ℝ)*Y^4 + (6508833199019468352:ℝ)*Y^5 + (-2301630087651924335040:ℝ)*Y^6 + (-967891995886542725376:ℝ)*Y^7 + (1292316865260354920448:ℝ)*Y^8 + (493899818538982883328:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 0 = 229171434127712213760 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 1 = -652544389239766422336 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 2 = -374618542581712441152 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 3 = 1131406471563457936896 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 4 = 1166139069020720782848 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 5 = 6508833199019468352 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 6 = -2301630087651924335040 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 7 = -967891995886542725376 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 8 = 1292316865260354920448 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 9 = 493899818538982883328 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 5 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value4I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 j:ℝ)*Y^j) = (-28310576112382427136:ℝ)*Y^0 + (144195002192112871104:ℝ)*Y^1 + (-124769762334489450528:ℝ)*Y^2 + (-211376827892269259136:ℝ)*Y^3 + (92205057497957732160:ℝ)*Y^4 + (242445555960467654592:ℝ)*Y^5 + (353701217667288881376:ℝ)*Y^6 + (-433398367578115586304:ℝ)*Y^7 + (-349246377499887092736:ℝ)*Y^8 + (258128699306265317376:ℝ)*Y^9 + (56414502769973354496:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 0 = -28310576112382427136 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 1 = 144195002192112871104 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 2 = -124769762334489450528 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 3 = -211376827892269259136 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 4 = 92205057497957732160 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 5 = 242445555960467654592 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 6 = 353701217667288881376 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 7 = -433398367578115586304 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 8 = -349246377499887092736 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 9 = 258128699306265317376 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 10 = 56414502769973354496 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 6 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value4I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 j:ℝ)*Y^j) = (1285084663899095808:ℝ)*Y^0 + (-9747245941272387072:ℝ)*Y^1 + (19781619482170284480:ℝ)*Y^2 + (-25607674761947712:ℝ)*Y^3 + (-24419825036999779968:ℝ)*Y^4 + (-6561255333450158208:ℝ)*Y^5 + (5780283107497617600:ℝ)*Y^6 + (54755022944009481408:ℝ)*Y^7 + (-23851507849287761664:ℝ)*Y^8 + (-40986134979374011392:ℝ)*Y^9 + (21424345632720543744:ℝ)*Y^10 + (2565220984849022976:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 0 = 1285084663899095808 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 1 = -9747245941272387072 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 2 = 19781619482170284480 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 3 = -25607674761947712 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 4 = -24419825036999779968 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 5 = -6561255333450158208 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 6 = 5780283107497617600 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 7 = 54755022944009481408 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 8 = -23851507849287761664 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 9 = -40986134979374011392 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 10 = 21424345632720543744 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 7 11 = 2565220984849022976 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

theorem multiplierEarlyC0Value4 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let lam := (72/17:ℝ)+(4:ℝ)*(373/84+x-72/17)
    (727103453755392:ℝ)*coreMultiplierNumerator x u 0 lam =
    X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12,
      (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 12,
    (multiplierC0GridCoefficient 5 multEarlyC0Coeff 4 i j:ℝ)*Y^j
  change _ = X^5 * (∑ i ∈ Finset.range 8,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowEarlyC0Value4I0,rowEarlyC0Value4I1,rowEarlyC0Value4I2,rowEarlyC0Value4I3,rowEarlyC0Value4I4,rowEarlyC0Value4I5,rowEarlyC0Value4I6,rowEarlyC0Value4I7]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierEarlyC0Value4
end QuantumFormalizations.HammingBound
