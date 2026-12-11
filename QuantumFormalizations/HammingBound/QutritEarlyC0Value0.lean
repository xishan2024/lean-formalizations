module

public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowEarlyC0Value0I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 j:ℝ)*Y^j) = (1768690092329645506560:ℝ)*Y^0 + (2205446906593215774720:ℝ)*Y^1 + (307341028317024092160:ℝ)*Y^2 + (1073101706172982886400:ℝ)*Y^3 + (1202517492119529062400:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 0 = 1768690092329645506560 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 1 = 2205446906593215774720 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 2 = 307341028317024092160 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 3 = 1073101706172982886400 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 4 = 1202517492119529062400 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 0 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value0I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 j:ℝ)*Y^j) = (-2747046191625778839552:ℝ)*Y^0 + (-1472268373306317103104:ℝ)*Y^1 + (3384623853167711551488:ℝ)*Y^2 + (1204906504922474618880:ℝ)*Y^3 + (102098915245440368640:ℝ)*Y^4 + (1007038445171215564800:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 0 = -2747046191625778839552 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 1 = -1472268373306317103104 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 2 = 3384623853167711551488 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 3 = 1204906504922474618880 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 4 = 102098915245440368640 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 5 = 1007038445171215564800 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 1 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value0I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 j:ℝ)*Y^j) = (1025344564994816962560:ℝ)*Y^0 + (-1229124458194232592384:ℝ)*Y^1 + (-4830282866858067505152:ℝ)*Y^2 + (-2022098997603446802432:ℝ)*Y^3 + (514898037572617875456:ℝ)*Y^4 + (72651281463370874880:ℝ)*Y^5 + (111468089956324147200:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 0 = 1025344564994816962560 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 1 = -1229124458194232592384 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 2 = -4830282866858067505152 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 3 = -2022098997603446802432 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 4 = 514898037572617875456 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 5 = 72651281463370874880 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 6 = 111468089956324147200 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 2 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value0I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 j:ℝ)*Y^j) = (505702258757914337280:ℝ)*Y^0 + (1516156499387393095680:ℝ)*Y^1 + (2146616629771333063680:ℝ)*Y^2 + (723631189250545293312:ℝ)*Y^3 + (-1248363675467156376576:ℝ)*Y^4 + (-670275341852418828288:ℝ)*Y^5 + (123005135861105541120:ℝ)*Y^6 + (-42551997862322995200:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 0 = 505702258757914337280 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 1 = 1516156499387393095680 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 2 = 2146616629771333063680 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 3 = 723631189250545293312 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 4 = -1248363675467156376576 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 5 = -670275341852418828288 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 6 = 123005135861105541120 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 7 = -42551997862322995200 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 3 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value0I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 j:ℝ)*Y^j) = (-530106906940157288448:ℝ)*Y^0 + (-576482616714518986752:ℝ)*Y^1 + (-189575422639529923584:ℝ)*Y^2 + (-51737493071894386176:ℝ)*Y^3 + (646283585406022824960:ℝ)*Y^4 + (374655898860520241664:ℝ)*Y^5 + (-195179728324279974912:ℝ)*Y^6 + (-13434820603362385920:ℝ)*Y^7 + (1579440968688844800:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 0 = -530106906940157288448 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 1 = -576482616714518986752 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 2 = -189575422639529923584 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 3 = -51737493071894386176 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 4 = 646283585406022824960 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 5 = 374655898860520241664 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 6 = -195179728324279974912 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 7 = -13434820603362385920 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 8 = 1579440968688844800 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 4 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value0I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 j:ℝ)*Y^j) = (170120811601156792320:ℝ)*Y^0 + (102195507218206832640:ℝ)*Y^1 + (-111176585296926073344:ℝ)*Y^2 + (-21962341806205796352:ℝ)*Y^3 + (-118784717372613470976:ℝ)*Y^4 + (-85583680225732523520:ℝ)*Y^5 + (74313675058355470080:ℝ)*Y^6 + (18589660834733678592:ℝ)*Y^7 + (-1234037968970526720:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 0 = 170120811601156792320 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 1 = 102195507218206832640 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 2 = -111176585296926073344 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 3 = -21962341806205796352 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 4 = -118784717372613470976 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 5 = -85583680225732523520 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 6 = 74313675058355470080 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 7 = 18589660834733678592 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 8 = -1234037968970526720 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 5 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value0I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 j:ℝ)*Y^j) = (-24191255254597740288:ℝ)*Y^0 + (-8710029597277088640:ℝ)*Y^1 + (30310055958642969600:ℝ)*Y^2 + (5562752496057179136:ℝ)*Y^3 + (4803269177058895872:ℝ)*Y^4 + (7778926101641756544:ℝ)*Y^5 + (-10804357534713313536:ℝ)*Y^6 + (-4245678250386693120:ℝ)*Y^7 + (268258403644342272:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 0 = -24191255254597740288 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 1 = -8710029597277088640 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 2 = 30310055958642969600 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 3 = 5562752496057179136 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 4 = 4803269177058895872 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 5 = 7778926101641756544 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 6 = -10804357534713313536 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 7 = -4245678250386693120 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 8 = 268258403644342272 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 6 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

private theorem rowEarlyC0Value0I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 12, (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 j:ℝ)*Y^j) = (1285084663899095808:ℝ)*Y^0 + (290962565411116032:ℝ)*Y^1 + (-2167003086014676672:ℝ)*Y^2 + (-392403595869073152:ℝ)*Y^3 + (364445458206270336:ℝ)*Y^4 + (-184573192003990272:ℝ)*Y^5 + (535286998526317632:ℝ)*Y^6 + (286014222461947392:ℝ)*Y^7 + (-17814034617007104:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 0 = 1285084663899095808 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 1 = 290962565411116032 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 2 = -2167003086014676672 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 3 = -392403595869073152 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 4 = 364445458206270336 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 5 = -184573192003990272 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 6 = 535286998526317632 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 7 = 286014222461947392 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 8 = -17814034617007104 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 7 11 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num <;> ring

theorem multiplierEarlyC0Value0 (X Y : ℝ) :
    let q := Y/2
    let x := q*X
    let u := 2-X
    let lam := (72/17:ℝ)+(0:ℝ)*(373/84+x-72/17)
    (727103453755392:ℝ)*coreMultiplierNumerator x u 0 lam =
    X^5 * (∑ i ∈ Finset.range 8, ∑ j ∈ Finset.range 12,
      (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 12,
    (multiplierC0GridCoefficient 5 multEarlyC0Coeff 0 i j:ℝ)*Y^j
  change _ = X^5 * (∑ i ∈ Finset.range 8,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowEarlyC0Value0I0,rowEarlyC0Value0I1,rowEarlyC0Value0I2,rowEarlyC0Value0I3,rowEarlyC0Value0I4,rowEarlyC0Value0I5,rowEarlyC0Value0I6,rowEarlyC0Value0I7]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierEarlyC0Value0
end QuantumFormalizations.HammingBound
