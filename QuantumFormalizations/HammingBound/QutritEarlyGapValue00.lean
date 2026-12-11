module

public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized00Row00 (P : ℝ) :
    earlyCollapsedZRow 0 0 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 0 0 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 0 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 0 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 0 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 0 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 0 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 0 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row01 (P : ℝ) :
    earlyCollapsedZRow 0 1 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 0 1 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 1 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 1 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 1 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 1 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 1 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 1 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row02 (P : ℝ) :
    earlyCollapsedZRow 0 2 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 0 2 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 2 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 2 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 2 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 2 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 2 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 2 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row03 (P : ℝ) :
    earlyCollapsedZRow 0 3 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 0 3 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 3 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 3 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 3 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 3 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 3 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 3 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row04 (P : ℝ) :
    earlyCollapsedZRow 0 4 P = (1306325085230688027120000000000000000:ℝ)*P^0 + (-8248434726151069281216000000000000000:ℝ)*P^1 + (22427478877167545293728000000000000000:ℝ)*P^2 + (-31722368704321847606208000000000000000:ℝ)*P^3 + (22068584323880985774576000000000000000:ℝ)*P^4 := by
  have h0 : earlyCollapsedCoefficient 0 4 0 = 1306325085230688027120000000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 4 1 = -8248434726151069281216000000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 4 2 = 22427478877167545293728000000000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 4 3 = -31722368704321847606208000000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 4 4 = 22068584323880985774576000000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 4 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 4 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row05 (P : ℝ) :
    earlyCollapsedZRow 0 5 P = (-3902483731004517410967600000000000000:ℝ)*P^0 + (22162347276014169988948800000000000000:ℝ)*P^1 + (-53326415181034653177088800000000000000:ℝ)*P^2 + (63937045355724893308017600000000000000:ℝ)*P^3 + (-33819559952256008160318000000000000000:ℝ)*P^4 + (-6640483423295200680432000000000000000:ℝ)*P^5 := by
  have h0 : earlyCollapsedCoefficient 0 5 0 = -3902483731004517410967600000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 5 1 = 22162347276014169988948800000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 5 2 = -53326415181034653177088800000000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 5 3 = 63937045355724893308017600000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 5 4 = -33819559952256008160318000000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 5 5 = -6640483423295200680432000000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 5 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row06 (P : ℝ) :
    earlyCollapsedZRow 0 6 P = (5067074400138567573503670000000000000:ℝ)*P^0 + (-25733274181206793633129320000000000000:ℝ)*P^1 + (54196046201270742250077540000000000000:ℝ)*P^2 + (-53262404700243449979555000000000000000:ℝ)*P^3 + (18175586893131616073859510000000000000:ℝ)*P^4 + (10828006126950596344239600000000000000:ℝ)*P^5 + (301520084602963040892000000000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 6 0 = 5067074400138567573503670000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 6 1 = -25733274181206793633129320000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 6 2 = 54196046201270742250077540000000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 6 3 = -53262404700243449979555000000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 6 4 = 18175586893131616073859510000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 6 5 = 10828006126950596344239600000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 6 6 = 301520084602963040892000000000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row07 (P : ℝ) :
    earlyCollapsedZRow 0 7 P = (-3750785659537064342023725000000000000:ℝ)*P^0 + (16935009552335378988591030000000000000:ℝ)*P^1 + (-30790706100075559514975490000000000000:ℝ)*P^2 + (23484016125206574574719600000000000000:ℝ)*P^3 + (-2511542637078584683283325000000000000:ℝ)*P^4 + (-7142448789806112281546190000000000000:ℝ)*P^5 + (-497537191893311453673900000000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 7 0 = -3750785659537064342023725000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 7 1 = 16935009552335378988591030000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 7 2 = -30790706100075559514975490000000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 7 3 = 23484016125206574574719600000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 7 4 = -2511542637078584683283325000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 7 5 = -7142448789806112281546190000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 7 6 = -497537191893311453673900000000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row08 (P : ℝ) :
    earlyCollapsedZRow 0 8 P = (1744149673255870060161975000000000000:ℝ)*P^0 + (-6960046935887501488031790000000000000:ℝ)*P^1 + (10725313129773788752656187500000000000:ℝ)*P^2 + (-5721492920229755825922990000000000000:ℝ)*P^3 + (-1441776846839532512213160000000000000:ℝ)*P^4 + (2437413217790341854956040000000000000:ℝ)*P^5 + (335391256682288832569737500000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 8 0 = 1744149673255870060161975000000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 8 1 = -6960046935887501488031790000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 8 2 = 10725313129773788752656187500000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 8 3 = -5721492920229755825922990000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 8 4 = -1441776846839532512213160000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 8 5 = 2437413217790341854956040000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 8 6 = 335391256682288832569737500000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row09 (P : ℝ) :
    earlyCollapsedZRow 0 9 P = (-528600111785435438341582500000000000:ℝ)*P^0 + (1853382530389104917127450000000000000:ℝ)*P^1 + (-2356466629720317353098413750000000000:ℝ)*P^2 + (670716962105389583756085000000000000:ℝ)*P^3 + (758959563734456848963065000000000000:ℝ)*P^4 + (-451046242581685297847685000000000000:ℝ)*P^5 + (-119228287022373721902918750000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 9 0 = -528600111785435438341582500000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 9 1 = 1853382530389104917127450000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 9 2 = -2356466629720317353098413750000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 9 3 = 670716962105389583756085000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 9 4 = 758959563734456848963065000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 9 5 = -451046242581685297847685000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 9 6 = -119228287022373721902918750000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row10 (P : ℝ) :
    earlyCollapsedZRow 0 10 P = (104496158035017804777946875000000000:ℝ)*P^0 + (-320100244410936309876045000000000000:ℝ)*P^1 + (321538149294610519405771875000000000:ℝ)*P^2 + (2338024707400202420985000000000000:ℝ)*P^3 + (-158901392726634052478739375000000000:ℝ)*P^4 + (41084785585008183094380000000000000:ℝ)*P^5 + (24007483365090586927700625000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 10 0 = 104496158035017804777946875000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 10 1 = -320100244410936309876045000000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 10 2 = 321538149294610519405771875000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 10 3 = 2338024707400202420985000000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 10 4 = -158901392726634052478739375000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 10 5 = 41084785585008183094380000000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 10 6 = 24007483365090586927700625000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row11 (P : ℝ) :
    earlyCollapsedZRow 0 11 P = (-13002423742177695151731562500000000:ℝ)*P^0 + (34630410236175218918210625000000000:ℝ)*P^1 + (-25404367083561531372372187500000000:ℝ)*P^2 + (-10332545885365545675146250000000000:ℝ)*P^3 + (17117576834524051388819062500000000:ℝ)*P^4 + (-806026292052866848974375000000000:ℝ)*P^5 + (-2713415866803574842805312500000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 11 0 = -13002423742177695151731562500000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 11 1 = 34630410236175218918210625000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 11 2 = -25404367083561531372372187500000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 11 3 = -10332545885365545675146250000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 11 4 = 17117576834524051388819062500000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 11 5 = -806026292052866848974375000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 11 6 = -2713415866803574842805312500000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row12 (P : ℝ) :
    earlyCollapsedZRow 0 12 P = (924378774357364947967500000000000:ℝ)*P^0 + (-2133977944334051192816250000000000:ℝ)*P^1 + (964068017586353298596250000000000:ℝ)*P^2 + (1116992152016462658667500000000000:ℝ)*P^3 + (-897540972907317186690000000000000:ℝ)*P^4 + (-130668403464045231131250000000000:ℝ)*P^5 + (156748376745232705406250000000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 12 0 = 924378774357364947967500000000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 12 1 = -2133977944334051192816250000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 12 2 = 964068017586353298596250000000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 12 3 = 1116992152016462658667500000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 12 4 = -897540972907317186690000000000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 12 5 = -130668403464045231131250000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 12 6 = 156748376745232705406250000000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized00Row13 (P : ℝ) :
    earlyCollapsedZRow 0 13 P = (-28605437338429007260312500000000:ℝ)*P^0 + (57210874676858014520625000000000:ℝ)*P^1 + (-8756766532172145079687500000000:ℝ)*P^2 + (-39697341612513724361250000000000:ℝ)*P^3 + (16405534033742916700312500000000:ℝ)*P^4 + (6886273545027890960625000000000:ℝ)*P^5 + (-3443136772513945480312500000000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 0 13 0 = -28605437338429007260312500000000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 0 13 1 = 57210874676858014520625000000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 0 13 2 = -8756766532172145079687500000000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 0 13 3 = -39697341612513724361250000000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 0 13 4 = 16405534033742916700312500000000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 0 13 5 = 6886273545027890960625000000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 0 13 6 = -3443136772513945480312500000000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue00 (Y P : ℝ) :
    eval (0:ℝ) (earlyGapPolynomial Y P) =
      eval (0:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (0:ℝ) = ((0:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (0:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((0:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized00Row00,earlySpecialized00Row01,earlySpecialized00Row02,earlySpecialized00Row03,earlySpecialized00Row04,earlySpecialized00Row05,earlySpecialized00Row06,earlySpecialized00Row07,earlySpecialized00Row08,earlySpecialized00Row09,earlySpecialized00Row10,earlySpecialized00Row11,earlySpecialized00Row12,earlySpecialized00Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue00
end QuantumFormalizations.HammingBound
