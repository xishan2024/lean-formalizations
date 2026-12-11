module

import QuantumFormalizations.HammingBound.QutritLateC0Value5
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowLateC0Value6I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 j:ℝ)*Y^j) = (502262824798071528263882596864204078472186463:ℝ)*Y^0 + (7178733610463683919869209927814193096446620144:ℝ)*Y^1 + (28683515381200102611054272387309320686437286858:ℝ)*Y^2 + (3846328579884746067102839961023035449179501640:ℝ)*Y^3 + (-95629920089853967778805505730935047154718046315:ℝ)*Y^4 + (83182112074445692444012458395776168917451562304:ℝ)*Y^5 + (-12466987056534233825780381696783843039602815588:ℝ)*Y^6 + (-11273977855051131552125997348059968651779001296:ℝ)*Y^7 + (3940426284763113380358610259820326152831408185:ℝ)*Y^8 + (279977260340442995689879814671752970800698640:ℝ)*Y^9 + (-221116079839073926153260564264907195804191942:ℝ)*Y^10 + (5038576353073353222890752656248270408547144:ℝ)*Y^11 + (3137943359184397755101244108516419876243763:ℝ)*Y^12 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 0 = 502262824798071528263882596864204078472186463 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 1 = 7178733610463683919869209927814193096446620144 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 2 = 28683515381200102611054272387309320686437286858 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 3 = 3846328579884746067102839961023035449179501640 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 4 = -95629920089853967778805505730935047154718046315 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 5 = 83182112074445692444012458395776168917451562304 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 6 = -12466987056534233825780381696783843039602815588 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 7 = -11273977855051131552125997348059968651779001296 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 8 = 3940426284763113380358610259820326152831408185 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 9 = 279977260340442995689879814671752970800698640 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 10 = -221116079839073926153260564264907195804191942 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 11 = 5038576353073353222890752656248270408547144 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 0 12 = 3137943359184397755101244108516419876243763 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 j:ℝ)*Y^j) = (148540655176232279605026066378256377699380664:ℝ)*Y^0 + (1508818207524296987418816610321954014645164196:ℝ)*Y^1 + (3007196588780382908403141752914103176264181520:ℝ)*Y^2 + (-4842025952327637656375845891337254515251832060:ℝ)*Y^3 + (-2347414352522320543380146604264369583311200880:ℝ)*Y^4 + (5503461247799389187291304923512454571440108232:ℝ)*Y^5 + (-2240528905725569332674360643825435721984951232:ℝ)*Y^6 + (-93681646883479289942480966541236403723564120:ℝ)*Y^7 + (231317790786987191913514077517948791927469560:ℝ)*Y^8 + (-31324626447132982531771236943747406615479020:ℝ)*Y^9 + (-4425334466499439263613463507620448702487696:ℝ)*Y^10 + (843432640734104924575375774947147613210836:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 0 = 148540655176232279605026066378256377699380664 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 1 = 1508818207524296987418816610321954014645164196 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 2 = 3007196588780382908403141752914103176264181520 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 3 = -4842025952327637656375845891337254515251832060 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 4 = -2347414352522320543380146604264369583311200880 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 5 = 5503461247799389187291304923512454571440108232 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 6 = -2240528905725569332674360643825435721984951232 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 7 = -93681646883479289942480966541236403723564120 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 8 = 231317790786987191913514077517948791927469560 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 9 = -31324626447132982531771236943747406615479020 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 10 = -4425334466499439263613463507620448702487696 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 11 = 843432640734104924575375774947147613210836 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 1 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 j:ℝ)*Y^j) = (14392812896016933750972483148000974417433968:ℝ)*Y^0 + (106321608157534237554289813980517408773273720:ℝ)*Y^1 + (71537227849580415362586655481642159012727960:ℝ)*Y^2 + (-305065958979200121505804496809092485039753760:ℝ)*Y^3 + (128258151781615169832496186455545274305767680:ℝ)*Y^4 + (81593748084365312194141667257987696661608464:ℝ)*Y^5 + (-72442761309424831746999997812621885487755120:ℝ)*Y^6 + (14358196871738161076544718500801893851129440:ℝ)*Y^7 + (1589087801004489441217192346560719026606160:ℝ)*Y^8 + (-801119623240679131590847462406006755579080:ℝ)*Y^9 + (64564407981850512869824913064251234540568:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 0 = 14392812896016933750972483148000974417433968 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 1 = 106321608157534237554289813980517408773273720 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 2 = 71537227849580415362586655481642159012727960 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 3 = -305065958979200121505804496809092485039753760 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 4 = 128258151781615169832496186455545274305767680 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 5 = 81593748084365312194141667257987696661608464 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 6 = -72442761309424831746999997812621885487755120 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 7 = 14358196871738161076544718500801893851129440 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 8 = 1589087801004489441217192346560719026606160 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 9 = -801119623240679131590847462406006755579080 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 10 = 64564407981850512869824913064251234540568 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 2 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 j:ℝ)*Y^j) = (617152444037662432380212208787223504028984:ℝ)*Y^0 + (4556249763785083230293460951886402789846344:ℝ)*Y^1 + (-1426382675133379365335476985939825954374176:ℝ)*Y^2 + (-6810529513965728618007797328546016885513056:ℝ)*Y^3 + (5671486651101959385825460102053872615888784:ℝ)*Y^4 + (-824431270408913527493363328544198190547984:ℝ)*Y^5 + (-601695041881911408414500227409017853168544:ℝ)*Y^6 + (250027498583967397990037930320790607718176:ℝ)*Y^7 + (-30551054379624950392374755828448834516744:ℝ)*Y^8 + (854263652696926549157433219218200638216:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 0 = 617152444037662432380212208787223504028984 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 1 = 4556249763785083230293460951886402789846344 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 2 = -1426382675133379365335476985939825954374176 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 3 = -6810529513965728618007797328546016885513056 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 4 = 5671486651101959385825460102053872615888784 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 5 = -824431270408913527493363328544198190547984 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 6 = -601695041881911408414500227409017853168544 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 7 = 250027498583967397990037930320790607718176 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 8 = -30551054379624950392374755828448834516744 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 9 = 854263652696926549157433219218200638216 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 3 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 j:ℝ)*Y^j) = (27167042148324520193338351217897402973504:ℝ)*Y^0 + (141455815626427408555512878938282147738368:ℝ)*Y^1 + (-118354556796783122804171718952001157746688:ℝ)*Y^2 + (-58025702105438844401649652635373746541824:ℝ)*Y^3 + (82540072822240446055112647906195919921280:ℝ)*Y^4 + (-26355171759307008686336795278912796692224:ℝ)*Y^5 + (1598949563014190942492897516265316403712:ℝ)*Y^6 + (494926766060523032084816957145498816768:ℝ)*Y^7 + (-50983881566732020130625669498584872896:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 0 = 27167042148324520193338351217897402973504 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 1 = 141455815626427408555512878938282147738368 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 2 = -118354556796783122804171718952001157746688 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 3 = -58025702105438844401649652635373746541824 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 4 = 82540072822240446055112647906195919921280 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 5 = -26355171759307008686336795278912796692224 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 6 = 1598949563014190942492897516265316403712 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 7 = 494926766060523032084816957145498816768 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 8 = -50983881566732020130625669498584872896 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 4 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 j:ℝ)*Y^j) = (1377093583057136160006782477763835283712:ℝ)*Y^0 + (2865863260907427048304936755940118390016:ℝ)*Y^1 + (-3261365085887837172003352553208672738048:ℝ)*Y^2 + (231856757621873040853768172757048910080:ℝ)*Y^3 + (581922027841472437999690469475529009920:ℝ)*Y^4 + (-194307660091451497248055373024469917952:ℝ)*Y^5 + (16965333696677458187962924649963529984:ℝ)*Y^6 + (294251783420673581057525646647532288:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 0 = 1377093583057136160006782477763835283712 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 1 = 2865863260907427048304936755940118390016 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 2 = -3261365085887837172003352553208672738048 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 3 = 231856757621873040853768172757048910080 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 4 = 581922027841472437999690469475529009920 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 5 = -194307660091451497248055373024469917952 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 6 = 16965333696677458187962924649963529984 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 7 = 294251783420673581057525646647532288 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 5 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 j:ℝ)*Y^j) = (46276571304193902141595375859521038336:ℝ)*Y^0 + (28269309834338613672668731935378499584:ℝ)*Y^1 + (-50575822204226420773520248073173032960:ℝ)*Y^2 + (11616271530179639529390703506566369280:ℝ)*Y^3 + (2145388528473494984374600909538519040:ℝ)*Y^4 + (-835720193876317019855501440102742016:ℝ)*Y^5 + (42808560727603122378017302271348736:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 0 = 46276571304193902141595375859521038336 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 1 = 28269309834338613672668731935378499584 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 2 = -50575822204226420773520248073173032960 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 3 = 11616271530179639529390703506566369280 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 4 = 2145388528473494984374600909538519040 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 5 = -835720193876317019855501440102742016 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 6 = 42808560727603122378017302271348736 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 6 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 j:ℝ)*Y^j) = (902359533501734534138492547382130688:ℝ)*Y^0 + (-52650279083532476900014311079434240:ℝ)*Y^1 + (-428110591268023915515326698674769920:ℝ)*Y^2 + (134793038183191680078602893799608320:ℝ)*Y^3 + (-2707618693537548961164316967823360:ℝ)*Y^4 + (-1862759214524856757420834459711488:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 0 = 902359533501734534138492547382130688 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 1 = -52650279083532476900014311079434240 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 2 = -428110591268023915515326698674769920 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 3 = 134793038183191680078602893799608320 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 4 = -2707618693537548961164316967823360 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 5 = -1862759214524856757420834459711488 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 7 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I8 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 j:ℝ)*Y^j) = (10132268875438765685830626394128384:ℝ)*Y^0 + (-4070877218788497126850517801435136:ℝ)*Y^1 + (-1476059442526962601598313509584896:ℝ)*Y^2 + (650382417228901646817110110961664:ℝ)*Y^3 + (-44870143758579541460882794070016:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 0 = 10132268875438765685830626394128384 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 1 = -4070877218788497126850517801435136 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 2 = -1476059442526962601598313509584896 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 3 = 650382417228901646817110110961664 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 4 = -44870143758579541460882794070016 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 8 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I9 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 j:ℝ)*Y^j) = (62691722505809003884052495204352:ℝ)*Y^0 + (-36179397609523081724487997587456:ℝ)*Y^1 + (1537484544865739181846789881856:ℝ)*Y^2 + (838737244460049192450088501248:ℝ)*Y^3 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 0 = 62691722505809003884052495204352 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 1 = -36179397609523081724487997587456 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 2 = 1537484544865739181846789881856 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 3 = 838737244460049192450088501248 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 9 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I10 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 j:ℝ)*Y^j) = (183332034151523108861478174720:ℝ)*Y^0 + (-115191377822174246843386429440:ℝ)*Y^1 + (14145815489511622029575454720:ℝ)*Y^2 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 0 = 183332034151523108861478174720 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 1 = -115191377822174246843386429440 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 2 = 14145815489511622029575454720 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 10 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value6I11 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 j:ℝ)*Y^j) = (146180656954212483701145600:ℝ)*Y^0 + (-67377068299650497878425600:ℝ)*Y^1 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 0 = 146180656954212483701145600 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 1 = -67377068299650497878425600 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 6 11 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

theorem multiplierLateC0Value6 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let lam := (72/17:ℝ)+(6:ℝ)*(373/84+x-72/17)
    (11633655260086272000000000000000000000000:ℝ)*coreMultiplierNumerator x u 0 lam =
    1 * (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13,
      (multiplierC0GridCoefficient 5 multLateC0Coeff 6 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 13,
    (multiplierC0GridCoefficient 5 multLateC0Coeff 6 i j:ℝ)*Y^j
  change _ = 1 * (∑ i ∈ Finset.range 12,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowLateC0Value6I0,rowLateC0Value6I1,rowLateC0Value6I2,rowLateC0Value6I3,rowLateC0Value6I4,rowLateC0Value6I5,rowLateC0Value6I6,rowLateC0Value6I7,rowLateC0Value6I8,rowLateC0Value6I9,rowLateC0Value6I10,rowLateC0Value6I11]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierLateC0Value6
end QuantumFormalizations.HammingBound
