module

import QuantumFormalizations.HammingBound.QutritLateC0Value1
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowLateC0Value2I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 j:ℝ)*Y^j) = (219999274409228502492334521910557431623575063:ℝ)*Y^0 + (3172489558924463488091589502810941315109805544:ℝ)*Y^1 + (13030624119486613682525100592182898385044059858:ℝ)*Y^2 + (3898837626498342772661968812332466731296082640:ℝ)*Y^3 + (-41140925590763181515815440928713809261035008315:ℝ)*Y^4 + (27235372757575146454117445654089566004226629104:ℝ)*Y^5 + (3735359134528836096987034718976636590356797612:ℝ)*Y^6 + (-7733080483929549547655587047651361613950639296:ℝ)*Y^7 + (1248574685328867758871872349603065696455327185:ℝ)*Y^8 + (553308137961174830402699499404166432115025640:ℝ)*Y^9 + (-150770724959083911188078228758845442538517342:ℝ)*Y^10 + (-6725907162899518174040690294798688579381456:ℝ)*Y^11 + (3137943359184397755101244108516419876243763:ℝ)*Y^12 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 0 = 219999274409228502492334521910557431623575063 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 1 = 3172489558924463488091589502810941315109805544 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 2 = 13030624119486613682525100592182898385044059858 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 3 = 3898837626498342772661968812332466731296082640 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 4 = -41140925590763181515815440928713809261035008315 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 5 = 27235372757575146454117445654089566004226629104 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 6 = 3735359134528836096987034718976636590356797612 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 7 = -7733080483929549547655587047651361613950639296 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 8 = 1248574685328867758871872349603065696455327185 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 9 = 553308137961174830402699499404166432115025640 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 10 = -150770724959083911188078228758845442538517342 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 11 = -6725907162899518174040690294798688579381456 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 0 12 = 3137943359184397755101244108516419876243763 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 j:ℝ)*Y^j) = (59075842898403889263907354298731605991400520:ℝ)*Y^0 + (582717302506918560141017388065807665560257580:ℝ)*Y^1 + (1063009373747850571642745165045324508157275600:ℝ)*Y^2 + (-1948389972304193937552212148911613061268157300:ℝ)*Y^3 + (-185338055392251269740421591915028647909744400:ℝ)*Y^4 + (1190466603029516127465062445241088469984332760:ℝ)*Y^5 + (-388686852335056251835267732294907499813231360:ℝ)*Y^6 + (-104753954643952563845617197016400357719758600:ℝ)*Y^7 + (64959130282519423859534965514347596159409800:ℝ)*Y^8 + (-3168381275244758065960169394390945579860100:ℝ)*Y^9 + (-2240725597072372460866308314592656689307280:ℝ)*Y^10 + (270064638658703547277829681633323127382780:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 0 = 59075842898403889263907354298731605991400520 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 1 = 582717302506918560141017388065807665560257580 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 2 = 1063009373747850571642745165045324508157275600 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 3 = -1948389972304193937552212148911613061268157300 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 4 = -185338055392251269740421591915028647909744400 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 5 = 1190466603029516127465062445241088469984332760 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 6 = -388686852335056251835267732294907499813231360 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 7 = -104753954643952563845617197016400357719758600 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 8 = 64959130282519423859534965514347596159409800 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 9 = -3168381275244758065960169394390945579860100 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 10 = -2240725597072372460866308314592656689307280 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 11 = 270064638658703547277829681633323127382780 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 1 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 j:ℝ)*Y^j) = (4721749854093487970402384477725343362269560:ℝ)*Y^0 + (31139059118148726258347546230512839273448600:ℝ)*Y^1 + (7922625891694738664033332672171973559392400:ℝ)*Y^2 + (-63503471623450723220854117597834701471636000:ℝ)*Y^3 + (28242736152145390245744038908285115992174800:ℝ)*Y^4 + (11446381937756677491197829709889479878880080:ℝ)*Y^5 + (-9131467231058455936250668546503591458361600:ℝ)*Y^6 + (759974419879425571163708097881576940405600:ℝ)*Y^7 + (488075732782123333685927679816085352619000:ℝ)*Y^8 + (-98939040390086723239622510822496297877800:ℝ)*Y^9 + (3943768014907027420840878878374868685360:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 0 = 4721749854093487970402384477725343362269560 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 1 = 31139059118148726258347546230512839273448600 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 2 = 7922625891694738664033332672171973559392400 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 3 = -63503471623450723220854117597834701471636000 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 4 = 28242736152145390245744038908285115992174800 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 5 = 11446381937756677491197829709889479878880080 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 6 = -9131467231058455936250668546503591458361600 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 7 = 759974419879425571163708097881576940405600 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 8 = 488075732782123333685927679816085352619000 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 9 = -98939040390086723239622510822496297877800 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 10 = 3943768014907027420840878878374868685360 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 2 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 j:ℝ)*Y^j) = (140050486825931176086942608339237526209000:ℝ)*Y^0 + (1031747552788463095083105498863869002331800:ℝ)*Y^1 + (-564055968815161765083766142124909995138400:ℝ)*Y^2 + (-780516019528721289787019149782282428877600:ℝ)*Y^3 + (605755095948704473909447435545895238257200:ℝ)*Y^4 + (-26135581761005726258396300883908393838000:ℝ)*Y^5 + (-69046431342546117433676288794436731960800:ℝ)*Y^6 + (14625302654158621036868218384271498594400:ℝ)*Y^7 + (296335594411985402188003024899367458600:ℝ)*Y^8 + (-160889836443894137389882572635083036200:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 0 = 140050486825931176086942608339237526209000 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 1 = 1031747552788463095083105498863869002331800 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 2 = -564055968815161765083766142124909995138400 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 3 = -780516019528721289787019149782282428877600 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 4 = 605755095948704473909447435545895238257200 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 5 = -26135581761005726258396300883908393838000 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 6 = -69046431342546117433676288794436731960800 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 7 = 14625302654158621036868218384271498594400 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 8 = 296335594411985402188003024899367458600 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 9 = -160889836443894137389882572635083036200 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 3 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 j:ℝ)*Y^j) = (6313091030442870781126814196199521439296:ℝ)*Y^0 + (21032471563967392557712139508976084223232:ℝ)*Y^1 + (-17303562932832923305637088086936321382912:ℝ)*Y^2 + (-4236036541816957173987577699285040990976:ℝ)*Y^3 + (5686339234469964015204227991694177134720:ℝ)*Y^4 + (-913242035539159361696700521336019384576:ℝ)*Y^5 + (-195890740619242120500209447346142989312:ℝ)*Y^6 + (56185717479465200453863377538007768832:ℝ)*Y^7 + (-3276612092295895234189319504265818304:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 0 = 6313091030442870781126814196199521439296 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 1 = 21032471563967392557712139508976084223232 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 2 = -17303562932832923305637088086936321382912 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 3 = -4236036541816957173987577699285040990976 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 4 = 5686339234469964015204227991694177134720 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 5 = -913242035539159361696700521336019384576 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 6 = -195890740619242120500209447346142989312 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 7 = 56185717479465200453863377538007768832 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 8 = -3276612092295895234189319504265818304 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 4 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 j:ℝ)*Y^j) = (226642877156584814567156696051300141824:ℝ)*Y^0 + (239715099658065899375847515599810060032:ℝ)*Y^1 + (-256823527894580175507309788966963978496:ℝ)*Y^2 + (-593499559020349134061787747083971840:ℝ)*Y^3 + (33465093367451080139555049720669507840:ℝ)*Y^4 + (-5048264520983261423043135284318786304:ℝ)*Y^5 + (-298415119986337272022924728176524032:ℝ)*Y^6 + (2430818833897876470375354763550976:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 0 = 226642877156584814567156696051300141824 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 1 = 239715099658065899375847515599810060032 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 2 = -256823527894580175507309788966963978496 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 3 = -593499559020349134061787747083971840 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 4 = 33465093367451080139555049720669507840 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 5 = -5048264520983261423043135284318786304 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 6 = -298415119986337272022924728176524032 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 7 = 2430818833897876470375354763550976 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 5 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 j:ℝ)*Y^j) = (4318247912562793428038122017862733824:ℝ)*Y^0 + (1110173361087669641082544772272121856:ℝ)*Y^1 + (-2364957132340293829282522641055856640:ℝ)*Y^2 + (196322046511761170698612803095531520:ℝ)*Y^3 + (150482056068175926340313718386319360:ℝ)*Y^4 + (-15881363317547786733094610372818944:ℝ)*Y^5 + (-1634377675137012470760060188030976:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 0 = 4318247912562793428038122017862733824 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 1 = 1110173361087669641082544772272121856 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 2 = -2364957132340293829282522641055856640 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 3 = 196322046511761170698612803095531520 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 4 = 150482056068175926340313718386319360 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 5 = -15881363317547786733094610372818944 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 6 = -1634377675137012470760060188030976 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 6 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 j:ℝ)*Y^j) = (45046507870337237772575538094761984:ℝ)*Y^0 + (-5206622755682013273688874463774720:ℝ)*Y^1 + (-13344330421697861775351329722920960:ℝ)*Y^2 + (1991270085080767268975049115791360:ℝ)*Y^3 + (470805813462456099461608718469120:ℝ)*Y^4 + (-35455699176536782439831742326784:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 0 = 45046507870337237772575538094761984 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 1 = -5206622755682013273688874463774720 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 2 = -13344330421697861775351329722920960 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 3 = 1991270085080767268975049115791360 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 4 = 470805813462456099461608718469120 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 5 = -35455699176536782439831742326784 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 7 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I8 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 j:ℝ)*Y^j) = (262025219203373449883478061891584:ℝ)*Y^0 + (-92279062959304597762712541659136:ℝ)*Y^1 + (-38360734176653437179107829252096:ℝ)*Y^2 + (10020677989479613357522635915264:ℝ)*Y^3 + (740840005220738457786073104384:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 0 = 262025219203373449883478061891584 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 1 = -92279062959304597762712541659136 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 2 = -38360734176653437179107829252096 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 3 = 10020677989479613357522635915264 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 4 = 740840005220738457786073104384 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 8 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I9 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 j:ℝ)*Y^j) = (803909238660674665624735580160:ℝ)*Y^0 + (-433934580987217686110711316480:ℝ)*Y^1 + (-16348229076137282078724587520:ℝ)*Y^2 + (21004029013508442551644323840:ℝ)*Y^3 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 0 = 803909238660674665624735580160 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 1 = -433934580987217686110711316480 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 2 = -16348229076137282078724587520 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 3 = 21004029013508442551644323840 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 9 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I10 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 j:ℝ)*Y^j) = (1058782853534159788780290048:ℝ)*Y^0 + (-733864634356304125095837696:ℝ)*Y^1 + (113318247092115892913307648:ℝ)*Y^2 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 0 = 1058782853534159788780290048 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 1 = -733864634356304125095837696 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 2 = 113318247092115892913307648 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 10 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value2I11 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 j:ℝ)*Y^j) = (216563936228462938816512:ℝ)*Y^0 + (-99817878962445182042112:ℝ)*Y^1 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 0 = 216563936228462938816512 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 1 = -99817878962445182042112 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 2 11 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

theorem multiplierLateC0Value2 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let lam := (72/17:ℝ)+(2:ℝ)*(373/84+x-72/17)
    (11633655260086272000000000000000000000000:ℝ)*coreMultiplierNumerator x u 0 lam =
    1 * (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13,
      (multiplierC0GridCoefficient 5 multLateC0Coeff 2 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 13,
    (multiplierC0GridCoefficient 5 multLateC0Coeff 2 i j:ℝ)*Y^j
  change _ = 1 * (∑ i ∈ Finset.range 12,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowLateC0Value2I0,rowLateC0Value2I1,rowLateC0Value2I2,rowLateC0Value2I3,rowLateC0Value2I4,rowLateC0Value2I5,rowLateC0Value2I6,rowLateC0Value2I7,rowLateC0Value2I8,rowLateC0Value2I9,rowLateC0Value2I10,rowLateC0Value2I11]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierLateC0Value2
end QuantumFormalizations.HammingBound
