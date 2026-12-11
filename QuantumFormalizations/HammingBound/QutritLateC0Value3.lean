module

import QuantumFormalizations.HammingBound.QutritLateC0Value2
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowLateC0Value3I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 j:ℝ)*Y^j) = (276288276522324252777560088230278652680641663:ℝ)*Y^0 + (3973126864888421353623926043459330614815684194:ℝ)*Y^1 + (16182229611447651038918227323454310748194922858:ℝ)*Y^2 + (4036207888820126859121741925481423197076537390:ℝ)*Y^3 + (-51972195210718421649396597570363214526747130315:ℝ)*Y^4 + (37711564663329558760397591491078681751086972404:ℝ)*Y^5 + (1326853493957423315876963924343525194188906812:ℝ)*Y^6 + (-8834822016880891057042949057528022784799129796:ℝ)*Y^7 + (1847806258813827471470246941686775676746216185:ℝ)*Y^8 + (512249868672688631271772877841080094874618890:ℝ)*Y^9 + (-170827389380104843520777402235648089162084742:ℝ)*Y^10 + (-3784786283906300324807829557036948832399306:ℝ)*Y^11 + (3137943359184397755101244108516419876243763:ℝ)*Y^12 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 0 = 276288276522324252777560088230278652680641663 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 1 = 3973126864888421353623926043459330614815684194 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 2 = 16182229611447651038918227323454310748194922858 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 3 = 4036207888820126859121741925481423197076537390 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 4 = -51972195210718421649396597570363214526747130315 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 5 = 37711564663329558760397591491078681751086972404 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 6 = 1326853493957423315876963924343525194188906812 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 7 = -8834822016880891057042949057528022784799129796 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 8 = 1847806258813827471470246941686775676746216185 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 9 = 512249868672688631271772877841080094874618890 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 10 = -170827389380104843520777402235648089162084742 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 11 = -3784786283906300324807829557036948832399306 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 0 12 = 3137943359184397755101244108516419876243763 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 j:ℝ)*Y^j) = (76529134418338676109120567111701369578879956:ℝ)*Y^0 + (762200770100867740275909009782875089392947734:ℝ)*Y^1 + (1434105099564835231269908829074485474587032580:ℝ)*Y^2 + (-2506435113623299847292017044796090667059133990:ℝ)*Y^3 + (-549797728985927426787226086375173058844214520:ℝ)*Y^4 + (1916255593517305246637217826356399166292952828:ℝ)*Y^5 + (-658874816468419230134272049850520477149182328:ℝ)*Y^6 + (-136190595271099104902093641847171886477007980:ℝ)*Y^7 + (101411668710506953595332606925526833420152740:ℝ)*Y^8 + (-7648703072081742762774164419590425570841330:ℝ)*Y^9 + (-3027671336685893839268068167403197420425484:ℝ)*Y^10 + (413406639177553891602216204961779248839794:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 0 = 76529134418338676109120567111701369578879956 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 1 = 762200770100867740275909009782875089392947734 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 2 = 1434105099564835231269908829074485474587032580 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 3 = -2506435113623299847292017044796090667059133990 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 4 = -549797728985927426787226086375173058844214520 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 5 = 1916255593517305246637217826356399166292952828 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 6 = -658874816468419230134272049850520477149182328 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 7 = -136190595271099104902093641847171886477007980 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 8 = 101411668710506953595332606925526833420152740 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 9 = -7648703072081742762774164419590425570841330 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 10 = -3027671336685893839268068167403197420425484 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 11 = 413406639177553891602216204961779248839794 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 1 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 j:ℝ)*Y^j) = (6536907110027693610570346230213428866225524:ℝ)*Y^0 + (44900893820024906623538959968262677503141760:ℝ)*Y^1 + (18314980888613440340699806417397036495105580:ℝ)*Y^2 + (-105662999969510796633989987742261366811010880:ℝ)*Y^3 + (47254562989705597225817451232201471442852040:ℝ)*Y^4 + (20851285717955293664146478915906310963509952:ℝ)*Y^5 + (-18009084665846580316623993696323770035561960:ℝ)*Y^6 + (2354552661887320261296907086639962098605120:ℝ)*Y^7 + (790689311621972650710833039248544714696580:ℝ)*Y^8 + (-219428796793737411623673685707389531922240:ℝ)*Y^9 + (13231126815812767728872234423094294358524:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 0 = 6536907110027693610570346230213428866225524 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 1 = 44900893820024906623538959968262677503141760 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 2 = 18314980888613440340699806417397036495105580 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 3 = -105662999969510796633989987742261366811010880 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 4 = 47254562989705597225817451232201471442852040 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 5 = 20851285717955293664146478915906310963509952 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 6 = -18009084665846580316623993696323770035561960 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 7 = 2354552661887320261296907086639962098605120 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 8 = 790689311621972650710833039248544714696580 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 9 = -219428796793737411623673685707389531922240 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 10 = 13231126815812767728872234423094294358524 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 2 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 j:ℝ)*Y^j) = (223547909172991460721933989686982238075552:ℝ)*Y^0 + (1627266718003586513173451593033619393694432:ℝ)*Y^1 + (-782643531853905484108531113339495087875328:ℝ)*Y^2 + (-1608207343998569769717651365747946942663168:ℝ)*Y^3 + (1295809721533691422097584633654348856953152:ℝ)*Y^4 + (-121366502673199659647534597665731625311552:ℝ)*Y^5 + (-139278304546106402934957588172489184620032:ℝ)*Y^6 + (41001979318335646456554990644266127363328:ℝ)*Y^7 + (-2284058894061946223036417967530505515232:ℝ)*Y^8 + (-144208329701036071766124126023270101152:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 0 = 223547909172991460721933989686982238075552 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 1 = 1627266718003586513173451593033619393694432 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 2 = -782643531853905484108531113339495087875328 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 3 = -1608207343998569769717651365747946942663168 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 4 = 1295809721533691422097584633654348856953152 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 5 = -121366502673199659647534597665731625311552 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 6 = -139278304546106402934957588172489184620032 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 7 = 41001979318335646456554990644266127363328 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 8 = -2284058894061946223036417967530505515232 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 9 = -144208329701036071766124126023270101152 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 3 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 j:ℝ)*Y^j) = (9727763290808403114914001943600672986816:ℝ)*Y^0 + (39074876658819460534641105464193928649472:ℝ)*Y^1 + (-33245447984945651625570168528250269937152:ℝ)*Y^2 + (-9464266041413446853089182132525737277696:ℝ)*Y^3 + (14070445775119238269671341685466523637120:ℝ)*Y^4 + (-3275998945111056916053392687868513021696:ℝ)*Y^5 + (-202550248757759952382726177073526193152:ℝ)*Y^6 + (131748211992224323526618909853918473472:ℝ)*Y^7 + (-8805312779647135281278477396997317184:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 0 = 9727763290808403114914001943600672986816 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 1 = 39074876658819460534641105464193928649472 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 2 = -33245447984945651625570168528250269937152 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 3 = -9464266041413446853089182132525737277696 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 4 = 14070445775119238269671341685466523637120 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 5 = -3275998945111056916053392687868513021696 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 6 = -202550248757759952382726177073526193152 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 7 = 131748211992224323526618909853918473472 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 8 = -8805312779647135281278477396997317184 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 4 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 j:ℝ)*Y^j) = (398544853981610179776648106050450352128:ℝ)*Y^0 + (553344565083335753079614300985182114304:ℝ)*Y^1 + (-617683989920357554471424956114002880512:ℝ)*Y^2 + (31292192419150276525120701123608363520:ℝ)*Y^3 + (85898559572127068215608187492990740480:ℝ)*Y^4 + (-20533939496481046595193960797782706688:ℝ)*Y^5 + (606841466429188229551170927928989696:ℝ)*Y^6 + (41630681473840220351650331625027072:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 0 = 398544853981610179776648106050450352128 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 1 = 553344565083335753079614300985182114304 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 2 = -617683989920357554471424956114002880512 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 3 = 31292192419150276525120701123608363520 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 4 = 85898559572127068215608187492990740480 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 5 = -20533939496481046595193960797782706688 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 6 = 606841466429188229551170927928989696 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 7 = 41630681473840220351650331625027072 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 5 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 j:ℝ)*Y^j) = (9465471628897492293695965293415271424:ℝ)*Y^0 + (3367338896792100653452931374787936256:ℝ)*Y^1 + (-6801209608413114402882917123079152640:ℝ)*Y^2 + (1075308461204784054763484951651819520:ℝ)*Y^3 + (355698679631971590871523163211023360:ℝ)*Y^4 + (-71297794331499515541897323492204544:ℝ)*Y^5 + (-1845937190706888577842336494693376:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 0 = 9465471628897492293695965293415271424 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 1 = 3367338896792100653452931374787936256 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 2 = -6801209608413114402882917123079152640 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 3 = 1075308461204784054763484951651819520 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 4 = 355698679631971590871523163211023360 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 5 = -71297794331499515541897323492204544 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 6 = -1845937190706888577842336494693376 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 6 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 j:ℝ)*Y^j) = (127107044303492224796957275094654976:ℝ)*Y^0 + (-14710468012206109819445473684807680:ℝ)*Y^1 + (-43695170336468151529151780961239040:ℝ)*Y^2 + (9937682979975148954149956670013440:ℝ)*Y^3 + (821457537235590819170366409646080:ℝ)*Y^4 + (-191437739217414952061143528267776:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 0 = 127107044303492224796957275094654976 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 1 = -14710468012206109819445473684807680 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 2 = -43695170336468151529151780961239040 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 3 = 9937682979975148954149956670013440 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 4 = 821457537235590819170366409646080 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 5 = -191437739217414952061143528267776 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 7 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I8 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 j:ℝ)*Y^j) = (975830704318413957712912036282368:ℝ)*Y^0 + (-374176146177333109703666458755072:ℝ)*Y^1 + (-132369584971511649818459703508992:ℝ)*Y^2 + (45271091308855830419817262153728:ℝ)*Y^3 + (-147767239609984639940736172032:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 0 = 975830704318413957712912036282368 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 1 = -374176146177333109703666458755072 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 2 = -132369584971511649818459703508992 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 3 = 45271091308855830419817262153728 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 4 = -147767239609984639940736172032 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 8 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I9 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 j:ℝ)*Y^j) = (4077046585193376880085527166976:ℝ)*Y^0 + (-2281636943358172659087274672128:ℝ)*Y^1 + (9079258239182897082967523328:ℝ)*Y^2 + (81315236086796134529851981824:ℝ)*Y^3 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 0 = 4077046585193376880085527166976 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 1 = -2281636943358172659087274672128 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 2 = 9079258239182897082967523328 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 3 = 81315236086796134529851981824 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 9 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I10 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 j:ℝ)*Y^j) = (7714363419550494360160174080:ℝ)*Y^0 + (-5152700617233220267419893760:ℝ)*Y^1 + (736094471173681689321799680:ℝ)*Y^2 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 0 = 7714363419550494360160174080 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 1 = -5152700617233220267419893760 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 2 = 736094471173681689321799680 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 10 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value3I11 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 j:ℝ)*Y^j) = (2923613139084249674022912:ℝ)*Y^0 + (-1347541365993009957568512:ℝ)*Y^1 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 0 = 2923613139084249674022912 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 1 = -1347541365993009957568512 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 3 11 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

theorem multiplierLateC0Value3 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let lam := (72/17:ℝ)+(3:ℝ)*(373/84+x-72/17)
    (11633655260086272000000000000000000000000:ℝ)*coreMultiplierNumerator x u 0 lam =
    1 * (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13,
      (multiplierC0GridCoefficient 5 multLateC0Coeff 3 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 13,
    (multiplierC0GridCoefficient 5 multLateC0Coeff 3 i j:ℝ)*Y^j
  change _ = 1 * (∑ i ∈ Finset.range 12,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowLateC0Value3I0,rowLateC0Value3I1,rowLateC0Value3I2,rowLateC0Value3I3,rowLateC0Value3I4,rowLateC0Value3I5,rowLateC0Value3I6,rowLateC0Value3I7,rowLateC0Value3I8,rowLateC0Value3I9,rowLateC0Value3I10,rowLateC0Value3I11]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierLateC0Value3
end QuantumFormalizations.HammingBound
