module

public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowLateC0Value0I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 j:ℝ)*Y^j) = (131687514315542851397003295670233235758864363:ℝ)*Y^0 + (1912896823587247775032877162978021113876448244:ℝ)*Y^1 + (8027321822387324380106011703293597999950221358:ℝ)*Y^2 + (3404480440469327877129308195336980160718973140:ℝ)*Y^3 + (-24205320797813513635908945877065762969682539315:ℝ)*Y^4 + (12040868963716937623691899760435847037302222504:ℝ)*Y^5 + (6047453214243526739749444191229143947945554212:ℝ)*Y^6 + (-5341955529409251221746323799113598738783858296:ℝ)*Y^7 + (235966449970385547313805514372096526933061685:ℝ)*Y^8 + (578563385239550028532197723129913166855239140:ℝ)*Y^9 + (-105716744714995189339872702604665732677085042:ℝ)*Y^10 + (-12608148920885953872506411770322168073345756:ℝ)*Y^11 + (3137943359184397755101244108516419876243763:ℝ)*Y^12 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 0 = 131687514315542851397003295670233235758864363 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 1 = 1912896823587247775032877162978021113876448244 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 2 = 8027321822387324380106011703293597999950221358 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 3 = 3404480440469327877129308195336980160718973140 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 4 = -24205320797813513635908945877065762969682539315 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 5 = 12040868963716937623691899760435847037302222504 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 6 = 6047453214243526739749444191229143947945554212 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 7 = -5341955529409251221746323799113598738783858296 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 8 = 235966449970385547313805514372096526933061685 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 9 = 578563385239550028532197723129913166855239140 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 10 = -105716744714995189339872702604665732677085042 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 11 = -12608148920885953872506411770322168073345756 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 0 12 = 3137943359184397755101244108516419876243763 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 j:ℝ)*Y^j) = (32452517132914909135981205771154418749262848:ℝ)*Y^0 + (311045551296371678578272412581670564363840272:ℝ)*Y^1 + (511525718051458491993518228939593573020140640:ℝ)*Y^2 + (-1108223837572027475141575490426257754686447920:ℝ)*Y^3 + (269378866198477414791470073167371203448947840:ℝ)*Y^4 + (281311911227486125084013043513821314820200224:ℝ)*Y^5 + (-124409977700479389539099912680098781292927424:ℝ)*Y^6 + (-9201485803968506355474957507342012701103840:ℝ)*Y^7 + (7987326030860114018130767319564758076577920:ℝ)*Y^8 + (336684919219390346208419185410695088465360:ℝ)*Y^9 + (-185247073331820348632846499864389771424672:ℝ)*Y^10 + (-16619362378997141370943365023589115531248:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 0 = 32452517132914909135981205771154418749262848 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 1 = 311045551296371678578272412581670564363840272 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 2 = 511525718051458491993518228939593573020140640 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 3 = -1108223837572027475141575490426257754686447920 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 4 = 269378866198477414791470073167371203448947840 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 5 = 281311911227486125084013043513821314820200224 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 6 = -124409977700479389539099912680098781292927424 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 7 = -9201485803968506355474957507342012701103840 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 8 = 7987326030860114018130767319564758076577920 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 9 = 336684919219390346208419185410695088465360 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 10 = -185247073331820348632846499864389771424672 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 11 = -16619362378997141370943365023589115531248 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 1 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 j:ℝ)*Y^j) = (2096140809190817243270566802003804919376308:ℝ)*Y^0 + (11840119456367296245445095826318659130132920:ℝ)*Y^1 + (-4441958333087052342731444495746971397690140:ℝ)*Y^2 + (-8085131821828129779543381126707720436420960:ℝ)*Y^3 + (763839871536304910657279875845946190080680:ℝ)*Y^4 + (3369029726329927630260958594064080215426384:ℝ)*Y^5 + (-408564294393553873040543315389464281071320:ℝ)*Y^6 + (-545997302979843198190607428225212542532960:ℝ)*Y^7 + (108379524149236189759372922816806551997860:ℝ)*Y^8 + (15451723658951553525894871227636301780920:ℝ)*Y^9 + (-2895347205244191086792526207564651079692:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 0 = 2096140809190817243270566802003804919376308 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 1 = 11840119456367296245445095826318659130132920 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 2 = -4441958333087052342731444495746971397690140 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 3 = -8085131821828129779543381126707720436420960 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 4 = 763839871536304910657279875845946190080680 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 5 = 3369029726329927630260958594064080215426384 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 6 = -408564294393553873040543315389464281071320 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 7 = -545997302979843198190607428225212542532960 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 8 = 108379524149236189759372922816806551997860 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 9 = 15451723658951553525894871227636301780920 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 10 = -2895347205244191086792526207564651079692 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 2 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 j:ℝ)*Y^j) = (31323342479043482555443381535487951022272:ℝ)*Y^0 + (282572029846172267948681448665925158021952:ℝ)*Y^1 + (-170377720283019288962398002480108610737408:ℝ)*Y^2 + (-71513251338066240166706603658490435323648:ℝ)*Y^3 + (43588759570421413009631254527583959391872:ℝ)*Y^4 + (2119989168285577801356710270275218361728:ℝ)*Y^5 + (-567732529879851595254002576127120183552:ℝ)*Y^6 + (-512152493774174884266063732942849614592:ℝ)*Y^7 + (-36131238191912862057682359843546898752:ℝ)*Y^8 + (12264164883148866417559808240275960128:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 0 = 31323342479043482555443381535487951022272 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 1 = 282572029846172267948681448665925158021952 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 2 = -170377720283019288962398002480108610737408 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 3 = -71513251338066240166706603658490435323648 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 4 = 43588759570421413009631254527583959391872 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 5 = 2119989168285577801356710270275218361728 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 6 = -567732529879851595254002576127120183552 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 7 = -512152493774174884266063732942849614592 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 8 = -36131238191912862057682359843546898752 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 9 = 12264164883148866417559808240275960128 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 3 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 j:ℝ)*Y^j) = (2193416348470431150142634087729423258496:ℝ)*Y^0 + (1704906946568753265105143859677884204032:ℝ)*Y^1 + (-36490360615492886944761942147782426112:ℝ)*Y^2 + (-1224654026396857903731027856063520203776:ℝ)*Y^3 + (-13736261798090235159776841980837825280:ℝ)*Y^4 + (232097241720050666065348689300552244224:ℝ)*Y^5 + (-21302218782889378560082464824110874112:ℝ)*Y^6 + (-8731688917096160148158556706363603968:ℝ)*Y^7 + (266441227301435517401025014755226496:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 0 = 2193416348470431150142634087729423258496 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 1 = 1704906946568753265105143859677884204032 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 2 = -36490360615492886944761942147782426112 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 3 = -1224654026396857903731027856063520203776 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 4 = -13736261798090235159776841980837825280 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 5 = 232097241720050666065348689300552244224 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 6 = -21302218782889378560082464824110874112 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 7 = -8731688917096160148158556706363603968 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 8 = 266441227301435517401025014755226496 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 4 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 j:ℝ)*Y^j) = (35788055586506958119985425399747668992:ℝ)*Y^0 + (7493551347464193923097811615982509056:ℝ)*Y^1 + (-3317794267261609107615427028254983168:ℝ)*Y^2 + (-2601636939632799188337073708063134720:ℝ)*Y^3 + (-1610361992554506739841198384816225280:ℝ)*Y^4 + (288720811939402352327895090938631168:ℝ)*Y^5 + (107653949487624594234499451970130944:ℝ)*Y^6 + (3156467972302551517667562495403008:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 0 = 35788055586506958119985425399747668992 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 1 = 7493551347464193923097811615982509056 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 2 = -3317794267261609107615427028254983168 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 3 = -2601636939632799188337073708063134720 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 4 = -1610361992554506739841198384816225280 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 5 = 288720811939402352327895090938631168 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 6 = 107653949487624594234499451970130944 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 7 = 3156467972302551517667562495403008 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 5 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 j:ℝ)*Y^j) = (49772417119942412574904326356247552:ℝ)*Y^0 + (103959775415349398835634529369253888:ℝ)*Y^1 + (-17561180692931543656808545018782720:ℝ)*Y^2 + (-33782494537819960799190937638359040:ℝ)*Y^3 + (947953514308362458523980391521280:ℝ)*Y^4 + (2267612773756253172287147223410688:ℝ)*Y^5 + (214132871080901500665499316708352:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 0 = 49772417119942412574904326356247552 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 1 = 103959775415349398835634529369253888 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 2 = -17561180692931543656808545018782720 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 3 = -33782494537819960799190937638359040 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 4 = 947953514308362458523980391521280 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 5 = 2267612773756253172287147223410688 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 6 = 214132871080901500665499316708352 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 6 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 j:ℝ)*Y^j) = (-1034102559596173059643524174938112:ℝ)*Y^0 + (-140746456968254664594910173757440:ℝ)*Y^1 + (308654854102721836529632785530880:ℝ)*Y^2 + (39316230398613656944467987333120:ℝ)*Y^3 + (-17433393170845558189526361538560:ℝ)*Y^4 + (-2676382339851871329020062629888:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 0 = -1034102559596173059643524174938112 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 1 = -140746456968254664594910173757440 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 2 = 308654854102721836529632785530880 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 3 = 39316230398613656944467987333120 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 4 = -17433393170845558189526361538560 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 5 = -2676382339851871329020062629888 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 7 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I8 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 j:ℝ)*Y^j) = (75734334081721157714299846656:ℝ)*Y^0 + (239690561071944735871730712576:ℝ)*Y^1 + (-32629006096954924553130737664:ℝ)*Y^2 + (-34837506377986031572850049024:ℝ)*Y^3 + (-3899300440505367079249772544:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 0 = 75734334081721157714299846656 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 1 = 239690561071944735871730712576 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 2 = -32629006096954924553130737664 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 3 = -34837506377986031572850049024 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 4 = -3899300440505367079249772544 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 8 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I9 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 j:ℝ)*Y^j) = (0:ℝ) := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 0 = 0 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 1 = 0 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 9 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I10 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 j:ℝ)*Y^j) = (0:ℝ) := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 0 = 0 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 1 = 0 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 10 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value0I11 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 j:ℝ)*Y^j) = (0:ℝ) := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 0 = 0 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 1 = 0 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 0 11 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

theorem multiplierLateC0Value0 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let lam := (72/17:ℝ)+(0:ℝ)*(373/84+x-72/17)
    (11633655260086272000000000000000000000000:ℝ)*coreMultiplierNumerator x u 0 lam =
    1 * (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13,
      (multiplierC0GridCoefficient 5 multLateC0Coeff 0 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 13,
    (multiplierC0GridCoefficient 5 multLateC0Coeff 0 i j:ℝ)*Y^j
  change _ = 1 * (∑ i ∈ Finset.range 12,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowLateC0Value0I0,rowLateC0Value0I1,rowLateC0Value0I2,rowLateC0Value0I3,rowLateC0Value0I4,rowLateC0Value0I5,rowLateC0Value0I6,rowLateC0Value0I7,rowLateC0Value0I8,rowLateC0Value0I9,rowLateC0Value0I10,rowLateC0Value0I11]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierLateC0Value0
end QuantumFormalizations.HammingBound
