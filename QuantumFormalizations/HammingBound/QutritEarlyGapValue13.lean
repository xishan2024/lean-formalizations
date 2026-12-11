module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue12
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized13Row00 (P : ℝ) :
    earlyCollapsedZRow 13 0 P = (891853730597664880117648467681784176:ℝ)*P^0 + (-2004365308775220477283682707511074240:ℝ)*P^1 + (1087548736484380313685504655154642544:ℝ)*P^2 + (2901871347002661552497170453959617920:ℝ)*P^3 + (208873519951785765331131095835206864:ℝ)*P^4 + (-398615983320525639689266783306194880:ℝ)*P^5 + (17289286507419415986142339121953616:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 0 0 = 891853730597664880117648467681784176 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 0 1 = -2004365308775220477283682707511074240 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 0 2 = 1087548736484380313685504655154642544 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 0 3 = 2901871347002661552497170453959617920 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 0 4 = 208873519951785765331131095835206864 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 0 5 = -398615983320525639689266783306194880 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 0 6 = 17289286507419415986142339121953616 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row01 (P : ℝ) :
    earlyCollapsedZRow 13 1 P = (4328872062843176557746397850497111104:ℝ)*P^0 + (-6578778340959419350013744533498770176:ℝ)*P^1 + (3466111555838333468616595268661638720:ℝ)*P^2 + (2742987567023790735224740077670661632:ℝ)*P^3 + (-705896207533190345268470152878104896:ℝ)*P^4 + (353370422423838732326224884196308224:ℝ)*P^5 + (-34131269091747172088748184290879808:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 1 0 = 4328872062843176557746397850497111104 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 1 1 = -6578778340959419350013744533498770176 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 1 2 = 3466111555838333468616595268661638720 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 1 3 = 2742987567023790735224740077670661632 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 1 4 = -705896207533190345268470152878104896 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 1 5 = 353370422423838732326224884196308224 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 1 6 = -34131269091747172088748184290879808 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row02 (P : ℝ) :
    earlyCollapsedZRow 13 2 P = (5723040156886310200409588584031488192:ℝ)*P^0 + (-8073856842218740017945829906986343168:ℝ)*P^1 + (-3416985437606993607153341003954875200:ℝ)*P^2 + (-10464580378711363716590617187252986368:ℝ)*P^3 + (480455441791807799309833155624236096:ℝ)*P^4 + (2325834360219116361771830671911337216:ℝ)*P^5 + (-91228465393650338403421984645304768:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 2 0 = 5723040156886310200409588584031488192 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 2 1 = -8073856842218740017945829906986343168 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 2 2 = -3416985437606993607153341003954875200 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 2 3 = -10464580378711363716590617187252986368 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 2 4 = 480455441791807799309833155624236096 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 2 5 = 2325834360219116361771830671911337216 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 2 6 = -91228465393650338403421984645304768 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row03 (P : ℝ) :
    earlyCollapsedZRow 13 3 P = (-777600775190411487636546596547065344:ℝ)*P^0 + (-2079640911894377587735533515484909568:ℝ)*P^1 + (-8979439424250202391025134936227569152:ℝ)*P^2 + (-11902199409314659441719118758941696000:ℝ)*P^3 + (1530935550999260945129382492469157376:ℝ)*P^4 + (-1528426334161726730582304094490234880:ℝ)*P^5 + (192398889033625022767332714250925568:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 3 0 = -777600775190411487636546596547065344 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 3 1 = -2079640911894377587735533515484909568 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 3 2 = -8979439424250202391025134936227569152 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 3 3 = -11902199409314659441719118758941696000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 3 4 = 1530935550999260945129382492469157376 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 3 5 = -1528426334161726730582304094490234880 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 3 6 = 192398889033625022767332714250925568 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row04 (P : ℝ) :
    earlyCollapsedZRow 13 4 P = (-3451551401352388101373989764696813568:ℝ)*P^0 + (9452695263017643203176349186245033984:ℝ)*P^1 + (5864712447135109788887542574502907904:ℝ)*P^2 + (10283193635927676376710377087841533952:ℝ)*P^3 + (-3334352509949049619628743489403228160:ℝ)*P^4 + (-5766340107930395767854964020461928448:ℝ)*P^5 + (197200145475114115888293376958836736:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 4 0 = -3451551401352388101373989764696813568 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 4 1 = 9452695263017643203176349186245033984 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 4 2 = 5864712447135109788887542574502907904 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 4 3 = 10283193635927676376710377087841533952 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 4 4 = -3334352509949049619628743489403228160 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 4 5 = -5766340107930395767854964020461928448 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 4 6 = 197200145475114115888293376958836736 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row05 (P : ℝ) :
    earlyCollapsedZRow 13 5 P = (4586941881607097339575526996560281600:ℝ)*P^0 + (17379405447332295397651673168282124288:ℝ)*P^1 + (6076080871385409260259901668815110144:ℝ)*P^2 + (14286262896993121864860709551876341760:ℝ)*P^3 + (-16467565354884171749508965577621504:ℝ)*P^4 + (2410540236091025475933562703501590528:ℝ)*P^5 + (-436881552239909248909927747442671616:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 5 0 = 4586941881607097339575526996560281600 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 5 1 = 17379405447332295397651673168282124288 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 5 2 = 6076080871385409260259901668815110144 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 5 3 = 14286262896993121864860709551876341760 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 5 4 = -16467565354884171749508965577621504 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 5 5 = 2410540236091025475933562703501590528 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 5 6 = -436881552239909248909927747442671616 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row06 (P : ℝ) :
    earlyCollapsedZRow 13 6 P = (5643692077112390426118980807936704512:ℝ)*P^0 + (12207604328490983166797089928555528192:ℝ)*P^1 + (-9761290318806175688352918645438939136:ℝ)*P^2 + (-240567139709739755209596284742664192:ℝ)*P^3 + (5332534537290806591219299604963000320:ℝ)*P^4 + (7384080523754971690159766056517763072:ℝ)*P^5 + (-223172755284804327279955245445152768:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 6 0 = 5643692077112390426118980807936704512 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 6 1 = 12207604328490983166797089928555528192 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 6 2 = -9761290318806175688352918645438939136 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 6 3 = -240567139709739755209596284742664192 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 6 4 = 5332534537290806591219299604963000320 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 6 5 = 7384080523754971690159766056517763072 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 6 6 = -223172755284804327279955245445152768 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row07 (P : ℝ) :
    earlyCollapsedZRow 13 7 P = (-1782883838111352673744369948035121152:ℝ)*P^0 + (1587557893442632815973408858777321472:ℝ)*P^1 + (-2826340290687413288317154722481963008:ℝ)*P^2 + (-1023609666216020423189178990022623232:ℝ)*P^3 + (-2075366256532911206414453132943687680:ℝ)*P^4 + (-1270423527200877794051614959141388288:ℝ)*P^5 + (487277060172700489985320438294642688:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 7 0 = -1782883838111352673744369948035121152 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 7 1 = 1587557893442632815973408858777321472 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 7 2 = -2826340290687413288317154722481963008 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 7 3 = -1023609666216020423189178990022623232 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 7 4 = -2075366256532911206414453132943687680 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 7 5 = -1270423527200877794051614959141388288 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 7 6 = 487277060172700489985320438294642688 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row08 (P : ℝ) :
    earlyCollapsedZRow 13 8 P = (-2702799961795764500757156532653654016:ℝ)*P^0 + (-1639277862939068435294002082649997312:ℝ)*P^1 + (6240045773093780193972163736357568512:ℝ)*P^2 + (529550410630727636000095508348534784:ℝ)*P^3 + (-3723338181299108304235102227881000960:ℝ)*P^4 + (-4833259183863819439238176824375640064:ℝ)*P^5 + (155326604866543930078615781723078656:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 8 0 = -2702799961795764500757156532653654016 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 8 1 = -1639277862939068435294002082649997312 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 8 2 = 6240045773093780193972163736357568512 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 8 3 = 529550410630727636000095508348534784 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 8 4 = -3723338181299108304235102227881000960 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 8 5 = -4833259183863819439238176824375640064 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 8 6 = 155326604866543930078615781723078656 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row09 (P : ℝ) :
    earlyCollapsedZRow 13 9 P = (51556635962203480136746223055929344:ℝ)*P^0 + (-110291801119624871015338270250762240:ℝ)*P^1 + (2913994874224556003105283654687916032:ℝ)*P^2 + (-3949014051321268590930273039491792896:ℝ)*P^3 + (1420014961663256758337285565758570496:ℝ)*P^4 + (-364927480714524288881247811675357184:ℝ)*P^5 + (-263736030543414168738888888250007552:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 9 0 = 51556635962203480136746223055929344 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 9 1 = -110291801119624871015338270250762240 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 9 2 = 2913994874224556003105283654687916032 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 9 3 = -3949014051321268590930273039491792896 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 9 4 = 1420014961663256758337285565758570496 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 9 5 = -364927480714524288881247811675357184 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 9 6 = -263736030543414168738888888250007552 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row10 (P : ℝ) :
    earlyCollapsedZRow 13 10 P = (253221198736511215436620952808456192:ℝ)*P^0 + (73644687179380438099651058013831168:ℝ)*P^1 + (1282186563661145720324919690572857344:ℝ)*P^2 + (-3681971647630409131359426835088670720:ℝ)*P^3 + (1271520766211056695699191100535209984:ℝ)*P^4 + (1253912893469384603457250273718697984:ℝ)*P^5 + (-76079907272226321231155027301629952:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 10 0 = 253221198736511215436620952808456192 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 10 1 = 73644687179380438099651058013831168 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 10 2 = 1282186563661145720324919690572857344 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 10 3 = -3681971647630409131359426835088670720 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 10 4 = 1271520766211056695699191100535209984 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 10 5 = 1253912893469384603457250273718697984 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 10 6 = -76079907272226321231155027301629952 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row11 (P : ℝ) :
    earlyCollapsedZRow 13 11 P = (-56451639200017745566354584555749376:ℝ)*P^0 + (-269682912917818122575811371134353408:ℝ)*P^1 + (1086638052155627382033768015823110144:ℝ)*P^2 + (-973455173560791392562940272942514176:ℝ)*P^3 + (-209210500777307335373776884892434432:ℝ)*P^4 + (423053748308341986186102903951851520:ℝ)*P^5 + (52860711360841515560580798562172928:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 11 0 = -56451639200017745566354584555749376 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 11 1 = -269682912917818122575811371134353408 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 11 2 = 1086638052155627382033768015823110144 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 11 3 = -973455173560791392562940272942514176 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 11 4 = -209210500777307335373776884892434432 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 11 5 = 423053748308341986186102903951851520 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 11 6 = 52860711360841515560580798562172928 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row12 (P : ℝ) :
    earlyCollapsedZRow 13 12 P = (8975991954732083969559448006950912:ℝ)*P^0 + (-160183295937172389131272255275270144:ℝ)*P^1 + (282896336666300907898976734399168512:ℝ)*P^2 + (-17424573263842157468478730804396032:ℝ)*P^3 + (-161032900028337251744146933841657856:ℝ)*P^4 + (25325965037327504219150547494633472:ℝ)*P^5 + (21442475570991302256211190020571136:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 12 0 = 8975991954732083969559448006950912 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 12 1 = -160183295937172389131272255275270144 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 12 2 = 282896336666300907898976734399168512 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 12 3 = -17424573263842157468478730804396032 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 12 4 = -161032900028337251744146933841657856 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 12 5 = 25325965037327504219150547494633472 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 12 6 = 21442475570991302256211190020571136 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized13Row13 (P : ℝ) :
    earlyCollapsedZRow 13 13 P = (12882743693811894997566226037735424:ℝ)*P^0 + (-25765487387623789995132452075470848:ℝ)*P^1 + (3943697049126090305377416134000640:ℝ)*P^2 + (17878093289371609384377619807469568:ℝ)*P^3 + (-7388395696117858980278506144923648:ℝ)*P^4 + (-3101301897135891423820607517622272:ℝ)*P^5 + (1550650948567945711910303758811136:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 13 13 0 = 12882743693811894997566226037735424 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 13 13 1 = -25765487387623789995132452075470848 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 13 13 2 = 3943697049126090305377416134000640 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 13 13 3 = 17878093289371609384377619807469568 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 13 13 4 = -7388395696117858980278506144923648 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 13 13 5 = -3101301897135891423820607517622272 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 13 13 6 = 1550650948567945711910303758811136 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue13 (Y P : ℝ) :
    eval (13:ℝ) (earlyGapPolynomial Y P) =
      eval (13:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (13:ℝ) = ((13:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (13:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((13:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized13Row00,earlySpecialized13Row01,earlySpecialized13Row02,earlySpecialized13Row03,earlySpecialized13Row04,earlySpecialized13Row05,earlySpecialized13Row06,earlySpecialized13Row07,earlySpecialized13Row08,earlySpecialized13Row09,earlySpecialized13Row10,earlySpecialized13Row11,earlySpecialized13Row12,earlySpecialized13Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue13
end QuantumFormalizations.HammingBound
