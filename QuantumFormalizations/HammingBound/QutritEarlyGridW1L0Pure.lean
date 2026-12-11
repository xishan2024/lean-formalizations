module

import QuantumFormalizations.HammingBound.QutritEarlyGridW0L6Pure
public import QuantumFormalizations.HammingBound.GridKernelLite
public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyData

@[expose] public section
namespace HammingKernelLite

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

def coeffEarlyGridW1L0Row0 : List Int := [5076715399699641277612032000, -1224501106837592746229760000, -5335880156381149351693516800, 3657898076830890673884364800, 2692561726674806001736089600, 0, 0, 0, 0, 0, 0, 0]

theorem exactEarlyGridW1L0Row0 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 0 = coeffEarlyGridW1L0Row0 := by
  decide +kernel

def coeffEarlyGridW1L0Row1 : List Int := [15269400100947246062764032000, 28344891521080203641723289600, 4444196216912721368580096000, -9797413025771889040451174400, 1088745988184996625933926400, 2254863810736649456005939200, 0, 0, 0, 0, 0, 0]

theorem exactEarlyGridW1L0Row1 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 1 = coeffEarlyGridW1L0Row1 := by
  decide +kernel

def coeffEarlyGridW1L0Row2 : List Int := [-31437362668475904732168192000, -32668510627286930382284390400, -90312401885909264577331200, -1325246775686734938321715200, -1674213424033559796095385600, 1041457554671856751057305600, 249588646093565223292108800, 0, 0, 0, 0, 0]

theorem exactEarlyGridW1L0Row2 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 2 = coeffEarlyGridW1L0Row2 := by
  decide +kernel

def coeffEarlyGridW1L0Row3 : List Int := [12508925377250771494502400000, 16673716564654151583557222400, 10009900634857684835342745600, 2445895983494525705256960000, -5163983637972195538265702400, -1126665442513554274359705600, 542826382877343355030732800, -95278348621518867844300800, 0, 0, 0, 0]

theorem exactEarlyGridW1L0Row3 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 3 = coeffEarlyGridW1L0Row3 := by
  decide +kernel

def coeffEarlyGridW1L0Row4 : List Int := [-1417678209421754102710272000, -3470061103914470520913920000, -5299891044986246749854105600, -1602565175017952997330124800, 2912409881256744584006860800, 977145113175931926400204800, -378674962262024330752819200, -84816637066033940319436800, 3536532590755067147059200, 0, 0, 0]

theorem exactEarlyGridW1L0Row4 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 4 = coeffEarlyGridW1L0Row4 := by
  decide +kernel

def coeffEarlyGridW1L0Row5 : List Int := [0, 219095723274271088600678400, 691339104690108717072384000, 322402749873450349127270400, -392748472971190596324556800, -212461049131977757792665600, 61658541315536536653004800, 29541719739743306868326400, -1670029278967670597222400, 0, 0, 0]

theorem exactEarlyGridW1L0Row5 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 5 = coeffEarlyGridW1L0Row5 := by
  decide +kernel

def coeffEarlyGridW1L0Row6 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem exactEarlyGridW1L0Row6 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 6 = coeffEarlyGridW1L0Row6 := by
  decide +kernel

def coeffEarlyGridW1L0Row7 : List Int := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem exactEarlyGridW1L0Row7 :
    multiplierGridRow multEarlyInteriorCoeff 1 0 12 7 = coeffEarlyGridW1L0Row7 := by
  decide +kernel

end HammingKernelLite
