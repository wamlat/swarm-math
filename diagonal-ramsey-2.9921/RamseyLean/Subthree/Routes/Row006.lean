import Subthree.CheckedTree
import Subthree.Sides.Part002
import Subthree.Sides.Part003
import Subthree.Sides.Part004
import Subthree.Sides.Part005
import Subthree.Sides.Part006

/-! All 171 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R006
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : SoloRow := ⟨520,65,99052380,67473039759493⟩
theorem member : row ∈ solo := by decide +kernel
def gx : Grid := ⟨520,145,65,0⟩
def gy : Grid := ⟨0,145,0,0⟩

lemma gx_ok (h : row ∈ solo) : gx.Matches (soloForm row h) 145 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,soloForm,row,SoloRow.s,SoloRow.z]

def x0 : Box := ⟨0,0,0,1000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches (valid_unit.initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,unitRange,val,D]

lemma gy_ok (h : row ∈ solo) : gy.Matches (soloForm row h) 145 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,soloForm,row,SoloRow.s,SoloRow.z]

def y0 : Box := ⟨0,0,0,0,0,0,false⟩
lemma y0_ok : y0.Matches (valid_null.initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,nullRange,val,D]

def t00196 : Card gx false := ⟨Group002.side00196,Group002.side00196_sound⟩
def t00197 : Card gy true := ⟨Group002.side00197,Group002.side00197_sound⟩
def t00198 : Card gx false := ⟨Group002.side00198,Group002.side00198_sound⟩
def t00199 : Card gx false := ⟨Group002.side00199,Group002.side00199_sound⟩
def t00200 : Card gx false := ⟨Group002.side00200,Group002.side00200_sound⟩
def t00201 : Card gx false := ⟨Group002.side00201,Group002.side00201_sound⟩
def t00202 : Card gx false := ⟨Group002.side00202,Group002.side00202_sound⟩
def t00203 : Card gx false := ⟨Group002.side00203,Group002.side00203_sound⟩
def t00204 : Card gx false := ⟨Group002.side00204,Group002.side00204_sound⟩
def t00205 : Card gx false := ⟨Group002.side00205,Group002.side00205_sound⟩
def t00206 : Card gx false := ⟨Group002.side00206,Group002.side00206_sound⟩
def t00207 : Card gx false := ⟨Group002.side00207,Group002.side00207_sound⟩
def t00208 : Card gx false := ⟨Group002.side00208,Group002.side00208_sound⟩
def t00209 : Card gx false := ⟨Group002.side00209,Group002.side00209_sound⟩
def t00210 : Card gx false := ⟨Group002.side00210,Group002.side00210_sound⟩
def t00211 : Card gx false := ⟨Group002.side00211,Group002.side00211_sound⟩
def t00212 : Card gx false := ⟨Group002.side00212,Group002.side00212_sound⟩
def t00213 : Card gx false := ⟨Group002.side00213,Group002.side00213_sound⟩
def t00214 : Card gx false := ⟨Group002.side00214,Group002.side00214_sound⟩
def t00215 : Card gx false := ⟨Group002.side00215,Group002.side00215_sound⟩
def t00216 : Card gx false := ⟨Group002.side00216,Group002.side00216_sound⟩
def t00217 : Card gx false := ⟨Group002.side00217,Group002.side00217_sound⟩
def t00218 : Card gx false := ⟨Group002.side00218,Group002.side00218_sound⟩
def t00219 : Card gx false := ⟨Group002.side00219,Group002.side00219_sound⟩
def t00220 : Card gx false := ⟨Group002.side00220,Group002.side00220_sound⟩
def t00221 : Card gx false := ⟨Group002.side00221,Group002.side00221_sound⟩
def t00222 : Card gx false := ⟨Group002.side00222,Group002.side00222_sound⟩
def t00223 : Card gx false := ⟨Group002.side00223,Group002.side00223_sound⟩
def t00224 : Card gx false := ⟨Group002.side00224,Group002.side00224_sound⟩
def t00225 : Card gx false := ⟨Group002.side00225,Group002.side00225_sound⟩
def t00226 : Card gx false := ⟨Group002.side00226,Group002.side00226_sound⟩
def t00227 : Card gx false := ⟨Group002.side00227,Group002.side00227_sound⟩
def t00228 : Card gx false := ⟨Group002.side00228,Group002.side00228_sound⟩
def t00229 : Card gx false := ⟨Group002.side00229,Group002.side00229_sound⟩
def t00230 : Card gx false := ⟨Group002.side00230,Group002.side00230_sound⟩
def t00231 : Card gx false := ⟨Group002.side00231,Group002.side00231_sound⟩
def t00232 : Card gx false := ⟨Group002.side00232,Group002.side00232_sound⟩
def t00233 : Card gx false := ⟨Group002.side00233,Group002.side00233_sound⟩
def t00234 : Card gx false := ⟨Group002.side00234,Group002.side00234_sound⟩
def t00235 : Card gx false := ⟨Group002.side00235,Group002.side00235_sound⟩
def t00236 : Card gx false := ⟨Group002.side00236,Group002.side00236_sound⟩
def t00237 : Card gx false := ⟨Group002.side00237,Group002.side00237_sound⟩
def t00238 : Card gx false := ⟨Group002.side00238,Group002.side00238_sound⟩
def t00239 : Card gx false := ⟨Group002.side00239,Group002.side00239_sound⟩
def t00240 : Card gx false := ⟨Group002.side00240,Group002.side00240_sound⟩
def t00241 : Card gx false := ⟨Group002.side00241,Group002.side00241_sound⟩
def t00242 : Card gx false := ⟨Group002.side00242,Group002.side00242_sound⟩
def t00243 : Card gx false := ⟨Group002.side00243,Group002.side00243_sound⟩
def t00244 : Card gx false := ⟨Group002.side00244,Group002.side00244_sound⟩
def t00245 : Card gx false := ⟨Group002.side00245,Group002.side00245_sound⟩
def t00246 : Card gx false := ⟨Group002.side00246,Group002.side00246_sound⟩
def t00247 : Card gx false := ⟨Group002.side00247,Group002.side00247_sound⟩
def t00248 : Card gx false := ⟨Group003.side00248,Group003.side00248_sound⟩
def t00249 : Card gx false := ⟨Group003.side00249,Group003.side00249_sound⟩
def t00250 : Card gx false := ⟨Group003.side00250,Group003.side00250_sound⟩
def t00251 : Card gx false := ⟨Group003.side00251,Group003.side00251_sound⟩
def t00252 : Card gx false := ⟨Group003.side00252,Group003.side00252_sound⟩
def t00253 : Card gx false := ⟨Group003.side00253,Group003.side00253_sound⟩
def t00254 : Card gx false := ⟨Group003.side00254,Group003.side00254_sound⟩
def t00255 : Card gx false := ⟨Group003.side00255,Group003.side00255_sound⟩
def t00256 : Card gx false := ⟨Group003.side00256,Group003.side00256_sound⟩
def t00257 : Card gx false := ⟨Group003.side00257,Group003.side00257_sound⟩
def t00258 : Card gx false := ⟨Group003.side00258,Group003.side00258_sound⟩
def t00259 : Card gx false := ⟨Group003.side00259,Group003.side00259_sound⟩
def t00260 : Card gx false := ⟨Group003.side00260,Group003.side00260_sound⟩
def t00261 : Card gx false := ⟨Group003.side00261,Group003.side00261_sound⟩
def t00262 : Card gx false := ⟨Group003.side00262,Group003.side00262_sound⟩
def t00263 : Card gx false := ⟨Group003.side00263,Group003.side00263_sound⟩
def t00264 : Card gx false := ⟨Group003.side00264,Group003.side00264_sound⟩
def t00265 : Card gx false := ⟨Group003.side00265,Group003.side00265_sound⟩
def t00266 : Card gx false := ⟨Group003.side00266,Group003.side00266_sound⟩
def t00267 : Card gx false := ⟨Group003.side00267,Group003.side00267_sound⟩
def t00268 : Card gx false := ⟨Group003.side00268,Group003.side00268_sound⟩
def t00269 : Card gx false := ⟨Group003.side00269,Group003.side00269_sound⟩
def t00270 : Card gx false := ⟨Group003.side00270,Group003.side00270_sound⟩
def t00271 : Card gx false := ⟨Group003.side00271,Group003.side00271_sound⟩
def t00272 : Card gx false := ⟨Group003.side00272,Group003.side00272_sound⟩
def t00273 : Card gx false := ⟨Group003.side00273,Group003.side00273_sound⟩
def t00274 : Card gx false := ⟨Group003.side00274,Group003.side00274_sound⟩
def t00275 : Card gx false := ⟨Group003.side00275,Group003.side00275_sound⟩
def t00276 : Card gx false := ⟨Group004.side00276,Group004.side00276_sound⟩
def t00277 : Card gx false := ⟨Group004.side00277,Group004.side00277_sound⟩
def t00278 : Card gx false := ⟨Group004.side00278,Group004.side00278_sound⟩
def t00279 : Card gx false := ⟨Group004.side00279,Group004.side00279_sound⟩
def t00280 : Card gx false := ⟨Group004.side00280,Group004.side00280_sound⟩
def t00281 : Card gx false := ⟨Group004.side00281,Group004.side00281_sound⟩
def t00282 : Card gx false := ⟨Group004.side00282,Group004.side00282_sound⟩
def t00283 : Card gx false := ⟨Group004.side00283,Group004.side00283_sound⟩
def t00284 : Card gx false := ⟨Group004.side00284,Group004.side00284_sound⟩
def t00285 : Card gx false := ⟨Group004.side00285,Group004.side00285_sound⟩
def t00286 : Card gx false := ⟨Group004.side00286,Group004.side00286_sound⟩
def t00287 : Card gx false := ⟨Group004.side00287,Group004.side00287_sound⟩
def t00288 : Card gx false := ⟨Group004.side00288,Group004.side00288_sound⟩
def t00289 : Card gx false := ⟨Group004.side00289,Group004.side00289_sound⟩
def t00290 : Card gx false := ⟨Group004.side00290,Group004.side00290_sound⟩
def t00291 : Card gx false := ⟨Group004.side00291,Group004.side00291_sound⟩
def t00292 : Card gx false := ⟨Group004.side00292,Group004.side00292_sound⟩
def t00293 : Card gx false := ⟨Group004.side00293,Group004.side00293_sound⟩
def t00294 : Card gx false := ⟨Group004.side00294,Group004.side00294_sound⟩
def t00295 : Card gx false := ⟨Group004.side00295,Group004.side00295_sound⟩
def t00296 : Card gx false := ⟨Group004.side00296,Group004.side00296_sound⟩
def t00297 : Card gx false := ⟨Group004.side00297,Group004.side00297_sound⟩
def t00298 : Card gx false := ⟨Group004.side00298,Group004.side00298_sound⟩
def t00299 : Card gx false := ⟨Group004.side00299,Group004.side00299_sound⟩
def t00300 : Card gx false := ⟨Group004.side00300,Group004.side00300_sound⟩
def t00301 : Card gx false := ⟨Group004.side00301,Group004.side00301_sound⟩
def t00302 : Card gx false := ⟨Group004.side00302,Group004.side00302_sound⟩
def t00303 : Card gx false := ⟨Group004.side00303,Group004.side00303_sound⟩
def t00304 : Card gx false := ⟨Group004.side00304,Group004.side00304_sound⟩
def t00305 : Card gx false := ⟨Group004.side00305,Group004.side00305_sound⟩
def t00306 : Card gx false := ⟨Group004.side00306,Group004.side00306_sound⟩
def t00307 : Card gx false := ⟨Group005.side00307,Group005.side00307_sound⟩
def t00308 : Card gx false := ⟨Group005.side00308,Group005.side00308_sound⟩
def t00309 : Card gx false := ⟨Group005.side00309,Group005.side00309_sound⟩
def t00310 : Card gx false := ⟨Group005.side00310,Group005.side00310_sound⟩
def t00311 : Card gx false := ⟨Group005.side00311,Group005.side00311_sound⟩
def t00312 : Card gx false := ⟨Group005.side00312,Group005.side00312_sound⟩
def t00313 : Card gx false := ⟨Group005.side00313,Group005.side00313_sound⟩
def t00314 : Card gx false := ⟨Group005.side00314,Group005.side00314_sound⟩
def t00315 : Card gx false := ⟨Group005.side00315,Group005.side00315_sound⟩
def t00316 : Card gx false := ⟨Group005.side00316,Group005.side00316_sound⟩
def t00317 : Card gx false := ⟨Group005.side00317,Group005.side00317_sound⟩
def t00318 : Card gx false := ⟨Group005.side00318,Group005.side00318_sound⟩
def t00319 : Card gx false := ⟨Group005.side00319,Group005.side00319_sound⟩
def t00320 : Card gx false := ⟨Group005.side00320,Group005.side00320_sound⟩
def t00321 : Card gx false := ⟨Group005.side00321,Group005.side00321_sound⟩
def t00322 : Card gx false := ⟨Group005.side00322,Group005.side00322_sound⟩
def t00323 : Card gx false := ⟨Group005.side00323,Group005.side00323_sound⟩
def t00324 : Card gx false := ⟨Group005.side00324,Group005.side00324_sound⟩
def t00325 : Card gx false := ⟨Group005.side00325,Group005.side00325_sound⟩
def t00326 : Card gx false := ⟨Group005.side00326,Group005.side00326_sound⟩
def t00327 : Card gx false := ⟨Group005.side00327,Group005.side00327_sound⟩
def t00328 : Card gx false := ⟨Group005.side00328,Group005.side00328_sound⟩
def t00329 : Card gx false := ⟨Group005.side00329,Group005.side00329_sound⟩
def t00330 : Card gx false := ⟨Group006.side00330,Group006.side00330_sound⟩
def t00331 : Card gx false := ⟨Group006.side00331,Group006.side00331_sound⟩
def t00332 : Card gx false := ⟨Group006.side00332,Group006.side00332_sound⟩
def t00333 : Card gx false := ⟨Group006.side00333,Group006.side00333_sound⟩
def t00334 : Card gx false := ⟨Group006.side00334,Group006.side00334_sound⟩
def t00335 : Card gx false := ⟨Group006.side00335,Group006.side00335_sound⟩
def t00336 : Card gx false := ⟨Group006.side00336,Group006.side00336_sound⟩
def t00337 : Card gx false := ⟨Group006.side00337,Group006.side00337_sound⟩
def t00338 : Card gx false := ⟨Group006.side00338,Group006.side00338_sound⟩
def t00339 : Card gx false := ⟨Group006.side00339,Group006.side00339_sound⟩
def t00340 : Card gx false := ⟨Group006.side00340,Group006.side00340_sound⟩
def t00341 : Card gx false := ⟨Group006.side00341,Group006.side00341_sound⟩
def t00342 : Card gx false := ⟨Group006.side00342,Group006.side00342_sound⟩
def t00343 : Card gx false := ⟨Group006.side00343,Group006.side00343_sound⟩
def t00344 : Card gx false := ⟨Group006.side00344,Group006.side00344_sound⟩
def t00345 : Card gx false := ⟨Group006.side00345,Group006.side00345_sound⟩
def t00346 : Card gx false := ⟨Group006.side00346,Group006.side00346_sound⟩
def t00347 : Card gx false := ⟨Group006.side00347,Group006.side00347_sound⟩
def t00348 : Card gx false := ⟨Group006.side00348,Group006.side00348_sound⟩
def t00349 : Card gx false := ⟨Group006.side00349,Group006.side00349_sound⟩
def t00350 : Card gx false := ⟨Group006.side00350,Group006.side00350_sound⟩
def t00351 : Card gx false := ⟨Group006.side00351,Group006.side00351_sound⟩
def t00352 : Card gx false := ⟨Group006.side00352,Group006.side00352_sound⟩
def t00353 : Card gx false := ⟨Group006.side00353,Group006.side00353_sound⟩
def t00354 : Card gx false := ⟨Group006.side00354,Group006.side00354_sound⟩
def t00355 : Card gx false := ⟨Group006.side00355,Group006.side00355_sound⟩
def t00356 : Card gx false := ⟨Group006.side00356,Group006.side00356_sound⟩
def t00357 : Card gx false := ⟨Group006.side00357,Group006.side00357_sound⟩
def t00358 : Card gx false := ⟨Group006.side00358,Group006.side00358_sound⟩
def t00359 : Card gx false := ⟨Group006.side00359,Group006.side00359_sound⟩
def t00360 : Card gx false := ⟨Group006.side00360,Group006.side00360_sound⟩
def t00361 : Card gx false := ⟨Group006.side00361,Group006.side00361_sound⟩
def t00362 : Card gx false := ⟨Group006.side00362,Group006.side00362_sound⟩
def t00363 : Card gx false := ⟨Group006.side00363,Group006.side00363_sound⟩
def t00364 : Card gx false := ⟨Group006.side00364,Group006.side00364_sound⟩
def t00365 : Card gx false := ⟨Group006.side00365,Group006.side00365_sound⟩
def t00366 : Card gx false := ⟨Group006.side00366,Group006.side00366_sound⟩
def t00367 : Card gx false := ⟨Group006.side00367,Group006.side00367_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 125000000000000000000000000
(.left false 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 62500000000000000000000000
(.left false 31250000000000000000000000
(.left true 1953125000000000000000000
(.stop 191 t00196 t00197)
(.stop 191 t00198 t00197))
(.left true 1953125000000000000000000
(.stop 191 t00199 t00197)
(.left true 6591796875000000000000000
(.stop 191 t00200 t00197)
(.stop 159 t00201 t00197))))
(.left false 93750000000000000000000000
(.left true 1953125000000000000000000
(.stop 191 t00202 t00197)
(.left true 6591796875000000000000000
(.stop 191 t00203 t00197)
(.stop 191 t00204 t00197)))
(.left true 1953125000000000000000000
(.stop 191 t00205 t00197)
(.left true 6591796875000000000000000
(.stop 191 t00206 t00197)
(.stop 255 t00207 t00197)))))
(.left true 52734375000000000000000000
(.left false 62500000000000000000000000
(.stop 359 t00208 t00197)
(.left true 30517578125000000000000000
(.left false 93750000000000000000000000
(.stop 159 t00209 t00197)
(.stop 191 t00210 t00197))
(.stop 255 t00211 t00197)))
(.left false 62500000000000000000000000
(.stop 127 t00212 t00197)
(.left true 83740234375000000000000000
(.stop 127 t00213 t00197)
(.stop 95 t00214 t00197)))))
(.left true 15625000000000000000000000
(.left false 187500000000000000000000000
(.left true 1953125000000000000000000
(.stop 191 t00215 t00197)
(.left true 6591796875000000000000000
(.stop 255 t00216 t00197)
(.left false 156250000000000000000000000
(.stop 255 t00217 t00197)
(.stop 319 t00218 t00197))))
(.left true 1953125000000000000000000
(.stop 191 t00219 t00197)
(.left true 6591796875000000000000000
(.stop 255 t00220 t00197)
(.stop 479 t00221 t00197))))
(.left true 52734375000000000000000000
(.left false 187500000000000000000000000
(.left true 30517578125000000000000000
(.left false 156250000000000000000000000
(.stop 255 t00222 t00197)
(.stop 319 t00223 t00197))
(.left false 156250000000000000000000000
(.stop 191 t00224 t00197)
(.stop 255 t00225 t00197)))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 359 t00226 t00197)
(.stop 479 t00227 t00197))
(.left true 40618896484375000000000000
(.stop 479 t00228 t00197)
(.left false 218750000000000000000000000
(.stop 255 t00229 t00197)
(.stop 319 t00230 t00197)))))
(.left false 187500000000000000000000000
(.left true 83740234375000000000000000
(.left false 156250000000000000000000000
(.stop 159 t00231 t00197)
(.stop 191 t00232 t00197))
(.stop 159 t00233 t00197))
(.left true 83740234375000000000000000
(.left false 218750000000000000000000000
(.stop 255 t00234 t00197)
(.stop 319 t00235 t00197))
(.left false 218750000000000000000000000
(.stop 159 t00236 t00197)
(.stop 255 t00237 t00197)))))))
(.left true 421875000000000000000000000
(.left false 125000000000000000000000000
(.left true 244140625000000000000000000
(.stop 127 t00238 t00197)
(.stop 63 t00239 t00197))
(.left true 244140625000000000000000000
(.left false 187500000000000000000000000
(.stop 191 t00240 t00197)
(.left true 177978515625000000000000000
(.stop 127 t00241 t00197)
(.stop 95 t00242 t00197)))
(.stop 63 t00243 t00197)))
(.left true 669921875000000000000000000
(.stop 47 t00244 t00197)
(.stop 23 t00245 t00197))))
(.left true 125000000000000000000000000
(.left false 375000000000000000000000000
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 191 t00246 t00197)
(.left true 6591796875000000000000000
(.stop 255 t00247 t00197)
(.left false 312500000000000000000000000
(.stop 479 t00248 t00197)
(.stop 479 t00249 t00197))))
(.left true 52734375000000000000000000
(.left false 312500000000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 479 t00250 t00197)
(.stop 479 t00251 t00197))
(.left true 40618896484375000000000000
(.stop 479 t00252 t00197)
(.left false 281250000000000000000000000
(.stop 359 t00253 t00197)
(.stop 479 t00254 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 479 t00255 t00197)
(.stop 479 t00256 t00197))
(.left true 40618896484375000000000000
(.stop 479 t00257 t00197)
(.left false 343750000000000000000000000
(.stop 479 t00258 t00197)
(.stop 479 t00259 t00197)))))
(.left false 312500000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 281250000000000000000000000
(.stop 319 t00260 t00197)
(.stop 359 t00261 t00197))
(.left false 281250000000000000000000000
(.stop 319 t00262 t00197)
(.stop 319 t00263 t00197)))
(.left true 102996826171875000000000000
(.stop 319 t00264 t00197)
(.stop 255 t00265 t00197)))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 343750000000000000000000000
(.stop 479 t00266 t00197)
(.stop 639 t00267 t00197))
(.left false 343750000000000000000000000
(.stop 359 t00268 t00197)
(.stop 479 t00269 t00197)))
(.left true 102996826171875000000000000
(.left false 343750000000000000000000000
(.stop 319 t00270 t00197)
(.stop 359 t00271 t00197))
(.stop 319 t00272 t00197))))))
(.left true 15625000000000000000000000
(.stop 639 t00273 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 479 t00274 t00197)
(.stop 639 t00275 t00197))
(.left false 437500000000000000000000000
(.left true 40618896484375000000000000
(.stop 639 t00276 t00197)
(.stop 799 t00277 t00197))
(.left true 40618896484375000000000000
(.stop 639 t00278 t00197)
(.stop 799 t00279 t00197))))
(.left true 83740234375000000000000000
(.left false 437500000000000000000000000
(.left true 67047119140625000000000000
(.left true 59604644775390625000000000
(.stop 639 t00280 t00197)
(.stop 639 t00281 t00197))
(.left true 75084686279296875000000000
(.stop 639 t00282 t00197)
(.stop 639 t00283 t00197)))
(.left true 67047119140625000000000000
(.left true 59604644775390625000000000
(.stop 639 t00284 t00197)
(.stop 639 t00285 t00197))
(.left true 75084686279296875000000000
(.stop 639 t00286 t00197)
(.stop 639 t00287 t00197))))
(.left false 437500000000000000000000000
(.left true 102996826171875000000000000
(.left false 406250000000000000000000000
(.stop 359 t00288 t00197)
(.stop 479 t00289 t00197))
(.stop 359 t00290 t00197))
(.left true 102996826171875000000000000
(.left true 93036651611328125000000000
(.stop 639 t00291 t00197)
(.stop 479 t00292 t00197))
(.stop 479 t00293 t00197)))))))
(.left true 421875000000000000000000000
(.left false 375000000000000000000000000
(.left true 244140625000000000000000000
(.left false 312500000000000000000000000
(.left true 177978515625000000000000000
(.stop 191 t00294 t00197)
(.stop 95 t00295 t00197))
(.left true 177978515625000000000000000
(.left true 149932861328125000000000000
(.stop 191 t00296 t00197)
(.stop 127 t00297 t00197))
(.stop 95 t00298 t00197)))
(.stop 95 t00299 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left false 437500000000000000000000000
(.left true 149932861328125000000000000
(.stop 255 t00300 t00197)
(.stop 159 t00301 t00197))
(.left true 149932861328125000000000000
(.stop 255 t00302 t00197)
(.stop 191 t00303 t00197)))
(.left false 437500000000000000000000000
(.stop 95 t00304 t00197)
(.stop 127 t00305 t00197)))
(.stop 95 t00306 t00197)))
(.left false 375000000000000000000000000
(.stop 47 t00307 t00197)
(.stop 47 t00308 t00197)))))
(.left false 750000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 639 t00309 t00197)
(.left true 52734375000000000000000000
(.left false 625000000000000000000000000
(.left true 30517578125000000000000000
(.stop 639 t00310 t00197)
(.left true 40618896484375000000000000
(.stop 639 t00311 t00197)
(.left false 562500000000000000000000000
(.stop 639 t00312 t00197)
(.stop 479 t00313 t00197))))
(.left true 30517578125000000000000000
(.stop 479 t00314 t00197)
(.left true 40618896484375000000000000
(.stop 479 t00315 t00197)
(.stop 639 t00316 t00197))))
(.left false 625000000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 562500000000000000000000000
(.stop 799 t00317 t00197)
(.stop 639 t00318 t00197))
(.left false 562500000000000000000000000
(.stop 799 t00319 t00197)
(.stop 639 t00320 t00197)))
(.left false 562500000000000000000000000
(.left true 102996826171875000000000000
(.stop 639 t00321 t00197)
(.stop 479 t00322 t00197))
(.left true 102996826171875000000000000
(.stop 479 t00323 t00197)
(.stop 359 t00324 t00197))))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 799 t00325 t00197)
(.stop 799 t00326 t00197))
(.left true 102996826171875000000000000
(.left false 687500000000000000000000000
(.stop 479 t00327 t00197)
(.stop 479 t00328 t00197))
(.left false 687500000000000000000000000
(.stop 359 t00329 t00197)
(.stop 319 t00330 t00197)))))))
(.left true 421875000000000000000000000
(.left false 625000000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left false 562500000000000000000000000
(.left true 149932861328125000000000000
(.stop 319 t00331 t00197)
(.stop 191 t00332 t00197))
(.left true 149932861328125000000000000
(.stop 319 t00333 t00197)
(.stop 255 t00334 t00197)))
(.left false 562500000000000000000000000
(.stop 127 t00335 t00197)
(.stop 127 t00336 t00197)))
(.stop 95 t00337 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left true 149932861328125000000000000
(.stop 359 t00338 t00197)
(.stop 255 t00339 t00197))
(.stop 255 t00340 t00197))
(.stop 95 t00341 t00197)))
(.left false 625000000000000000000000000
(.left true 669921875000000000000000000
(.stop 47 t00342 t00197)
(.stop 23 t00343 t00197))
(.left true 669921875000000000000000000
(.stop 47 t00344 t00197)
(.stop 23 t00345 t00197)))))
(.left false 875000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 255 t00346 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 479 t00347 t00197)
(.stop 479 t00348 t00197))
(.left true 83740234375000000000000000
(.stop 479 t00349 t00197)
(.left true 102996826171875000000000000
(.stop 479 t00350 t00197)
(.stop 359 t00351 t00197)))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left true 149932861328125000000000000
(.stop 319 t00352 t00197)
(.stop 255 t00353 t00197))
(.stop 191 t00354 t00197))
(.stop 95 t00355 t00197))
(.left true 669921875000000000000000000
(.stop 47 t00356 t00197)
(.stop 23 t00357 t00197))))
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 255 t00358 t00197)
(.left true 52734375000000000000000000
(.stop 479 t00359 t00197)
(.left true 83740234375000000000000000
(.stop 479 t00360 t00197)
(.stop 479 t00361 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 319 t00362 t00197)
(.stop 159 t00363 t00197))
(.left true 324951171875000000000000000
(.stop 95 t00364 t00197)
(.stop 63 t00365 t00197)))
(.left true 669921875000000000000000000
(.stop 47 t00366 t00197)
(.stop 23 t00367 t00197)))))))

theorem tree00_ok : Route.test 145 1599 67473039759493 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ solo) : Packed.Proved valid_unit valid_null
    (soloForm row h) 145 1599 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [unitRange])
  have hb : j = false := hj.resolve_right (by norm_num [nullRange])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R006
