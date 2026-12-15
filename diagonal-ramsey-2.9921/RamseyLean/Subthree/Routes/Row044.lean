import Subthree.CheckedTree
import Subthree.Sides.Part286
import Subthree.Sides.Part287
import Subthree.Sides.Part288
import Subthree.Sides.Part289
import Subthree.Sides.Part290
import Subthree.Sides.Part291
import Subthree.Sides.Part292
import Subthree.Sides.Part293
import Subthree.Sides.Part294
import Subthree.Sides.Part295
import Subthree.Sides.Part296
import Subthree.Sides.Part297

/-! All 6448 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R044
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,14,14,0,89961992,63305132506792⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,0⟩
def gy : Grid := ⟨280,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,235000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,235000000000000000000000000,0,285000000000000000000000000,0,755000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,755000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t22221 : Card gx false := ⟨Group286.side22221,Group286.side22221_sound⟩
def t22222 : Card gy true := ⟨Group286.side22222,Group286.side22222_sound⟩
def t22223 : Card gx false := ⟨Group286.side22223,Group286.side22223_sound⟩
def t22224 : Card gy true := ⟨Group286.side22224,Group286.side22224_sound⟩
def t22225 : Card gy true := ⟨Group286.side22225,Group286.side22225_sound⟩
def t22226 : Card gx false := ⟨Group286.side22226,Group286.side22226_sound⟩
def t22227 : Card gx false := ⟨Group286.side22227,Group286.side22227_sound⟩
def t22228 : Card gy true := ⟨Group286.side22228,Group286.side22228_sound⟩
def t22229 : Card gy true := ⟨Group286.side22229,Group286.side22229_sound⟩
def t22230 : Card gx false := ⟨Group286.side22230,Group286.side22230_sound⟩
def t22231 : Card gy true := ⟨Group287.side22231,Group287.side22231_sound⟩
def t22232 : Card gx false := ⟨Group287.side22232,Group287.side22232_sound⟩
def t22233 : Card gy true := ⟨Group287.side22233,Group287.side22233_sound⟩
def t22234 : Card gx false := ⟨Group287.side22234,Group287.side22234_sound⟩
def t22235 : Card gx false := ⟨Group287.side22235,Group287.side22235_sound⟩
def t22236 : Card gx false := ⟨Group287.side22236,Group287.side22236_sound⟩
def t22237 : Card gx false := ⟨Group287.side22237,Group287.side22237_sound⟩
def t22238 : Card gx false := ⟨Group287.side22238,Group287.side22238_sound⟩
def t22239 : Card gx false := ⟨Group287.side22239,Group287.side22239_sound⟩
def t22240 : Card gx false := ⟨Group287.side22240,Group287.side22240_sound⟩
def t22241 : Card gy true := ⟨Group287.side22241,Group287.side22241_sound⟩
def t22242 : Card gy true := ⟨Group287.side22242,Group287.side22242_sound⟩
def t22243 : Card gy true := ⟨Group287.side22243,Group287.side22243_sound⟩
def t22244 : Card gy true := ⟨Group287.side22244,Group287.side22244_sound⟩
def t22245 : Card gx false := ⟨Group287.side22245,Group287.side22245_sound⟩
def t22246 : Card gx false := ⟨Group287.side22246,Group287.side22246_sound⟩
def t22247 : Card gy true := ⟨Group287.side22247,Group287.side22247_sound⟩
def t22248 : Card gy true := ⟨Group287.side22248,Group287.side22248_sound⟩
def t22249 : Card gy true := ⟨Group287.side22249,Group287.side22249_sound⟩
def t22250 : Card gy true := ⟨Group287.side22250,Group287.side22250_sound⟩
def t22251 : Card gy true := ⟨Group287.side22251,Group287.side22251_sound⟩
def t22252 : Card gy true := ⟨Group287.side22252,Group287.side22252_sound⟩
def t22253 : Card gy true := ⟨Group287.side22253,Group287.side22253_sound⟩
def t22254 : Card gy true := ⟨Group287.side22254,Group287.side22254_sound⟩
def t22255 : Card gx false := ⟨Group287.side22255,Group287.side22255_sound⟩
def t22256 : Card gx false := ⟨Group287.side22256,Group287.side22256_sound⟩
def t22257 : Card gx false := ⟨Group287.side22257,Group287.side22257_sound⟩
def t22258 : Card gx false := ⟨Group287.side22258,Group287.side22258_sound⟩
def t22259 : Card gx false := ⟨Group287.side22259,Group287.side22259_sound⟩
def t22260 : Card gy true := ⟨Group287.side22260,Group287.side22260_sound⟩
def t22261 : Card gx false := ⟨Group287.side22261,Group287.side22261_sound⟩
def t22262 : Card gy true := ⟨Group287.side22262,Group287.side22262_sound⟩
def t22263 : Card gy true := ⟨Group287.side22263,Group287.side22263_sound⟩
def t22264 : Card gy true := ⟨Group287.side22264,Group287.side22264_sound⟩
def t22265 : Card gy true := ⟨Group287.side22265,Group287.side22265_sound⟩
def t22266 : Card gy true := ⟨Group287.side22266,Group287.side22266_sound⟩
def t22267 : Card gy true := ⟨Group287.side22267,Group287.side22267_sound⟩
def t22268 : Card gy true := ⟨Group287.side22268,Group287.side22268_sound⟩
def t22269 : Card gx false := ⟨Group287.side22269,Group287.side22269_sound⟩
def t22270 : Card gx false := ⟨Group287.side22270,Group287.side22270_sound⟩
def t22271 : Card gy true := ⟨Group287.side22271,Group287.side22271_sound⟩
def t22272 : Card gy true := ⟨Group287.side22272,Group287.side22272_sound⟩
def t22273 : Card gy true := ⟨Group287.side22273,Group287.side22273_sound⟩
def t22274 : Card gy true := ⟨Group287.side22274,Group287.side22274_sound⟩
def t22275 : Card gx false := ⟨Group287.side22275,Group287.side22275_sound⟩
def t22276 : Card gx false := ⟨Group287.side22276,Group287.side22276_sound⟩
def t22277 : Card gy true := ⟨Group287.side22277,Group287.side22277_sound⟩
def t22278 : Card gy true := ⟨Group287.side22278,Group287.side22278_sound⟩
def t22279 : Card gx false := ⟨Group287.side22279,Group287.side22279_sound⟩
def t22280 : Card gy true := ⟨Group287.side22280,Group287.side22280_sound⟩
def t22281 : Card gx false := ⟨Group287.side22281,Group287.side22281_sound⟩
def t22282 : Card gy true := ⟨Group287.side22282,Group287.side22282_sound⟩
def t22283 : Card gx false := ⟨Group287.side22283,Group287.side22283_sound⟩
def t22284 : Card gx false := ⟨Group287.side22284,Group287.side22284_sound⟩
def t22285 : Card gy true := ⟨Group287.side22285,Group287.side22285_sound⟩
def t22286 : Card gy true := ⟨Group287.side22286,Group287.side22286_sound⟩
def t22287 : Card gy true := ⟨Group287.side22287,Group287.side22287_sound⟩
def t22288 : Card gy true := ⟨Group287.side22288,Group287.side22288_sound⟩
def t22289 : Card gy true := ⟨Group287.side22289,Group287.side22289_sound⟩
def t22290 : Card gy true := ⟨Group287.side22290,Group287.side22290_sound⟩
def t22291 : Card gy true := ⟨Group287.side22291,Group287.side22291_sound⟩
def t22292 : Card gx false := ⟨Group287.side22292,Group287.side22292_sound⟩
def t22293 : Card gx false := ⟨Group287.side22293,Group287.side22293_sound⟩
def t22294 : Card gy true := ⟨Group288.side22294,Group288.side22294_sound⟩
def t22295 : Card gy true := ⟨Group288.side22295,Group288.side22295_sound⟩
def t22296 : Card gy true := ⟨Group288.side22296,Group288.side22296_sound⟩
def t22297 : Card gx false := ⟨Group288.side22297,Group288.side22297_sound⟩
def t22298 : Card gx false := ⟨Group288.side22298,Group288.side22298_sound⟩
def t22299 : Card gx false := ⟨Group288.side22299,Group288.side22299_sound⟩
def t22300 : Card gx false := ⟨Group288.side22300,Group288.side22300_sound⟩
def t22301 : Card gx false := ⟨Group288.side22301,Group288.side22301_sound⟩
def t22302 : Card gx false := ⟨Group288.side22302,Group288.side22302_sound⟩
def t22303 : Card gy true := ⟨Group288.side22303,Group288.side22303_sound⟩
def t22304 : Card gy true := ⟨Group288.side22304,Group288.side22304_sound⟩
def t22305 : Card gx false := ⟨Group288.side22305,Group288.side22305_sound⟩
def t22306 : Card gx false := ⟨Group288.side22306,Group288.side22306_sound⟩
def t22307 : Card gx false := ⟨Group288.side22307,Group288.side22307_sound⟩
def t22308 : Card gx false := ⟨Group288.side22308,Group288.side22308_sound⟩
def t22309 : Card gx false := ⟨Group288.side22309,Group288.side22309_sound⟩
def t22310 : Card gx false := ⟨Group288.side22310,Group288.side22310_sound⟩
def t22311 : Card gx false := ⟨Group288.side22311,Group288.side22311_sound⟩
def t22312 : Card gx false := ⟨Group288.side22312,Group288.side22312_sound⟩
def t22313 : Card gx false := ⟨Group288.side22313,Group288.side22313_sound⟩
def t22314 : Card gx false := ⟨Group288.side22314,Group288.side22314_sound⟩
def t22315 : Card gx false := ⟨Group288.side22315,Group288.side22315_sound⟩
def t22316 : Card gx false := ⟨Group288.side22316,Group288.side22316_sound⟩
def t22317 : Card gx false := ⟨Group288.side22317,Group288.side22317_sound⟩
def t22318 : Card gx false := ⟨Group288.side22318,Group288.side22318_sound⟩
def t22319 : Card gx false := ⟨Group288.side22319,Group288.side22319_sound⟩
def t22320 : Card gx false := ⟨Group288.side22320,Group288.side22320_sound⟩
def t22321 : Card gx false := ⟨Group288.side22321,Group288.side22321_sound⟩
def t22322 : Card gx false := ⟨Group288.side22322,Group288.side22322_sound⟩
def t22323 : Card gx false := ⟨Group288.side22323,Group288.side22323_sound⟩
def t22324 : Card gx false := ⟨Group288.side22324,Group288.side22324_sound⟩
def t22325 : Card gx false := ⟨Group288.side22325,Group288.side22325_sound⟩
def t22326 : Card gx false := ⟨Group288.side22326,Group288.side22326_sound⟩
def t22327 : Card gx false := ⟨Group288.side22327,Group288.side22327_sound⟩
def t22328 : Card gx false := ⟨Group288.side22328,Group288.side22328_sound⟩
def t22329 : Card gx false := ⟨Group288.side22329,Group288.side22329_sound⟩
def t22330 : Card gx false := ⟨Group288.side22330,Group288.side22330_sound⟩
def t22331 : Card gx false := ⟨Group288.side22331,Group288.side22331_sound⟩
def t22332 : Card gy true := ⟨Group288.side22332,Group288.side22332_sound⟩
def t22333 : Card gy true := ⟨Group288.side22333,Group288.side22333_sound⟩
def t22334 : Card gx false := ⟨Group288.side22334,Group288.side22334_sound⟩
def t22335 : Card gy true := ⟨Group288.side22335,Group288.side22335_sound⟩
def t22336 : Card gy true := ⟨Group288.side22336,Group288.side22336_sound⟩
def t22337 : Card gy true := ⟨Group288.side22337,Group288.side22337_sound⟩
def t22338 : Card gy true := ⟨Group288.side22338,Group288.side22338_sound⟩
def t22339 : Card gy true := ⟨Group288.side22339,Group288.side22339_sound⟩
def t22340 : Card gy true := ⟨Group288.side22340,Group288.side22340_sound⟩
def t22341 : Card gy true := ⟨Group288.side22341,Group288.side22341_sound⟩
def t22342 : Card gy true := ⟨Group288.side22342,Group288.side22342_sound⟩
def t22343 : Card gy true := ⟨Group288.side22343,Group288.side22343_sound⟩
def t22344 : Card gy true := ⟨Group288.side22344,Group288.side22344_sound⟩
def t22345 : Card gy true := ⟨Group288.side22345,Group288.side22345_sound⟩
def t22346 : Card gy true := ⟨Group288.side22346,Group288.side22346_sound⟩
def t22347 : Card gy true := ⟨Group288.side22347,Group288.side22347_sound⟩
def t22348 : Card gy true := ⟨Group288.side22348,Group288.side22348_sound⟩
def t22349 : Card gy true := ⟨Group288.side22349,Group288.side22349_sound⟩
def t22350 : Card gy true := ⟨Group288.side22350,Group288.side22350_sound⟩
def t22351 : Card gy true := ⟨Group288.side22351,Group288.side22351_sound⟩
def t22352 : Card gy true := ⟨Group288.side22352,Group288.side22352_sound⟩
def t22353 : Card gy true := ⟨Group288.side22353,Group288.side22353_sound⟩
def t22354 : Card gy true := ⟨Group288.side22354,Group288.side22354_sound⟩
def t22355 : Card gy true := ⟨Group288.side22355,Group288.side22355_sound⟩
def t22356 : Card gy true := ⟨Group288.side22356,Group288.side22356_sound⟩
def t22357 : Card gx false := ⟨Group289.side22357,Group289.side22357_sound⟩
def t22358 : Card gx false := ⟨Group289.side22358,Group289.side22358_sound⟩
def t22359 : Card gx false := ⟨Group289.side22359,Group289.side22359_sound⟩
def t22360 : Card gx false := ⟨Group289.side22360,Group289.side22360_sound⟩
def t22361 : Card gx false := ⟨Group289.side22361,Group289.side22361_sound⟩
def t22362 : Card gx false := ⟨Group289.side22362,Group289.side22362_sound⟩
def t22363 : Card gx false := ⟨Group289.side22363,Group289.side22363_sound⟩
def t22364 : Card gx false := ⟨Group289.side22364,Group289.side22364_sound⟩
def t22365 : Card gy true := ⟨Group289.side22365,Group289.side22365_sound⟩
def t22366 : Card gy true := ⟨Group289.side22366,Group289.side22366_sound⟩
def t22367 : Card gy true := ⟨Group289.side22367,Group289.side22367_sound⟩
def t22368 : Card gy true := ⟨Group289.side22368,Group289.side22368_sound⟩
def t22369 : Card gx false := ⟨Group289.side22369,Group289.side22369_sound⟩
def t22370 : Card gy true := ⟨Group289.side22370,Group289.side22370_sound⟩
def t22371 : Card gx false := ⟨Group289.side22371,Group289.side22371_sound⟩
def t22372 : Card gy true := ⟨Group289.side22372,Group289.side22372_sound⟩
def t22373 : Card gx false := ⟨Group289.side22373,Group289.side22373_sound⟩
def t22374 : Card gx false := ⟨Group289.side22374,Group289.side22374_sound⟩
def t22375 : Card gx false := ⟨Group289.side22375,Group289.side22375_sound⟩
def t22376 : Card gx false := ⟨Group289.side22376,Group289.side22376_sound⟩
def t22377 : Card gx false := ⟨Group289.side22377,Group289.side22377_sound⟩
def t22378 : Card gx false := ⟨Group289.side22378,Group289.side22378_sound⟩
def t22379 : Card gy true := ⟨Group289.side22379,Group289.side22379_sound⟩
def t22380 : Card gy true := ⟨Group289.side22380,Group289.side22380_sound⟩
def t22381 : Card gy true := ⟨Group289.side22381,Group289.side22381_sound⟩
def t22382 : Card gy true := ⟨Group289.side22382,Group289.side22382_sound⟩
def t22383 : Card gx false := ⟨Group289.side22383,Group289.side22383_sound⟩
def t22384 : Card gx false := ⟨Group289.side22384,Group289.side22384_sound⟩
def t22385 : Card gx false := ⟨Group289.side22385,Group289.side22385_sound⟩
def t22386 : Card gx false := ⟨Group289.side22386,Group289.side22386_sound⟩
def t22387 : Card gx false := ⟨Group289.side22387,Group289.side22387_sound⟩
def t22388 : Card gx false := ⟨Group289.side22388,Group289.side22388_sound⟩
def t22389 : Card gx false := ⟨Group289.side22389,Group289.side22389_sound⟩
def t22390 : Card gx false := ⟨Group289.side22390,Group289.side22390_sound⟩
def t22391 : Card gx false := ⟨Group289.side22391,Group289.side22391_sound⟩
def t22392 : Card gx false := ⟨Group289.side22392,Group289.side22392_sound⟩
def t22393 : Card gx false := ⟨Group289.side22393,Group289.side22393_sound⟩
def t22394 : Card gx false := ⟨Group289.side22394,Group289.side22394_sound⟩
def t22395 : Card gx false := ⟨Group289.side22395,Group289.side22395_sound⟩
def t22396 : Card gx false := ⟨Group289.side22396,Group289.side22396_sound⟩
def t22397 : Card gx false := ⟨Group289.side22397,Group289.side22397_sound⟩
def t22398 : Card gx false := ⟨Group289.side22398,Group289.side22398_sound⟩
def t22399 : Card gx false := ⟨Group289.side22399,Group289.side22399_sound⟩
def t22400 : Card gx false := ⟨Group289.side22400,Group289.side22400_sound⟩
def t22401 : Card gx false := ⟨Group289.side22401,Group289.side22401_sound⟩
def t22402 : Card gx false := ⟨Group289.side22402,Group289.side22402_sound⟩
def t22403 : Card gx false := ⟨Group289.side22403,Group289.side22403_sound⟩
def t22404 : Card gx false := ⟨Group289.side22404,Group289.side22404_sound⟩
def t22405 : Card gx false := ⟨Group289.side22405,Group289.side22405_sound⟩
def t22406 : Card gx false := ⟨Group289.side22406,Group289.side22406_sound⟩
def t22407 : Card gx false := ⟨Group289.side22407,Group289.side22407_sound⟩
def t22408 : Card gx false := ⟨Group289.side22408,Group289.side22408_sound⟩
def t22409 : Card gx false := ⟨Group289.side22409,Group289.side22409_sound⟩
def t22410 : Card gx false := ⟨Group289.side22410,Group289.side22410_sound⟩
def t22411 : Card gx false := ⟨Group289.side22411,Group289.side22411_sound⟩
def t22412 : Card gx false := ⟨Group289.side22412,Group289.side22412_sound⟩
def t22413 : Card gx false := ⟨Group289.side22413,Group289.side22413_sound⟩
def t22414 : Card gx false := ⟨Group289.side22414,Group289.side22414_sound⟩
def t22415 : Card gx false := ⟨Group289.side22415,Group289.side22415_sound⟩
def t22416 : Card gx false := ⟨Group289.side22416,Group289.side22416_sound⟩
def t22417 : Card gx false := ⟨Group289.side22417,Group289.side22417_sound⟩
def t22418 : Card gy true := ⟨Group289.side22418,Group289.side22418_sound⟩
def t22419 : Card gx false := ⟨Group289.side22419,Group289.side22419_sound⟩
def t22420 : Card gx false := ⟨Group289.side22420,Group289.side22420_sound⟩
def t22421 : Card gx false := ⟨Group289.side22421,Group289.side22421_sound⟩
def t22422 : Card gx false := ⟨Group289.side22422,Group289.side22422_sound⟩
def t22423 : Card gx false := ⟨Group289.side22423,Group289.side22423_sound⟩
def t22424 : Card gx false := ⟨Group289.side22424,Group289.side22424_sound⟩
def t22425 : Card gx false := ⟨Group289.side22425,Group289.side22425_sound⟩
def t22426 : Card gx false := ⟨Group289.side22426,Group289.side22426_sound⟩
def t22427 : Card gx false := ⟨Group289.side22427,Group289.side22427_sound⟩
def t22428 : Card gy true := ⟨Group289.side22428,Group289.side22428_sound⟩
def t22429 : Card gx false := ⟨Group289.side22429,Group289.side22429_sound⟩
def t22430 : Card gx false := ⟨Group289.side22430,Group289.side22430_sound⟩
def t22431 : Card gx false := ⟨Group289.side22431,Group289.side22431_sound⟩
def t22432 : Card gy true := ⟨Group289.side22432,Group289.side22432_sound⟩
def t22433 : Card gx false := ⟨Group289.side22433,Group289.side22433_sound⟩
def t22434 : Card gy true := ⟨Group289.side22434,Group289.side22434_sound⟩
def t22435 : Card gx false := ⟨Group289.side22435,Group289.side22435_sound⟩
def t22436 : Card gx false := ⟨Group289.side22436,Group289.side22436_sound⟩
def t22437 : Card gx false := ⟨Group289.side22437,Group289.side22437_sound⟩
def t22438 : Card gx false := ⟨Group289.side22438,Group289.side22438_sound⟩
def t22439 : Card gx false := ⟨Group289.side22439,Group289.side22439_sound⟩
def t22440 : Card gx false := ⟨Group289.side22440,Group289.side22440_sound⟩
def t22441 : Card gx false := ⟨Group289.side22441,Group289.side22441_sound⟩
def t22442 : Card gx false := ⟨Group289.side22442,Group289.side22442_sound⟩
def t22443 : Card gx false := ⟨Group289.side22443,Group289.side22443_sound⟩
def t22444 : Card gx false := ⟨Group290.side22444,Group290.side22444_sound⟩
def t22445 : Card gy true := ⟨Group290.side22445,Group290.side22445_sound⟩
def t22446 : Card gy true := ⟨Group290.side22446,Group290.side22446_sound⟩
def t22447 : Card gx false := ⟨Group290.side22447,Group290.side22447_sound⟩
def t22448 : Card gy true := ⟨Group290.side22448,Group290.side22448_sound⟩
def t22449 : Card gx false := ⟨Group290.side22449,Group290.side22449_sound⟩
def t22450 : Card gy true := ⟨Group290.side22450,Group290.side22450_sound⟩
def t22451 : Card gx false := ⟨Group290.side22451,Group290.side22451_sound⟩
def t22452 : Card gx false := ⟨Group290.side22452,Group290.side22452_sound⟩
def t22453 : Card gx false := ⟨Group290.side22453,Group290.side22453_sound⟩
def t22454 : Card gx false := ⟨Group290.side22454,Group290.side22454_sound⟩
def t22455 : Card gx false := ⟨Group290.side22455,Group290.side22455_sound⟩
def t22456 : Card gx false := ⟨Group290.side22456,Group290.side22456_sound⟩
def t22457 : Card gy true := ⟨Group290.side22457,Group290.side22457_sound⟩
def t22458 : Card gy true := ⟨Group290.side22458,Group290.side22458_sound⟩
def t22459 : Card gy true := ⟨Group290.side22459,Group290.side22459_sound⟩
def t22460 : Card gy true := ⟨Group290.side22460,Group290.side22460_sound⟩
def t22461 : Card gx false := ⟨Group290.side22461,Group290.side22461_sound⟩
def t22462 : Card gx false := ⟨Group290.side22462,Group290.side22462_sound⟩
def t22463 : Card gx false := ⟨Group290.side22463,Group290.side22463_sound⟩
def t22464 : Card gx false := ⟨Group290.side22464,Group290.side22464_sound⟩
def t22465 : Card gx false := ⟨Group290.side22465,Group290.side22465_sound⟩
def t22466 : Card gx false := ⟨Group290.side22466,Group290.side22466_sound⟩
def t22467 : Card gx false := ⟨Group290.side22467,Group290.side22467_sound⟩
def t22468 : Card gx false := ⟨Group290.side22468,Group290.side22468_sound⟩
def t22469 : Card gx false := ⟨Group290.side22469,Group290.side22469_sound⟩
def t22470 : Card gx false := ⟨Group290.side22470,Group290.side22470_sound⟩
def t22471 : Card gx false := ⟨Group290.side22471,Group290.side22471_sound⟩
def t22472 : Card gx false := ⟨Group290.side22472,Group290.side22472_sound⟩
def t22473 : Card gx false := ⟨Group290.side22473,Group290.side22473_sound⟩
def t22474 : Card gy true := ⟨Group290.side22474,Group290.side22474_sound⟩
def t22475 : Card gx false := ⟨Group290.side22475,Group290.side22475_sound⟩
def t22476 : Card gy true := ⟨Group290.side22476,Group290.side22476_sound⟩
def t22477 : Card gx false := ⟨Group290.side22477,Group290.side22477_sound⟩
def t22478 : Card gx false := ⟨Group290.side22478,Group290.side22478_sound⟩
def t22479 : Card gx false := ⟨Group290.side22479,Group290.side22479_sound⟩
def t22480 : Card gx false := ⟨Group290.side22480,Group290.side22480_sound⟩
def t22481 : Card gx false := ⟨Group290.side22481,Group290.side22481_sound⟩
def t22482 : Card gx false := ⟨Group290.side22482,Group290.side22482_sound⟩
def t22483 : Card gx false := ⟨Group290.side22483,Group290.side22483_sound⟩
def t22484 : Card gx false := ⟨Group290.side22484,Group290.side22484_sound⟩
def t22485 : Card gx false := ⟨Group290.side22485,Group290.side22485_sound⟩
def t22486 : Card gx false := ⟨Group290.side22486,Group290.side22486_sound⟩
def t22487 : Card gx false := ⟨Group290.side22487,Group290.side22487_sound⟩
def t22488 : Card gx false := ⟨Group290.side22488,Group290.side22488_sound⟩
def t22489 : Card gx false := ⟨Group290.side22489,Group290.side22489_sound⟩
def t22490 : Card gx false := ⟨Group290.side22490,Group290.side22490_sound⟩
def t22491 : Card gx false := ⟨Group290.side22491,Group290.side22491_sound⟩
def t22492 : Card gy true := ⟨Group290.side22492,Group290.side22492_sound⟩
def t22493 : Card gy true := ⟨Group290.side22493,Group290.side22493_sound⟩
def t22494 : Card gx false := ⟨Group290.side22494,Group290.side22494_sound⟩
def t22495 : Card gx false := ⟨Group290.side22495,Group290.side22495_sound⟩
def t22496 : Card gx false := ⟨Group290.side22496,Group290.side22496_sound⟩
def t22497 : Card gy true := ⟨Group290.side22497,Group290.side22497_sound⟩
def t22498 : Card gx false := ⟨Group290.side22498,Group290.side22498_sound⟩
def t22499 : Card gx false := ⟨Group290.side22499,Group290.side22499_sound⟩
def t22500 : Card gx false := ⟨Group290.side22500,Group290.side22500_sound⟩
def t22501 : Card gx false := ⟨Group290.side22501,Group290.side22501_sound⟩
def t22502 : Card gx false := ⟨Group290.side22502,Group290.side22502_sound⟩
def t22503 : Card gx false := ⟨Group290.side22503,Group290.side22503_sound⟩
def t22504 : Card gx false := ⟨Group290.side22504,Group290.side22504_sound⟩
def t22505 : Card gy true := ⟨Group290.side22505,Group290.side22505_sound⟩
def t22506 : Card gy true := ⟨Group290.side22506,Group290.side22506_sound⟩
def t22507 : Card gx false := ⟨Group290.side22507,Group290.side22507_sound⟩
def t22508 : Card gx false := ⟨Group290.side22508,Group290.side22508_sound⟩
def t22509 : Card gx false := ⟨Group290.side22509,Group290.side22509_sound⟩
def t22510 : Card gx false := ⟨Group290.side22510,Group290.side22510_sound⟩
def t22511 : Card gx false := ⟨Group290.side22511,Group290.side22511_sound⟩
def t22512 : Card gx false := ⟨Group290.side22512,Group290.side22512_sound⟩
def t22513 : Card gx false := ⟨Group290.side22513,Group290.side22513_sound⟩
def t22514 : Card gx false := ⟨Group290.side22514,Group290.side22514_sound⟩
def t22515 : Card gx false := ⟨Group290.side22515,Group290.side22515_sound⟩
def t22516 : Card gx false := ⟨Group290.side22516,Group290.side22516_sound⟩
def t22517 : Card gx false := ⟨Group290.side22517,Group290.side22517_sound⟩
def t22518 : Card gx false := ⟨Group290.side22518,Group290.side22518_sound⟩
def t22519 : Card gx false := ⟨Group291.side22519,Group291.side22519_sound⟩
def t22520 : Card gx false := ⟨Group291.side22520,Group291.side22520_sound⟩
def t22521 : Card gy true := ⟨Group291.side22521,Group291.side22521_sound⟩
def t22522 : Card gy true := ⟨Group291.side22522,Group291.side22522_sound⟩
def t22523 : Card gy true := ⟨Group291.side22523,Group291.side22523_sound⟩
def t22524 : Card gy true := ⟨Group291.side22524,Group291.side22524_sound⟩
def t22525 : Card gx false := ⟨Group291.side22525,Group291.side22525_sound⟩
def t22526 : Card gx false := ⟨Group291.side22526,Group291.side22526_sound⟩
def t22527 : Card gx false := ⟨Group291.side22527,Group291.side22527_sound⟩
def t22528 : Card gx false := ⟨Group291.side22528,Group291.side22528_sound⟩
def t22529 : Card gx false := ⟨Group291.side22529,Group291.side22529_sound⟩
def t22530 : Card gx false := ⟨Group291.side22530,Group291.side22530_sound⟩
def t22531 : Card gx false := ⟨Group291.side22531,Group291.side22531_sound⟩
def t22532 : Card gx false := ⟨Group291.side22532,Group291.side22532_sound⟩
def t22533 : Card gx false := ⟨Group291.side22533,Group291.side22533_sound⟩
def t22534 : Card gx false := ⟨Group291.side22534,Group291.side22534_sound⟩
def t22535 : Card gx false := ⟨Group291.side22535,Group291.side22535_sound⟩
def t22536 : Card gx false := ⟨Group291.side22536,Group291.side22536_sound⟩
def t22537 : Card gx false := ⟨Group291.side22537,Group291.side22537_sound⟩
def t22538 : Card gx false := ⟨Group291.side22538,Group291.side22538_sound⟩
def t22539 : Card gy true := ⟨Group291.side22539,Group291.side22539_sound⟩
def t22540 : Card gy true := ⟨Group291.side22540,Group291.side22540_sound⟩
def t22541 : Card gy true := ⟨Group291.side22541,Group291.side22541_sound⟩
def t22542 : Card gy true := ⟨Group291.side22542,Group291.side22542_sound⟩
def t22543 : Card gy true := ⟨Group291.side22543,Group291.side22543_sound⟩
def t22544 : Card gy true := ⟨Group291.side22544,Group291.side22544_sound⟩
def t22545 : Card gy true := ⟨Group291.side22545,Group291.side22545_sound⟩
def t22546 : Card gx false := ⟨Group291.side22546,Group291.side22546_sound⟩
def t22547 : Card gx false := ⟨Group291.side22547,Group291.side22547_sound⟩
def t22548 : Card gx false := ⟨Group291.side22548,Group291.side22548_sound⟩
def t22549 : Card gx false := ⟨Group291.side22549,Group291.side22549_sound⟩
def t22550 : Card gy true := ⟨Group291.side22550,Group291.side22550_sound⟩
def t22551 : Card gy true := ⟨Group291.side22551,Group291.side22551_sound⟩
def t22552 : Card gx false := ⟨Group291.side22552,Group291.side22552_sound⟩
def t22553 : Card gx false := ⟨Group291.side22553,Group291.side22553_sound⟩
def t22554 : Card gx false := ⟨Group291.side22554,Group291.side22554_sound⟩
def t22555 : Card gx false := ⟨Group291.side22555,Group291.side22555_sound⟩
def t22556 : Card gx false := ⟨Group291.side22556,Group291.side22556_sound⟩
def t22557 : Card gx false := ⟨Group291.side22557,Group291.side22557_sound⟩
def t22558 : Card gx false := ⟨Group291.side22558,Group291.side22558_sound⟩
def t22559 : Card gx false := ⟨Group291.side22559,Group291.side22559_sound⟩
def t22560 : Card gx false := ⟨Group291.side22560,Group291.side22560_sound⟩
def t22561 : Card gx false := ⟨Group291.side22561,Group291.side22561_sound⟩
def t22562 : Card gx false := ⟨Group291.side22562,Group291.side22562_sound⟩
def t22563 : Card gx false := ⟨Group291.side22563,Group291.side22563_sound⟩
def t22564 : Card gy true := ⟨Group291.side22564,Group291.side22564_sound⟩
def t22565 : Card gx false := ⟨Group291.side22565,Group291.side22565_sound⟩
def t22566 : Card gx false := ⟨Group291.side22566,Group291.side22566_sound⟩
def t22567 : Card gy true := ⟨Group291.side22567,Group291.side22567_sound⟩
def t22568 : Card gy true := ⟨Group291.side22568,Group291.side22568_sound⟩
def t22569 : Card gy true := ⟨Group291.side22569,Group291.side22569_sound⟩
def t22570 : Card gy true := ⟨Group291.side22570,Group291.side22570_sound⟩
def t22571 : Card gx false := ⟨Group291.side22571,Group291.side22571_sound⟩
def t22572 : Card gx false := ⟨Group291.side22572,Group291.side22572_sound⟩
def t22573 : Card gx false := ⟨Group291.side22573,Group291.side22573_sound⟩
def t22574 : Card gx false := ⟨Group291.side22574,Group291.side22574_sound⟩
def t22575 : Card gx false := ⟨Group291.side22575,Group291.side22575_sound⟩
def t22576 : Card gx false := ⟨Group291.side22576,Group291.side22576_sound⟩
def t22577 : Card gx false := ⟨Group291.side22577,Group291.side22577_sound⟩
def t22578 : Card gx false := ⟨Group291.side22578,Group291.side22578_sound⟩
def t22579 : Card gx false := ⟨Group291.side22579,Group291.side22579_sound⟩
def t22580 : Card gx false := ⟨Group291.side22580,Group291.side22580_sound⟩
def t22581 : Card gx false := ⟨Group291.side22581,Group291.side22581_sound⟩
def t22582 : Card gx false := ⟨Group291.side22582,Group291.side22582_sound⟩
def t22583 : Card gx false := ⟨Group291.side22583,Group291.side22583_sound⟩
def t22584 : Card gx false := ⟨Group291.side22584,Group291.side22584_sound⟩
def t22585 : Card gy true := ⟨Group292.side22585,Group292.side22585_sound⟩
def t22586 : Card gx false := ⟨Group292.side22586,Group292.side22586_sound⟩
def t22587 : Card gy true := ⟨Group292.side22587,Group292.side22587_sound⟩
def t22588 : Card gx false := ⟨Group292.side22588,Group292.side22588_sound⟩
def t22589 : Card gx false := ⟨Group292.side22589,Group292.side22589_sound⟩
def t22590 : Card gx false := ⟨Group292.side22590,Group292.side22590_sound⟩
def t22591 : Card gx false := ⟨Group292.side22591,Group292.side22591_sound⟩
def t22592 : Card gx false := ⟨Group292.side22592,Group292.side22592_sound⟩
def t22593 : Card gx false := ⟨Group292.side22593,Group292.side22593_sound⟩
def t22594 : Card gx false := ⟨Group292.side22594,Group292.side22594_sound⟩
def t22595 : Card gx false := ⟨Group292.side22595,Group292.side22595_sound⟩
def t22596 : Card gy true := ⟨Group292.side22596,Group292.side22596_sound⟩
def t22597 : Card gy true := ⟨Group292.side22597,Group292.side22597_sound⟩
def t22598 : Card gx false := ⟨Group292.side22598,Group292.side22598_sound⟩
def t22599 : Card gx false := ⟨Group292.side22599,Group292.side22599_sound⟩
def t22600 : Card gx false := ⟨Group292.side22600,Group292.side22600_sound⟩
def t22601 : Card gy true := ⟨Group292.side22601,Group292.side22601_sound⟩
def t22602 : Card gy true := ⟨Group292.side22602,Group292.side22602_sound⟩
def t22603 : Card gy true := ⟨Group292.side22603,Group292.side22603_sound⟩
def t22604 : Card gx false := ⟨Group292.side22604,Group292.side22604_sound⟩
def t22605 : Card gx false := ⟨Group292.side22605,Group292.side22605_sound⟩
def t22606 : Card gx false := ⟨Group292.side22606,Group292.side22606_sound⟩
def t22607 : Card gx false := ⟨Group292.side22607,Group292.side22607_sound⟩
def t22608 : Card gx false := ⟨Group292.side22608,Group292.side22608_sound⟩
def t22609 : Card gx false := ⟨Group292.side22609,Group292.side22609_sound⟩
def t22610 : Card gx false := ⟨Group292.side22610,Group292.side22610_sound⟩
def t22611 : Card gx false := ⟨Group292.side22611,Group292.side22611_sound⟩
def t22612 : Card gx false := ⟨Group292.side22612,Group292.side22612_sound⟩
def t22613 : Card gx false := ⟨Group292.side22613,Group292.side22613_sound⟩
def t22614 : Card gx false := ⟨Group292.side22614,Group292.side22614_sound⟩
def t22615 : Card gx false := ⟨Group292.side22615,Group292.side22615_sound⟩
def t22616 : Card gx false := ⟨Group292.side22616,Group292.side22616_sound⟩
def t22617 : Card gx false := ⟨Group292.side22617,Group292.side22617_sound⟩
def t22618 : Card gx false := ⟨Group292.side22618,Group292.side22618_sound⟩
def t22619 : Card gx false := ⟨Group292.side22619,Group292.side22619_sound⟩
def t22620 : Card gx false := ⟨Group292.side22620,Group292.side22620_sound⟩
def t22621 : Card gx false := ⟨Group292.side22621,Group292.side22621_sound⟩
def t22622 : Card gx false := ⟨Group292.side22622,Group292.side22622_sound⟩
def t22623 : Card gx false := ⟨Group292.side22623,Group292.side22623_sound⟩
def t22624 : Card gx false := ⟨Group292.side22624,Group292.side22624_sound⟩
def t22625 : Card gx false := ⟨Group292.side22625,Group292.side22625_sound⟩
def t22626 : Card gx false := ⟨Group292.side22626,Group292.side22626_sound⟩
def t22627 : Card gx false := ⟨Group292.side22627,Group292.side22627_sound⟩
def t22628 : Card gx false := ⟨Group292.side22628,Group292.side22628_sound⟩
def t22629 : Card gx false := ⟨Group292.side22629,Group292.side22629_sound⟩
def t22630 : Card gx false := ⟨Group292.side22630,Group292.side22630_sound⟩
def t22631 : Card gx false := ⟨Group292.side22631,Group292.side22631_sound⟩
def t22632 : Card gx false := ⟨Group292.side22632,Group292.side22632_sound⟩
def t22633 : Card gx false := ⟨Group292.side22633,Group292.side22633_sound⟩
def t22634 : Card gx false := ⟨Group292.side22634,Group292.side22634_sound⟩
def t22635 : Card gx false := ⟨Group292.side22635,Group292.side22635_sound⟩
def t22636 : Card gx false := ⟨Group292.side22636,Group292.side22636_sound⟩
def t22637 : Card gx false := ⟨Group292.side22637,Group292.side22637_sound⟩
def t22638 : Card gx false := ⟨Group292.side22638,Group292.side22638_sound⟩
def t22639 : Card gy true := ⟨Group292.side22639,Group292.side22639_sound⟩
def t22640 : Card gy true := ⟨Group292.side22640,Group292.side22640_sound⟩
def t22641 : Card gx false := ⟨Group292.side22641,Group292.side22641_sound⟩
def t22642 : Card gx false := ⟨Group292.side22642,Group292.side22642_sound⟩
def t22643 : Card gx false := ⟨Group292.side22643,Group292.side22643_sound⟩
def t22644 : Card gy true := ⟨Group292.side22644,Group292.side22644_sound⟩
def t22645 : Card gy true := ⟨Group292.side22645,Group292.side22645_sound⟩
def t22646 : Card gy true := ⟨Group292.side22646,Group292.side22646_sound⟩
def t22647 : Card gy true := ⟨Group292.side22647,Group292.side22647_sound⟩
def t22648 : Card gy true := ⟨Group292.side22648,Group292.side22648_sound⟩
def t22649 : Card gy true := ⟨Group292.side22649,Group292.side22649_sound⟩
def t22650 : Card gx false := ⟨Group293.side22650,Group293.side22650_sound⟩
def t22651 : Card gx false := ⟨Group293.side22651,Group293.side22651_sound⟩
def t22652 : Card gx false := ⟨Group293.side22652,Group293.side22652_sound⟩
def t22653 : Card gx false := ⟨Group293.side22653,Group293.side22653_sound⟩
def t22654 : Card gx false := ⟨Group293.side22654,Group293.side22654_sound⟩
def t22655 : Card gx false := ⟨Group293.side22655,Group293.side22655_sound⟩
def t22656 : Card gx false := ⟨Group293.side22656,Group293.side22656_sound⟩
def t22657 : Card gx false := ⟨Group293.side22657,Group293.side22657_sound⟩
def t22658 : Card gx false := ⟨Group293.side22658,Group293.side22658_sound⟩
def t22659 : Card gx false := ⟨Group293.side22659,Group293.side22659_sound⟩
def t22660 : Card gx false := ⟨Group293.side22660,Group293.side22660_sound⟩
def t22661 : Card gx false := ⟨Group293.side22661,Group293.side22661_sound⟩
def t22662 : Card gx false := ⟨Group293.side22662,Group293.side22662_sound⟩
def t22663 : Card gx false := ⟨Group293.side22663,Group293.side22663_sound⟩
def t22664 : Card gx false := ⟨Group293.side22664,Group293.side22664_sound⟩
def t22665 : Card gx false := ⟨Group293.side22665,Group293.side22665_sound⟩
def t22666 : Card gx false := ⟨Group293.side22666,Group293.side22666_sound⟩
def t22667 : Card gy true := ⟨Group293.side22667,Group293.side22667_sound⟩
def t22668 : Card gy true := ⟨Group293.side22668,Group293.side22668_sound⟩
def t22669 : Card gy true := ⟨Group293.side22669,Group293.side22669_sound⟩
def t22670 : Card gy true := ⟨Group293.side22670,Group293.side22670_sound⟩
def t22671 : Card gy true := ⟨Group293.side22671,Group293.side22671_sound⟩
def t22672 : Card gy true := ⟨Group293.side22672,Group293.side22672_sound⟩
def t22673 : Card gx false := ⟨Group293.side22673,Group293.side22673_sound⟩
def t22674 : Card gy true := ⟨Group293.side22674,Group293.side22674_sound⟩
def t22675 : Card gy true := ⟨Group293.side22675,Group293.side22675_sound⟩
def t22676 : Card gx false := ⟨Group293.side22676,Group293.side22676_sound⟩
def t22677 : Card gx false := ⟨Group293.side22677,Group293.side22677_sound⟩
def t22678 : Card gx false := ⟨Group293.side22678,Group293.side22678_sound⟩
def t22679 : Card gx false := ⟨Group293.side22679,Group293.side22679_sound⟩
def t22680 : Card gx false := ⟨Group293.side22680,Group293.side22680_sound⟩
def t22681 : Card gx false := ⟨Group293.side22681,Group293.side22681_sound⟩
def t22682 : Card gy true := ⟨Group293.side22682,Group293.side22682_sound⟩
def t22683 : Card gy true := ⟨Group293.side22683,Group293.side22683_sound⟩
def t22684 : Card gy true := ⟨Group293.side22684,Group293.side22684_sound⟩
def t22685 : Card gy true := ⟨Group293.side22685,Group293.side22685_sound⟩
def t22686 : Card gx false := ⟨Group293.side22686,Group293.side22686_sound⟩
def t22687 : Card gx false := ⟨Group293.side22687,Group293.side22687_sound⟩
def t22688 : Card gx false := ⟨Group293.side22688,Group293.side22688_sound⟩
def t22689 : Card gx false := ⟨Group293.side22689,Group293.side22689_sound⟩
def t22690 : Card gy true := ⟨Group293.side22690,Group293.side22690_sound⟩
def t22691 : Card gy true := ⟨Group293.side22691,Group293.side22691_sound⟩
def t22692 : Card gy true := ⟨Group293.side22692,Group293.side22692_sound⟩
def t22693 : Card gy true := ⟨Group293.side22693,Group293.side22693_sound⟩
def t22694 : Card gy true := ⟨Group293.side22694,Group293.side22694_sound⟩
def t22695 : Card gy true := ⟨Group293.side22695,Group293.side22695_sound⟩
def t22696 : Card gy true := ⟨Group293.side22696,Group293.side22696_sound⟩
def t22697 : Card gy true := ⟨Group293.side22697,Group293.side22697_sound⟩
def t22698 : Card gx false := ⟨Group293.side22698,Group293.side22698_sound⟩
def t22699 : Card gy true := ⟨Group293.side22699,Group293.side22699_sound⟩
def t22700 : Card gy true := ⟨Group293.side22700,Group293.side22700_sound⟩
def t22701 : Card gy true := ⟨Group293.side22701,Group293.side22701_sound⟩
def t22702 : Card gy true := ⟨Group293.side22702,Group293.side22702_sound⟩
def t22703 : Card gy true := ⟨Group293.side22703,Group293.side22703_sound⟩
def t22704 : Card gy true := ⟨Group293.side22704,Group293.side22704_sound⟩
def t22705 : Card gx false := ⟨Group293.side22705,Group293.side22705_sound⟩
def t22706 : Card gx false := ⟨Group293.side22706,Group293.side22706_sound⟩
def t22707 : Card gx false := ⟨Group293.side22707,Group293.side22707_sound⟩
def t22708 : Card gy true := ⟨Group293.side22708,Group293.side22708_sound⟩
def t22709 : Card gy true := ⟨Group293.side22709,Group293.side22709_sound⟩
def t22710 : Card gy true := ⟨Group293.side22710,Group293.side22710_sound⟩
def t22711 : Card gy true := ⟨Group293.side22711,Group293.side22711_sound⟩
def t22712 : Card gy true := ⟨Group293.side22712,Group293.side22712_sound⟩
def t22713 : Card gy true := ⟨Group293.side22713,Group293.side22713_sound⟩
def t22714 : Card gy true := ⟨Group293.side22714,Group293.side22714_sound⟩
def t22715 : Card gy true := ⟨Group293.side22715,Group293.side22715_sound⟩
def t22716 : Card gx false := ⟨Group293.side22716,Group293.side22716_sound⟩
def t22717 : Card gx false := ⟨Group294.side22717,Group294.side22717_sound⟩
def t22718 : Card gx false := ⟨Group294.side22718,Group294.side22718_sound⟩
def t22719 : Card gx false := ⟨Group294.side22719,Group294.side22719_sound⟩
def t22720 : Card gx false := ⟨Group294.side22720,Group294.side22720_sound⟩
def t22721 : Card gx false := ⟨Group294.side22721,Group294.side22721_sound⟩
def t22722 : Card gx false := ⟨Group294.side22722,Group294.side22722_sound⟩
def t22723 : Card gx false := ⟨Group294.side22723,Group294.side22723_sound⟩
def t22724 : Card gx false := ⟨Group294.side22724,Group294.side22724_sound⟩
def t22725 : Card gx false := ⟨Group294.side22725,Group294.side22725_sound⟩
def t22726 : Card gx false := ⟨Group294.side22726,Group294.side22726_sound⟩
def t22727 : Card gx false := ⟨Group294.side22727,Group294.side22727_sound⟩
def t22728 : Card gx false := ⟨Group294.side22728,Group294.side22728_sound⟩
def t22729 : Card gx false := ⟨Group294.side22729,Group294.side22729_sound⟩
def t22730 : Card gx false := ⟨Group294.side22730,Group294.side22730_sound⟩
def t22731 : Card gx false := ⟨Group294.side22731,Group294.side22731_sound⟩
def t22732 : Card gx false := ⟨Group294.side22732,Group294.side22732_sound⟩
def t22733 : Card gx false := ⟨Group294.side22733,Group294.side22733_sound⟩
def t22734 : Card gx false := ⟨Group294.side22734,Group294.side22734_sound⟩
def t22735 : Card gx false := ⟨Group294.side22735,Group294.side22735_sound⟩
def t22736 : Card gx false := ⟨Group294.side22736,Group294.side22736_sound⟩
def t22737 : Card gy true := ⟨Group294.side22737,Group294.side22737_sound⟩
def t22738 : Card gx false := ⟨Group294.side22738,Group294.side22738_sound⟩
def t22739 : Card gy true := ⟨Group294.side22739,Group294.side22739_sound⟩
def t22740 : Card gx false := ⟨Group294.side22740,Group294.side22740_sound⟩
def t22741 : Card gx false := ⟨Group294.side22741,Group294.side22741_sound⟩
def t22742 : Card gx false := ⟨Group294.side22742,Group294.side22742_sound⟩
def t22743 : Card gx false := ⟨Group294.side22743,Group294.side22743_sound⟩
def t22744 : Card gx false := ⟨Group294.side22744,Group294.side22744_sound⟩
def t22745 : Card gx false := ⟨Group294.side22745,Group294.side22745_sound⟩
def t22746 : Card gx false := ⟨Group294.side22746,Group294.side22746_sound⟩
def t22747 : Card gx false := ⟨Group294.side22747,Group294.side22747_sound⟩
def t22748 : Card gx false := ⟨Group294.side22748,Group294.side22748_sound⟩
def t22749 : Card gx false := ⟨Group294.side22749,Group294.side22749_sound⟩
def t22750 : Card gx false := ⟨Group294.side22750,Group294.side22750_sound⟩
def t22751 : Card gx false := ⟨Group294.side22751,Group294.side22751_sound⟩
def t22752 : Card gx false := ⟨Group294.side22752,Group294.side22752_sound⟩
def t22753 : Card gx false := ⟨Group294.side22753,Group294.side22753_sound⟩
def t22754 : Card gx false := ⟨Group294.side22754,Group294.side22754_sound⟩
def t22755 : Card gx false := ⟨Group294.side22755,Group294.side22755_sound⟩
def t22756 : Card gx false := ⟨Group294.side22756,Group294.side22756_sound⟩
def t22757 : Card gx false := ⟨Group294.side22757,Group294.side22757_sound⟩
def t22758 : Card gx false := ⟨Group294.side22758,Group294.side22758_sound⟩
def t22759 : Card gx false := ⟨Group294.side22759,Group294.side22759_sound⟩
def t22760 : Card gx false := ⟨Group294.side22760,Group294.side22760_sound⟩
def t22761 : Card gx false := ⟨Group294.side22761,Group294.side22761_sound⟩
def t22762 : Card gx false := ⟨Group294.side22762,Group294.side22762_sound⟩
def t22763 : Card gx false := ⟨Group294.side22763,Group294.side22763_sound⟩
def t22764 : Card gx false := ⟨Group294.side22764,Group294.side22764_sound⟩
def t22765 : Card gy true := ⟨Group294.side22765,Group294.side22765_sound⟩
def t22766 : Card gy true := ⟨Group294.side22766,Group294.side22766_sound⟩
def t22767 : Card gy true := ⟨Group294.side22767,Group294.side22767_sound⟩
def t22768 : Card gy true := ⟨Group294.side22768,Group294.side22768_sound⟩
def t22769 : Card gx false := ⟨Group294.side22769,Group294.side22769_sound⟩
def t22770 : Card gx false := ⟨Group294.side22770,Group294.side22770_sound⟩
def t22771 : Card gy true := ⟨Group294.side22771,Group294.side22771_sound⟩
def t22772 : Card gy true := ⟨Group294.side22772,Group294.side22772_sound⟩
def t22773 : Card gx false := ⟨Group294.side22773,Group294.side22773_sound⟩
def t22774 : Card gx false := ⟨Group294.side22774,Group294.side22774_sound⟩
def t22775 : Card gx false := ⟨Group294.side22775,Group294.side22775_sound⟩
def t22776 : Card gx false := ⟨Group294.side22776,Group294.side22776_sound⟩
def t22777 : Card gx false := ⟨Group294.side22777,Group294.side22777_sound⟩
def t22778 : Card gx false := ⟨Group294.side22778,Group294.side22778_sound⟩
def t22779 : Card gx false := ⟨Group294.side22779,Group294.side22779_sound⟩
def t22780 : Card gx false := ⟨Group294.side22780,Group294.side22780_sound⟩
def t22781 : Card gx false := ⟨Group294.side22781,Group294.side22781_sound⟩
def t22782 : Card gx false := ⟨Group294.side22782,Group294.side22782_sound⟩
def t22783 : Card gy true := ⟨Group294.side22783,Group294.side22783_sound⟩
def t22784 : Card gy true := ⟨Group294.side22784,Group294.side22784_sound⟩
def t22785 : Card gx false := ⟨Group294.side22785,Group294.side22785_sound⟩
def t22786 : Card gx false := ⟨Group294.side22786,Group294.side22786_sound⟩
def t22787 : Card gx false := ⟨Group294.side22787,Group294.side22787_sound⟩
def t22788 : Card gx false := ⟨Group294.side22788,Group294.side22788_sound⟩
def t22789 : Card gx false := ⟨Group294.side22789,Group294.side22789_sound⟩
def t22790 : Card gx false := ⟨Group294.side22790,Group294.side22790_sound⟩
def t22791 : Card gx false := ⟨Group294.side22791,Group294.side22791_sound⟩
def t22792 : Card gx false := ⟨Group294.side22792,Group294.side22792_sound⟩
def t22793 : Card gx false := ⟨Group294.side22793,Group294.side22793_sound⟩
def t22794 : Card gx false := ⟨Group294.side22794,Group294.side22794_sound⟩
def t22795 : Card gx false := ⟨Group294.side22795,Group294.side22795_sound⟩
def t22796 : Card gx false := ⟨Group294.side22796,Group294.side22796_sound⟩
def t22797 : Card gx false := ⟨Group294.side22797,Group294.side22797_sound⟩
def t22798 : Card gx false := ⟨Group294.side22798,Group294.side22798_sound⟩
def t22799 : Card gx false := ⟨Group294.side22799,Group294.side22799_sound⟩
def t22800 : Card gx false := ⟨Group294.side22800,Group294.side22800_sound⟩
def t22801 : Card gx false := ⟨Group294.side22801,Group294.side22801_sound⟩
def t22802 : Card gx false := ⟨Group294.side22802,Group294.side22802_sound⟩
def t22803 : Card gx false := ⟨Group294.side22803,Group294.side22803_sound⟩
def t22804 : Card gx false := ⟨Group294.side22804,Group294.side22804_sound⟩
def t22805 : Card gx false := ⟨Group294.side22805,Group294.side22805_sound⟩
def t22806 : Card gx false := ⟨Group294.side22806,Group294.side22806_sound⟩
def t22807 : Card gx false := ⟨Group294.side22807,Group294.side22807_sound⟩
def t22808 : Card gx false := ⟨Group294.side22808,Group294.side22808_sound⟩
def t22809 : Card gx false := ⟨Group294.side22809,Group294.side22809_sound⟩
def t22810 : Card gx false := ⟨Group294.side22810,Group294.side22810_sound⟩
def t22811 : Card gx false := ⟨Group294.side22811,Group294.side22811_sound⟩
def t22812 : Card gx false := ⟨Group295.side22812,Group295.side22812_sound⟩
def t22813 : Card gy true := ⟨Group295.side22813,Group295.side22813_sound⟩
def t22814 : Card gy true := ⟨Group295.side22814,Group295.side22814_sound⟩
def t22815 : Card gx false := ⟨Group295.side22815,Group295.side22815_sound⟩
def t22816 : Card gx false := ⟨Group295.side22816,Group295.side22816_sound⟩
def t22817 : Card gx false := ⟨Group295.side22817,Group295.side22817_sound⟩
def t22818 : Card gx false := ⟨Group295.side22818,Group295.side22818_sound⟩
def t22819 : Card gx false := ⟨Group295.side22819,Group295.side22819_sound⟩
def t22820 : Card gy true := ⟨Group295.side22820,Group295.side22820_sound⟩
def t22821 : Card gy true := ⟨Group295.side22821,Group295.side22821_sound⟩
def t22822 : Card gx false := ⟨Group295.side22822,Group295.side22822_sound⟩
def t22823 : Card gx false := ⟨Group295.side22823,Group295.side22823_sound⟩
def t22824 : Card gx false := ⟨Group295.side22824,Group295.side22824_sound⟩
def t22825 : Card gx false := ⟨Group295.side22825,Group295.side22825_sound⟩
def t22826 : Card gx false := ⟨Group295.side22826,Group295.side22826_sound⟩
def t22827 : Card gx false := ⟨Group295.side22827,Group295.side22827_sound⟩
def t22828 : Card gx false := ⟨Group295.side22828,Group295.side22828_sound⟩
def t22829 : Card gx false := ⟨Group295.side22829,Group295.side22829_sound⟩
def t22830 : Card gx false := ⟨Group295.side22830,Group295.side22830_sound⟩
def t22831 : Card gx false := ⟨Group295.side22831,Group295.side22831_sound⟩
def t22832 : Card gx false := ⟨Group295.side22832,Group295.side22832_sound⟩
def t22833 : Card gx false := ⟨Group295.side22833,Group295.side22833_sound⟩
def t22834 : Card gx false := ⟨Group295.side22834,Group295.side22834_sound⟩
def t22835 : Card gx false := ⟨Group295.side22835,Group295.side22835_sound⟩
def t22836 : Card gx false := ⟨Group295.side22836,Group295.side22836_sound⟩
def t22837 : Card gx false := ⟨Group295.side22837,Group295.side22837_sound⟩
def t22838 : Card gx false := ⟨Group295.side22838,Group295.side22838_sound⟩
def t22839 : Card gx false := ⟨Group295.side22839,Group295.side22839_sound⟩
def t22840 : Card gx false := ⟨Group295.side22840,Group295.side22840_sound⟩
def t22841 : Card gx false := ⟨Group295.side22841,Group295.side22841_sound⟩
def t22842 : Card gx false := ⟨Group295.side22842,Group295.side22842_sound⟩
def t22843 : Card gx false := ⟨Group295.side22843,Group295.side22843_sound⟩
def t22844 : Card gx false := ⟨Group295.side22844,Group295.side22844_sound⟩
def t22845 : Card gx false := ⟨Group295.side22845,Group295.side22845_sound⟩
def t22846 : Card gx false := ⟨Group295.side22846,Group295.side22846_sound⟩
def t22847 : Card gx false := ⟨Group295.side22847,Group295.side22847_sound⟩
def t22848 : Card gx false := ⟨Group295.side22848,Group295.side22848_sound⟩
def t22849 : Card gx false := ⟨Group295.side22849,Group295.side22849_sound⟩
def t22850 : Card gx false := ⟨Group295.side22850,Group295.side22850_sound⟩
def t22851 : Card gx false := ⟨Group295.side22851,Group295.side22851_sound⟩
def t22852 : Card gx false := ⟨Group295.side22852,Group295.side22852_sound⟩
def t22853 : Card gx false := ⟨Group295.side22853,Group295.side22853_sound⟩
def t22854 : Card gx false := ⟨Group295.side22854,Group295.side22854_sound⟩
def t22855 : Card gx false := ⟨Group295.side22855,Group295.side22855_sound⟩
def t22856 : Card gx false := ⟨Group295.side22856,Group295.side22856_sound⟩
def t22857 : Card gx false := ⟨Group295.side22857,Group295.side22857_sound⟩
def t22858 : Card gx false := ⟨Group295.side22858,Group295.side22858_sound⟩
def t22859 : Card gx false := ⟨Group295.side22859,Group295.side22859_sound⟩
def t22860 : Card gx false := ⟨Group295.side22860,Group295.side22860_sound⟩
def t22861 : Card gx false := ⟨Group295.side22861,Group295.side22861_sound⟩
def t22862 : Card gx false := ⟨Group295.side22862,Group295.side22862_sound⟩
def t22863 : Card gx false := ⟨Group295.side22863,Group295.side22863_sound⟩
def t22864 : Card gx false := ⟨Group295.side22864,Group295.side22864_sound⟩
def t22865 : Card gx false := ⟨Group295.side22865,Group295.side22865_sound⟩
def t22866 : Card gx false := ⟨Group295.side22866,Group295.side22866_sound⟩
def t22867 : Card gx false := ⟨Group295.side22867,Group295.side22867_sound⟩
def t22868 : Card gx false := ⟨Group295.side22868,Group295.side22868_sound⟩
def t22869 : Card gx false := ⟨Group295.side22869,Group295.side22869_sound⟩
def t22870 : Card gx false := ⟨Group295.side22870,Group295.side22870_sound⟩
def t22871 : Card gx false := ⟨Group295.side22871,Group295.side22871_sound⟩
def t22872 : Card gx false := ⟨Group295.side22872,Group295.side22872_sound⟩
def t22873 : Card gx false := ⟨Group295.side22873,Group295.side22873_sound⟩
def t22874 : Card gx false := ⟨Group295.side22874,Group295.side22874_sound⟩
def t22875 : Card gx false := ⟨Group295.side22875,Group295.side22875_sound⟩
def t22876 : Card gx false := ⟨Group295.side22876,Group295.side22876_sound⟩
def t22877 : Card gx false := ⟨Group295.side22877,Group295.side22877_sound⟩
def t22878 : Card gy true := ⟨Group295.side22878,Group295.side22878_sound⟩
def t22879 : Card gy true := ⟨Group295.side22879,Group295.side22879_sound⟩
def t22880 : Card gx false := ⟨Group295.side22880,Group295.side22880_sound⟩
def t22881 : Card gx false := ⟨Group295.side22881,Group295.side22881_sound⟩
def t22882 : Card gy true := ⟨Group295.side22882,Group295.side22882_sound⟩
def t22883 : Card gy true := ⟨Group295.side22883,Group295.side22883_sound⟩
def t22884 : Card gy true := ⟨Group295.side22884,Group295.side22884_sound⟩
def t22885 : Card gy true := ⟨Group295.side22885,Group295.side22885_sound⟩
def t22886 : Card gx false := ⟨Group295.side22886,Group295.side22886_sound⟩
def t22887 : Card gx false := ⟨Group295.side22887,Group295.side22887_sound⟩
def t22888 : Card gx false := ⟨Group295.side22888,Group295.side22888_sound⟩
def t22889 : Card gx false := ⟨Group295.side22889,Group295.side22889_sound⟩
def t22890 : Card gx false := ⟨Group295.side22890,Group295.side22890_sound⟩
def t22891 : Card gx false := ⟨Group296.side22891,Group296.side22891_sound⟩
def t22892 : Card gx false := ⟨Group296.side22892,Group296.side22892_sound⟩
def t22893 : Card gx false := ⟨Group296.side22893,Group296.side22893_sound⟩
def t22894 : Card gx false := ⟨Group296.side22894,Group296.side22894_sound⟩
def t22895 : Card gx false := ⟨Group296.side22895,Group296.side22895_sound⟩
def t22896 : Card gx false := ⟨Group296.side22896,Group296.side22896_sound⟩
def t22897 : Card gx false := ⟨Group296.side22897,Group296.side22897_sound⟩
def t22898 : Card gx false := ⟨Group296.side22898,Group296.side22898_sound⟩
def t22899 : Card gy true := ⟨Group296.side22899,Group296.side22899_sound⟩
def t22900 : Card gy true := ⟨Group296.side22900,Group296.side22900_sound⟩
def t22901 : Card gy true := ⟨Group296.side22901,Group296.side22901_sound⟩
def t22902 : Card gy true := ⟨Group296.side22902,Group296.side22902_sound⟩
def t22903 : Card gy true := ⟨Group296.side22903,Group296.side22903_sound⟩
def t22904 : Card gy true := ⟨Group296.side22904,Group296.side22904_sound⟩
def t22905 : Card gx false := ⟨Group296.side22905,Group296.side22905_sound⟩
def t22906 : Card gx false := ⟨Group296.side22906,Group296.side22906_sound⟩
def t22907 : Card gx false := ⟨Group296.side22907,Group296.side22907_sound⟩
def t22908 : Card gx false := ⟨Group296.side22908,Group296.side22908_sound⟩
def t22909 : Card gx false := ⟨Group296.side22909,Group296.side22909_sound⟩
def t22910 : Card gx false := ⟨Group296.side22910,Group296.side22910_sound⟩
def t22911 : Card gx false := ⟨Group296.side22911,Group296.side22911_sound⟩
def t22912 : Card gx false := ⟨Group296.side22912,Group296.side22912_sound⟩
def t22913 : Card gx false := ⟨Group296.side22913,Group296.side22913_sound⟩
def t22914 : Card gx false := ⟨Group296.side22914,Group296.side22914_sound⟩
def t22915 : Card gx false := ⟨Group296.side22915,Group296.side22915_sound⟩
def t22916 : Card gx false := ⟨Group296.side22916,Group296.side22916_sound⟩
def t22917 : Card gy true := ⟨Group296.side22917,Group296.side22917_sound⟩
def t22918 : Card gy true := ⟨Group296.side22918,Group296.side22918_sound⟩
def t22919 : Card gx false := ⟨Group296.side22919,Group296.side22919_sound⟩
def t22920 : Card gx false := ⟨Group296.side22920,Group296.side22920_sound⟩
def t22921 : Card gx false := ⟨Group296.side22921,Group296.side22921_sound⟩
def t22922 : Card gx false := ⟨Group296.side22922,Group296.side22922_sound⟩
def t22923 : Card gx false := ⟨Group296.side22923,Group296.side22923_sound⟩
def t22924 : Card gx false := ⟨Group296.side22924,Group296.side22924_sound⟩
def t22925 : Card gx false := ⟨Group296.side22925,Group296.side22925_sound⟩
def t22926 : Card gx false := ⟨Group296.side22926,Group296.side22926_sound⟩
def t22927 : Card gx false := ⟨Group296.side22927,Group296.side22927_sound⟩
def t22928 : Card gx false := ⟨Group296.side22928,Group296.side22928_sound⟩
def t22929 : Card gx false := ⟨Group296.side22929,Group296.side22929_sound⟩
def t22930 : Card gx false := ⟨Group296.side22930,Group296.side22930_sound⟩
def t22931 : Card gx false := ⟨Group296.side22931,Group296.side22931_sound⟩
def t22932 : Card gx false := ⟨Group296.side22932,Group296.side22932_sound⟩
def t22933 : Card gx false := ⟨Group296.side22933,Group296.side22933_sound⟩
def t22934 : Card gx false := ⟨Group296.side22934,Group296.side22934_sound⟩
def t22935 : Card gx false := ⟨Group296.side22935,Group296.side22935_sound⟩
def t22936 : Card gx false := ⟨Group296.side22936,Group296.side22936_sound⟩
def t22937 : Card gx false := ⟨Group296.side22937,Group296.side22937_sound⟩
def t22938 : Card gx false := ⟨Group296.side22938,Group296.side22938_sound⟩
def t22939 : Card gx false := ⟨Group296.side22939,Group296.side22939_sound⟩
def t22940 : Card gx false := ⟨Group296.side22940,Group296.side22940_sound⟩
def t22941 : Card gx false := ⟨Group296.side22941,Group296.side22941_sound⟩
def t22942 : Card gx false := ⟨Group296.side22942,Group296.side22942_sound⟩
def t22943 : Card gx false := ⟨Group296.side22943,Group296.side22943_sound⟩
def t22944 : Card gx false := ⟨Group296.side22944,Group296.side22944_sound⟩
def t22945 : Card gx false := ⟨Group296.side22945,Group296.side22945_sound⟩
def t22946 : Card gx false := ⟨Group296.side22946,Group296.side22946_sound⟩
def t22947 : Card gx false := ⟨Group296.side22947,Group296.side22947_sound⟩
def t22948 : Card gx false := ⟨Group296.side22948,Group296.side22948_sound⟩
def t22949 : Card gx false := ⟨Group296.side22949,Group296.side22949_sound⟩
def t22950 : Card gx false := ⟨Group296.side22950,Group296.side22950_sound⟩
def t22951 : Card gx false := ⟨Group296.side22951,Group296.side22951_sound⟩
def t22952 : Card gx false := ⟨Group296.side22952,Group296.side22952_sound⟩
def t22953 : Card gx false := ⟨Group296.side22953,Group296.side22953_sound⟩
def t22954 : Card gx false := ⟨Group296.side22954,Group296.side22954_sound⟩
def t22955 : Card gx false := ⟨Group296.side22955,Group296.side22955_sound⟩
def t22956 : Card gx false := ⟨Group296.side22956,Group296.side22956_sound⟩
def t22957 : Card gx false := ⟨Group296.side22957,Group296.side22957_sound⟩
def t22958 : Card gy true := ⟨Group296.side22958,Group296.side22958_sound⟩
def t22959 : Card gy true := ⟨Group296.side22959,Group296.side22959_sound⟩
def t22960 : Card gy true := ⟨Group296.side22960,Group296.side22960_sound⟩
def t22961 : Card gy true := ⟨Group296.side22961,Group296.side22961_sound⟩
def t22962 : Card gx false := ⟨Group296.side22962,Group296.side22962_sound⟩
def t22963 : Card gx false := ⟨Group296.side22963,Group296.side22963_sound⟩
def t22964 : Card gx false := ⟨Group296.side22964,Group296.side22964_sound⟩
def t22965 : Card gx false := ⟨Group296.side22965,Group296.side22965_sound⟩
def t22966 : Card gx false := ⟨Group296.side22966,Group296.side22966_sound⟩
def t22967 : Card gy true := ⟨Group296.side22967,Group296.side22967_sound⟩
def t22968 : Card gy true := ⟨Group296.side22968,Group296.side22968_sound⟩
def t22969 : Card gy true := ⟨Group296.side22969,Group296.side22969_sound⟩
def t22970 : Card gy true := ⟨Group297.side22970,Group297.side22970_sound⟩
def t22971 : Card gx false := ⟨Group297.side22971,Group297.side22971_sound⟩
def t22972 : Card gx false := ⟨Group297.side22972,Group297.side22972_sound⟩
def t22973 : Card gx false := ⟨Group297.side22973,Group297.side22973_sound⟩
def t22974 : Card gx false := ⟨Group297.side22974,Group297.side22974_sound⟩
def t22975 : Card gx false := ⟨Group297.side22975,Group297.side22975_sound⟩
def t22976 : Card gx false := ⟨Group297.side22976,Group297.side22976_sound⟩
def t22977 : Card gx false := ⟨Group297.side22977,Group297.side22977_sound⟩
def t22978 : Card gx false := ⟨Group297.side22978,Group297.side22978_sound⟩
def t22979 : Card gx false := ⟨Group297.side22979,Group297.side22979_sound⟩
def t22980 : Card gx false := ⟨Group297.side22980,Group297.side22980_sound⟩
def t22981 : Card gx false := ⟨Group297.side22981,Group297.side22981_sound⟩
def t22982 : Card gx false := ⟨Group297.side22982,Group297.side22982_sound⟩
def t22983 : Card gx false := ⟨Group297.side22983,Group297.side22983_sound⟩
def t22984 : Card gx false := ⟨Group297.side22984,Group297.side22984_sound⟩
def t22985 : Card gx false := ⟨Group297.side22985,Group297.side22985_sound⟩
def t22986 : Card gx false := ⟨Group297.side22986,Group297.side22986_sound⟩
def t22987 : Card gx false := ⟨Group297.side22987,Group297.side22987_sound⟩
def t22988 : Card gx false := ⟨Group297.side22988,Group297.side22988_sound⟩
def t22989 : Card gx false := ⟨Group297.side22989,Group297.side22989_sound⟩
def t22990 : Card gy true := ⟨Group297.side22990,Group297.side22990_sound⟩
def t22991 : Card gy true := ⟨Group297.side22991,Group297.side22991_sound⟩
def t22992 : Card gx false := ⟨Group297.side22992,Group297.side22992_sound⟩
def t22993 : Card gx false := ⟨Group297.side22993,Group297.side22993_sound⟩
def t22994 : Card gx false := ⟨Group297.side22994,Group297.side22994_sound⟩
def t22995 : Card gy true := ⟨Group297.side22995,Group297.side22995_sound⟩
def t22996 : Card gy true := ⟨Group297.side22996,Group297.side22996_sound⟩
def t22997 : Card gx false := ⟨Group297.side22997,Group297.side22997_sound⟩
def t22998 : Card gx false := ⟨Group297.side22998,Group297.side22998_sound⟩
def t22999 : Card gx false := ⟨Group297.side22999,Group297.side22999_sound⟩
def t23000 : Card gx false := ⟨Group297.side23000,Group297.side23000_sound⟩
def t23001 : Card gx false := ⟨Group297.side23001,Group297.side23001_sound⟩
def t23002 : Card gx false := ⟨Group297.side23002,Group297.side23002_sound⟩
def t23003 : Card gx false := ⟨Group297.side23003,Group297.side23003_sound⟩
def t23004 : Card gx false := ⟨Group297.side23004,Group297.side23004_sound⟩
def t23005 : Card gx false := ⟨Group297.side23005,Group297.side23005_sound⟩
def t23006 : Card gx false := ⟨Group297.side23006,Group297.side23006_sound⟩
def t23007 : Card gx false := ⟨Group297.side23007,Group297.side23007_sound⟩
def t23008 : Card gx false := ⟨Group297.side23008,Group297.side23008_sound⟩
def t23009 : Card gy true := ⟨Group297.side23009,Group297.side23009_sound⟩
def t23010 : Card gy true := ⟨Group297.side23010,Group297.side23010_sound⟩
def t23011 : Card gy true := ⟨Group297.side23011,Group297.side23011_sound⟩
def t23012 : Card gy true := ⟨Group297.side23012,Group297.side23012_sound⟩
def t23013 : Card gy true := ⟨Group297.side23013,Group297.side23013_sound⟩
def t23014 : Card gy true := ⟨Group297.side23014,Group297.side23014_sound⟩
def t23015 : Card gy true := ⟨Group297.side23015,Group297.side23015_sound⟩
def t23016 : Card gy true := ⟨Group297.side23016,Group297.side23016_sound⟩
def t23017 : Card gy true := ⟨Group297.side23017,Group297.side23017_sound⟩
def t23018 : Card gy true := ⟨Group297.side23018,Group297.side23018_sound⟩
def t23019 : Card gy true := ⟨Group297.side23019,Group297.side23019_sound⟩
def t23020 : Card gy true := ⟨Group297.side23020,Group297.side23020_sound⟩
def t23021 : Card gy true := ⟨Group297.side23021,Group297.side23021_sound⟩
def t23022 : Card gy true := ⟨Group297.side23022,Group297.side23022_sound⟩
def t23023 : Card gy true := ⟨Group297.side23023,Group297.side23023_sound⟩
def t23024 : Card gy true := ⟨Group297.side23024,Group297.side23024_sound⟩
def t23025 : Card gy true := ⟨Group297.side23025,Group297.side23025_sound⟩
def t23026 : Card gy true := ⟨Group297.side23026,Group297.side23026_sound⟩
def t23027 : Card gy true := ⟨Group297.side23027,Group297.side23027_sound⟩
def t23028 : Card gy true := ⟨Group297.side23028,Group297.side23028_sound⟩
def t23029 : Card gy true := ⟨Group297.side23029,Group297.side23029_sound⟩
def t23030 : Card gy true := ⟨Group297.side23030,Group297.side23030_sound⟩
def t23031 : Card gy true := ⟨Group297.side23031,Group297.side23031_sound⟩
def t23032 : Card gy true := ⟨Group297.side23032,Group297.side23032_sound⟩
def t23033 : Card gy true := ⟨Group297.side23033,Group297.side23033_sound⟩
def t23034 : Card gy true := ⟨Group297.side23034,Group297.side23034_sound⟩
def t23035 : Card gy true := ⟨Group297.side23035,Group297.side23035_sound⟩
def t23036 : Card gy true := ⟨Group297.side23036,Group297.side23036_sound⟩
def t23037 : Card gy true := ⟨Group297.side23037,Group297.side23037_sound⟩
def t23038 : Card gy true := ⟨Group297.side23038,Group297.side23038_sound⟩
def t23039 : Card gy true := ⟨Group297.side23039,Group297.side23039_sound⟩
def t23040 : Card gy true := ⟨Group297.side23040,Group297.side23040_sound⟩
def t23041 : Card gy true := ⟨Group297.side23041,Group297.side23041_sound⟩
def t23042 : Card gy true := ⟨Group297.side23042,Group297.side23042_sound⟩
def t23043 : Card gy true := ⟨Group297.side23043,Group297.side23043_sound⟩
def t23044 : Card gx false := ⟨Group297.side23044,Group297.side23044_sound⟩
def t23045 : Card gx false := ⟨Group297.side23045,Group297.side23045_sound⟩
def t23046 : Card gx false := ⟨Group297.side23046,Group297.side23046_sound⟩
def t23047 : Card gx false := ⟨Group297.side23047,Group297.side23047_sound⟩
def t23048 : Card gx false := ⟨Group297.side23048,Group297.side23048_sound⟩
def t23049 : Card gy true := ⟨Group297.side23049,Group297.side23049_sound⟩
def t23050 : Card gy true := ⟨Group297.side23050,Group297.side23050_sound⟩
def t23051 : Card gy true := ⟨Group297.side23051,Group297.side23051_sound⟩
def t23052 : Card gy true := ⟨Group297.side23052,Group297.side23052_sound⟩
def t23053 : Card gy true := ⟨Group297.side23053,Group297.side23053_sound⟩
def t23054 : Card gy true := ⟨Group297.side23054,Group297.side23054_sound⟩
def t23055 : Card gy true := ⟨Group297.side23055,Group297.side23055_sound⟩
def t23056 : Card gx false := ⟨Group297.side23056,Group297.side23056_sound⟩
def t23057 : Card gx false := ⟨Group297.side23057,Group297.side23057_sound⟩
def t23058 : Card gx false := ⟨Group297.side23058,Group297.side23058_sound⟩
def t23059 : Card gx false := ⟨Group297.side23059,Group297.side23059_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t22221 t22222)
(.stop 95 t22223 t22222))
(.left false 125000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t22221 t22224)
(.stop 95 t22221 t22225))
(.right false 283125000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t22226 t22224)
(.stop 95 t22227 t22224))
(.right true 176250000000000000000000000
(.stop 95 t22223 t22229)
(.left false 187500000000000000000000000
(.stop 95 t22226 t22228)
(.stop 127 t22227 t22228))))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22230 t22231)
(.left true 176250000000000000000000000
(.stop 63 t22234 t22233)
(.stop 95 t22232 t22233)))
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t22236 t22231)
(.stop 95 t22235 t22231))
(.left true 176250000000000000000000000
(.stop 95 t22236 t22233)
(.left false 437500000000000000000000000
(.stop 95 t22237 t22233)
(.stop 159 t22238 t22233)))))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22234 t22224)
(.left false 312500000000000000000000000
(.stop 127 t22239 t22224)
(.right true 176250000000000000000000000
(.stop 95 t22240 t22242)
(.stop 95 t22240 t22241))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22234 t22229)
(.stop 159 t22234 t22228))
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22239 t22229)
(.stop 95 t22240 t22229))
(.left false 312500000000000000000000000
(.stop 127 t22239 t22228)
(.stop 127 t22240 t22228)))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t22246 t22224)
(.stop 95 t22245 t22224))
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22237 t22242)
(.stop 95 t22238 t22242))
(.left false 437500000000000000000000000
(.stop 127 t22237 t22241)
(.right false 235937500000000000000000000
(.stop 95 t22238 t22243)
(.stop 127 t22238 t22244)))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22236 t22229)
(.left true 102812500000000000000000000
(.stop 95 t22246 t22228)
(.stop 95 t22245 t22228)))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22235 t22250)
(.stop 127 t22235 t22249))
(.left false 437500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22237 t22247)
(.stop 127 t22237 t22248))
(.right false 330312500000000000000000000
(.stop 127 t22238 t22247)
(.stop 127 t22238 t22248)))))))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t22221 t22252)
(.stop 95 t22221 t22251))
(.right true 176250000000000000000000000
(.stop 63 t22221 t22254)
(.stop 127 t22221 t22253)))
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t22223 t22252)
(.left false 187500000000000000000000000
(.stop 95 t22226 t22254)
(.stop 95 t22227 t22254)))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t22226 t22251)
(.left true 176250000000000000000000000
(.stop 95 t22256 t22251)
(.stop 127 t22255 t22251)))
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22258 t22253)
(.stop 95 t22257 t22253))
(.left true 176250000000000000000000000
(.stop 95 t22256 t22253)
(.stop 127 t22255 t22253))))))
(.left false 125000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22221 t22263)
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t22259 t22260)
(.stop 95 t22261 t22260))
(.left false 62500000000000000000000000
(.stop 95 t22259 t22262)
(.stop 95 t22261 t22262))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22223 t22266)
(.right false 660625000000000000000000000
(.stop 95 t22223 t22264)
(.stop 127 t22223 t22265)))
(.right false 660625000000000000000000000
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22258 t22260)
(.stop 127 t22257 t22260))
(.left true 176250000000000000000000000
(.stop 127 t22256 t22260)
(.stop 127 t22255 t22260)))
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22258 t22262)
(.stop 127 t22257 t22262))
(.left true 176250000000000000000000000
(.stop 127 t22256 t22262)
(.stop 159 t22255 t22262)))))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22234 t22252)
(.stop 95 t22234 t22254))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22239 t22252)
(.stop 95 t22240 t22252))
(.right true 102812500000000000000000000
(.stop 95 t22232 t22278)
(.stop 127 t22232 t22277))))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22270 t22251)
(.stop 127 t22269 t22251))
(.left false 312500000000000000000000000
(.stop 127 t22239 t22251)
(.right false 424687500000000000000000000
(.stop 127 t22240 t22267)
(.stop 127 t22240 t22268))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22270 t22253)
(.left false 312500000000000000000000000
(.stop 95 t22275 t22253)
(.stop 95 t22276 t22253)))
(.left false 312500000000000000000000000
(.right false 519062500000000000000000000
(.stop 127 t22239 t22271)
(.stop 127 t22239 t22272))
(.right true 220312500000000000000000000
(.stop 127 t22240 t22274)
(.stop 191 t22240 t22273))))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22236 t22252)
(.stop 127 t22236 t22254))
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22235 t22286)
(.stop 95 t22235 t22278))
(.right false 471875000000000000000000000
(.stop 127 t22235 t22285)
(.stop 127 t22235 t22277))))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22246 t22251)
(.stop 127 t22245 t22251))
(.left true 102812500000000000000000000
(.stop 95 t22246 t22253)
(.stop 127 t22245 t22253)))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t22237 t22267)
(.stop 159 t22237 t22268))
(.right true 220312500000000000000000000
(.stop 159 t22238 t22282)
(.left true 220312500000000000000000000
(.stop 127 t22281 t22280)
(.stop 159 t22279 t22280))))
(.left false 437500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22237 t22274)
(.left true 220312500000000000000000000
(.stop 127 t22284 t22273)
(.stop 159 t22283 t22273)))
(.right true 220312500000000000000000000
(.stop 159 t22238 t22274)
(.stop 255 t22238 t22273)))))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22234 t22266)
(.stop 127 t22234 t22291))
(.right true 102812500000000000000000000
(.stop 95 t22232 t22266)
(.left false 312500000000000000000000000
(.stop 127 t22239 t22291)
(.stop 127 t22240 t22291))))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22270 t22260)
(.left false 312500000000000000000000000
(.stop 95 t22275 t22260)
(.stop 127 t22276 t22260)))
(.left true 102812500000000000000000000
(.stop 95 t22270 t22262)
(.left false 312500000000000000000000000
(.stop 95 t22275 t22262)
(.stop 127 t22276 t22262))))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22239 t22288)
(.stop 159 t22239 t22287))
(.right true 220312500000000000000000000
(.stop 127 t22239 t22290)
(.stop 159 t22239 t22289)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22240 t22288)
(.stop 191 t22240 t22287))
(.right true 220312500000000000000000000
(.stop 127 t22240 t22290)
(.stop 159 t22240 t22289))))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22236 t22266)
(.left true 102812500000000000000000000
(.stop 95 t22246 t22291)
(.stop 95 t22245 t22291)))
(.right true 102812500000000000000000000
(.stop 95 t22235 t22266)
(.right false 660625000000000000000000000
(.stop 127 t22235 t22264)
(.stop 127 t22235 t22265))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22246 t22260)
(.stop 95 t22246 t22262))
(.right false 660625000000000000000000000
(.stop 127 t22245 t22260)
(.stop 127 t22245 t22262)))
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22237 t22288)
(.stop 159 t22237 t22287))
(.right true 220312500000000000000000000
(.stop 127 t22238 t22288)
(.stop 159 t22238 t22287)))
(.left false 437500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22237 t22290)
(.stop 159 t22237 t22289))
(.right true 220312500000000000000000000
(.stop 127 t22238 t22290)
(.stop 159 t22238 t22289))))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t22293 t22231)
(.stop 95 t22292 t22231))
(.left true 176250000000000000000000000
(.stop 95 t22293 t22233)
(.right true 176250000000000000000000000
(.stop 127 t22292 t22296)
(.right false 141562500000000000000000000
(.stop 95 t22292 t22294)
(.stop 127 t22292 t22295)))))
(.left true 176250000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22300 t22231)
(.stop 95 t22300 t22233))
(.right false 94375000000000000000000000
(.stop 127 t22297 t22231)
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t22298 t22296)
(.stop 95 t22299 t22296))
(.right false 141562500000000000000000000
(.stop 95 t22297 t22294)
(.stop 127 t22297 t22295))))))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t22306 t22224)
(.stop 127 t22305 t22224))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22292 t22304)
(.stop 127 t22292 t22303))
(.right false 235937500000000000000000000
(.stop 159 t22292 t22243)
(.left false 562500000000000000000000000
(.stop 127 t22301 t22244)
(.stop 127 t22302 t22244)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22308 t22224)
(.stop 127 t22307 t22224))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22297 t22304)
(.stop 159 t22297 t22303))
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t22298 t22243)
(.stop 127 t22299 t22243))
(.left false 687500000000000000000000000
(.stop 127 t22298 t22244)
(.stop 127 t22299 t22244))))))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22293 t22229)
(.left true 102812500000000000000000000
(.stop 95 t22306 t22228)
(.stop 95 t22305 t22228)))
(.right true 176250000000000000000000000
(.stop 95 t22300 t22229)
(.left true 102812500000000000000000000
(.stop 95 t22308 t22228)
(.stop 95 t22307 t22228))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22292 t22250)
(.stop 127 t22292 t22249))
(.right false 330312500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t22301 t22247)
(.stop 127 t22302 t22247))
(.left false 562500000000000000000000000
(.stop 159 t22301 t22248)
(.stop 159 t22302 t22248))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22297 t22250)
(.stop 159 t22297 t22249))
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t22298 t22247)
(.stop 127 t22299 t22247))
(.left true 220312500000000000000000000
(.stop 127 t22311 t22248)
(.left false 687500000000000000000000000
(.stop 127 t22309 t22248)
(.stop 127 t22310 t22248)))))))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 176250000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22315 t22231)
(.stop 95 t22315 t22233))
(.right false 94375000000000000000000000
(.stop 127 t22312 t22231)
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t22313 t22296)
(.stop 95 t22314 t22296))
(.right false 141562500000000000000000000
(.stop 95 t22312 t22294)
(.stop 127 t22312 t22295)))))
(.left true 176250000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22317 t22231)
(.stop 95 t22317 t22233))
(.right false 94375000000000000000000000
(.stop 127 t22316 t22231)
(.right true 176250000000000000000000000
(.stop 159 t22316 t22296)
(.right false 141562500000000000000000000
(.stop 95 t22316 t22294)
(.stop 127 t22316 t22295))))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22319 t22224)
(.stop 127 t22318 t22224))
(.left true 102812500000000000000000000
(.stop 95 t22321 t22224)
(.stop 127 t22320 t22224)))
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22312 t22304)
(.stop 191 t22312 t22303))
(.right false 235937500000000000000000000
(.stop 159 t22312 t22243)
(.left false 812500000000000000000000000
(.stop 127 t22313 t22244)
(.stop 127 t22314 t22244))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22316 t22304)
(.stop 127 t22316 t22303))
(.right false 235937500000000000000000000
(.stop 127 t22316 t22243)
(.stop 159 t22316 t22244)))))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22315 t22229)
(.left true 102812500000000000000000000
(.stop 95 t22319 t22228)
(.stop 95 t22318 t22228)))
(.left true 102812500000000000000000000
(.stop 95 t22321 t22225)
(.right true 176250000000000000000000000
(.stop 95 t22320 t22229)
(.stop 95 t22320 t22228))))
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22312 t22250)
(.stop 127 t22312 t22249))
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22323 t22247)
(.stop 159 t22322 t22247))
(.left true 220312500000000000000000000
(.stop 127 t22323 t22248)
(.stop 159 t22322 t22248))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22316 t22250)
(.stop 127 t22316 t22249))
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22325 t22247)
(.stop 127 t22324 t22247))
(.left true 220312500000000000000000000
(.stop 127 t22325 t22248)
(.stop 127 t22324 t22248)))))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t22293 t22252)
(.left true 102812500000000000000000000
(.stop 95 t22306 t22254)
(.stop 95 t22305 t22254)))
(.right false 471875000000000000000000000
(.stop 191 t22300 t22252)
(.left true 102812500000000000000000000
(.stop 95 t22308 t22254)
(.stop 95 t22307 t22254))))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22306 t22251)
(.stop 127 t22305 t22251))
(.left true 102812500000000000000000000
(.stop 95 t22306 t22253)
(.stop 127 t22305 t22253)))
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22308 t22251)
(.stop 127 t22307 t22251))
(.left true 102812500000000000000000000
(.stop 95 t22308 t22253)
(.stop 127 t22307 t22253)))))
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22292 t22286)
(.stop 95 t22292 t22278))
(.right false 471875000000000000000000000
(.stop 127 t22292 t22285)
(.stop 127 t22292 t22277)))
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22297 t22286)
(.stop 95 t22297 t22278))
(.right false 471875000000000000000000000
(.stop 127 t22297 t22285)
(.stop 127 t22297 t22277))))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.left true 220312500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t22328 t22251)
(.stop 159 t22329 t22251))
(.right true 220312500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t22326 t22282)
(.stop 127 t22327 t22282))
(.left false 562500000000000000000000000
(.stop 159 t22326 t22280)
(.stop 159 t22327 t22280))))
(.left true 220312500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t22328 t22253)
(.stop 127 t22329 t22253))
(.right true 220312500000000000000000000
(.stop 159 t22330 t22274)
(.stop 255 t22330 t22273))))
(.right false 471875000000000000000000000
(.left true 220312500000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22311 t22282)
(.stop 159 t22311 t22280))
(.right true 220312500000000000000000000
(.stop 159 t22331 t22282)
(.right false 424687500000000000000000000
(.stop 159 t22331 t22332)
(.stop 159 t22331 t22333))))
(.left true 220312500000000000000000000
(.stop 255 t22311 t22253)
(.right true 220312500000000000000000000
(.stop 159 t22331 t22274)
(.stop 159 t22331 t22273)))))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22293 t22266)
(.left true 102812500000000000000000000
(.stop 95 t22306 t22291)
(.stop 95 t22305 t22291)))
(.right true 102812500000000000000000000
(.stop 95 t22300 t22266)
(.left true 102812500000000000000000000
(.stop 95 t22308 t22291)
(.stop 95 t22307 t22291))))
(.left true 102812500000000000000000000
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22306 t22260)
(.stop 95 t22306 t22262))
(.right false 660625000000000000000000000
(.stop 95 t22308 t22260)
(.stop 95 t22308 t22262)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22305 t22260)
(.stop 127 t22305 t22262))
(.right false 660625000000000000000000000
(.stop 127 t22307 t22260)
(.stop 127 t22307 t22262)))))
(.right true 176250000000000000000000000
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t22292 t22266)
(.right false 660625000000000000000000000
(.stop 127 t22292 t22264)
(.stop 127 t22292 t22265)))
(.right true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22297 t22335)
(.stop 127 t22297 t22336))
(.right false 660625000000000000000000000
(.stop 127 t22297 t22264)
(.stop 127 t22297 t22265))))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22334 t22288)
(.stop 159 t22334 t22287))
(.right true 220312500000000000000000000
(.stop 159 t22330 t22288)
(.stop 191 t22330 t22287)))
(.right true 220312500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22334 t22290)
(.stop 159 t22330 t22290))
(.left true 220312500000000000000000000
(.stop 159 t22334 t22289)
(.stop 159 t22330 t22289))))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t22297 t22288)
(.stop 159 t22297 t22290))
(.left true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t22311 t22287)
(.stop 127 t22311 t22289))
(.right false 660625000000000000000000000
(.stop 159 t22331 t22287)
(.stop 159 t22331 t22289))))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22319 t22252)
(.stop 95 t22318 t22252))
(.left true 102812500000000000000000000
(.stop 95 t22319 t22254)
(.stop 95 t22318 t22254)))
(.left true 102812500000000000000000000
(.stop 95 t22321 t22339)
(.right true 102812500000000000000000000
(.stop 95 t22320 t22338)
(.stop 95 t22320 t22337))))
(.left true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t22319 t22251)
(.stop 95 t22321 t22251))
(.left false 875000000000000000000000000
(.stop 95 t22319 t22253)
(.stop 95 t22321 t22253)))
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t22318 t22251)
(.stop 127 t22318 t22253))
(.right false 471875000000000000000000000
(.stop 95 t22320 t22251)
(.stop 127 t22320 t22253)))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22312 t22286)
(.stop 127 t22312 t22278))
(.right false 471875000000000000000000000
(.stop 127 t22312 t22285)
(.stop 127 t22312 t22277)))
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22316 t22286)
(.stop 127 t22316 t22278))
(.right false 471875000000000000000000000
(.stop 127 t22316 t22285)
(.stop 127 t22316 t22277))))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 191 t22323 t22251)
(.right true 220312500000000000000000000
(.stop 159 t22322 t22282)
(.stop 159 t22322 t22280)))
(.left true 220312500000000000000000000
(.stop 159 t22325 t22251)
(.right true 220312500000000000000000000
(.stop 127 t22324 t22282)
(.stop 159 t22324 t22280))))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t22323 t22253)
(.right true 220312500000000000000000000
(.stop 127 t22322 t22274)
(.stop 159 t22322 t22273)))
(.left true 220312500000000000000000000
(.stop 159 t22325 t22253)
(.right true 220312500000000000000000000
(.stop 127 t22324 t22274)
(.stop 127 t22324 t22273)))))))
(.left true 176250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22315 t22266)
(.stop 159 t22315 t22291))
(.left true 102812500000000000000000000
(.stop 95 t22321 t22263)
(.stop 127 t22320 t22263)))
(.left true 102812500000000000000000000
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22319 t22260)
(.stop 127 t22319 t22262))
(.right false 660625000000000000000000000
(.stop 95 t22321 t22260)
(.stop 127 t22321 t22262)))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22318 t22260)
(.stop 127 t22318 t22262))
(.right false 660625000000000000000000000
(.stop 127 t22320 t22260)
(.stop 127 t22320 t22262)))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22312 t22335)
(.stop 127 t22312 t22336))
(.right false 660625000000000000000000000
(.stop 127 t22312 t22264)
(.stop 127 t22312 t22265)))
(.right true 102812500000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22316 t22341)
(.stop 95 t22316 t22340))
(.right false 660625000000000000000000000
(.stop 127 t22316 t22264)
(.stop 127 t22316 t22265))))
(.left false 875000000000000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t22312 t22288)
(.stop 127 t22312 t22290))
(.left true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22323 t22287)
(.stop 127 t22323 t22289))
(.right false 660625000000000000000000000
(.stop 127 t22322 t22287)
(.stop 127 t22322 t22289))))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22316 t22288)
(.stop 127 t22316 t22290))
(.left true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22325 t22287)
(.stop 127 t22325 t22289))
(.right false 660625000000000000000000000
(.stop 127 t22324 t22287)
(.stop 127 t22324 t22289)))))))))))

theorem tree11_ok : Route.test 92 359 63305132506792 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t22221 t22342)
(.stop 95 t22223 t22342))
(.right false 283125000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t22221 t22343)
(.stop 127 t22223 t22343))
(.left false 125000000000000000000000000
(.stop 95 t22221 t22344)
(.left false 187500000000000000000000000
(.stop 95 t22226 t22344)
(.left true 176250000000000000000000000
(.stop 95 t22256 t22344)
(.stop 95 t22255 t22344))))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22230 t22345)
(.left true 176250000000000000000000000
(.stop 63 t22234 t22346)
(.stop 95 t22232 t22346)))
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t22236 t22345)
(.stop 95 t22235 t22345))
(.left true 176250000000000000000000000
(.stop 95 t22236 t22346)
(.left false 437500000000000000000000000
(.stop 95 t22237 t22346)
(.stop 127 t22238 t22346)))))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22234 t22343)
(.left false 312500000000000000000000000
(.stop 95 t22239 t22343)
(.stop 127 t22240 t22343)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22270 t22344)
(.stop 127 t22269 t22344))
(.left false 312500000000000000000000000
(.stop 159 t22239 t22344)
(.right false 330312500000000000000000000
(.stop 127 t22240 t22347)
(.stop 127 t22240 t22348)))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t22246 t22343)
(.stop 95 t22245 t22343))
(.right false 235937500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22237 t22349)
(.stop 95 t22238 t22349))
(.left false 437500000000000000000000000
(.stop 127 t22237 t22350)
(.stop 127 t22238 t22350))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22246 t22344)
(.stop 127 t22245 t22344))
(.left false 437500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22237 t22347)
(.stop 159 t22237 t22348))
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22281 t22347)
(.stop 159 t22279 t22347))
(.left true 220312500000000000000000000
(.stop 127 t22281 t22348)
(.stop 159 t22279 t22348)))))))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22221 t22351)
(.left false 62500000000000000000000000
(.stop 95 t22259 t22352)
(.stop 127 t22261 t22352)))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22258 t22351)
(.stop 95 t22257 t22351))
(.left true 176250000000000000000000000
(.stop 95 t22256 t22351)
(.right false 424687500000000000000000000
(.stop 95 t22255 t22353)
(.stop 127 t22255 t22354))))
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.stop 127 t22258 t22352)
(.right false 519062500000000000000000000
(.stop 95 t22257 t22355)
(.stop 127 t22257 t22356)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22358 t22352)
(.stop 127 t22357 t22352))
(.right false 519062500000000000000000000
(.stop 127 t22255 t22355)
(.stop 159 t22255 t22356))))))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22270 t22351)
(.left false 312500000000000000000000000
(.stop 95 t22275 t22351)
(.stop 127 t22276 t22351)))
(.left false 312500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t22239 t22353)
(.stop 159 t22239 t22354))
(.right false 424687500000000000000000000
(.stop 159 t22240 t22353)
(.stop 191 t22240 t22354))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 127 t22270 t22352)
(.left false 312500000000000000000000000
(.stop 127 t22275 t22352)
(.stop 127 t22276 t22352)))
(.left false 312500000000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22239 t22355)
(.left false 281250000000000000000000000
(.stop 127 t22359 t22356)
(.stop 159 t22360 t22356)))
(.right false 519062500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22362 t22355)
(.stop 159 t22361 t22355))
(.left true 220312500000000000000000000
(.stop 159 t22362 t22356)
(.stop 191 t22361 t22356))))))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22246 t22351)
(.left false 437500000000000000000000000
(.stop 127 t22363 t22351)
(.stop 127 t22364 t22351)))
(.left false 437500000000000000000000000
(.right false 424687500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22284 t22353)
(.stop 159 t22283 t22353))
(.left true 220312500000000000000000000
(.stop 127 t22284 t22354)
(.stop 159 t22283 t22354)))
(.right false 424687500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22281 t22353)
(.stop 191 t22279 t22353))
(.left true 220312500000000000000000000
(.stop 159 t22281 t22354)
(.stop 191 t22279 t22354)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 127 t22246 t22352)
(.left false 437500000000000000000000000
(.stop 127 t22363 t22352)
(.stop 127 t22364 t22352)))
(.left false 437500000000000000000000000
(.left true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22284 t22355)
(.stop 159 t22284 t22356))
(.right false 519062500000000000000000000
(.stop 191 t22283 t22355)
(.stop 191 t22283 t22356)))
(.left true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22281 t22355)
(.stop 159 t22281 t22356))
(.right false 519062500000000000000000000
(.stop 191 t22279 t22355)
(.stop 159 t22279 t22356))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t22259 t22365)
(.right false 613437500000000000000000000
(.stop 95 t22261 t22366)
(.stop 127 t22261 t22367)))
(.left false 62500000000000000000000000
(.stop 95 t22259 t22368)
(.right false 707812500000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22371 t22370)
(.stop 95 t22369 t22370))
(.left true 176250000000000000000000000
(.stop 95 t22371 t22372)
(.stop 127 t22369 t22372)))))
(.right false 660625000000000000000000000
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.right false 613437500000000000000000000
(.stop 95 t22258 t22366)
(.stop 127 t22258 t22367))
(.right false 613437500000000000000000000
(.stop 127 t22257 t22366)
(.stop 127 t22257 t22367)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22358 t22365)
(.stop 127 t22357 t22365))
(.right false 613437500000000000000000000
(.stop 191 t22255 t22366)
(.left false 218750000000000000000000000
(.stop 127 t22373 t22367)
(.stop 127 t22374 t22367)))))
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22258 t22370)
(.stop 127 t22258 t22372))
(.right false 707812500000000000000000000
(.stop 159 t22257 t22370)
(.stop 159 t22257 t22372)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22358 t22368)
(.stop 127 t22357 t22368))
(.right false 707812500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t22373 t22370)
(.stop 127 t22374 t22370))
(.left false 218750000000000000000000000
(.stop 127 t22373 t22372)
(.stop 127 t22374 t22372)))))))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.left true 102812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22375 t22365)
(.stop 95 t22376 t22365))
(.left false 312500000000000000000000000
(.stop 127 t22275 t22365)
(.stop 127 t22276 t22365)))
(.left true 102812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22375 t22368)
(.stop 127 t22376 t22368))
(.left false 312500000000000000000000000
(.stop 127 t22275 t22368)
(.stop 127 t22276 t22368))))
(.right false 660625000000000000000000000
(.left false 312500000000000000000000000
(.right false 613437500000000000000000000
(.left false 281250000000000000000000000
(.stop 159 t22359 t22366)
(.stop 159 t22360 t22366))
(.left false 281250000000000000000000000
(.stop 159 t22359 t22367)
(.stop 159 t22360 t22367)))
(.left true 220312500000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22362 t22366)
(.stop 159 t22362 t22367))
(.right false 613437500000000000000000000
(.stop 191 t22361 t22366)
(.stop 191 t22361 t22367))))
(.left false 312500000000000000000000000
(.right false 707812500000000000000000000
(.left false 281250000000000000000000000
(.stop 159 t22359 t22370)
(.stop 159 t22360 t22370))
(.left false 281250000000000000000000000
(.stop 127 t22359 t22372)
(.stop 159 t22360 t22372)))
(.left true 220312500000000000000000000
(.stop 191 t22362 t22368)
(.stop 319 t22361 t22368)))))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.left true 102812500000000000000000000
(.stop 127 t22246 t22365)
(.left false 437500000000000000000000000
(.stop 127 t22363 t22365)
(.stop 127 t22364 t22365)))
(.left true 102812500000000000000000000
(.left true 55078125000000000000000000
(.stop 95 t22378 t22368)
(.stop 127 t22377 t22368))
(.left false 437500000000000000000000000
(.stop 127 t22363 t22368)
(.stop 127 t22364 t22368))))
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.left true 220312500000000000000000000
(.stop 255 t22284 t22365)
(.stop 319 t22283 t22365))
(.left true 220312500000000000000000000
(.stop 191 t22281 t22365)
(.stop 255 t22279 t22365)))
(.left false 437500000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t22284 t22368)
(.stop 191 t22283 t22368))
(.left true 220312500000000000000000000
(.stop 159 t22281 t22368)
(.stop 159 t22279 t22368)))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t22293 t22345)
(.stop 127 t22292 t22345))
(.left true 176250000000000000000000000
(.stop 95 t22293 t22346)
(.right false 141562500000000000000000000
(.stop 127 t22292 t22379)
(.left false 562500000000000000000000000
(.stop 95 t22301 t22380)
(.stop 127 t22302 t22380)))))
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22300 t22345)
(.right false 47187500000000000000000000
(.stop 95 t22297 t22381)
(.stop 95 t22297 t22382)))
(.left true 176250000000000000000000000
(.stop 95 t22300 t22346)
(.right false 141562500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t22298 t22379)
(.stop 95 t22299 t22379))
(.left false 687500000000000000000000000
(.stop 127 t22298 t22380)
(.stop 127 t22299 t22380))))))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t22306 t22343)
(.stop 95 t22305 t22343))
(.right false 235937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t22301 t22349)
(.stop 159 t22302 t22349))
(.left false 562500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22328 t22350)
(.stop 159 t22326 t22350))
(.left true 220312500000000000000000000
(.stop 127 t22329 t22350)
(.stop 159 t22327 t22350)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t22308 t22343)
(.stop 95 t22307 t22343))
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t22383 t22349)
(.stop 127 t22309 t22349))
(.left true 220312500000000000000000000
(.stop 95 t22384 t22349)
(.stop 159 t22310 t22349)))
(.left false 687500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22383 t22350)
(.stop 191 t22309 t22350))
(.left true 220312500000000000000000000
(.stop 127 t22384 t22350)
(.stop 191 t22310 t22350))))))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22306 t22344)
(.stop 159 t22305 t22344))
(.left true 102812500000000000000000000
(.stop 95 t22308 t22344)
(.stop 159 t22307 t22344)))
(.left false 625000000000000000000000000
(.right false 330312500000000000000000000
(.left false 562500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22328 t22347)
(.stop 159 t22326 t22347))
(.left true 220312500000000000000000000
(.stop 127 t22329 t22347)
(.stop 191 t22327 t22347)))
(.left false 562500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22328 t22348)
(.stop 191 t22326 t22348))
(.left true 220312500000000000000000000
(.stop 159 t22329 t22348)
(.stop 255 t22327 t22348))))
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22383 t22347)
(.stop 255 t22309 t22347))
(.left true 220312500000000000000000000
(.stop 127 t22384 t22347)
(.stop 319 t22310 t22347)))
(.left true 220312500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t22383 t22348)
(.stop 159 t22384 t22348))
(.left false 687500000000000000000000000
(.stop 255 t22309 t22348)
(.stop 255 t22310 t22348))))))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22315 t22345)
(.right false 47187500000000000000000000
(.stop 95 t22312 t22381)
(.stop 95 t22312 t22382)))
(.left true 176250000000000000000000000
(.stop 95 t22315 t22346)
(.right false 141562500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t22313 t22379)
(.stop 95 t22314 t22379))
(.left false 812500000000000000000000000
(.stop 127 t22313 t22380)
(.stop 127 t22314 t22380)))))
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t22317 t22345)
(.left false 937500000000000000000000000
(.stop 95 t22385 t22345)
(.stop 95 t22386 t22345)))
(.left true 176250000000000000000000000
(.stop 95 t22317 t22346)
(.right false 141562500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t22385 t22379)
(.stop 95 t22386 t22379))
(.left false 937500000000000000000000000
(.stop 127 t22385 t22380)
(.stop 127 t22386 t22380))))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t22319 t22343)
(.stop 95 t22318 t22343))
(.left true 102812500000000000000000000
(.stop 95 t22321 t22343)
(.stop 95 t22320 t22343)))
(.left false 875000000000000000000000000
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22388 t22349)
(.stop 159 t22387 t22349))
(.left true 220312500000000000000000000
(.stop 127 t22390 t22349)
(.stop 159 t22389 t22349)))
(.left false 812500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22388 t22350)
(.stop 191 t22387 t22350))
(.left true 220312500000000000000000000
(.stop 127 t22390 t22350)
(.stop 159 t22389 t22350))))
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t22392 t22349)
(.stop 127 t22391 t22349))
(.stop 159 t22386 t22349))
(.left false 937500000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t22392 t22350)
(.stop 159 t22391 t22350))
(.left true 220312500000000000000000000
(.stop 127 t22394 t22350)
(.stop 159 t22393 t22350))))))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22319 t22344)
(.stop 159 t22318 t22344))
(.left true 102812500000000000000000000
(.stop 95 t22321 t22344)
(.stop 127 t22320 t22344)))
(.left false 875000000000000000000000000
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t22388 t22347)
(.stop 127 t22390 t22347))
(.left false 812500000000000000000000000
(.stop 255 t22387 t22347)
(.stop 191 t22389 t22347)))
(.left true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t22388 t22348)
(.stop 159 t22390 t22348))
(.left false 812500000000000000000000000
(.stop 255 t22387 t22348)
(.stop 191 t22389 t22348))))
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t22392 t22347)
(.stop 127 t22394 t22347))
(.left false 937500000000000000000000000
(.stop 159 t22391 t22347)
(.stop 159 t22393 t22347)))
(.left true 220312500000000000000000000
(.stop 255 t22325 t22348)
(.left false 937500000000000000000000000
(.stop 159 t22391 t22348)
(.stop 159 t22393 t22348)))))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22306 t22351)
(.right false 424687500000000000000000000
(.stop 127 t22305 t22353)
(.stop 127 t22305 t22354)))
(.left true 102812500000000000000000000
(.stop 95 t22308 t22351)
(.stop 159 t22307 t22351)))
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22306 t22352)
(.left false 562500000000000000000000000
(.stop 127 t22395 t22352)
(.stop 127 t22396 t22352)))
(.left true 102812500000000000000000000
(.stop 95 t22308 t22352)
(.stop 159 t22307 t22352))))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.left true 220312500000000000000000000
(.left false 562500000000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22328 t22353)
(.stop 159 t22328 t22354))
(.right false 424687500000000000000000000
(.stop 159 t22329 t22353)
(.stop 159 t22329 t22354)))
(.right false 424687500000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t22326 t22353)
(.stop 255 t22327 t22353))
(.left false 562500000000000000000000000
(.stop 191 t22326 t22354)
(.stop 191 t22327 t22354))))
(.left true 220312500000000000000000000
(.right false 424687500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t22383 t22353)
(.stop 159 t22384 t22353))
(.left false 687500000000000000000000000
(.stop 159 t22383 t22354)
(.stop 159 t22384 t22354)))
(.right false 424687500000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t22309 t22353)
(.stop 191 t22310 t22353))
(.left false 687500000000000000000000000
(.stop 191 t22309 t22354)
(.stop 159 t22310 t22354)))))
(.left false 625000000000000000000000000
(.left true 220312500000000000000000000
(.left false 562500000000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22328 t22355)
(.stop 159 t22328 t22356))
(.stop 255 t22329 t22352))
(.left false 562500000000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22326 t22355)
(.stop 159 t22326 t22356))
(.right false 519062500000000000000000000
(.stop 159 t22327 t22355)
(.stop 159 t22327 t22356))))
(.left true 220312500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t22383 t22352)
(.stop 191 t22384 t22352))
(.right false 519062500000000000000000000
(.stop 319 t22331 t22355)
(.stop 255 t22331 t22356))))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t22306 t22365)
(.stop 127 t22308 t22365))
(.left false 625000000000000000000000000
(.left true 55078125000000000000000000
(.stop 95 t22400 t22368)
(.stop 95 t22399 t22368))
(.left true 55078125000000000000000000
(.stop 95 t22402 t22368)
(.stop 95 t22401 t22368))))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 191 t22305 t22365)
(.stop 255 t22305 t22368))
(.right false 660625000000000000000000000
(.stop 159 t22307 t22365)
(.stop 159 t22307 t22368))))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t22328 t22365)
(.stop 159 t22329 t22365))
(.left false 562500000000000000000000000
(.stop 191 t22326 t22365)
(.stop 191 t22327 t22365)))
(.left true 220312500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t22328 t22368)
(.stop 159 t22329 t22368))
(.left false 562500000000000000000000000
(.stop 159 t22326 t22368)
(.stop 159 t22327 t22368))))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.left true 201953125000000000000000000
(.stop 159 t22398 t22365)
(.stop 159 t22397 t22365))
(.left false 687500000000000000000000000
(.stop 159 t22309 t22365)
(.stop 159 t22310 t22365)))
(.left true 220312500000000000000000000
(.stop 191 t22311 t22368)
(.stop 191 t22331 t22368))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t22319 t22351)
(.stop 159 t22318 t22351))
(.left true 102812500000000000000000000
(.stop 95 t22321 t22351)
(.stop 127 t22320 t22351)))
(.left true 102812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t22319 t22352)
(.stop 127 t22321 t22352))
(.left false 875000000000000000000000000
(.stop 159 t22318 t22352)
(.stop 127 t22320 t22352))))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.right false 424687500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t22388 t22353)
(.stop 159 t22390 t22353))
(.stop 191 t22323 t22354))
(.right false 424687500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t22387 t22353)
(.stop 159 t22389 t22353))
(.stop 319 t22322 t22354)))
(.left true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 191 t22325 t22353)
(.stop 159 t22325 t22354))
(.right false 424687500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22391 t22353)
(.stop 159 t22393 t22353))
(.stop 191 t22324 t22354))))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.left true 201953125000000000000000000
(.stop 159 t22404 t22352)
(.stop 191 t22403 t22352))
(.right false 519062500000000000000000000
(.stop 191 t22322 t22355)
(.stop 191 t22322 t22356)))
(.left true 220312500000000000000000000
(.left true 201953125000000000000000000
(.stop 159 t22406 t22352)
(.stop 191 t22405 t22352))
(.right false 519062500000000000000000000
(.stop 191 t22324 t22355)
(.stop 159 t22324 t22356))))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t22319 t22365)
(.left true 55078125000000000000000000
(.stop 95 t22408 t22365)
(.stop 95 t22407 t22365)))
(.left false 875000000000000000000000000
(.left true 55078125000000000000000000
(.stop 95 t22410 t22368)
(.stop 95 t22409 t22368))
(.left true 55078125000000000000000000
(.stop 95 t22408 t22368)
(.stop 95 t22407 t22368))))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t22318 t22365)
(.stop 159 t22318 t22368))
(.right false 660625000000000000000000000
(.stop 159 t22320 t22365)
(.stop 127 t22320 t22368))))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 255 t22323 t22365)
(.stop 191 t22322 t22365))
(.left true 220312500000000000000000000
(.stop 159 t22323 t22368)
(.stop 159 t22322 t22368)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 191 t22325 t22365)
(.stop 191 t22324 t22365))
(.left true 220312500000000000000000000
(.stop 159 t22325 t22368)
(.stop 159 t22324 t22368)))))))))

theorem tree10_ok : Route.test 92 359 63305132506792 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t22411 t22222)
(.stop 63 t22412 t22222))
(.left true 309453125000000000000000000
(.stop 95 t22413 t22222)
(.left true 402519531250000000000000000
(.stop 63 t22414 t22222)
(.stop 63 t22415 t22222))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t22411 t22224)
(.stop 95 t22411 t22225))
(.left true 402519531250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t22416 t22224)
(.stop 63 t22416 t22225))
(.stop 63 t22417 t22418)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t22419 t22224)
(.stop 95 t22420 t22224))
(.left false 187500000000000000000000000
(.stop 127 t22419 t22225)
(.right true 176250000000000000000000000
(.stop 95 t22420 t22229)
(.stop 95 t22420 t22228))))
(.left true 402519531250000000000000000
(.right false 283125000000000000000000000
(.stop 95 t22414 t22224)
(.left false 187500000000000000000000000
(.stop 95 t22421 t22225)
(.stop 95 t22422 t22225)))
(.right false 283125000000000000000000000
(.stop 63 t22415 t22224)
(.stop 95 t22415 t22225))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t22423 t22222)
(.stop 47 t22423 t22418))
(.right false 188750000000000000000000000
(.stop 47 t22424 t22222)
(.left true 700332031250000000000000000
(.stop 47 t22425 t22418)
(.stop 47 t22426 t22418))))
(.stop 47 t22427 t22428)))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t22411 t22252)
(.stop 95 t22411 t22251))
(.right true 176250000000000000000000000
(.stop 95 t22411 t22254)
(.left false 62500000000000000000000000
(.stop 95 t22429 t22253)
(.stop 95 t22430 t22253))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t22431 t22432)
(.stop 95 t22433 t22432))
(.right true 176250000000000000000000000
(.stop 63 t22416 t22254)
(.stop 127 t22416 t22253)))
(.right false 471875000000000000000000000
(.stop 63 t22417 t22432)
(.stop 63 t22417 t22434))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t22413 t22252)
(.left false 187500000000000000000000000
(.stop 95 t22419 t22254)
(.stop 95 t22420 t22254)))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t22419 t22251)
(.left true 253613281250000000000000000
(.stop 127 t22435 t22251)
(.stop 127 t22436 t22251)))
(.left false 187500000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22437 t22253)
(.stop 127 t22438 t22253))
(.left true 253613281250000000000000000
(.stop 159 t22435 t22253)
(.left false 218750000000000000000000000
(.stop 127 t22439 t22253)
(.stop 127 t22440 t22253))))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t22421 t22252)
(.stop 95 t22421 t22251))
(.right true 176250000000000000000000000
(.stop 63 t22422 t22252)
(.stop 127 t22422 t22251)))
(.left false 187500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t22421 t22254)
(.stop 95 t22421 t22253))
(.right true 176250000000000000000000000
(.stop 95 t22422 t22254)
(.left true 351333007812500000000000000
(.stop 127 t22441 t22253)
(.stop 95 t22442 t22253)))))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t22443 t22432)
(.stop 95 t22444 t22432))
(.left false 187500000000000000000000000
(.stop 95 t22443 t22434)
(.right true 176250000000000000000000000
(.stop 63 t22444 t22254)
(.stop 95 t22444 t22253)))))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22411 t22445)
(.stop 95 t22411 t22446))
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t22429 t22260)
(.stop 95 t22430 t22260))
(.left false 62500000000000000000000000
(.stop 95 t22429 t22262)
(.stop 127 t22430 t22262))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22416 t22263)
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t22431 t22260)
(.stop 95 t22433 t22260))
(.left false 62500000000000000000000000
(.stop 95 t22431 t22262)
(.stop 95 t22433 t22262))))
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t22447 t22448)
(.stop 63 t22449 t22448))
(.left false 62500000000000000000000000
(.stop 63 t22447 t22450)
(.stop 127 t22449 t22450)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22419 t22445)
(.stop 95 t22419 t22446))
(.right true 102812500000000000000000000
(.stop 63 t22420 t22266)
(.stop 127 t22420 t22291)))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22437 t22260)
(.left false 156250000000000000000000000
(.stop 95 t22451 t22260)
(.stop 127 t22452 t22260)))
(.left false 156250000000000000000000000
(.stop 127 t22453 t22262)
(.left true 253613281250000000000000000
(.stop 127 t22454 t22262)
(.stop 127 t22452 t22262))))
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.left false 218750000000000000000000000
(.stop 127 t22455 t22260)
(.stop 127 t22456 t22260))
(.left false 218750000000000000000000000
(.stop 159 t22439 t22260)
(.right false 613437500000000000000000000
(.stop 127 t22440 t22457)
(.stop 159 t22440 t22458))))
(.left false 218750000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22455 t22262)
(.right false 707812500000000000000000000
(.stop 127 t22439 t22459)
(.stop 127 t22439 t22460)))
(.left true 253613281250000000000000000
(.stop 127 t22456 t22262)
(.right false 707812500000000000000000000
(.stop 191 t22440 t22459)
(.left true 276879882812500000000000000
(.stop 127 t22461 t22460)
(.stop 127 t22462 t22460))))))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t22421 t22263)
(.right false 660625000000000000000000000
(.stop 95 t22422 t22445)
(.stop 95 t22422 t22446)))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t22463 t22260)
(.stop 95 t22464 t22260))
(.left true 351333007812500000000000000
(.left false 156250000000000000000000000
(.stop 95 t22465 t22262)
(.stop 95 t22466 t22262))
(.stop 95 t22464 t22262)))
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.left false 218750000000000000000000000
(.stop 95 t22467 t22260)
(.stop 127 t22468 t22260))
(.stop 127 t22442 t22260))
(.left true 351333007812500000000000000
(.left false 218750000000000000000000000
(.stop 127 t22467 t22262)
(.right false 707812500000000000000000000
(.stop 127 t22468 t22459)
(.stop 127 t22468 t22460)))
(.left false 218750000000000000000000000
(.stop 95 t22469 t22262)
(.stop 127 t22470 t22262))))))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t22443 t22445)
(.stop 95 t22443 t22260))
(.right true 176250000000000000000000000
(.stop 63 t22443 t22446)
(.stop 95 t22443 t22262)))
(.right false 660625000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t22444 t22445)
(.stop 95 t22444 t22260))
(.right true 176250000000000000000000000
(.stop 63 t22444 t22446)
(.left true 463012695312500000000000000
(.stop 95 t22471 t22262)
(.stop 63 t22472 t22262)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t22473 t22474)
(.stop 47 t22475 t22474))
(.left true 700332031250000000000000000
(.stop 63 t22425 t22474)
(.stop 47 t22426 t22474)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t22473 t22476)
(.stop 47 t22475 t22476))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t22477 t22476)
(.stop 95 t22478 t22476))
(.stop 47 t22426 t22476))))
(.right false 566250000000000000000000000
(.stop 47 t22427 t22474)
(.left false 125000000000000000000000000
(.stop 47 t22479 t22476)
(.stop 47 t22480 t22476))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22481 t22231)
(.left false 312500000000000000000000000
(.stop 95 t22482 t22233)
(.stop 95 t22483 t22233)))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22484 t22222)
(.right false 94375000000000000000000000
(.stop 63 t22485 t22231)
(.stop 95 t22485 t22233)))
(.left false 312500000000000000000000000
(.stop 63 t22486 t22222)
(.stop 63 t22487 t22222))))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22482 t22242)
(.stop 95 t22482 t22241))
(.right true 176250000000000000000000000
(.stop 95 t22483 t22242)
(.stop 127 t22483 t22241)))
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22482 t22229)
(.stop 159 t22482 t22228))
(.right true 176250000000000000000000000
(.stop 95 t22483 t22229)
(.right false 330312500000000000000000000
(.stop 127 t22483 t22247)
(.stop 159 t22483 t22248)))))
(.left true 402519531250000000000000000
(.right false 283125000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22484 t22224)
(.right true 176250000000000000000000000
(.stop 95 t22485 t22242)
(.stop 95 t22485 t22241)))
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22484 t22229)
(.stop 127 t22484 t22228))
(.right true 176250000000000000000000000
(.stop 95 t22485 t22229)
(.left true 351333007812500000000000000
(.stop 127 t22488 t22228)
(.stop 95 t22489 t22228)))))
(.right false 283125000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t22486 t22224)
(.stop 95 t22487 t22224))
(.left false 312500000000000000000000000
(.stop 95 t22486 t22225)
(.right true 176250000000000000000000000
(.stop 63 t22487 t22229)
(.stop 95 t22487 t22228)))))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22490 t22231)
(.stop 95 t22491 t22231))
(.left false 437500000000000000000000000
(.stop 127 t22490 t22233)
(.right false 141562500000000000000000000
(.stop 95 t22491 t22492)
(.right true 176250000000000000000000000
(.stop 95 t22491 t22493)
(.stop 95 t22491 t22295)))))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22494 t22231)
(.stop 95 t22495 t22231))
(.left false 437500000000000000000000000
(.stop 95 t22494 t22233)
(.right false 141562500000000000000000000
(.stop 95 t22495 t22492)
(.left true 351333007812500000000000000
(.stop 95 t22496 t22497)
(.stop 95 t22498 t22497)))))
(.left false 437500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t22499 t22231)
(.stop 95 t22499 t22233))
(.right false 94375000000000000000000000
(.stop 95 t22500 t22231)
(.stop 127 t22500 t22233)))))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t22490 t22242)
(.right true 102812500000000000000000000
(.stop 95 t22491 t22304)
(.stop 127 t22491 t22303)))
(.left false 437500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t22490 t22243)
(.stop 127 t22490 t22244))
(.right false 235937500000000000000000000
(.stop 127 t22491 t22243)
(.left true 253613281250000000000000000
(.stop 127 t22501 t22244)
(.stop 159 t22502 t22244)))))
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22490 t22250)
(.stop 127 t22490 t22249))
(.right true 102812500000000000000000000
(.stop 95 t22491 t22250)
(.stop 127 t22491 t22249)))
(.left false 437500000000000000000000000
(.right false 330312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22503 t22247)
(.stop 127 t22504 t22247))
(.left true 253613281250000000000000000
(.stop 127 t22503 t22248)
(.stop 255 t22504 t22248)))
(.right false 330312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22501 t22247)
(.stop 191 t22502 t22247))
(.left true 253613281250000000000000000
(.stop 127 t22501 t22248)
(.right true 220312500000000000000000000
(.stop 159 t22502 t22506)
(.stop 191 t22502 t22505)))))))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22494 t22242)
(.right false 235937500000000000000000000
(.stop 95 t22494 t22243)
(.stop 127 t22494 t22244)))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22495 t22304)
(.stop 127 t22495 t22303))
(.right false 235937500000000000000000000
(.stop 159 t22495 t22243)
(.left true 351333007812500000000000000
(.stop 127 t22496 t22244)
(.stop 127 t22498 t22244)))))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22507 t22224)
(.stop 63 t22508 t22224))
(.right true 176250000000000000000000000
(.stop 127 t22500 t22242)
(.left true 463012695312500000000000000
(.stop 95 t22509 t22241)
(.stop 95 t22510 t22241)))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22494 t22250)
(.stop 95 t22494 t22249))
(.right true 102812500000000000000000000
(.stop 95 t22495 t22250)
(.stop 127 t22495 t22249)))
(.left false 437500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22511 t22247)
(.stop 95 t22512 t22247))
(.left true 351333007812500000000000000
(.stop 127 t22511 t22248)
(.stop 127 t22512 t22248)))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22496 t22247)
(.stop 127 t22498 t22247))
(.left true 351333007812500000000000000
(.stop 159 t22496 t22248)
(.stop 159 t22498 t22248)))))
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22499 t22229)
(.left true 463012695312500000000000000
(.stop 95 t22507 t22228)
(.stop 95 t22508 t22228)))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22509 t22229)
(.stop 95 t22510 t22229))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 95 t22509 t22247)
(.stop 127 t22509 t22248))
(.stop 95 t22510 t22228)))))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22482 t22252)
(.right true 102812500000000000000000000
(.stop 95 t22483 t22286)
(.stop 95 t22483 t22285)))
(.left false 312500000000000000000000000
(.stop 127 t22482 t22254)
(.right true 102812500000000000000000000
(.stop 95 t22483 t22278)
(.stop 127 t22483 t22277))))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22513 t22251)
(.right false 424687500000000000000000000
(.stop 127 t22514 t22267)
(.stop 159 t22514 t22268)))
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22515 t22267)
(.stop 191 t22516 t22267))
(.left true 253613281250000000000000000
(.stop 127 t22515 t22268)
(.left false 343750000000000000000000000
(.stop 127 t22517 t22268)
(.stop 159 t22518 t22268)))))
(.left false 312500000000000000000000000
(.left true 253613281250000000000000000
(.right false 519062500000000000000000000
(.stop 127 t22513 t22271)
(.stop 127 t22513 t22272))
(.left false 281250000000000000000000000
(.right false 519062500000000000000000000
(.stop 127 t22519 t22271)
(.stop 127 t22519 t22272))
(.right false 519062500000000000000000000
(.stop 127 t22520 t22271)
(.stop 255 t22520 t22272))))
(.left true 253613281250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22515 t22274)
(.stop 159 t22515 t22273))
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 127 t22516 t22523)
(.stop 159 t22516 t22524))
(.right false 519062500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t22517 t22521)
(.stop 159 t22518 t22521))
(.left false 343750000000000000000000000
(.stop 159 t22517 t22522)
(.stop 191 t22518 t22522))))))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22484 t22252)
(.stop 95 t22484 t22254))
(.right false 471875000000000000000000000
(.stop 127 t22485 t22252)
(.right true 102812500000000000000000000
(.stop 95 t22485 t22278)
(.stop 95 t22485 t22277))))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22525 t22251)
(.stop 95 t22526 t22251))
(.left true 351333007812500000000000000
(.left false 281250000000000000000000000
(.stop 127 t22527 t22253)
(.right false 519062500000000000000000000
(.stop 127 t22528 t22271)
(.stop 127 t22528 t22272)))
(.left false 281250000000000000000000000
(.stop 95 t22529 t22253)
(.stop 127 t22530 t22253))))
(.right false 471875000000000000000000000
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t22488 t22267)
(.stop 159 t22488 t22268))
(.right false 424687500000000000000000000
(.stop 95 t22489 t22267)
(.stop 127 t22489 t22268)))
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t22531 t22271)
(.stop 127 t22532 t22271))
(.left false 343750000000000000000000000
(.stop 127 t22531 t22272)
(.stop 159 t22532 t22272)))
(.left false 343750000000000000000000000
(.stop 191 t22533 t22253)
(.right false 519062500000000000000000000
(.stop 127 t22534 t22271)
(.stop 127 t22534 t22272)))))))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t22486 t22252)
(.stop 95 t22486 t22251))
(.right true 176250000000000000000000000
(.stop 63 t22486 t22254)
(.left true 463012695312500000000000000
(.stop 95 t22535 t22253)
(.stop 63 t22536 t22253))))
(.right false 471875000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22487 t22252)
(.left true 463012695312500000000000000
(.stop 95 t22537 t22251)
(.stop 63 t22538 t22251)))
(.right true 176250000000000000000000000
(.stop 95 t22487 t22254)
(.left true 463012695312500000000000000
(.stop 127 t22537 t22253)
(.stop 95 t22538 t22253)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22482 t22266)
(.right false 660625000000000000000000000
(.stop 95 t22482 t22264)
(.stop 95 t22482 t22265)))
(.right true 102812500000000000000000000
(.stop 95 t22483 t22266)
(.right false 660625000000000000000000000
(.stop 127 t22483 t22264)
(.stop 127 t22483 t22265))))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22513 t22288)
(.stop 159 t22513 t22287))
(.left false 281250000000000000000000000
(.right false 613437500000000000000000000
(.stop 191 t22519 t22457)
(.right true 220312500000000000000000000
(.stop 127 t22519 t22540)
(.stop 159 t22519 t22539)))
(.right true 220312500000000000000000000
(.stop 127 t22520 t22288)
(.right false 613437500000000000000000000
(.stop 159 t22520 t22541)
(.stop 159 t22520 t22539)))))
(.left true 253613281250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22513 t22290)
(.stop 191 t22513 t22289))
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22519 t22543)
(.stop 159 t22519 t22542))
(.right true 220312500000000000000000000
(.stop 127 t22519 t22545)
(.stop 159 t22519 t22544)))
(.right true 220312500000000000000000000
(.stop 159 t22520 t22290)
(.right false 707812500000000000000000000
(.stop 191 t22520 t22542)
(.stop 191 t22520 t22544))))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22515 t22288)
(.left false 343750000000000000000000000
(.stop 159 t22517 t22288)
(.stop 191 t22518 t22288)))
(.left true 253613281250000000000000000
(.stop 191 t22515 t22287)
(.left false 343750000000000000000000000
(.right false 613437500000000000000000000
(.stop 191 t22517 t22541)
(.stop 191 t22517 t22539))
(.right false 613437500000000000000000000
(.stop 191 t22518 t22541)
(.stop 255 t22518 t22539)))))
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22515 t22290)
(.left false 343750000000000000000000000
(.stop 159 t22517 t22290)
(.stop 191 t22518 t22290)))
(.left true 253613281250000000000000000
(.stop 191 t22515 t22289)
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t22517 t22542)
(.stop 255 t22517 t22544))
(.right false 707812500000000000000000000
(.stop 255 t22518 t22542)
(.stop 255 t22518 t22544))))))))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22484 t22445)
(.right true 102812500000000000000000000
(.stop 63 t22484 t22336)
(.stop 95 t22484 t22265)))
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.left false 281250000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t22527 t22457)
(.stop 127 t22527 t22458))
(.right false 613437500000000000000000000
(.stop 127 t22528 t22457)
(.stop 127 t22528 t22458)))
(.left false 281250000000000000000000000
(.stop 127 t22529 t22260)
(.right false 613437500000000000000000000
(.stop 127 t22530 t22457)
(.stop 127 t22530 t22458))))
(.left true 351333007812500000000000000
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22527 t22459)
(.stop 127 t22527 t22460))
(.right false 707812500000000000000000000
(.stop 159 t22528 t22459)
(.stop 255 t22528 t22460)))
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22529 t22459)
(.stop 127 t22529 t22460))
(.right false 707812500000000000000000000
(.stop 127 t22530 t22459)
(.stop 159 t22530 t22460))))))
(.right true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22486 t22445)
(.stop 95 t22486 t22446))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22535 t22260)
(.stop 95 t22536 t22260))
(.left true 463012695312500000000000000
(.left false 281250000000000000000000000
(.stop 95 t22546 t22262)
(.stop 127 t22547 t22262))
(.stop 95 t22536 t22262)))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22485 t22266)
(.right false 660625000000000000000000000
(.stop 95 t22485 t22264)
(.stop 95 t22485 t22265)))
(.right false 660625000000000000000000000
(.stop 159 t22487 t22445)
(.right true 102812500000000000000000000
(.stop 63 t22487 t22336)
(.stop 95 t22487 t22265))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.left false 343750000000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22531 t22457)
(.stop 255 t22531 t22458))
(.right true 220312500000000000000000000
(.stop 127 t22532 t22288)
(.right false 613437500000000000000000000
(.stop 159 t22532 t22541)
(.stop 159 t22532 t22539))))
(.left false 343750000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t22533 t22457)
(.stop 159 t22533 t22458))
(.right false 613437500000000000000000000
(.stop 159 t22534 t22457)
(.right true 220312500000000000000000000
(.stop 127 t22534 t22540)
(.stop 127 t22534 t22539)))))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t22531 t22290)
(.stop 159 t22532 t22290))
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 159 t22531 t22542)
(.stop 159 t22531 t22544))
(.right false 707812500000000000000000000
(.stop 159 t22532 t22542)
(.stop 159 t22532 t22544))))
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t22533 t22459)
(.right true 220312500000000000000000000
(.stop 95 t22533 t22545)
(.stop 127 t22533 t22544)))
(.right false 707812500000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22534 t22543)
(.stop 159 t22534 t22542))
(.right true 220312500000000000000000000
(.stop 127 t22534 t22545)
(.stop 159 t22534 t22544))))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.left false 343750000000000000000000000
(.stop 127 t22548 t22260)
(.stop 127 t22549 t22260))
(.stop 95 t22538 t22260))
(.left true 463012695312500000000000000
(.left false 343750000000000000000000000
(.stop 159 t22548 t22262)
(.right false 707812500000000000000000000
(.stop 127 t22549 t22459)
(.stop 127 t22549 t22460)))
(.stop 95 t22538 t22262))))))))
(.right false 566250000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22490 t22338)
(.right false 471875000000000000000000000
(.stop 95 t22491 t22286)
(.stop 95 t22491 t22278)))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t22490 t22285)
(.stop 159 t22491 t22285))
(.left false 437500000000000000000000000
(.stop 127 t22490 t22277)
(.stop 159 t22491 t22277))))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22503 t22267)
(.right true 220312500000000000000000000
(.stop 127 t22504 t22550)
(.stop 159 t22504 t22332)))
(.left true 253613281250000000000000000
(.stop 159 t22503 t22268)
(.right true 220312500000000000000000000
(.stop 159 t22504 t22551)
(.stop 255 t22504 t22333))))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 255 t22491 t22550)
(.left true 253613281250000000000000000
(.stop 127 t22501 t22551)
(.stop 159 t22502 t22551)))
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22501 t22332)
(.stop 191 t22502 t22332))
(.left true 253613281250000000000000000
(.stop 159 t22501 t22333)
(.stop 255 t22502 t22333)))))
(.left false 437500000000000000000000000
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22503 t22274)
(.right false 519062500000000000000000000
(.stop 159 t22504 t22523)
(.stop 191 t22504 t22524)))
(.left true 253613281250000000000000000
(.stop 191 t22503 t22273)
(.right false 519062500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t22552 t22521)
(.stop 159 t22553 t22521))
(.left false 406250000000000000000000000
(.stop 191 t22552 t22522)
(.stop 191 t22553 t22522)))))
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22501 t22274)
(.right false 519062500000000000000000000
(.stop 191 t22502 t22523)
(.stop 191 t22502 t22524)))
(.left true 253613281250000000000000000
(.stop 159 t22501 t22273)
(.right false 519062500000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t22554 t22521)
(.stop 191 t22555 t22521))
(.left true 276879882812500000000000000
(.stop 159 t22554 t22522)
(.stop 191 t22555 t22522))))))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22494 t22286)
(.stop 127 t22494 t22285))
(.right true 102812500000000000000000000
(.stop 95 t22495 t22286)
(.stop 159 t22495 t22285)))
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22494 t22278)
(.stop 127 t22494 t22277))
(.right true 102812500000000000000000000
(.stop 95 t22495 t22278)
(.stop 159 t22495 t22277))))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22507 t22252)
(.stop 63 t22508 t22252))
(.right true 102812500000000000000000000
(.stop 63 t22499 t22278)
(.stop 95 t22499 t22277)))
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22500 t22286)
(.left true 463012695312500000000000000
(.stop 95 t22509 t22285)
(.stop 95 t22510 t22285)))
(.right true 102812500000000000000000000
(.stop 95 t22500 t22278)
(.left true 463012695312500000000000000
(.stop 95 t22509 t22277)
(.stop 95 t22510 t22277))))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22511 t22267)
(.left false 406250000000000000000000000
(.stop 127 t22556 t22268)
(.stop 159 t22557 t22268)))
(.right false 424687500000000000000000000
(.stop 159 t22512 t22267)
(.left false 406250000000000000000000000
(.stop 127 t22558 t22268)
(.stop 127 t22559 t22268))))
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22496 t22550)
(.stop 159 t22496 t22332))
(.right true 220312500000000000000000000
(.stop 159 t22496 t22551)
(.stop 191 t22496 t22333)))
(.right false 424687500000000000000000000
(.stop 319 t22498 t22267)
(.right true 220312500000000000000000000
(.stop 127 t22498 t22551)
(.stop 159 t22498 t22333)))))
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 127 t22511 t22523)
(.stop 159 t22511 t22524))
(.right false 519062500000000000000000000
(.stop 191 t22511 t22521)
(.stop 255 t22511 t22522)))
(.right false 519062500000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t22558 t22271)
(.stop 159 t22559 t22271))
(.left false 406250000000000000000000000
(.stop 159 t22558 t22272)
(.stop 319 t22559 t22272))))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22496 t22523)
(.stop 159 t22496 t22524))
(.right false 519062500000000000000000000
(.stop 255 t22496 t22521)
(.stop 255 t22496 t22522)))
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22498 t22523)
(.stop 159 t22498 t22524))
(.right false 519062500000000000000000000
(.stop 255 t22498 t22521)
(.stop 255 t22498 t22522))))))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22507 t22251)
(.stop 95 t22508 t22251))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t22509 t22267)
(.stop 159 t22509 t22268))
(.stop 95 t22510 t22251)))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.stop 127 t22560 t22253)
(.stop 159 t22561 t22253))
(.stop 95 t22508 t22253))
(.left true 463012695312500000000000000
(.right false 519062500000000000000000000
(.stop 255 t22509 t22271)
(.left false 468750000000000000000000000
(.stop 127 t22562 t22272)
(.stop 159 t22563 t22272)))
(.stop 127 t22510 t22253)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22490 t22266)
(.right false 660625000000000000000000000
(.stop 95 t22491 t22335)
(.stop 95 t22491 t22336)))
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t22490 t22264)
(.stop 159 t22491 t22264))
(.left false 437500000000000000000000000
(.stop 127 t22490 t22265)
(.stop 127 t22491 t22265))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22503 t22288)
(.right false 613437500000000000000000000
(.stop 191 t22504 t22564)
(.stop 255 t22504 t22540)))
(.left true 253613281250000000000000000
(.stop 159 t22503 t22287)
(.right false 613437500000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t22552 t22541)
(.stop 191 t22553 t22541))
(.left false 406250000000000000000000000
(.stop 255 t22552 t22539)
(.stop 191 t22553 t22539)))))
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22503 t22290)
(.right true 201953125000000000000000000
(.stop 127 t22504 t22568)
(.left false 406250000000000000000000000
(.stop 159 t22552 t22567)
(.stop 159 t22553 t22567))))
(.left true 253613281250000000000000000
(.stop 159 t22503 t22289)
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t22552 t22542)
(.stop 255 t22552 t22544))
(.left true 276879882812500000000000000
(.stop 159 t22565 t22289)
(.stop 191 t22566 t22289))))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22501 t22288)
(.right true 201953125000000000000000000
(.stop 159 t22502 t22570)
(.stop 255 t22502 t22569)))
(.left true 253613281250000000000000000
(.stop 159 t22501 t22287)
(.right false 613437500000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t22554 t22541)
(.stop 191 t22555 t22541))
(.left true 276879882812500000000000000
(.stop 159 t22554 t22539)
(.stop 191 t22555 t22539)))))
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22501 t22290)
(.right true 201953125000000000000000000
(.stop 159 t22502 t22568)
(.stop 191 t22502 t22567)))
(.left true 253613281250000000000000000
(.stop 159 t22501 t22289)
(.left true 276879882812500000000000000
(.stop 159 t22554 t22289)
(.stop 319 t22555 t22289)))))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22494 t22266)
(.stop 127 t22495 t22266))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22494 t22264)
(.stop 127 t22494 t22265))
(.right false 660625000000000000000000000
(.stop 159 t22495 t22264)
(.stop 159 t22495 t22265))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22499 t22335)
(.stop 127 t22499 t22264))
(.right true 102812500000000000000000000
(.stop 95 t22499 t22336)
(.stop 127 t22499 t22265)))
(.right true 102812500000000000000000000
(.stop 127 t22500 t22266)
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22509 t22264)
(.stop 95 t22510 t22264))
(.left true 463012695312500000000000000
(.stop 95 t22509 t22265)
(.stop 95 t22510 t22265))))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22511 t22564)
(.stop 159 t22511 t22540))
(.left false 406250000000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22556 t22541)
(.stop 159 t22556 t22539))
(.right false 613437500000000000000000000
(.stop 159 t22557 t22541)
(.stop 191 t22557 t22539))))
(.right true 220312500000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t22558 t22288)
(.stop 159 t22559 t22288))
(.left false 406250000000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22558 t22541)
(.stop 159 t22558 t22539))
(.right false 613437500000000000000000000
(.stop 159 t22559 t22541)
(.stop 159 t22559 t22539)))))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t22556 t22290)
(.stop 191 t22557 t22290))
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t22556 t22542)
(.stop 191 t22556 t22544))
(.right false 707812500000000000000000000
(.stop 191 t22557 t22542)
(.stop 191 t22557 t22544))))
(.right true 220312500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t22558 t22290)
(.stop 159 t22559 t22290))
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 159 t22558 t22542)
(.stop 159 t22558 t22544))
(.right false 707812500000000000000000000
(.stop 159 t22559 t22542)
(.stop 159 t22559 t22544))))))
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22496 t22564)
(.stop 191 t22496 t22540))
(.right false 613437500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t22571 t22541)
(.stop 159 t22572 t22541))
(.left false 468750000000000000000000000
(.stop 191 t22571 t22539)
(.stop 159 t22572 t22539))))
(.right true 220312500000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22498 t22564)
(.stop 159 t22498 t22540))
(.right false 613437500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t22573 t22541)
(.stop 159 t22574 t22541))
(.left false 468750000000000000000000000
(.stop 159 t22573 t22539)
(.stop 159 t22574 t22539)))))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.right true 201953125000000000000000000
(.stop 127 t22496 t22568)
(.stop 255 t22496 t22567))
(.left false 468750000000000000000000000
(.stop 159 t22573 t22290)
(.stop 159 t22574 t22290)))
(.left true 351333007812500000000000000
(.left false 468750000000000000000000000
(.stop 319 t22571 t22289)
(.stop 255 t22572 t22289))
(.left false 468750000000000000000000000
(.stop 255 t22573 t22289)
(.stop 255 t22574 t22289))))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t22560 t22457)
(.stop 127 t22560 t22458))
(.right false 613437500000000000000000000
(.stop 127 t22561 t22457)
(.stop 159 t22561 t22458)))
(.stop 95 t22508 t22260))
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22560 t22459)
(.stop 159 t22560 t22460))
(.right true 220312500000000000000000000
(.stop 127 t22561 t22290)
(.stop 191 t22561 t22289)))
(.stop 127 t22508 t22262)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t22509 t22288)
(.left false 468750000000000000000000000
(.stop 191 t22562 t22287)
(.stop 191 t22563 t22287)))
(.stop 127 t22510 t22260))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t22562 t22290)
(.stop 159 t22563 t22290))
(.left false 468750000000000000000000000
(.stop 191 t22562 t22289)
(.stop 191 t22563 t22289)))
(.stop 159 t22510 t22262))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t22575 t22222)
(.stop 47 t22576 t22222))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t22577 t22418)
(.stop 63 t22578 t22418))
(.stop 47 t22576 t22418)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t22579 t22222)
(.stop 63 t22580 t22222))
(.stop 47 t22581 t22222))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22579 t22418)
(.right false 283125000000000000000000000
(.stop 63 t22580 t22224)
(.stop 95 t22580 t22225)))
(.stop 47 t22581 t22418))))
(.left false 375000000000000000000000000
(.stop 47 t22582 t22428)
(.stop 47 t22583 t22428)))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t22577 t22474)
(.right false 471875000000000000000000000
(.stop 63 t22578 t22432)
(.stop 63 t22578 t22434)))
(.stop 47 t22576 t22474))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t22577 t22448)
(.stop 63 t22577 t22450))
(.right false 660625000000000000000000000
(.stop 95 t22578 t22448)
(.right true 176250000000000000000000000
(.stop 63 t22578 t22446)
(.stop 63 t22578 t22262))))
(.stop 47 t22576 t22476)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t22579 t22432)
(.stop 95 t22579 t22434))
(.right false 471875000000000000000000000
(.stop 127 t22580 t22432)
(.right true 176250000000000000000000000
(.stop 95 t22580 t22254)
(.stop 95 t22580 t22253))))
(.stop 63 t22581 t22474))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22579 t22263)
(.right false 660625000000000000000000000
(.stop 95 t22579 t22260)
(.stop 95 t22579 t22262)))
(.right true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22580 t22445)
(.stop 95 t22580 t22446))
(.right false 660625000000000000000000000
(.stop 95 t22580 t22260)
(.stop 95 t22580 t22262))))
(.stop 63 t22581 t22476))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t22582 t22474)
(.stop 47 t22582 t22476))
(.right false 566250000000000000000000000
(.stop 47 t22583 t22474)
(.stop 47 t22583 t22476)))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t22584 t22428)
(.stop 31 t22584 t22585))
(.stop 23 t22586 t22587))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t22588 t22428)
(.stop 47 t22588 t22585))
(.stop 31 t22589 t22587)))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t22590 t22587)
(.stop 15 t22591 t22587))
(.left true 3883203125000000000000000000
(.stop 23 t22592 t22587)
(.stop 15 t22593 t22587)))))
(.left false 750000000000000000000000000
(.left true 1426250000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22594 t22231)
(.right false 47187500000000000000000000
(.stop 95 t22595 t22596)
(.stop 95 t22595 t22597)))
(.left false 562500000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t22594 t22492)
(.right true 176250000000000000000000000
(.stop 95 t22594 t22493)
(.stop 127 t22594 t22295)))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t22595 t22601)
(.right true 102812500000000000000000000
(.stop 95 t22595 t22603)
(.stop 127 t22595 t22602)))
(.right false 141562500000000000000000000
(.stop 127 t22595 t22294)
(.left true 253613281250000000000000000
(.stop 95 t22598 t22295)
(.left false 593750000000000000000000000
(.stop 127 t22599 t22295)
(.stop 127 t22600 t22295)))))))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22604 t22231)
(.right false 47187500000000000000000000
(.stop 95 t22605 t22596)
(.stop 127 t22605 t22597)))
(.left false 562500000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t22606 t22492)
(.stop 95 t22607 t22492))
(.right true 176250000000000000000000000
(.stop 95 t22604 t22493)
(.left true 351333007812500000000000000
(.stop 95 t22606 t22295)
(.stop 95 t22607 t22295))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t22608 t22601)
(.stop 127 t22608 t22294))
(.right true 176250000000000000000000000
(.stop 95 t22609 t22601)
(.stop 127 t22609 t22294)))
(.right true 176250000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22608 t22493)
(.stop 127 t22609 t22493))
(.left true 351333007812500000000000000
(.left false 593750000000000000000000000
(.stop 127 t22610 t22295)
(.stop 127 t22611 t22295))
(.left false 593750000000000000000000000
(.stop 95 t22612 t22295)
(.stop 127 t22613 t22295)))))))
(.right false 94375000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22614 t22231)
(.left true 463012695312500000000000000
(.stop 95 t22615 t22231)
(.stop 95 t22616 t22231)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t22617 t22492)
(.stop 95 t22617 t22497))
(.stop 95 t22618 t22233))
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 127 t22615 t22492)
(.right true 176250000000000000000000000
(.stop 95 t22615 t22493)
(.stop 127 t22615 t22295)))
(.stop 127 t22616 t22233))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t22619 t22596)
(.left true 253613281250000000000000000
(.stop 95 t22620 t22597)
(.stop 127 t22621 t22597)))
(.right false 47187500000000000000000000
(.stop 95 t22622 t22596)
(.left true 253613281250000000000000000
(.stop 95 t22623 t22597)
(.left false 718750000000000000000000000
(.stop 127 t22624 t22597)
(.stop 127 t22625 t22597)))))
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t22619 t22601)
(.right true 102812500000000000000000000
(.stop 95 t22619 t22603)
(.stop 127 t22619 t22602)))
(.right false 141562500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22620 t22294)
(.stop 159 t22621 t22294))
(.left true 253613281250000000000000000
(.stop 95 t22620 t22295)
(.left false 656250000000000000000000000
(.stop 127 t22626 t22295)
(.stop 159 t22627 t22295)))))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22623 t22601)
(.stop 127 t22628 t22601))
(.right true 102812500000000000000000000
(.stop 95 t22622 t22603)
(.stop 127 t22622 t22602)))
(.right false 141562500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22623 t22294)
(.left false 718750000000000000000000000
(.stop 127 t22624 t22294)
(.stop 127 t22625 t22294)))
(.left true 253613281250000000000000000
(.stop 95 t22623 t22295)
(.left false 718750000000000000000000000
(.stop 159 t22624 t22295)
(.stop 159 t22625 t22295)))))))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t22629 t22596)
(.stop 95 t22630 t22596))
(.left true 351333007812500000000000000
(.left false 656250000000000000000000000
(.stop 95 t22631 t22597)
(.stop 127 t22632 t22597))
(.left false 656250000000000000000000000
(.stop 95 t22633 t22597)
(.stop 127 t22634 t22597))))
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22635 t22596)
(.left false 718750000000000000000000000
(.stop 95 t22636 t22596)
(.stop 127 t22637 t22596)))
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22638 t22640)
(.stop 127 t22638 t22639))
(.right true 176250000000000000000000000
(.stop 127 t22641 t22640)
(.stop 127 t22641 t22639)))
(.left false 718750000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t22636 t22640)
(.stop 127 t22636 t22639))
(.right true 176250000000000000000000000
(.stop 127 t22637 t22640)
(.left true 375762939453125000000000000
(.stop 127 t22642 t22639)
(.stop 127 t22643 t22639)))))))
(.left false 687500000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.right true 176250000000000000000000000
(.stop 127 t22629 t22601)
(.left false 656250000000000000000000000
(.stop 127 t22631 t22294)
(.stop 127 t22632 t22294)))
(.right true 176250000000000000000000000
(.left false 656250000000000000000000000
(.stop 95 t22633 t22601)
(.stop 127 t22634 t22601))
(.left false 656250000000000000000000000
(.stop 127 t22633 t22294)
(.stop 127 t22634 t22294))))
(.right true 176250000000000000000000000
(.left true 351333007812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t22629 t22603)
(.stop 127 t22629 t22602))
(.right true 102812500000000000000000000
(.stop 95 t22630 t22603)
(.stop 127 t22630 t22602)))
(.left true 351333007812500000000000000
(.left false 656250000000000000000000000
(.stop 159 t22631 t22295)
(.right false 165156250000000000000000000
(.stop 127 t22632 t22644)
(.stop 127 t22632 t22645)))
(.left false 656250000000000000000000000
(.stop 159 t22633 t22295)
(.right false 165156250000000000000000000
(.stop 127 t22634 t22644)
(.stop 127 t22634 t22645))))))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.stop 127 t22638 t22601)
(.stop 159 t22641 t22601))
(.left false 718750000000000000000000000
(.stop 127 t22636 t22601)
(.right true 102812500000000000000000000
(.stop 95 t22637 t22649)
(.stop 127 t22637 t22648))))
(.left true 351333007812500000000000000
(.right true 102812500000000000000000000
(.stop 127 t22635 t22603)
(.left false 718750000000000000000000000
(.stop 127 t22638 t22602)
(.stop 127 t22641 t22602)))
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22636 t22603)
(.stop 127 t22637 t22603))
(.left false 718750000000000000000000000
(.stop 127 t22636 t22602)
(.stop 159 t22637 t22602)))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22638 t22646)
(.stop 127 t22638 t22647))
(.right false 117968750000000000000000000
(.stop 127 t22641 t22646)
(.stop 127 t22641 t22647)))
(.left false 718750000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22636 t22646)
(.stop 127 t22636 t22647))
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22642 t22646)
(.stop 127 t22643 t22646))
(.left true 375762939453125000000000000
(.stop 127 t22642 t22647)
(.stop 127 t22643 t22647)))))
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.right false 165156250000000000000000000
(.stop 127 t22638 t22644)
(.stop 159 t22638 t22645))
(.right false 165156250000000000000000000
(.stop 159 t22641 t22644)
(.stop 159 t22641 t22645)))
(.left false 718750000000000000000000000
(.right false 165156250000000000000000000
(.stop 159 t22636 t22644)
(.stop 159 t22636 t22645))
(.right false 165156250000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22642 t22644)
(.stop 159 t22643 t22644))
(.left true 375762939453125000000000000
(.stop 159 t22642 t22645)
(.stop 159 t22643 t22645)))))))))
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t22650 t22596)
(.left false 656250000000000000000000000
(.stop 95 t22651 t22597)
(.stop 95 t22652 t22597)))
(.stop 95 t22653 t22231))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22654 t22596)
(.stop 127 t22655 t22596))
(.left false 718750000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22656 t22597)
(.stop 95 t22657 t22597))
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.stop 95 t22658 t22640)
(.stop 127 t22658 t22639))
(.stop 127 t22659 t22597))))
(.right false 47187500000000000000000000
(.stop 95 t22660 t22596)
(.left false 718750000000000000000000000
(.stop 95 t22661 t22597)
(.stop 95 t22662 t22597)))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t22651 t22492)
(.right true 176250000000000000000000000
(.stop 95 t22652 t22601)
(.stop 127 t22652 t22294)))
(.right true 176250000000000000000000000
(.left false 656250000000000000000000000
(.stop 95 t22651 t22493)
(.stop 127 t22652 t22493))
(.left false 656250000000000000000000000
(.stop 127 t22651 t22295)
(.stop 159 t22652 t22295))))
(.right false 141562500000000000000000000
(.stop 95 t22653 t22492)
(.right true 176250000000000000000000000
(.stop 95 t22653 t22493)
(.stop 95 t22653 t22295))))
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.right true 176250000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t22654 t22601)
(.left true 431602783203125000000000000
(.stop 127 t22658 t22601)
(.stop 127 t22659 t22601)))
(.left false 718750000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22656 t22294)
(.stop 95 t22657 t22294))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22658 t22646)
(.stop 127 t22658 t22647))
(.stop 127 t22659 t22294))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22654 t22603)
(.stop 127 t22655 t22603))
(.left false 718750000000000000000000000
(.stop 127 t22654 t22602)
(.left true 431602783203125000000000000
(.stop 127 t22658 t22602)
(.stop 127 t22659 t22602))))
(.left false 718750000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22656 t22295)
(.stop 127 t22657 t22295))
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 127 t22658 t22644)
(.stop 127 t22658 t22645))
(.stop 127 t22659 t22295)))))
(.right false 141562500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22661 t22492)
(.right true 176250000000000000000000000
(.stop 95 t22662 t22601)
(.stop 95 t22662 t22294)))
(.right true 176250000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22661 t22493)
(.stop 127 t22662 t22493))
(.left false 718750000000000000000000000
(.stop 95 t22661 t22295)
(.stop 127 t22662 t22295))))))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22594 t22304)
(.right false 235937500000000000000000000
(.stop 95 t22594 t22669)
(.stop 127 t22594 t22670)))
(.right true 102812500000000000000000000
(.stop 127 t22595 t22304)
(.right false 235937500000000000000000000
(.stop 127 t22595 t22669)
(.stop 127 t22595 t22670))))
(.right false 235937500000000000000000000
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22663 t22243)
(.stop 159 t22664 t22243))
(.left true 253613281250000000000000000
(.stop 127 t22598 t22243)
(.left false 593750000000000000000000000
(.stop 127 t22599 t22243)
(.stop 159 t22600 t22243))))
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22663 t22244)
(.left false 531250000000000000000000000
(.stop 127 t22665 t22244)
(.stop 159 t22666 t22244)))
(.left true 253613281250000000000000000
(.stop 127 t22598 t22244)
(.left false 593750000000000000000000000
(.stop 191 t22599 t22244)
(.right true 220312500000000000000000000
(.stop 127 t22600 t22668)
(.stop 159 t22600 t22667)))))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22604 t22304)
(.left true 351333007812500000000000000
(.stop 127 t22606 t22303)
(.stop 127 t22607 t22303)))
(.right true 102812500000000000000000000
(.stop 127 t22605 t22304)
(.right false 235937500000000000000000000
(.stop 127 t22605 t22669)
(.stop 159 t22605 t22670))))
(.left false 562500000000000000000000000
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22606 t22243)
(.stop 127 t22607 t22243))
(.left true 351333007812500000000000000
(.stop 159 t22606 t22244)
(.stop 159 t22607 t22244)))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.left false 593750000000000000000000000
(.stop 127 t22610 t22243)
(.stop 159 t22611 t22243))
(.left false 593750000000000000000000000
(.stop 127 t22612 t22243)
(.stop 127 t22613 t22243)))
(.left true 351333007812500000000000000
(.left false 593750000000000000000000000
(.stop 159 t22610 t22244)
(.stop 191 t22611 t22244))
(.left false 593750000000000000000000000
(.stop 159 t22612 t22244)
(.stop 191 t22613 t22244))))))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22617 t22242)
(.stop 95 t22618 t22242))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t22617 t22243)
(.stop 127 t22617 t22244))
(.stop 95 t22618 t22241)))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t22615 t22304)
(.stop 159 t22615 t22303))
(.stop 95 t22616 t22242))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.stop 159 t22615 t22243)
(.stop 319 t22615 t22244))
(.stop 127 t22616 t22241))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22594 t22250)
(.stop 127 t22595 t22250))
(.left false 562500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22594 t22674)
(.stop 127 t22594 t22675))
(.right false 330312500000000000000000000
(.stop 127 t22595 t22674)
(.stop 127 t22595 t22675))))
(.left false 562500000000000000000000000
(.right false 330312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22663 t22247)
(.right true 220312500000000000000000000
(.stop 159 t22664 t22672)
(.stop 191 t22664 t22671)))
(.right true 220312500000000000000000000
(.stop 255 t22594 t22506)
(.left true 253613281250000000000000000
(.stop 127 t22663 t22505)
(.stop 191 t22664 t22505))))
(.right false 330312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22598 t22247)
(.right true 220312500000000000000000000
(.stop 159 t22673 t22672)
(.stop 191 t22673 t22671)))
(.right true 220312500000000000000000000
(.stop 255 t22595 t22506)
(.left true 253613281250000000000000000
(.stop 127 t22598 t22505)
(.stop 191 t22673 t22505))))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22604 t22250)
(.left true 351333007812500000000000000
(.stop 127 t22606 t22249)
(.stop 127 t22607 t22249)))
(.right true 102812500000000000000000000
(.stop 127 t22605 t22250)
(.left true 351333007812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22608 t22674)
(.stop 127 t22608 t22675))
(.right false 330312500000000000000000000
(.stop 127 t22609 t22674)
(.stop 127 t22609 t22675)))))
(.left false 562500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.left false 531250000000000000000000000
(.stop 127 t22676 t22247)
(.stop 159 t22677 t22247))
(.left false 531250000000000000000000000
(.stop 127 t22678 t22247)
(.stop 159 t22679 t22247)))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22606 t22506)
(.stop 159 t22606 t22505))
(.left false 531250000000000000000000000
(.stop 159 t22678 t22248)
(.stop 159 t22679 t22248))))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22608 t22672)
(.stop 191 t22608 t22671))
(.left false 593750000000000000000000000
(.stop 159 t22612 t22247)
(.stop 191 t22613 t22247)))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22608 t22506)
(.stop 191 t22608 t22505))
(.right true 220312500000000000000000000
(.stop 159 t22609 t22506)
(.stop 191 t22609 t22505))))))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t22617 t22250)
(.stop 95 t22617 t22249))
(.stop 95 t22618 t22229))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22615 t22250)
(.stop 95 t22616 t22250))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22615 t22674)
(.stop 127 t22615 t22675))
(.stop 95 t22616 t22249))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22617 t22247)
(.stop 159 t22617 t22248))
(.stop 95 t22618 t22228))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t22680 t22247)
(.stop 127 t22681 t22247))
(.stop 255 t22615 t22248))
(.stop 159 t22616 t22228)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t22619 t22304)
(.left true 253613281250000000000000000
(.stop 95 t22623 t22304)
(.stop 127 t22628 t22304)))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t22619 t22669)
(.stop 127 t22619 t22670))
(.right false 235937500000000000000000000
(.stop 127 t22622 t22669)
(.stop 127 t22622 t22670))))
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22620 t22243)
(.left false 656250000000000000000000000
(.stop 191 t22626 t22243)
(.right false 212343750000000000000000000
(.stop 127 t22627 t22682)
(.stop 159 t22627 t22683))))
(.left true 253613281250000000000000000
(.stop 127 t22623 t22243)
(.right false 212343750000000000000000000
(.stop 191 t22628 t22682)
(.stop 255 t22628 t22683))))
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22620 t22244)
(.right true 220312500000000000000000000
(.stop 159 t22621 t22668)
(.left false 656250000000000000000000000
(.stop 159 t22626 t22667)
(.stop 159 t22627 t22667))))
(.left true 253613281250000000000000000
(.stop 127 t22623 t22244)
(.right true 220312500000000000000000000
(.stop 159 t22628 t22668)
(.stop 255 t22628 t22667))))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22629 t22304)
(.stop 159 t22630 t22304))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22629 t22669)
(.stop 127 t22630 t22669))
(.left true 351333007812500000000000000
(.stop 127 t22629 t22670)
(.stop 127 t22630 t22670))))
(.right true 102812500000000000000000000
(.left true 351333007812500000000000000
(.right false 235937500000000000000000000
(.stop 127 t22635 t22684)
(.stop 127 t22635 t22685))
(.right false 235937500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22636 t22684)
(.stop 127 t22637 t22684))
(.left false 718750000000000000000000000
(.stop 95 t22636 t22685)
(.stop 127 t22637 t22685))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22635 t22669)
(.left false 718750000000000000000000000
(.stop 127 t22636 t22669)
(.stop 159 t22637 t22669)))
(.left true 351333007812500000000000000
(.stop 127 t22635 t22670)
(.left false 718750000000000000000000000
(.stop 127 t22636 t22670)
(.stop 127 t22637 t22670))))))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.left false 656250000000000000000000000
(.stop 319 t22631 t22243)
(.right false 212343750000000000000000000
(.stop 159 t22632 t22682)
(.stop 159 t22632 t22683)))
(.left false 656250000000000000000000000
(.right false 212343750000000000000000000
(.stop 127 t22633 t22682)
(.stop 159 t22633 t22683))
(.right false 212343750000000000000000000
(.stop 159 t22634 t22682)
(.stop 159 t22634 t22683))))
(.left true 351333007812500000000000000
(.left false 656250000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22631 t22668)
(.stop 159 t22631 t22667))
(.right true 220312500000000000000000000
(.stop 159 t22632 t22668)
(.stop 159 t22632 t22667)))
(.left false 656250000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22633 t22668)
(.stop 159 t22633 t22667))
(.right true 220312500000000000000000000
(.stop 159 t22634 t22668)
(.stop 159 t22634 t22667)))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22638 t22682)
(.stop 159 t22638 t22683))
(.right false 212343750000000000000000000
(.stop 159 t22641 t22682)
(.stop 159 t22641 t22683)))
(.left false 718750000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22636 t22682)
(.stop 159 t22636 t22683))
(.right false 212343750000000000000000000
(.stop 191 t22637 t22682)
(.stop 159 t22637 t22683))))
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22638 t22668)
(.stop 191 t22638 t22667))
(.right true 220312500000000000000000000
(.stop 159 t22641 t22668)
(.stop 159 t22641 t22667)))
(.left false 718750000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22636 t22668)
(.stop 191 t22636 t22667))
(.right true 220312500000000000000000000
(.stop 159 t22637 t22668)
(.stop 159 t22637 t22667)))))))
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right true 102812500000000000000000000
(.left false 656250000000000000000000000
(.stop 95 t22651 t22304)
(.stop 95 t22652 t22304))
(.right false 235937500000000000000000000
(.stop 159 t22650 t22669)
(.stop 159 t22650 t22670)))
(.right true 102812500000000000000000000
(.stop 95 t22653 t22304)
(.stop 127 t22653 t22303)))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t22651 t22243)
(.left true 431602783203125000000000000
(.stop 127 t22686 t22243)
(.stop 127 t22687 t22243)))
(.left false 656250000000000000000000000
(.stop 159 t22651 t22244)
(.stop 191 t22652 t22244)))
(.right false 235937500000000000000000000
(.stop 127 t22653 t22243)
(.stop 127 t22653 t22244))))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t22654 t22304)
(.right false 235937500000000000000000000
(.stop 127 t22655 t22684)
(.stop 127 t22655 t22685)))
(.right false 235937500000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t22654 t22669)
(.stop 159 t22655 t22669))
(.left false 718750000000000000000000000
(.stop 127 t22654 t22670)
(.stop 127 t22655 t22670))))
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22661 t22304)
(.stop 127 t22662 t22304))
(.right false 235937500000000000000000000
(.stop 127 t22660 t22669)
(.stop 127 t22660 t22670))))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 718750000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22656 t22243)
(.stop 127 t22657 t22243))
(.left true 431602783203125000000000000
(.right false 212343750000000000000000000
(.stop 127 t22658 t22682)
(.stop 127 t22658 t22683))
(.stop 127 t22659 t22243)))
(.left false 718750000000000000000000000
(.stop 127 t22661 t22243)
(.stop 127 t22662 t22243)))
(.left true 463012695312500000000000000
(.left false 718750000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22656 t22244)
(.stop 127 t22657 t22244))
(.left true 431602783203125000000000000
(.stop 159 t22658 t22244)
(.stop 127 t22659 t22244)))
(.stop 159 t22660 t22244)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t22619 t22250)
(.stop 127 t22622 t22250))
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22619 t22674)
(.stop 127 t22619 t22675))
(.right false 330312500000000000000000000
(.stop 127 t22622 t22674)
(.stop 127 t22622 t22675))))
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22620 t22672)
(.stop 159 t22621 t22672))
(.left true 253613281250000000000000000
(.stop 127 t22620 t22671)
(.stop 191 t22621 t22671)))
(.right true 220312500000000000000000000
(.stop 191 t22622 t22672)
(.stop 255 t22622 t22671)))
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t22619 t22506)
(.stop 255 t22619 t22505))
(.right true 220312500000000000000000000
(.stop 159 t22622 t22506)
(.stop 191 t22622 t22505)))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22629 t22250)
(.right true 55078125000000000000000000
(.stop 95 t22630 t22691)
(.stop 127 t22630 t22690)))
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 95 t22635 t22691)
(.stop 127 t22635 t22690))
(.right true 55078125000000000000000000
(.stop 127 t22688 t22691)
(.left false 718750000000000000000000000
(.stop 127 t22636 t22690)
(.stop 127 t22637 t22690)))))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22629 t22674)
(.stop 127 t22629 t22675))
(.right false 330312500000000000000000000
(.stop 127 t22630 t22674)
(.stop 127 t22630 t22675)))
(.left true 351333007812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22635 t22674)
(.stop 127 t22635 t22675))
(.right false 330312500000000000000000000
(.stop 191 t22688 t22674)
(.stop 159 t22688 t22675)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.left false 656250000000000000000000000
(.stop 95 t22651 t22250)
(.stop 127 t22652 t22250))
(.stop 95 t22653 t22250))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22650 t22674)
(.stop 127 t22650 t22675))
(.stop 127 t22653 t22249)))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22689 t22691)
(.left false 718750000000000000000000000
(.stop 127 t22654 t22690)
(.stop 127 t22655 t22690)))
(.left false 718750000000000000000000000
(.stop 95 t22661 t22250)
(.stop 127 t22662 t22250)))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t22654 t22674)
(.stop 127 t22655 t22674))
(.stop 159 t22689 t22675))
(.right false 330312500000000000000000000
(.stop 127 t22660 t22674)
(.stop 127 t22660 t22675))))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22629 t22672)
(.stop 191 t22629 t22671))
(.right true 220312500000000000000000000
(.stop 191 t22630 t22672)
(.stop 255 t22630 t22671)))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22629 t22506)
(.stop 191 t22629 t22505))
(.right true 220312500000000000000000000
(.stop 159 t22630 t22506)
(.stop 191 t22630 t22505))))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22635 t22672)
(.stop 191 t22635 t22671))
(.right true 220312500000000000000000000
(.stop 191 t22688 t22672)
(.stop 191 t22688 t22671)))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22635 t22506)
(.stop 159 t22635 t22505))
(.right true 220312500000000000000000000
(.stop 159 t22688 t22506)
(.stop 159 t22688 t22505)))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t22651 t22247)
(.stop 159 t22652 t22247))
(.right true 220312500000000000000000000
(.stop 159 t22650 t22506)
(.stop 159 t22650 t22505)))
(.right false 330312500000000000000000000
(.stop 127 t22653 t22247)
(.stop 127 t22653 t22248)))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t22654 t22247)
(.stop 191 t22655 t22247))
(.right true 220312500000000000000000000
(.stop 159 t22689 t22506)
(.stop 159 t22689 t22505)))
(.right false 330312500000000000000000000
(.stop 159 t22660 t22247)
(.stop 159 t22660 t22248))))))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22594 t22286)
(.stop 127 t22595 t22286))
(.left false 562500000000000000000000000
(.stop 95 t22594 t22278)
(.stop 127 t22595 t22278)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t22594 t22694)
(.stop 127 t22594 t22695))
(.right true 143203125000000000000000000
(.stop 127 t22595 t22697)
(.stop 159 t22595 t22696)))
(.left false 562500000000000000000000000
(.stop 159 t22594 t22277)
(.stop 159 t22595 t22277))))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 319 t22594 t22550)
(.left true 253613281250000000000000000
(.stop 127 t22663 t22551)
(.stop 159 t22664 t22551)))
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22663 t22332)
(.stop 191 t22664 t22332))
(.left true 253613281250000000000000000
(.stop 127 t22663 t22333)
(.stop 191 t22664 t22333))))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 191 t22595 t22550)
(.stop 191 t22595 t22551))
(.right false 424687500000000000000000000
(.stop 255 t22595 t22332)
(.stop 255 t22595 t22333))))
(.right true 220312500000000000000000000
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22663 t22274)
(.right false 519062500000000000000000000
(.stop 159 t22664 t22523)
(.stop 159 t22664 t22524)))
(.right true 201953125000000000000000000
(.stop 159 t22595 t22693)
(.stop 255 t22595 t22692)))
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22663 t22273)
(.right false 519062500000000000000000000
(.stop 191 t22664 t22521)
(.stop 191 t22664 t22522)))
(.left true 253613281250000000000000000
(.stop 159 t22598 t22273)
(.right false 519062500000000000000000000
(.stop 159 t22673 t22521)
(.stop 159 t22673 t22522)))))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22604 t22286)
(.stop 95 t22604 t22278))
(.right false 471875000000000000000000000
(.stop 159 t22605 t22286)
(.stop 159 t22605 t22278)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22606 t22285)
(.stop 127 t22607 t22285))
(.left true 351333007812500000000000000
(.stop 159 t22608 t22285)
(.stop 159 t22609 t22285)))
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22606 t22277)
(.stop 127 t22607 t22277))
(.left true 351333007812500000000000000
(.stop 127 t22608 t22277)
(.stop 127 t22609 t22277)))))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22614 t22286)
(.left true 463012695312500000000000000
(.stop 127 t22617 t22285)
(.stop 95 t22618 t22285)))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22615 t22286)
(.stop 95 t22616 t22286))
(.left true 463012695312500000000000000
(.stop 159 t22615 t22285)
(.stop 95 t22616 t22285))))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22614 t22278)
(.left true 463012695312500000000000000
(.stop 127 t22617 t22277)
(.stop 95 t22618 t22277)))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22615 t22278)
(.stop 95 t22616 t22278))
(.left true 463012695312500000000000000
(.stop 127 t22615 t22277)
(.stop 95 t22616 t22277))))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22606 t22550)
(.stop 159 t22606 t22551))
(.right false 424687500000000000000000000
(.stop 159 t22606 t22332)
(.stop 191 t22606 t22333)))
(.right false 424687500000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22607 t22550)
(.stop 159 t22607 t22332))
(.right true 220312500000000000000000000
(.stop 159 t22607 t22551)
(.stop 191 t22607 t22333))))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22608 t22550)
(.stop 159 t22608 t22551))
(.right false 424687500000000000000000000
(.stop 159 t22609 t22550)
(.stop 159 t22609 t22551)))
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 191 t22608 t22332)
(.stop 191 t22608 t22333))
(.right false 424687500000000000000000000
(.stop 191 t22609 t22332)
(.stop 159 t22609 t22333)))))
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 159 t22606 t22523)
(.stop 159 t22606 t22524))
(.right false 519062500000000000000000000
(.stop 159 t22607 t22523)
(.stop 159 t22607 t22524)))
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 191 t22606 t22521)
(.stop 191 t22606 t22522))
(.right false 519062500000000000000000000
(.stop 191 t22607 t22521)
(.stop 191 t22607 t22522))))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 159 t22608 t22523)
(.stop 159 t22608 t22524))
(.right false 519062500000000000000000000
(.stop 159 t22609 t22523)
(.stop 159 t22609 t22524)))
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 191 t22608 t22521)
(.stop 159 t22608 t22522))
(.right false 519062500000000000000000000
(.stop 191 t22609 t22521)
(.stop 191 t22609 t22522))))))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22617 t22267)
(.right true 220312500000000000000000000
(.stop 127 t22617 t22551)
(.stop 159 t22617 t22333)))
(.stop 127 t22618 t22251))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t22615 t22550)
(.stop 159 t22615 t22332))
(.right true 220312500000000000000000000
(.stop 159 t22615 t22551)
(.stop 159 t22615 t22333)))
(.stop 159 t22616 t22251)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t22617 t22274)
(.right false 519062500000000000000000000
(.stop 159 t22617 t22521)
(.stop 191 t22617 t22522)))
(.stop 127 t22618 t22253))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22615 t22523)
(.stop 159 t22615 t22524))
(.right false 519062500000000000000000000
(.stop 159 t22615 t22521)
(.stop 159 t22615 t22522)))
(.right true 220312500000000000000000000
(.stop 127 t22616 t22274)
(.stop 159 t22616 t22273))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t22619 t22286)
(.right true 55078125000000000000000000
(.stop 95 t22622 t22700)
(.stop 127 t22622 t22699)))
(.left false 687500000000000000000000000
(.stop 127 t22619 t22278)
(.right true 55078125000000000000000000
(.stop 95 t22622 t22702)
(.stop 127 t22622 t22701))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t22619 t22697)
(.stop 159 t22619 t22696))
(.right true 143203125000000000000000000
(.stop 127 t22622 t22697)
(.stop 127 t22622 t22696)))
(.left false 687500000000000000000000000
(.stop 159 t22619 t22277)
(.stop 159 t22622 t22277))))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22629 t22286)
(.stop 127 t22630 t22286))
(.right true 55078125000000000000000000
(.stop 127 t22705 t22702)
(.stop 127 t22705 t22701)))
(.right false 471875000000000000000000000
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 95 t22635 t22700)
(.stop 127 t22635 t22699))
(.right true 55078125000000000000000000
(.stop 127 t22688 t22700)
(.stop 127 t22688 t22699)))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22635 t22702)
(.stop 127 t22688 t22702))
(.left true 351333007812500000000000000
(.stop 127 t22635 t22701)
(.stop 127 t22688 t22701)))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22629 t22285)
(.right false 424687500000000000000000000
(.stop 127 t22630 t22694)
(.stop 127 t22630 t22695)))
(.left true 351333007812500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22635 t22697)
(.stop 127 t22635 t22696))
(.right true 143203125000000000000000000
(.stop 127 t22688 t22697)
(.stop 159 t22688 t22696))))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22629 t22277)
(.stop 191 t22630 t22277))
(.left true 351333007812500000000000000
(.stop 159 t22635 t22277)
(.right true 143203125000000000000000000
(.stop 127 t22688 t22704)
(.stop 127 t22688 t22703))))))
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22650 t22286)
(.stop 95 t22653 t22286))
(.left true 463012695312500000000000000
(.stop 127 t22650 t22278)
(.stop 95 t22653 t22278)))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 159 t22689 t22700)
(.stop 127 t22689 t22699))
(.right true 55078125000000000000000000
(.stop 95 t22660 t22700)
(.stop 127 t22660 t22699)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22654 t22702)
(.stop 127 t22655 t22702))
(.stop 127 t22689 t22701))
(.right true 55078125000000000000000000
(.stop 95 t22660 t22702)
(.stop 127 t22660 t22701)))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t22650 t22694)
(.stop 127 t22650 t22695))
(.stop 127 t22653 t22285))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22689 t22694)
(.stop 159 t22689 t22695))
(.left false 718750000000000000000000000
(.stop 127 t22661 t22285)
(.stop 127 t22662 t22285))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t22650 t22277)
(.stop 127 t22653 t22277))
(.left true 463012695312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22689 t22704)
(.stop 127 t22689 t22703))
(.stop 159 t22660 t22277)))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22619 t22550)
(.stop 159 t22619 t22551))
(.right false 424687500000000000000000000
(.stop 159 t22622 t22550)
(.stop 159 t22622 t22551)))
(.left false 687500000000000000000000000
(.right false 424687500000000000000000000
(.stop 191 t22619 t22332)
(.stop 191 t22619 t22333))
(.right false 424687500000000000000000000
(.stop 159 t22622 t22332)
(.stop 159 t22622 t22333))))
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t22619 t22693)
(.stop 191 t22619 t22692))
(.stop 255 t22622 t22274))
(.left false 687500000000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22619 t22521)
(.stop 159 t22619 t22522))
(.stop 191 t22622 t22273))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22629 t22550)
(.stop 159 t22629 t22551))
(.right false 424687500000000000000000000
(.stop 159 t22630 t22550)
(.stop 159 t22630 t22551)))
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22629 t22332)
(.stop 159 t22630 t22332))
(.left true 351333007812500000000000000
(.stop 159 t22629 t22333)
(.stop 159 t22630 t22333))))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22635 t22550)
(.stop 159 t22688 t22550))
(.left true 351333007812500000000000000
(.stop 159 t22635 t22551)
(.stop 159 t22688 t22551)))
(.right false 424687500000000000000000000
(.stop 319 t22698 t22332)
(.stop 255 t22698 t22333))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22650 t22550)
(.stop 159 t22650 t22551))
(.right false 424687500000000000000000000
(.stop 159 t22650 t22332)
(.stop 159 t22650 t22333)))
(.right false 424687500000000000000000000
(.stop 127 t22653 t22267)
(.stop 127 t22653 t22268)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22689 t22550)
(.stop 159 t22689 t22551))
(.right false 424687500000000000000000000
(.stop 159 t22689 t22332)
(.stop 159 t22689 t22333)))
(.right true 220312500000000000000000000
(.stop 191 t22660 t22282)
(.stop 191 t22660 t22280)))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 255 t22629 t22274)
(.right false 519062500000000000000000000
(.stop 159 t22630 t22523)
(.stop 159 t22630 t22524)))
(.left true 351333007812500000000000000
(.stop 191 t22635 t22274)
(.stop 319 t22688 t22274)))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 255 t22629 t22273)
(.stop 319 t22630 t22273))
(.left true 351333007812500000000000000
(.stop 191 t22635 t22273)
(.stop 191 t22688 t22273))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 319 t22650 t22274)
(.stop 255 t22650 t22273))
(.right true 220312500000000000000000000
(.stop 159 t22653 t22274)
(.stop 159 t22653 t22273)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t22689 t22274)
(.stop 191 t22689 t22273))
(.right true 220312500000000000000000000
(.stop 159 t22660 t22274)
(.stop 159 t22660 t22273)))))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22594 t22335)
(.stop 95 t22594 t22336))
(.right false 660625000000000000000000000
(.stop 127 t22595 t22335)
(.stop 127 t22595 t22336)))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t22594 t22264)
(.stop 159 t22595 t22264))
(.left false 562500000000000000000000000
(.stop 159 t22594 t22265)
(.stop 159 t22595 t22265))))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22604 t22335)
(.stop 95 t22604 t22336))
(.right false 660625000000000000000000000
(.stop 127 t22605 t22335)
(.stop 127 t22605 t22336)))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22606 t22264)
(.stop 127 t22607 t22264))
(.left true 351333007812500000000000000
(.stop 127 t22608 t22264)
(.stop 127 t22609 t22264)))
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22606 t22265)
(.stop 127 t22607 t22265))
(.left true 351333007812500000000000000
(.stop 127 t22608 t22265)
(.stop 127 t22609 t22265)))))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22614 t22335)
(.stop 127 t22614 t22336))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22615 t22335)
(.stop 95 t22616 t22335))
(.left true 463012695312500000000000000
(.stop 95 t22615 t22336)
(.stop 95 t22616 t22336))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22617 t22264)
(.stop 95 t22618 t22264))
(.left true 463012695312500000000000000
(.stop 127 t22617 t22265)
(.stop 95 t22618 t22265)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22615 t22264)
(.stop 95 t22616 t22264))
(.left true 463012695312500000000000000
(.stop 127 t22615 t22265)
(.stop 95 t22616 t22265)))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 562500000000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t22594 t22570)
(.stop 255 t22594 t22569))
(.right true 201953125000000000000000000
(.stop 159 t22595 t22570)
(.stop 191 t22595 t22569)))
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22663 t22287)
(.right false 613437500000000000000000000
(.stop 191 t22664 t22541)
(.stop 191 t22664 t22539)))
(.left true 253613281250000000000000000
(.stop 159 t22598 t22287)
(.stop 255 t22673 t22287))))
(.right true 220312500000000000000000000
(.left false 562500000000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t22594 t22568)
(.stop 191 t22594 t22567))
(.stop 255 t22595 t22290))
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22663 t22289)
(.stop 255 t22664 t22289))
(.stop 255 t22595 t22289))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.right true 201953125000000000000000000
(.stop 159 t22606 t22570)
(.stop 191 t22606 t22569))
(.right false 613437500000000000000000000
(.stop 159 t22607 t22564)
(.stop 159 t22607 t22540)))
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.stop 191 t22606 t22541)
(.stop 191 t22606 t22539))
(.right false 613437500000000000000000000
(.stop 255 t22607 t22541)
(.stop 255 t22607 t22539))))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22608 t22288)
(.stop 255 t22609 t22288))
(.left true 351333007812500000000000000
(.stop 255 t22608 t22287)
(.right false 613437500000000000000000000
(.stop 191 t22609 t22541)
(.stop 191 t22609 t22539)))))
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.stop 255 t22606 t22290)
(.right true 201953125000000000000000000
(.stop 127 t22607 t22568)
(.stop 191 t22607 t22567)))
(.left true 351333007812500000000000000
(.right false 707812500000000000000000000
(.stop 191 t22606 t22542)
(.stop 191 t22606 t22544))
(.left false 531250000000000000000000000
(.stop 255 t22678 t22289)
(.stop 191 t22679 t22289))))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22608 t22290)
(.stop 191 t22609 t22290))
(.left true 351333007812500000000000000
(.stop 191 t22608 t22289)
(.stop 255 t22609 t22289)))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t22706 t22288)
(.stop 159 t22707 t22288))
(.left false 531250000000000000000000000
(.stop 191 t22706 t22287)
(.stop 191 t22707 t22287)))
(.right true 220312500000000000000000000
(.stop 127 t22618 t22288)
(.stop 127 t22618 t22287)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t22706 t22290)
(.stop 159 t22707 t22290))
(.left false 531250000000000000000000000
(.stop 191 t22706 t22289)
(.stop 159 t22707 t22289)))
(.right true 220312500000000000000000000
(.stop 127 t22618 t22290)
(.stop 159 t22618 t22289))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t22615 t22288)
(.stop 319 t22615 t22287))
(.right true 220312500000000000000000000
(.stop 127 t22616 t22288)
(.stop 159 t22616 t22287)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22615 t22290)
(.stop 255 t22615 t22289))
(.right true 220312500000000000000000000
(.stop 127 t22616 t22290)
(.stop 159 t22616 t22289))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t22619 t22335)
(.right true 55078125000000000000000000
(.stop 95 t22619 t22709)
(.stop 95 t22619 t22708)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22622 t22711)
(.stop 127 t22622 t22710))
(.right true 55078125000000000000000000
(.stop 95 t22622 t22709)
(.stop 95 t22622 t22708))))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t22619 t22264)
(.stop 159 t22622 t22264))
(.left false 687500000000000000000000000
(.stop 159 t22619 t22265)
(.stop 159 t22622 t22265))))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t22705 t22711)
(.stop 127 t22705 t22710))
(.right true 55078125000000000000000000
(.stop 127 t22705 t22709)
(.stop 127 t22705 t22708)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22635 t22711)
(.stop 127 t22688 t22711))
(.left true 351333007812500000000000000
(.stop 127 t22635 t22710)
(.stop 127 t22688 t22710)))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22635 t22709)
(.stop 127 t22688 t22709))
(.stop 159 t22698 t22708))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22650 t22335)
(.stop 95 t22653 t22335))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t22650 t22709)
(.stop 95 t22650 t22708))
(.stop 95 t22653 t22336)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22654 t22711)
(.stop 127 t22655 t22711))
(.stop 127 t22689 t22710))
(.right true 55078125000000000000000000
(.stop 127 t22660 t22711)
(.stop 95 t22660 t22710)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22654 t22709)
(.stop 127 t22655 t22709))
(.stop 127 t22689 t22708))
(.right true 55078125000000000000000000
(.stop 127 t22660 t22709)
(.stop 95 t22660 t22708))))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t22705 t22713)
(.stop 159 t22705 t22712))
(.right true 143203125000000000000000000
(.stop 127 t22698 t22713)
(.stop 159 t22698 t22712)))
(.left false 687500000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t22705 t22715)
(.stop 159 t22705 t22714))
(.right true 143203125000000000000000000
(.stop 127 t22698 t22715)
(.stop 127 t22698 t22714))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22650 t22264)
(.stop 127 t22653 t22264))
(.left true 463012695312500000000000000
(.stop 127 t22650 t22265)
(.stop 127 t22653 t22265)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22689 t22264)
(.stop 127 t22660 t22264))
(.left true 463012695312500000000000000
(.stop 159 t22689 t22265)
(.stop 127 t22660 t22265)))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t22619 t22288)
(.stop 191 t22622 t22288))
(.left false 687500000000000000000000000
(.stop 191 t22619 t22290)
(.stop 159 t22622 t22290)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t22619 t22287)
(.stop 159 t22622 t22287))
(.left false 687500000000000000000000000
(.stop 191 t22619 t22289)
(.stop 159 t22622 t22289))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22629 t22288)
(.stop 255 t22630 t22288))
(.left true 351333007812500000000000000
(.stop 159 t22635 t22288)
(.stop 191 t22688 t22288)))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22629 t22287)
(.stop 255 t22630 t22287))
(.left true 351333007812500000000000000
(.stop 159 t22635 t22287)
(.stop 159 t22688 t22287))))
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22629 t22290)
(.stop 191 t22630 t22290))
(.right true 201953125000000000000000000
(.stop 159 t22698 t22568)
(.stop 159 t22698 t22567)))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22629 t22289)
(.stop 191 t22630 t22289))
(.stop 255 t22698 t22289))))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t22650 t22288)
(.stop 191 t22650 t22287))
(.right true 220312500000000000000000000
(.stop 159 t22653 t22288)
(.stop 159 t22653 t22287)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22689 t22288)
(.stop 159 t22660 t22288))
(.left true 463012695312500000000000000
(.stop 159 t22689 t22287)
(.stop 159 t22660 t22287))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22650 t22290)
(.stop 191 t22650 t22289))
(.right true 220312500000000000000000000
(.stop 159 t22653 t22290)
(.stop 159 t22653 t22289)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22689 t22290)
(.stop 159 t22660 t22290))
(.left true 463012695312500000000000000
(.stop 159 t22689 t22289)
(.stop 159 t22660 t22289)))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22716 t22222)
(.right false 94375000000000000000000000
(.stop 95 t22717 t22231)
(.stop 95 t22717 t22233)))
(.stop 63 t22718 t22222))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22716 t22224)
(.left true 611918945312500000000000000
(.stop 95 t22719 t22224)
(.stop 63 t22720 t22224)))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22721 t22225)
(.stop 63 t22722 t22225))
(.right true 176250000000000000000000000
(.stop 95 t22717 t22229)
(.stop 95 t22717 t22228))))
(.stop 63 t22718 t22418)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 687500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22723 t22231)
(.left true 611918945312500000000000000
(.stop 95 t22724 t22233)
(.stop 63 t22725 t22233)))
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22726 t22231)
(.stop 63 t22727 t22231))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22233)
(.stop 63 t22727 t22233))))
(.stop 159 t22728 t22222))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22724 t22224)
(.stop 63 t22725 t22224))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t22726 t22242)
(.stop 127 t22726 t22241))
(.stop 95 t22727 t22224)))
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22229)
(.stop 63 t22725 t22229))
(.left true 611918945312500000000000000
(.stop 95 t22724 t22228)
(.stop 63 t22725 t22228)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22726 t22229)
(.stop 95 t22727 t22229))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22228)
(.stop 95 t22727 t22228)))))
(.right false 283125000000000000000000000
(.stop 95 t22728 t22224)
(.left false 687500000000000000000000000
(.stop 63 t22729 t22225)
(.stop 63 t22730 t22225))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t22731 t22428)
(.stop 31 t22732 t22428))
(.left true 1147050781250000000000000000
(.stop 47 t22733 t22428)
(.stop 31 t22734 t22428))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22716 t22252)
(.stop 95 t22716 t22254))
(.right false 471875000000000000000000000
(.stop 127 t22717 t22252)
(.left true 611918945312500000000000000
(.stop 95 t22719 t22254)
(.stop 63 t22720 t22254))))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22716 t22251)
(.stop 127 t22717 t22251))
(.left false 562500000000000000000000000
(.stop 95 t22716 t22253)
(.left true 611918945312500000000000000
(.stop 95 t22719 t22253)
(.stop 63 t22720 t22253)))))
(.left false 562500000000000000000000000
(.stop 63 t22735 t22474)
(.stop 63 t22736 t22474)))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22716 t22445)
(.stop 127 t22716 t22446))
(.right true 102812500000000000000000000
(.stop 95 t22717 t22266)
(.right false 660625000000000000000000000
(.stop 95 t22717 t22264)
(.stop 95 t22717 t22265))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22716 t22260)
(.left true 611918945312500000000000000
(.stop 95 t22721 t22262)
(.stop 63 t22722 t22262)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22719 t22260)
(.stop 63 t22720 t22260))
(.left true 611918945312500000000000000
(.stop 95 t22719 t22262)
(.stop 63 t22720 t22262)))))
(.left false 562500000000000000000000000
(.stop 63 t22735 t22476)
(.stop 63 t22736 t22476))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22252)
(.stop 63 t22725 t22252))
(.left true 611918945312500000000000000
(.stop 127 t22724 t22254)
(.stop 63 t22725 t22254)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t22726 t22286)
(.stop 95 t22726 t22285))
(.stop 95 t22727 t22252))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22726 t22278)
(.stop 63 t22727 t22278))
(.left true 611918945312500000000000000
(.stop 95 t22726 t22277)
(.stop 95 t22727 t22277)))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22251)
(.stop 63 t22725 t22251))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22251)
(.stop 95 t22727 t22251)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22724 t22253)
(.stop 95 t22725 t22253))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22253)
(.stop 95 t22727 t22253)))))
(.left false 687500000000000000000000000
(.stop 95 t22729 t22474)
(.right true 176250000000000000000000000
(.stop 95 t22730 t22339)
(.stop 95 t22730 t22737))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22266)
(.stop 63 t22725 t22266))
(.right false 660625000000000000000000000
(.stop 127 t22723 t22264)
(.stop 127 t22723 t22265)))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t22726 t22335)
(.stop 95 t22726 t22336))
(.stop 95 t22727 t22266))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22726 t22264)
(.stop 95 t22727 t22264))
(.stop 159 t22738 t22265))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22724 t22260)
(.stop 95 t22725 t22260))
(.left true 611918945312500000000000000
(.stop 127 t22724 t22262)
(.stop 95 t22725 t22262)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22726 t22260)
(.stop 95 t22727 t22260))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22262)
(.stop 95 t22727 t22262)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t22729 t22263)
(.stop 95 t22730 t22263))
(.left false 687500000000000000000000000
(.stop 63 t22729 t22739)
(.stop 95 t22730 t22739))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.stop 95 t22740 t22474)
(.left true 1147050781250000000000000000
(.stop 47 t22731 t22476)
(.stop 31 t22732 t22476)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t22733 t22474)
(.stop 31 t22734 t22474))
(.left true 1147050781250000000000000000
(.stop 47 t22733 t22476)
(.stop 31 t22734 t22476)))))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t22741 t22428)
(.stop 31 t22741 t22585))
(.right false 377500000000000000000000000
(.stop 31 t22742 t22428)
(.stop 31 t22742 t22585)))
(.left false 625000000000000000000000000
(.stop 23 t22743 t22587)
(.stop 23 t22744 t22587)))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t22745 t22587)
(.stop 15 t22746 t22587))
(.left false 625000000000000000000000000
(.stop 15 t22747 t22587)
(.stop 15 t22748 t22587)))))
(.left true 1426250000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t22749 t22596)
(.left true 253613281250000000000000000
(.stop 95 t22750 t22597)
(.left false 781250000000000000000000000
(.stop 127 t22751 t22597)
(.stop 127 t22752 t22597))))
(.right false 47187500000000000000000000
(.stop 127 t22753 t22596)
(.left true 253613281250000000000000000
(.stop 95 t22754 t22597)
(.left false 843750000000000000000000000
(.stop 127 t22755 t22597)
(.stop 127 t22756 t22597)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22750 t22601)
(.stop 127 t22758 t22601))
(.right true 102812500000000000000000000
(.stop 95 t22749 t22603)
(.stop 127 t22749 t22602)))
(.right false 141562500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22754 t22601)
(.stop 127 t22757 t22601))
(.right true 102812500000000000000000000
(.stop 127 t22753 t22603)
(.stop 127 t22753 t22602))))
(.right false 141562500000000000000000000
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22750 t22294)
(.left false 781250000000000000000000000
(.stop 127 t22751 t22294)
(.stop 127 t22752 t22294)))
(.left true 253613281250000000000000000
(.stop 95 t22754 t22294)
(.stop 127 t22757 t22294)))
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22750 t22295)
(.right false 165156250000000000000000000
(.stop 127 t22758 t22644)
(.stop 159 t22758 t22645)))
(.left true 253613281250000000000000000
(.stop 95 t22754 t22295)
(.right false 165156250000000000000000000
(.stop 127 t22757 t22644)
(.stop 127 t22757 t22645)))))))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.stop 95 t22759 t22596)
(.stop 127 t22760 t22596))
(.left false 781250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22761 t22596)
(.stop 127 t22762 t22596))
(.left true 375762939453125000000000000
(.stop 127 t22763 t22596)
(.right false 23593750000000000000000000
(.stop 95 t22764 t22765)
(.stop 127 t22764 t22766)))))
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t22759 t22640)
(.stop 159 t22759 t22639))
(.right true 176250000000000000000000000
(.stop 127 t22760 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22760 t22767)
(.stop 127 t22760 t22768))))
(.left false 781250000000000000000000000
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22761 t22640)
(.stop 127 t22762 t22640))
(.left true 375762939453125000000000000
(.right false 70781250000000000000000000
(.stop 127 t22761 t22767)
(.stop 127 t22761 t22768))
(.right false 70781250000000000000000000
(.stop 127 t22762 t22767)
(.stop 127 t22762 t22768))))
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22763 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22764 t22771)
(.stop 127 t22764 t22772)))
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22763 t22767)
(.stop 127 t22764 t22767))
(.left true 375762939453125000000000000
(.stop 127 t22763 t22768)
(.left false 796875000000000000000000000
(.stop 127 t22769 t22768)
(.stop 127 t22770 t22768))))))))
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.stop 127 t22773 t22596)
(.stop 127 t22774 t22596))
(.left false 843750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22596)
(.right false 23593750000000000000000000
(.stop 127 t22776 t22765)
(.left false 828125000000000000000000000
(.stop 127 t22777 t22766)
(.stop 127 t22778 t22766))))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22596)
(.right false 23593750000000000000000000
(.stop 127 t22780 t22765)
(.left false 859375000000000000000000000
(.stop 127 t22781 t22766)
(.stop 127 t22782 t22766))))))
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t22773 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22773 t22767)
(.stop 127 t22773 t22768)))
(.right true 176250000000000000000000000
(.stop 127 t22774 t22640)
(.stop 127 t22774 t22639)))
(.left false 843750000000000000000000000
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22775 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22776 t22771)
(.right true 102812500000000000000000000
(.stop 127 t22776 t22784)
(.stop 127 t22776 t22783))))
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22767)
(.left false 828125000000000000000000000
(.stop 127 t22777 t22767)
(.stop 127 t22778 t22767)))
(.left true 375762939453125000000000000
(.stop 127 t22775 t22768)
(.left false 828125000000000000000000000
(.stop 127 t22777 t22768)
(.stop 127 t22778 t22768)))))
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22779 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22780 t22771)
(.right true 102812500000000000000000000
(.stop 127 t22780 t22784)
(.stop 127 t22780 t22783))))
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22779 t22767)
(.left false 859375000000000000000000000
(.stop 127 t22781 t22767)
(.stop 127 t22782 t22767)))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22768)
(.left false 859375000000000000000000000
(.stop 127 t22781 t22768)
(.stop 127 t22782 t22768)))))))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22785 t22596)
(.stop 95 t22786 t22596))
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 95 t22787 t22765)
(.stop 127 t22787 t22766))
(.right false 23593750000000000000000000
(.stop 95 t22788 t22765)
(.stop 127 t22788 t22766))))
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.stop 127 t22785 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22785 t22767)
(.stop 127 t22785 t22768)))
(.right true 176250000000000000000000000
(.stop 127 t22786 t22640)
(.stop 127 t22786 t22639)))
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22787 t22771)
(.stop 127 t22787 t22772))
(.right false 70781250000000000000000000
(.stop 159 t22787 t22767)
(.left false 796875000000000000000000000
(.stop 127 t22789 t22768)
(.stop 127 t22790 t22768))))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22788 t22771)
(.stop 127 t22788 t22772))
(.right false 70781250000000000000000000
(.stop 127 t22788 t22767)
(.stop 127 t22788 t22768))))))
(.right false 47187500000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t22791 t22596)
(.left true 496749267578125000000000000
(.stop 95 t22792 t22596)
(.stop 95 t22793 t22596)))
(.left false 781250000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t22794 t22597)
(.stop 95 t22795 t22597))
(.left true 496749267578125000000000000
(.stop 127 t22792 t22597)
(.stop 95 t22793 t22597)))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22796 t22765)
(.left false 828125000000000000000000000
(.stop 127 t22797 t22766)
(.stop 127 t22798 t22766)))
(.right false 23593750000000000000000000
(.stop 127 t22799 t22765)
(.left false 828125000000000000000000000
(.stop 127 t22800 t22766)
(.stop 127 t22801 t22766))))
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22802 t22765)
(.left false 859375000000000000000000000
(.stop 127 t22803 t22766)
(.stop 127 t22804 t22766)))
(.right false 23593750000000000000000000
(.stop 127 t22805 t22765)
(.left false 859375000000000000000000000
(.stop 127 t22806 t22766)
(.stop 127 t22807 t22766)))))
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22796 t22771)
(.right true 102812500000000000000000000
(.stop 127 t22796 t22784)
(.stop 127 t22796 t22783)))
(.right false 70781250000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t22797 t22767)
(.stop 127 t22798 t22767))
(.left false 828125000000000000000000000
(.stop 127 t22797 t22768)
(.stop 127 t22798 t22768))))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22799 t22771)
(.right true 102812500000000000000000000
(.stop 127 t22799 t22784)
(.stop 127 t22799 t22783)))
(.right false 70781250000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t22800 t22767)
(.stop 127 t22801 t22767))
(.left false 828125000000000000000000000
(.stop 127 t22800 t22768)
(.stop 127 t22801 t22768)))))
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22803 t22771)
(.stop 127 t22804 t22771))
(.right true 102812500000000000000000000
(.stop 127 t22802 t22784)
(.stop 127 t22802 t22783)))
(.right false 70781250000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22803 t22767)
(.stop 127 t22804 t22767))
(.left false 859375000000000000000000000
(.stop 127 t22803 t22768)
(.stop 127 t22804 t22768))))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22806 t22771)
(.stop 127 t22807 t22771))
(.right true 102812500000000000000000000
(.stop 127 t22805 t22784)
(.stop 127 t22805 t22783)))
(.right false 70781250000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22806 t22767)
(.stop 127 t22807 t22767))
(.left false 859375000000000000000000000
(.stop 127 t22806 t22768)
(.stop 127 t22807 t22768)))))))
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22596)
(.stop 95 t22809 t22596))
(.left true 496749267578125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22810 t22765)
(.stop 127 t22810 t22766))
(.stop 95 t22811 t22596)))
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.stop 127 t22808 t22640)
(.stop 127 t22808 t22639))
(.stop 95 t22809 t22597))
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22810 t22771)
(.stop 127 t22810 t22772))
(.right false 70781250000000000000000000
(.stop 127 t22810 t22767)
(.stop 127 t22810 t22768)))
(.stop 95 t22811 t22597)))))))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22759 t22649)
(.stop 127 t22759 t22648))
(.right true 102812500000000000000000000
(.stop 95 t22760 t22649)
(.stop 127 t22760 t22648)))
(.left false 781250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t22812 t22649)
(.left true 375762939453125000000000000
(.stop 127 t22761 t22648)
(.stop 127 t22762 t22648)))
(.right true 102812500000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22763 t22649)
(.stop 127 t22764 t22649))
(.left true 375762939453125000000000000
(.stop 127 t22763 t22648)
(.right false 117968750000000000000000000
(.stop 127 t22764 t22813)
(.stop 127 t22764 t22814))))))
(.left true 351333007812500000000000000
(.right true 102812500000000000000000000
(.stop 127 t22815 t22603)
(.left false 781250000000000000000000000
(.stop 127 t22759 t22602)
(.stop 127 t22760 t22602)))
(.right true 102812500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22812 t22603)
(.left true 375762939453125000000000000
(.stop 127 t22763 t22603)
(.stop 127 t22764 t22603)))
(.left false 781250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22761 t22602)
(.stop 127 t22762 t22602))
(.left true 375762939453125000000000000
(.stop 127 t22763 t22602)
(.stop 159 t22764 t22602))))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22759 t22646)
(.stop 127 t22759 t22647))
(.right false 117968750000000000000000000
(.stop 127 t22760 t22646)
(.stop 127 t22760 t22647)))
(.left false 781250000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22761 t22646)
(.stop 127 t22762 t22646))
(.left true 375762939453125000000000000
(.stop 159 t22761 t22647)
(.stop 159 t22762 t22647)))
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22763 t22646)
(.left false 796875000000000000000000000
(.stop 127 t22769 t22646)
(.stop 127 t22770 t22646)))
(.left true 375762939453125000000000000
(.stop 159 t22763 t22647)
(.left false 796875000000000000000000000
(.stop 127 t22769 t22647)
(.stop 159 t22770 t22647))))))
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right false 165156250000000000000000000
(.stop 159 t22759 t22644)
(.stop 159 t22759 t22645))
(.right false 165156250000000000000000000
(.stop 159 t22760 t22644)
(.stop 159 t22760 t22645)))
(.left false 781250000000000000000000000
(.right false 165156250000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22761 t22644)
(.stop 159 t22762 t22644))
(.left true 375762939453125000000000000
(.stop 159 t22761 t22645)
(.stop 159 t22762 t22645)))
(.right false 165156250000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22763 t22644)
(.stop 159 t22764 t22644))
(.left true 375762939453125000000000000
(.stop 159 t22763 t22645)
(.stop 159 t22764 t22645)))))))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.right true 102812500000000000000000000
(.stop 127 t22817 t22649)
(.left false 843750000000000000000000000
(.stop 127 t22773 t22648)
(.stop 127 t22774 t22648)))
(.left false 843750000000000000000000000
(.right true 102812500000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22649)
(.stop 127 t22776 t22649))
(.left true 375762939453125000000000000
(.stop 127 t22775 t22648)
(.right false 117968750000000000000000000
(.stop 127 t22776 t22813)
(.stop 127 t22776 t22814))))
(.right true 102812500000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22779 t22649)
(.stop 127 t22780 t22649))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22648)
(.right false 117968750000000000000000000
(.stop 127 t22780 t22813)
(.stop 127 t22780 t22814))))))
(.left true 351333007812500000000000000
(.right true 102812500000000000000000000
(.stop 127 t22817 t22603)
(.left false 843750000000000000000000000
(.stop 127 t22773 t22602)
(.stop 127 t22774 t22602)))
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22603)
(.stop 127 t22776 t22603))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22603)
(.stop 127 t22780 t22603)))
(.left false 843750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22602)
(.stop 191 t22776 t22602))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22602)
(.stop 159 t22780 t22602))))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22773 t22646)
(.stop 127 t22773 t22647))
(.right false 117968750000000000000000000
(.stop 127 t22774 t22646)
(.stop 127 t22774 t22647)))
(.left false 843750000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22646)
(.left false 828125000000000000000000000
(.stop 159 t22777 t22646)
(.stop 159 t22778 t22646)))
(.left true 375762939453125000000000000
(.stop 159 t22775 t22647)
(.left false 828125000000000000000000000
(.stop 159 t22777 t22647)
(.stop 159 t22778 t22647))))
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22779 t22646)
(.left false 859375000000000000000000000
(.stop 159 t22781 t22646)
(.stop 127 t22782 t22646)))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22647)
(.left false 859375000000000000000000000
(.stop 127 t22781 t22647)
(.stop 127 t22782 t22647))))))
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.right false 165156250000000000000000000
(.stop 127 t22773 t22644)
(.stop 127 t22773 t22645))
(.right false 165156250000000000000000000
(.stop 127 t22774 t22644)
(.stop 127 t22774 t22645)))
(.left false 843750000000000000000000000
(.right false 165156250000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22775 t22644)
(.stop 191 t22776 t22644))
(.left true 375762939453125000000000000
(.stop 159 t22775 t22645)
(.stop 159 t22776 t22645)))
(.right false 165156250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22779 t22644)
(.stop 159 t22780 t22644))
(.stop 191 t22816 t22645)))))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.right true 176250000000000000000000000
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.right true 102812500000000000000000000
(.stop 95 t22785 t22649)
(.stop 127 t22785 t22648))
(.right true 102812500000000000000000000
(.stop 95 t22786 t22649)
(.stop 127 t22786 t22648)))
(.right true 102812500000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22787 t22649)
(.stop 127 t22788 t22649))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22787 t22813)
(.stop 127 t22787 t22814))
(.stop 127 t22788 t22648))))
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 159 t22785 t22646)
(.stop 191 t22785 t22647))
(.stop 159 t22786 t22294))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 796875000000000000000000000
(.stop 127 t22789 t22646)
(.stop 127 t22790 t22646))
(.left false 796875000000000000000000000
(.stop 127 t22789 t22647)
(.stop 159 t22790 t22647)))
(.right false 117968750000000000000000000
(.stop 127 t22788 t22646)
(.stop 127 t22788 t22647)))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22818 t22603)
(.left true 431602783203125000000000000
(.stop 127 t22787 t22603)
(.stop 127 t22788 t22603)))
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22785 t22602)
(.stop 127 t22786 t22602))
(.left true 431602783203125000000000000
(.stop 159 t22787 t22602)
(.stop 127 t22788 t22602))))
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 159 t22785 t22644)
(.stop 159 t22785 t22645))
(.right false 165156250000000000000000000
(.stop 127 t22786 t22644)
(.stop 127 t22786 t22645)))
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 191 t22787 t22644)
(.stop 159 t22787 t22645))
(.right false 165156250000000000000000000
(.stop 127 t22788 t22644)
(.stop 127 t22788 t22645))))))
(.right false 141562500000000000000000000
(.left false 781250000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t22791 t22601)
(.stop 127 t22791 t22294))
(.right true 176250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22792 t22601)
(.stop 95 t22793 t22601))
(.left true 496749267578125000000000000
(.stop 127 t22792 t22294)
(.stop 95 t22793 t22294))))
(.right true 176250000000000000000000000
(.left false 781250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22791 t22603)
(.stop 127 t22791 t22602))
(.right true 102812500000000000000000000
(.stop 127 t22819 t22603)
(.stop 127 t22819 t22602)))
(.left false 781250000000000000000000000
(.stop 127 t22791 t22295)
(.left true 496749267578125000000000000
(.stop 127 t22792 t22295)
(.stop 95 t22793 t22295))))))
(.left true 463012695312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.right true 102812500000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22796 t22649)
(.stop 127 t22799 t22649))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22796 t22813)
(.stop 127 t22796 t22814))
(.right false 117968750000000000000000000
(.stop 127 t22799 t22813)
(.stop 127 t22799 t22814))))
(.right true 102812500000000000000000000
(.left true 431602783203125000000000000
(.left false 859375000000000000000000000
(.stop 127 t22803 t22649)
(.stop 127 t22804 t22649))
(.left false 859375000000000000000000000
(.stop 127 t22806 t22649)
(.stop 127 t22807 t22649)))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22802 t22813)
(.stop 127 t22802 t22814))
(.right false 117968750000000000000000000
(.stop 127 t22805 t22813)
(.stop 127 t22805 t22814)))))
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22796 t22603)
(.stop 127 t22799 t22603))
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22802 t22821)
(.stop 127 t22802 t22820))
(.right true 55078125000000000000000000
(.stop 127 t22805 t22821)
(.stop 127 t22805 t22820))))
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.stop 191 t22796 t22602)
(.stop 127 t22799 t22602))
(.left true 431602783203125000000000000
(.stop 159 t22802 t22602)
(.stop 159 t22805 t22602)))))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 828125000000000000000000000
(.stop 159 t22797 t22646)
(.stop 159 t22798 t22646))
(.left false 828125000000000000000000000
(.stop 159 t22797 t22647)
(.stop 159 t22798 t22647)))
(.right false 117968750000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t22800 t22646)
(.stop 127 t22801 t22646))
(.stop 127 t22799 t22647)))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 859375000000000000000000000
(.stop 159 t22803 t22646)
(.stop 127 t22804 t22646))
(.left false 859375000000000000000000000
(.stop 127 t22803 t22647)
(.stop 127 t22804 t22647)))
(.right false 117968750000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22806 t22646)
(.stop 127 t22807 t22646))
(.stop 159 t22805 t22647))))
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t22797 t22644)
(.stop 127 t22798 t22644))
(.stop 159 t22796 t22645))
(.right false 165156250000000000000000000
(.stop 127 t22799 t22644)
(.stop 127 t22799 t22645)))
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 159 t22802 t22644)
(.stop 127 t22802 t22645))
(.right false 165156250000000000000000000
(.stop 127 t22805 t22644)
(.stop 127 t22805 t22645))))))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.right true 176250000000000000000000000
(.left true 496749267578125000000000000
(.right true 102812500000000000000000000
(.stop 95 t22808 t22649)
(.stop 127 t22808 t22648))
(.stop 95 t22809 t22601))
(.left true 496749267578125000000000000
(.stop 127 t22808 t22294)
(.stop 95 t22809 t22294)))
(.right true 176250000000000000000000000
(.left true 496749267578125000000000000
(.right true 102812500000000000000000000
(.stop 127 t22810 t22649)
(.stop 127 t22810 t22648))
(.stop 127 t22811 t22601))
(.left true 496749267578125000000000000
(.stop 159 t22810 t22294)
(.stop 95 t22811 t22294))))
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22603)
(.stop 95 t22809 t22603))
(.left true 496749267578125000000000000
(.stop 127 t22808 t22602)
(.stop 95 t22809 t22602)))
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22810 t22603)
(.stop 95 t22811 t22603))
(.left true 496749267578125000000000000
(.stop 127 t22810 t22602)
(.stop 95 t22811 t22602))))
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22295)
(.stop 95 t22809 t22295))
(.left true 496749267578125000000000000
(.stop 127 t22810 t22295)
(.stop 95 t22811 t22295))))))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t22822 t22596)
(.left true 253613281250000000000000000
(.stop 95 t22823 t22597)
(.stop 127 t22824 t22597)))
(.right false 47187500000000000000000000
(.stop 95 t22825 t22596)
(.stop 127 t22825 t22597)))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t22822 t22601)
(.right true 102812500000000000000000000
(.stop 95 t22822 t22603)
(.stop 127 t22822 t22602)))
(.right false 141562500000000000000000000
(.stop 127 t22825 t22601)
(.stop 127 t22825 t22493)))
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t22822 t22294)
(.stop 159 t22822 t22295))
(.right false 141562500000000000000000000
(.stop 127 t22825 t22294)
(.stop 127 t22825 t22295)))))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t22826 t22596)
(.stop 95 t22827 t22596))
(.left false 906250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22596)
(.right false 23593750000000000000000000
(.stop 127 t22829 t22765)
(.left false 890625000000000000000000000
(.stop 127 t22830 t22766)
(.stop 127 t22831 t22766))))
(.left true 375762939453125000000000000
(.stop 127 t22832 t22596)
(.right false 23593750000000000000000000
(.stop 127 t22833 t22765)
(.stop 127 t22833 t22766)))))
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t22826 t22640)
(.stop 127 t22826 t22639))
(.stop 127 t22827 t22597))
(.left false 906250000000000000000000000
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22829 t22771)
(.right true 102812500000000000000000000
(.stop 127 t22829 t22784)
(.stop 127 t22829 t22783))))
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22767)
(.left false 890625000000000000000000000
(.stop 127 t22830 t22767)
(.stop 127 t22831 t22767)))
(.left true 375762939453125000000000000
(.stop 127 t22828 t22768)
(.left false 890625000000000000000000000
(.stop 127 t22830 t22768)
(.stop 127 t22831 t22768)))))
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22832 t22640)
(.right false 70781250000000000000000000
(.stop 127 t22833 t22771)
(.stop 127 t22833 t22772)))
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22832 t22767)
(.stop 127 t22833 t22767))
(.left true 375762939453125000000000000
(.stop 127 t22832 t22768)
(.stop 127 t22833 t22768)))))))
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22596)
(.left false 968750000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22835 t22765)
(.left true 375762939453125000000000000
(.stop 95 t22836 t22766)
(.stop 127 t22837 t22766)))
(.stop 159 t22838 t22596)))
(.left true 351333007812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t22839 t22597)
(.stop 95 t22840 t22597))
(.left false 968750000000000000000000000
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22836 t22640)
(.stop 159 t22837 t22640))
(.right false 70781250000000000000000000
(.stop 127 t22835 t22767)
(.stop 127 t22835 t22768)))
(.right true 176250000000000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22841 t22640)
(.stop 127 t22842 t22640))
(.stop 127 t22838 t22639))))))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22843 t22765)
(.left false 890625000000000000000000000
(.stop 127 t22844 t22766)
(.stop 127 t22845 t22766)))
(.right false 23593750000000000000000000
(.stop 127 t22846 t22765)
(.left false 890625000000000000000000000
(.stop 127 t22847 t22766)
(.stop 127 t22848 t22766))))
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22849 t22765)
(.left false 921875000000000000000000000
(.stop 127 t22850 t22766)
(.stop 127 t22851 t22766)))
(.right false 23593750000000000000000000
(.stop 127 t22852 t22765)
(.left false 921875000000000000000000000
(.stop 127 t22853 t22766)
(.stop 127 t22854 t22766)))))
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22844 t22771)
(.stop 127 t22845 t22771))
(.right true 102812500000000000000000000
(.stop 127 t22843 t22784)
(.stop 127 t22843 t22783)))
(.right false 70781250000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22844 t22767)
(.stop 127 t22845 t22767))
(.left false 890625000000000000000000000
(.stop 127 t22844 t22768)
(.stop 127 t22845 t22768))))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22847 t22771)
(.stop 127 t22848 t22771))
(.right true 102812500000000000000000000
(.stop 127 t22846 t22784)
(.stop 127 t22846 t22783)))
(.right false 70781250000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22847 t22767)
(.stop 127 t22848 t22767))
(.left false 890625000000000000000000000
(.stop 127 t22847 t22768)
(.stop 127 t22848 t22768)))))
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22850 t22771)
(.stop 127 t22851 t22771))
(.right true 102812500000000000000000000
(.stop 127 t22849 t22784)
(.stop 127 t22849 t22783)))
(.right false 70781250000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22850 t22767)
(.stop 127 t22851 t22767))
(.stop 159 t22849 t22768)))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22853 t22771)
(.stop 127 t22854 t22771))
(.right true 102812500000000000000000000
(.stop 127 t22852 t22784)
(.stop 127 t22852 t22783)))
(.right false 70781250000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22853 t22767)
(.stop 127 t22854 t22767))
(.left false 921875000000000000000000000
(.stop 127 t22853 t22768)
(.stop 127 t22854 t22768)))))))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22855 t22765)
(.stop 127 t22855 t22766))
(.stop 95 t22856 t22596))
(.left true 496749267578125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22857 t22765)
(.stop 127 t22857 t22766))
(.stop 95 t22858 t22596)))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22855 t22771)
(.stop 127 t22855 t22772))
(.right false 70781250000000000000000000
(.stop 127 t22855 t22767)
(.stop 127 t22855 t22768)))
(.stop 127 t22856 t22597))
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22857 t22771)
(.stop 127 t22857 t22772))
(.right false 70781250000000000000000000
(.stop 127 t22857 t22767)
(.stop 127 t22857 t22768)))
(.stop 127 t22858 t22597)))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22859 t22765)
(.stop 127 t22859 t22766))
(.right false 23593750000000000000000000
(.stop 127 t22860 t22765)
(.stop 127 t22860 t22766)))
(.left true 431602783203125000000000000
(.stop 127 t22861 t22596)
(.stop 127 t22862 t22596)))
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22859 t22771)
(.stop 127 t22859 t22772))
(.right false 70781250000000000000000000
(.stop 127 t22859 t22767)
(.stop 127 t22859 t22768)))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22860 t22771)
(.stop 159 t22860 t22772))
(.right false 70781250000000000000000000
(.stop 127 t22860 t22767)
(.stop 127 t22860 t22768))))
(.left true 431602783203125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22861 t22771)
(.stop 127 t22861 t22772))
(.stop 127 t22861 t22639))
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22862 t22771)
(.stop 127 t22862 t22772))
(.stop 127 t22862 t22639)))))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22863 t22765)
(.stop 127 t22863 t22766))
(.stop 127 t22864 t22596))
(.left true 496749267578125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22865 t22765)
(.stop 127 t22865 t22766))
(.stop 127 t22866 t22596)))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22863 t22771)
(.stop 127 t22863 t22772))
(.right false 70781250000000000000000000
(.stop 127 t22863 t22767)
(.stop 127 t22863 t22768)))
(.right true 176250000000000000000000000
(.stop 127 t22864 t22640)
(.stop 95 t22864 t22639)))
(.left true 496749267578125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t22867 t22640)
(.stop 127 t22868 t22640))
(.stop 127 t22865 t22639))
(.stop 159 t22866 t22597)))))))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.stop 159 t22826 t22601)
(.stop 127 t22827 t22601))
(.left false 906250000000000000000000000
(.right true 102812500000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22649)
(.stop 127 t22829 t22649))
(.left true 375762939453125000000000000
(.stop 127 t22828 t22648)
(.right false 117968750000000000000000000
(.stop 127 t22829 t22813)
(.stop 127 t22829 t22814))))
(.right true 102812500000000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22832 t22649)
(.stop 127 t22833 t22649))
(.left true 375762939453125000000000000
(.stop 127 t22832 t22648)
(.stop 127 t22833 t22648)))))
(.left true 351333007812500000000000000
(.right true 102812500000000000000000000
(.stop 127 t22871 t22603)
(.stop 127 t22871 t22602))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22603)
(.stop 127 t22829 t22603))
(.left true 375762939453125000000000000
(.stop 127 t22832 t22603)
(.stop 127 t22833 t22603)))
(.left false 906250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22602)
(.stop 127 t22829 t22602))
(.stop 191 t22869 t22602)))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t22826 t22294)
(.stop 127 t22827 t22294))
(.left false 906250000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22646)
(.left false 890625000000000000000000000
(.stop 127 t22830 t22646)
(.stop 127 t22831 t22646)))
(.left true 375762939453125000000000000
(.stop 127 t22828 t22647)
(.stop 127 t22829 t22647)))
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22832 t22646)
(.stop 127 t22833 t22646))
(.stop 159 t22869 t22647))))
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.stop 159 t22826 t22295)
(.stop 127 t22827 t22295))
(.left false 906250000000000000000000000
(.right false 165156250000000000000000000
(.stop 191 t22870 t22644)
(.stop 127 t22870 t22645))
(.right false 165156250000000000000000000
(.stop 127 t22869 t22644)
(.stop 127 t22869 t22645))))))
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t22839 t22601)
(.stop 95 t22840 t22601))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t22835 t22649)
(.stop 159 t22835 t22648))
(.right true 102812500000000000000000000
(.stop 127 t22838 t22649)
(.stop 127 t22838 t22648))))
(.right true 102812500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22603)
(.left false 968750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22836 t22603)
(.stop 127 t22837 t22603))
(.stop 127 t22838 t22603)))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22602)
(.left false 968750000000000000000000000
(.stop 127 t22835 t22602)
(.stop 127 t22838 t22602)))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22294)
(.left false 968750000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22835 t22646)
(.stop 127 t22835 t22647))
(.stop 127 t22838 t22294)))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22295)
(.left false 968750000000000000000000000
(.stop 159 t22835 t22295)
(.stop 127 t22838 t22295))))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.right true 102812500000000000000000000
(.left true 431602783203125000000000000
(.left false 890625000000000000000000000
(.stop 127 t22844 t22649)
(.stop 127 t22845 t22649))
(.left false 890625000000000000000000000
(.stop 127 t22847 t22649)
(.stop 127 t22848 t22649)))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22843 t22813)
(.stop 127 t22843 t22814))
(.right false 117968750000000000000000000
(.stop 127 t22846 t22813)
(.stop 127 t22846 t22814))))
(.right true 102812500000000000000000000
(.left true 431602783203125000000000000
(.left false 921875000000000000000000000
(.stop 127 t22850 t22649)
(.stop 127 t22851 t22649))
(.left false 921875000000000000000000000
(.stop 127 t22853 t22649)
(.stop 127 t22854 t22649)))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22849 t22813)
(.stop 127 t22849 t22814))
(.right false 117968750000000000000000000
(.stop 127 t22852 t22813)
(.stop 127 t22852 t22814)))))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22843 t22821)
(.stop 127 t22843 t22820))
(.right true 55078125000000000000000000
(.stop 127 t22846 t22821)
(.stop 127 t22846 t22820)))
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22849 t22821)
(.stop 127 t22849 t22820))
(.right true 55078125000000000000000000
(.stop 127 t22852 t22821)
(.stop 127 t22852 t22820))))
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22843 t22602)
(.stop 159 t22846 t22602))
(.left true 431602783203125000000000000
(.stop 127 t22849 t22602)
(.stop 127 t22852 t22602)))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 102812500000000000000000000
(.stop 127 t22855 t22649)
(.stop 127 t22855 t22648))
(.stop 127 t22856 t22601))
(.left true 496749267578125000000000000
(.right true 102812500000000000000000000
(.stop 159 t22857 t22649)
(.stop 127 t22857 t22648))
(.stop 159 t22858 t22601)))
(.left false 906250000000000000000000000
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22855 t22821)
(.stop 127 t22855 t22820))
(.stop 127 t22856 t22603))
(.left true 496749267578125000000000000
(.stop 127 t22855 t22602)
(.stop 95 t22856 t22602)))
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22857 t22821)
(.stop 127 t22857 t22820))
(.stop 127 t22858 t22603))
(.left true 496749267578125000000000000
(.stop 127 t22857 t22602)
(.stop 95 t22858 t22602))))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22844 t22646)
(.stop 127 t22845 t22646))
(.stop 159 t22843 t22647))
(.right false 117968750000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22847 t22646)
(.stop 127 t22848 t22646))
(.stop 127 t22846 t22647)))
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22849 t22646)
(.stop 127 t22849 t22647))
(.right false 117968750000000000000000000
(.stop 127 t22852 t22646)
(.stop 127 t22852 t22647))))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 159 t22855 t22294)
(.stop 95 t22856 t22294))
(.left true 496749267578125000000000000
(.stop 159 t22857 t22294)
(.stop 95 t22858 t22294))))
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 127 t22843 t22644)
(.stop 127 t22843 t22645))
(.right false 165156250000000000000000000
(.stop 127 t22846 t22644)
(.stop 127 t22846 t22645)))
(.left true 431602783203125000000000000
(.stop 159 t22849 t22295)
(.stop 159 t22852 t22295)))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22855 t22295)
(.stop 95 t22856 t22295))
(.left true 496749267578125000000000000
(.stop 127 t22857 t22295)
(.stop 95 t22858 t22295))))))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22859 t22649)
(.left false 953125000000000000000000000
(.stop 127 t22876 t22649)
(.stop 127 t22877 t22649)))
(.left true 431602783203125000000000000
(.stop 127 t22859 t22648)
(.stop 127 t22860 t22648)))
(.right true 102812500000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22861 t22649)
(.stop 127 t22862 t22649))
(.left true 431602783203125000000000000
(.stop 127 t22861 t22648)
(.stop 127 t22862 t22648))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22859 t22821)
(.stop 127 t22859 t22820))
(.right true 55078125000000000000000000
(.stop 127 t22860 t22821)
(.stop 127 t22860 t22820)))
(.left true 431602783203125000000000000
(.stop 159 t22861 t22603)
(.right true 55078125000000000000000000
(.stop 127 t22862 t22821)
(.stop 127 t22862 t22820))))
(.left false 968750000000000000000000000
(.stop 159 t22873 t22602)
(.stop 127 t22872 t22602))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 102812500000000000000000000
(.stop 191 t22863 t22649)
(.stop 127 t22863 t22648))
(.right true 102812500000000000000000000
(.stop 127 t22864 t22649)
(.stop 95 t22864 t22648)))
(.left true 496749267578125000000000000
(.right true 102812500000000000000000000
(.stop 127 t22865 t22649)
(.stop 127 t22865 t22648))
(.right true 102812500000000000000000000
(.stop 127 t22866 t22649)
(.stop 95 t22866 t22648))))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22863 t22821)
(.stop 127 t22863 t22820))
(.stop 127 t22864 t22603))
(.left true 496749267578125000000000000
(.stop 127 t22863 t22602)
(.stop 95 t22864 t22602)))
(.right true 102812500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22865 t22821)
(.stop 127 t22865 t22820))
(.stop 127 t22866 t22603))
(.stop 127 t22875 t22602)))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22859 t22646)
(.stop 127 t22859 t22647))
(.right false 117968750000000000000000000
(.stop 127 t22860 t22646)
(.stop 127 t22860 t22647)))
(.stop 191 t22872 t22294))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22863 t22294)
(.stop 95 t22864 t22294))
(.left true 496749267578125000000000000
(.stop 127 t22865 t22294)
(.stop 95 t22866 t22294))))
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 159 t22873 t22295)
(.stop 127 t22872 t22295))
(.left false 968750000000000000000000000
(.stop 159 t22874 t22295)
(.stop 127 t22875 t22295))))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22749 t22879)
(.stop 127 t22749 t22878))
(.right true 55078125000000000000000000
(.stop 95 t22753 t22879)
(.stop 127 t22753 t22878)))
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t22749 t22669)
(.stop 127 t22749 t22670))
(.right false 235937500000000000000000000
(.stop 127 t22753 t22669)
(.stop 127 t22753 t22670))))
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22750 t22243)
(.right false 212343750000000000000000000
(.stop 159 t22758 t22682)
(.stop 159 t22758 t22683)))
(.left true 253613281250000000000000000
(.stop 127 t22754 t22243)
(.stop 255 t22757 t22243)))
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22750 t22244)
(.right true 220312500000000000000000000
(.stop 159 t22758 t22668)
(.stop 191 t22758 t22667)))
(.left true 253613281250000000000000000
(.stop 127 t22754 t22244)
(.stop 159 t22757 t22244)))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22815 t22879)
(.stop 159 t22815 t22878))
(.right false 235937500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22812 t22684)
(.right true 55078125000000000000000000
(.stop 127 t22880 t22883)
(.stop 127 t22880 t22882)))
(.left false 781250000000000000000000000
(.stop 127 t22812 t22685)
(.right true 55078125000000000000000000
(.stop 127 t22880 t22885)
(.stop 127 t22880 t22884)))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.stop 127 t22759 t22669)
(.stop 127 t22760 t22669))
(.left false 781250000000000000000000000
(.stop 159 t22812 t22669)
(.stop 255 t22880 t22669)))
(.left true 351333007812500000000000000
(.stop 159 t22815 t22670)
(.left false 781250000000000000000000000
(.stop 127 t22812 t22670)
(.stop 159 t22880 t22670)))))
(.right true 102812500000000000000000000
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22817 t22879)
(.right false 235937500000000000000000000
(.stop 127 t22817 t22882)
(.stop 127 t22817 t22884)))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22879)
(.stop 127 t22776 t22879))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22879)
(.right false 235937500000000000000000000
(.stop 127 t22780 t22883)
(.stop 127 t22780 t22885))))
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t22881 t22882)
(.stop 127 t22816 t22882))
(.left false 843750000000000000000000000
(.stop 127 t22881 t22884)
(.stop 127 t22816 t22884)))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22817 t22669)
(.left false 843750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22669)
(.stop 127 t22776 t22669))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22669)
(.stop 127 t22780 t22669))))
(.left true 351333007812500000000000000
(.stop 127 t22817 t22670)
(.left false 843750000000000000000000000
(.stop 159 t22881 t22670)
(.stop 159 t22816 t22670))))))
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22759 t22682)
(.stop 159 t22759 t22683))
(.right false 212343750000000000000000000
(.stop 159 t22760 t22682)
(.stop 159 t22760 t22683)))
(.left false 781250000000000000000000000
(.right false 212343750000000000000000000
(.stop 191 t22812 t22682)
(.stop 159 t22812 t22683))
(.right false 212343750000000000000000000
(.stop 191 t22880 t22682)
(.stop 159 t22880 t22683))))
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.right false 212343750000000000000000000
(.stop 127 t22773 t22682)
(.stop 127 t22773 t22683))
(.stop 159 t22774 t22243))
(.left false 843750000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22881 t22682)
(.stop 159 t22881 t22683))
(.right false 212343750000000000000000000
(.stop 159 t22816 t22682)
(.stop 127 t22816 t22683)))))
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 255 t22815 t22668)
(.stop 359 t22815 t22667))
(.left false 781250000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22812 t22668)
(.stop 159 t22812 t22667))
(.right true 220312500000000000000000000
(.stop 159 t22880 t22668)
(.stop 159 t22880 t22667))))
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22817 t22668)
(.stop 159 t22817 t22667))
(.left false 843750000000000000000000000
(.stop 255 t22881 t22244)
(.stop 159 t22816 t22244))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right true 102812500000000000000000000
(.left false 781250000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t22818 t22684)
(.stop 127 t22818 t22685))
(.right false 235937500000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22787 t22684)
(.stop 127 t22788 t22684))
(.right true 55078125000000000000000000
(.stop 127 t22890 t22885)
(.stop 127 t22890 t22884))))
(.right false 235937500000000000000000000
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22785 t22669)
(.stop 127 t22786 t22669))
(.left true 431602783203125000000000000
(.stop 127 t22787 t22669)
(.stop 127 t22788 t22669)))
(.left false 781250000000000000000000000
(.stop 127 t22818 t22670)
(.stop 159 t22890 t22670))))
(.right true 102812500000000000000000000
(.left false 781250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22794 t22304)
(.stop 95 t22795 t22304))
(.left true 496749267578125000000000000
(.right false 235937500000000000000000000
(.stop 95 t22792 t22684)
(.stop 127 t22792 t22685))
(.stop 95 t22793 t22304)))
(.right false 235937500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22791 t22669)
(.stop 127 t22819 t22669))
(.left false 781250000000000000000000000
(.stop 127 t22791 t22670)
(.stop 127 t22819 t22670)))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.right false 235937500000000000000000000
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22796 t22883)
(.stop 127 t22796 t22882))
(.right true 55078125000000000000000000
(.stop 127 t22799 t22883)
(.stop 127 t22799 t22882)))
(.right true 55078125000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22796 t22885)
(.stop 127 t22799 t22885))
(.stop 127 t22888 t22884)))
(.right false 235937500000000000000000000
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22802 t22883)
(.stop 127 t22802 t22882))
(.right true 55078125000000000000000000
(.stop 127 t22805 t22883)
(.stop 127 t22805 t22882)))
(.right true 55078125000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22802 t22885)
(.stop 127 t22805 t22885))
(.stop 127 t22889 t22884))))
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.right false 235937500000000000000000000
(.stop 127 t22808 t22684)
(.stop 127 t22808 t22685))
(.stop 127 t22809 t22304))
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22810 t22883)
(.stop 127 t22810 t22882))
(.stop 127 t22811 t22684))
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22810 t22885)
(.stop 127 t22810 t22884))
(.stop 127 t22811 t22685)))))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22796 t22669)
(.stop 127 t22799 t22669))
(.left true 431602783203125000000000000
(.stop 127 t22802 t22669)
(.stop 127 t22805 t22669)))
(.left false 843750000000000000000000000
(.stop 159 t22888 t22670)
(.stop 159 t22889 t22670)))
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t22886 t22669)
(.stop 159 t22887 t22669))
(.left false 843750000000000000000000000
(.stop 127 t22886 t22670)
(.stop 127 t22887 t22670))))))
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.right false 212343750000000000000000000
(.stop 127 t22785 t22682)
(.stop 127 t22785 t22683))
(.stop 159 t22786 t22243))
(.left true 431602783203125000000000000
(.right false 212343750000000000000000000
(.stop 127 t22787 t22682)
(.stop 127 t22787 t22683))
(.stop 159 t22788 t22243)))
(.left false 781250000000000000000000000
(.stop 127 t22791 t22243)
(.stop 127 t22819 t22243)))
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22785 t22244)
(.stop 127 t22786 t22244))
(.left true 431602783203125000000000000
(.stop 159 t22787 t22244)
(.stop 127 t22788 t22244)))
(.left false 781250000000000000000000000
(.stop 127 t22791 t22244)
(.stop 127 t22819 t22244))))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right false 212343750000000000000000000
(.stop 127 t22796 t22682)
(.stop 127 t22796 t22683))
(.stop 159 t22799 t22243))
(.left true 431602783203125000000000000
(.stop 159 t22802 t22243)
(.stop 159 t22805 t22243)))
(.left false 843750000000000000000000000
(.stop 159 t22886 t22243)
(.stop 159 t22887 t22243)))
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.stop 255 t22888 t22244)
(.stop 159 t22889 t22244))
(.left false 843750000000000000000000000
(.stop 127 t22886 t22244)
(.stop 127 t22887 t22244))))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22749 t22691)
(.stop 127 t22749 t22690))
(.right true 55078125000000000000000000
(.stop 95 t22753 t22691)
(.stop 127 t22753 t22690)))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22749 t22674)
(.stop 127 t22749 t22675))
(.right false 330312500000000000000000000
(.stop 127 t22753 t22674)
(.stop 127 t22753 t22675))))
(.right false 330312500000000000000000000
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22749 t22672)
(.stop 191 t22749 t22671))
(.stop 191 t22753 t22247))
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22749 t22506)
(.stop 159 t22749 t22505))
(.stop 191 t22753 t22248))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22815 t22691)
(.stop 127 t22815 t22690))
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22812 t22691)
(.left true 375762939453125000000000000
(.stop 127 t22763 t22691)
(.stop 127 t22764 t22691)))
(.left false 781250000000000000000000000
(.stop 127 t22812 t22690)
(.stop 159 t22880 t22690))))
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22817 t22691)
(.stop 127 t22817 t22690))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22691)
(.stop 127 t22776 t22691))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22691)
(.right false 330312500000000000000000000
(.stop 127 t22780 t22903)
(.stop 127 t22780 t22904))))
(.left false 843750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22881 t22901)
(.stop 127 t22881 t22902))
(.right false 330312500000000000000000000
(.stop 127 t22816 t22901)
(.stop 127 t22816 t22902))))))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22815 t22674)
(.left false 781250000000000000000000000
(.stop 127 t22812 t22674)
(.stop 127 t22880 t22674)))
(.left true 351333007812500000000000000
(.stop 127 t22815 t22675)
(.stop 191 t22891 t22675)))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22817 t22674)
(.left false 843750000000000000000000000
(.stop 159 t22881 t22674)
(.stop 127 t22816 t22674)))
(.left true 351333007812500000000000000
(.stop 127 t22817 t22675)
(.right true 143203125000000000000000000
(.stop 127 t22893 t22900)
(.stop 127 t22893 t22899))))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22818 t22691)
(.left true 431602783203125000000000000
(.stop 127 t22787 t22691)
(.stop 127 t22788 t22691)))
(.left false 781250000000000000000000000
(.stop 127 t22818 t22690)
(.right false 330312500000000000000000000
(.stop 127 t22890 t22901)
(.stop 127 t22890 t22902))))
(.left false 781250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22791 t22691)
(.stop 127 t22791 t22690))
(.right true 55078125000000000000000000
(.stop 127 t22819 t22691)
(.stop 127 t22819 t22690))))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22818 t22674)
(.stop 127 t22890 t22674))
(.left false 781250000000000000000000000
(.stop 127 t22818 t22675)
(.stop 127 t22890 t22675)))
(.right false 330312500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22791 t22674)
(.stop 127 t22819 t22674))
(.stop 159 t22896 t22675))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22796 t22903)
(.stop 127 t22796 t22904))
(.right false 330312500000000000000000000
(.stop 127 t22799 t22903)
(.stop 127 t22799 t22904)))
(.left true 431602783203125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22802 t22903)
(.stop 127 t22802 t22904))
(.right false 330312500000000000000000000
(.stop 127 t22805 t22903)
(.stop 159 t22805 t22904))))
(.left false 843750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22888 t22901)
(.stop 127 t22888 t22902))
(.right false 330312500000000000000000000
(.stop 127 t22889 t22901)
(.stop 127 t22889 t22902))))
(.left false 843750000000000000000000000
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22691)
(.stop 95 t22809 t22691))
(.stop 159 t22886 t22690))
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22810 t22903)
(.stop 127 t22810 t22904))
(.stop 95 t22811 t22691))
(.left true 496749267578125000000000000
(.stop 127 t22810 t22690)
(.stop 95 t22811 t22690)))))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t22888 t22674)
(.stop 127 t22889 t22674))
(.left false 843750000000000000000000000
(.stop 127 t22888 t22675)
(.stop 127 t22889 t22675)))
(.right false 330312500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t22886 t22674)
(.stop 127 t22887 t22674))
(.stop 191 t22898 t22675))))))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t22815 t22672)
(.stop 159 t22815 t22671))
(.right true 220312500000000000000000000
(.stop 191 t22891 t22672)
(.stop 191 t22891 t22671)))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22815 t22506)
(.stop 159 t22891 t22506))
(.stop 255 t22892 t22505)))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22817 t22247)
(.right true 220312500000000000000000000
(.stop 159 t22893 t22672)
(.stop 159 t22893 t22671)))
(.right true 220312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22817 t22506)
(.stop 159 t22893 t22506))
(.stop 191 t22894 t22505))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.right true 220312500000000000000000000
(.stop 255 t22895 t22672)
(.stop 191 t22895 t22671))
(.right true 220312500000000000000000000
(.stop 159 t22895 t22506)
(.stop 159 t22895 t22505)))
(.right false 330312500000000000000000000
(.stop 191 t22896 t22247)
(.stop 191 t22896 t22248)))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22897 t22672)
(.stop 159 t22897 t22671))
(.right true 220312500000000000000000000
(.stop 159 t22897 t22506)
(.stop 127 t22897 t22505)))
(.right false 330312500000000000000000000
(.stop 319 t22898 t22247)
(.stop 191 t22898 t22248))))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t22822 t22304)
(.stop 127 t22825 t22304))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t22822 t22669)
(.stop 127 t22822 t22670))
(.right false 235937500000000000000000000
(.stop 127 t22825 t22669)
(.stop 127 t22825 t22670))))
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22822 t22243)
(.stop 127 t22825 t22243))
(.left false 937500000000000000000000000
(.stop 159 t22822 t22244)
(.stop 127 t22825 t22244))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22871 t22879)
(.stop 159 t22871 t22878))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t22870 t22883)
(.left true 375762939453125000000000000
(.stop 127 t22828 t22885)
(.stop 127 t22829 t22885)))
(.right false 235937500000000000000000000
(.stop 127 t22869 t22883)
(.stop 159 t22869 t22885)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t22870 t22882)
(.stop 127 t22869 t22882))
(.left false 906250000000000000000000000
(.stop 127 t22870 t22884)
(.stop 127 t22869 t22884)))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22871 t22669)
(.left false 906250000000000000000000000
(.stop 159 t22870 t22669)
(.stop 127 t22869 t22669)))
(.left true 351333007812500000000000000
(.stop 127 t22871 t22670)
(.left false 906250000000000000000000000
(.stop 127 t22870 t22670)
(.stop 127 t22869 t22670)))))
(.right true 102812500000000000000000000
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22834 t22879)
(.stop 127 t22834 t22878))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t22835 t22883)
(.stop 127 t22835 t22885))
(.right false 235937500000000000000000000
(.stop 127 t22835 t22882)
(.stop 127 t22835 t22884)))
(.right true 55078125000000000000000000
(.stop 127 t22838 t22879)
(.stop 127 t22838 t22878))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22669)
(.left false 968750000000000000000000000
(.stop 127 t22835 t22669)
(.stop 127 t22838 t22669)))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22670)
(.stop 159 t22905 t22670)))))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 319 t22871 t22243)
(.left false 906250000000000000000000000
(.stop 191 t22870 t22243)
(.stop 159 t22869 t22243)))
(.left true 351333007812500000000000000
(.stop 159 t22871 t22244)
(.left false 906250000000000000000000000
(.stop 159 t22870 t22244)
(.stop 159 t22869 t22244))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22243)
(.stop 319 t22905 t22243))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22244)
(.stop 159 t22905 t22244)))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.right false 235937500000000000000000000
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22843 t22883)
(.stop 127 t22843 t22882))
(.right true 55078125000000000000000000
(.stop 127 t22846 t22883)
(.stop 127 t22846 t22882)))
(.right true 55078125000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22843 t22885)
(.stop 127 t22846 t22885))
(.stop 127 t22906 t22884)))
(.right false 235937500000000000000000000
(.left true 431602783203125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22849 t22883)
(.stop 127 t22849 t22882))
(.right true 55078125000000000000000000
(.stop 127 t22852 t22883)
(.stop 127 t22852 t22882)))
(.right true 55078125000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22849 t22885)
(.stop 159 t22852 t22885))
(.stop 127 t22907 t22884))))
(.left false 906250000000000000000000000
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22855 t22883)
(.stop 127 t22855 t22882))
(.stop 127 t22856 t22684))
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22855 t22885)
(.stop 127 t22855 t22884))
(.stop 127 t22856 t22685)))
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22857 t22883)
(.stop 127 t22857 t22882))
(.stop 127 t22858 t22684))
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22857 t22885)
(.stop 127 t22857 t22884))
(.stop 127 t22858 t22685)))))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22843 t22669)
(.stop 127 t22846 t22669))
(.stop 159 t22907 t22669))
(.left false 906250000000000000000000000
(.stop 127 t22906 t22670)
(.stop 127 t22907 t22670)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t22908 t22669)
(.stop 159 t22909 t22669))
(.left false 906250000000000000000000000
(.stop 127 t22908 t22670)
(.stop 127 t22909 t22670)))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 431602783203125000000000000
(.right false 235937500000000000000000000
(.stop 127 t22859 t22883)
(.stop 127 t22859 t22885))
(.right false 235937500000000000000000000
(.stop 127 t22860 t22883)
(.stop 127 t22860 t22885)))
(.right false 235937500000000000000000000
(.stop 127 t22873 t22882)
(.stop 127 t22873 t22884)))
(.right true 55078125000000000000000000
(.left true 431602783203125000000000000
(.right false 235937500000000000000000000
(.stop 127 t22861 t22883)
(.stop 127 t22861 t22885))
(.right false 235937500000000000000000000
(.stop 127 t22862 t22883)
(.stop 127 t22862 t22885)))
(.right false 235937500000000000000000000
(.stop 127 t22872 t22882)
(.stop 127 t22872 t22884))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22863 t22883)
(.stop 127 t22863 t22882))
(.stop 127 t22864 t22684))
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22863 t22885)
(.stop 127 t22863 t22884))
(.stop 159 t22864 t22685)))
(.right false 235937500000000000000000000
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22865 t22883)
(.stop 127 t22865 t22882))
(.stop 127 t22866 t22684))
(.left true 496749267578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t22865 t22885)
(.stop 95 t22865 t22884))
(.stop 127 t22866 t22685)))))
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t22873 t22669)
(.stop 127 t22872 t22669))
(.left false 968750000000000000000000000
(.stop 127 t22873 t22670)
(.stop 127 t22872 t22670)))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t22874 t22669)
(.stop 127 t22875 t22669))
(.left false 968750000000000000000000000
(.stop 127 t22874 t22670)
(.stop 127 t22875 t22670))))))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 255 t22906 t22243)
(.stop 159 t22907 t22243))
(.left false 906250000000000000000000000
(.stop 159 t22908 t22243)
(.stop 127 t22909 t22243)))
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 159 t22906 t22244)
(.stop 127 t22907 t22244))
(.left false 906250000000000000000000000
(.stop 127 t22908 t22244)
(.stop 127 t22909 t22244))))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 127 t22873 t22243)
(.stop 127 t22872 t22243))
(.left false 968750000000000000000000000
(.stop 127 t22874 t22243)
(.stop 127 t22875 t22243)))
(.left true 463012695312500000000000000
(.stop 159 t22910 t22244)
(.stop 159 t22911 t22244)))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22822 t22691)
(.stop 127 t22822 t22690))
(.stop 127 t22825 t22250))
(.left false 937500000000000000000000000
(.stop 159 t22822 t22249)
(.stop 127 t22825 t22249)))
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22822 t22247)
(.stop 127 t22825 t22247))
(.left false 937500000000000000000000000
(.stop 159 t22822 t22248)
(.stop 127 t22825 t22248))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.right true 55078125000000000000000000
(.stop 127 t22871 t22691)
(.stop 127 t22871 t22690))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22691)
(.right false 330312500000000000000000000
(.stop 127 t22829 t22903)
(.stop 127 t22829 t22904)))
(.left true 375762939453125000000000000
(.stop 127 t22832 t22691)
(.right false 330312500000000000000000000
(.stop 127 t22833 t22903)
(.stop 127 t22833 t22904))))
(.left false 906250000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22870 t22901)
(.stop 127 t22870 t22902))
(.stop 127 t22869 t22690))))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22691)
(.left false 968750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22836 t22691)
(.stop 127 t22837 t22691))
(.left true 375762939453125000000000000
(.stop 127 t22841 t22691)
(.stop 127 t22842 t22691))))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22690)
(.left false 968750000000000000000000000
(.stop 127 t22835 t22690)
(.stop 127 t22838 t22690)))))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22871 t22674)
(.left false 906250000000000000000000000
(.stop 127 t22870 t22674)
(.stop 127 t22869 t22674)))
(.left true 351333007812500000000000000
(.stop 127 t22871 t22675)
(.stop 159 t22912 t22675)))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22674)
(.stop 127 t22905 t22674))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22675)
(.stop 127 t22905 t22675)))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right false 330312500000000000000000000
(.stop 159 t22843 t22903)
(.right true 28457031250000000000000000
(.stop 127 t22843 t22918)
(.stop 127 t22843 t22917)))
(.right false 330312500000000000000000000
(.stop 159 t22846 t22903)
(.right true 28457031250000000000000000
(.stop 127 t22846 t22918)
(.stop 127 t22846 t22917))))
(.left true 431602783203125000000000000
(.right false 330312500000000000000000000
(.stop 159 t22849 t22903)
(.right true 28457031250000000000000000
(.stop 127 t22849 t22918)
(.stop 127 t22849 t22917)))
(.right false 330312500000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22853 t22903)
(.stop 127 t22854 t22903))
(.right true 28457031250000000000000000
(.stop 127 t22852 t22918)
(.stop 127 t22852 t22917)))))
(.left false 906250000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t22906 t22901)
(.stop 127 t22906 t22902))
(.right false 330312500000000000000000000
(.stop 127 t22907 t22901)
(.stop 127 t22907 t22902))))
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22855 t22903)
(.stop 127 t22855 t22904))
(.stop 127 t22856 t22691))
(.left true 496749267578125000000000000
(.stop 127 t22855 t22690)
(.stop 127 t22856 t22690)))
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22857 t22903)
(.stop 127 t22857 t22904))
(.stop 127 t22858 t22691))
(.left true 496749267578125000000000000
(.stop 127 t22857 t22690)
(.stop 127 t22858 t22690)))))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t22906 t22674)
(.stop 127 t22907 t22674))
(.stop 159 t22915 t22675))
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t22908 t22674)
(.stop 127 t22909 t22674))
(.stop 255 t22916 t22675))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22859 t22903)
(.stop 127 t22859 t22904))
(.right false 330312500000000000000000000
(.stop 127 t22860 t22903)
(.stop 159 t22860 t22904)))
(.left true 431602783203125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22861 t22903)
(.stop 127 t22861 t22904))
(.right false 330312500000000000000000000
(.stop 127 t22862 t22903)
(.stop 127 t22862 t22904))))
(.left false 968750000000000000000000000
(.stop 159 t22873 t22690)
(.stop 127 t22872 t22690)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22863 t22903)
(.stop 127 t22863 t22904))
(.stop 127 t22864 t22691))
(.stop 191 t22874 t22690))
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.right false 330312500000000000000000000
(.stop 127 t22865 t22903)
(.stop 127 t22865 t22904))
(.stop 127 t22866 t22691))
(.stop 127 t22875 t22690))))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 159 t22910 t22674)
(.stop 127 t22910 t22675))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t22874 t22674)
(.stop 127 t22875 t22674))
(.stop 159 t22911 t22675))))))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22871 t22247)
(.stop 191 t22912 t22247))
(.right true 220312500000000000000000000
(.stop 159 t22913 t22506)
(.stop 159 t22913 t22505)))
(.right false 330312500000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t22914 t22672)
(.stop 159 t22914 t22671))
(.stop 319 t22914 t22248)))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t22915 t22247)
(.stop 159 t22916 t22247))
(.left true 463012695312500000000000000
(.stop 159 t22915 t22248)
(.stop 159 t22916 t22248)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22910 t22247)
(.stop 159 t22911 t22247))
(.left true 463012695312500000000000000
(.stop 159 t22910 t22248)
(.stop 127 t22911 t22248))))))))))
(.left false 875000000000000000000000000
(.left true 905078125000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22919 t22231)
(.stop 63 t22920 t22231))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t22919 t22492)
(.stop 127 t22919 t22497))
(.stop 95 t22920 t22233)))
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.left false 843750000000000000000000000
(.stop 95 t22921 t22231)
(.stop 127 t22922 t22231))
(.stop 95 t22923 t22231))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t22921 t22492)
(.stop 95 t22922 t22492))
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t22921 t22493)
(.stop 127 t22922 t22493))
(.stop 95 t22924 t22295)))
(.stop 95 t22923 t22233))))
(.left false 812500000000000000000000000
(.stop 63 t22925 t22222)
(.stop 95 t22926 t22222)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t22919 t22304)
(.stop 127 t22919 t22303))
(.stop 95 t22920 t22242))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t22919 t22243)
(.stop 95 t22919 t22244))
(.stop 95 t22920 t22241)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t22921 t22304)
(.stop 127 t22922 t22304))
(.right false 235937500000000000000000000
(.stop 127 t22924 t22669)
(.stop 127 t22924 t22670)))
(.stop 95 t22923 t22242))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t22924 t22243)
(.stop 127 t22924 t22244))
(.stop 95 t22923 t22241))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 127 t22919 t22250)
(.stop 127 t22919 t22249))
(.stop 95 t22920 t22229))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t22921 t22250)
(.stop 127 t22922 t22250))
(.stop 127 t22924 t22249))
(.stop 127 t22923 t22229)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22919 t22228)
(.stop 95 t22920 t22228))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22924 t22247)
(.stop 127 t22924 t22248))
(.stop 95 t22923 t22228)))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t22925 t22224)
(.stop 95 t22926 t22224))
(.left false 812500000000000000000000000
(.stop 95 t22925 t22225)
(.left true 798051757812500000000000000
(.stop 95 t22927 t22225)
(.stop 63 t22928 t22225))))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t22929 t22222)
(.stop 63 t22929 t22418))
(.stop 47 t22930 t22428)))
(.left true 905078125000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t22931 t22596)
(.stop 95 t22931 t22597))
(.right false 47187500000000000000000000
(.stop 95 t22932 t22596)
(.stop 95 t22932 t22597)))
(.stop 95 t22933 t22231))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t22931 t22492)
(.right true 176250000000000000000000000
(.stop 127 t22932 t22601)
(.stop 95 t22932 t22294)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t22931 t22493)
(.right true 102812500000000000000000000
(.stop 95 t22932 t22603)
(.stop 95 t22932 t22602)))
(.stop 127 t22934 t22295)))
(.stop 127 t22933 t22233)))
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t22935 t22596)
(.stop 127 t22935 t22597))
(.right false 47187500000000000000000000
(.stop 95 t22936 t22596)
(.stop 127 t22936 t22597)))
(.stop 95 t22937 t22231))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t22935 t22601)
(.stop 95 t22935 t22294))
(.right true 176250000000000000000000000
(.stop 127 t22936 t22601)
(.stop 95 t22936 t22294)))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22935 t22603)
(.stop 95 t22935 t22602))
(.right true 102812500000000000000000000
(.stop 127 t22936 t22603)
(.stop 95 t22936 t22602)))
(.stop 127 t22938 t22295)))
(.right false 141562500000000000000000000
(.stop 95 t22937 t22492)
(.stop 95 t22937 t22497)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22939 t22222)
(.stop 63 t22940 t22222))
(.right false 94375000000000000000000000
(.stop 95 t22941 t22231)
(.stop 127 t22941 t22233))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t22931 t22304)
(.left true 571202392578125000000000000
(.stop 127 t22942 t22304)
(.stop 95 t22943 t22304)))
(.right false 235937500000000000000000000
(.stop 127 t22934 t22669)
(.stop 127 t22934 t22670)))
(.stop 159 t22933 t22242))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t22934 t22243)
(.stop 127 t22934 t22244))
(.stop 95 t22933 t22241)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t22944 t22304)
(.stop 95 t22945 t22304))
(.left true 571202392578125000000000000
(.stop 127 t22946 t22304)
(.stop 95 t22947 t22304)))
(.right false 235937500000000000000000000
(.stop 127 t22938 t22669)
(.stop 127 t22938 t22670)))
(.right true 102812500000000000000000000
(.stop 95 t22937 t22304)
(.stop 95 t22937 t22303)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t22938 t22243)
(.stop 127 t22938 t22244))
(.stop 95 t22937 t22241))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t22948 t22250)
(.stop 95 t22949 t22250))
(.right true 55078125000000000000000000
(.stop 127 t22932 t22691)
(.stop 95 t22932 t22690)))
(.stop 159 t22934 t22249))
(.right true 102812500000000000000000000
(.stop 95 t22933 t22250)
(.stop 95 t22933 t22249)))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t22935 t22691)
(.stop 95 t22935 t22690))
(.right true 55078125000000000000000000
(.stop 127 t22936 t22691)
(.stop 95 t22936 t22690)))
(.left false 968750000000000000000000000
(.stop 127 t22935 t22249)
(.stop 127 t22936 t22249)))
(.right true 102812500000000000000000000
(.stop 95 t22937 t22250)
(.stop 95 t22937 t22249))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22934 t22247)
(.stop 127 t22934 t22248))
(.stop 95 t22933 t22228))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22938 t22247)
(.stop 127 t22938 t22248))
(.stop 95 t22937 t22228)))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22939 t22224)
(.stop 63 t22940 t22224))
(.left true 798051757812500000000000000
(.stop 95 t22950 t22224)
(.stop 63 t22951 t22224)))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t22952 t22229)
(.stop 95 t22952 t22228))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22950 t22229)
(.stop 63 t22951 t22229))
(.stop 95 t22941 t22228))))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 95 t22953 t22222)
(.left false 937500000000000000000000000
(.stop 47 t22954 t22418)
(.stop 63 t22955 t22418)))
(.stop 47 t22956 t22428)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22749 t22700)
(.stop 127 t22749 t22699))
(.right true 55078125000000000000000000
(.stop 127 t22753 t22700)
(.stop 127 t22753 t22699)))
(.left false 812500000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t22749 t22702)
(.stop 127 t22749 t22701))
(.right true 55078125000000000000000000
(.stop 127 t22753 t22702)
(.stop 127 t22753 t22701))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t22749 t22285)
(.stop 159 t22753 t22285))
(.left false 812500000000000000000000000
(.stop 159 t22749 t22277)
(.stop 159 t22753 t22277))))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22815 t22700)
(.left false 781250000000000000000000000
(.stop 127 t22812 t22700)
(.left true 375762939453125000000000000
(.stop 127 t22763 t22700)
(.stop 127 t22764 t22700))))
(.left true 351333007812500000000000000
(.stop 127 t22815 t22699)
(.left false 781250000000000000000000000
(.stop 127 t22812 t22699)
(.stop 127 t22880 t22699))))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22815 t22702)
(.left false 781250000000000000000000000
(.stop 127 t22812 t22702)
(.left true 375762939453125000000000000
(.stop 127 t22763 t22702)
(.stop 127 t22764 t22702))))
(.left true 351333007812500000000000000
(.stop 127 t22815 t22701)
(.stop 127 t22891 t22701))))
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22817 t22700)
(.left false 843750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t22700)
(.stop 159 t22776 t22700))
(.left true 375762939453125000000000000
(.stop 127 t22779 t22700)
(.right true 28457031250000000000000000
(.stop 127 t22780 t22959)
(.stop 127 t22780 t22958)))))
(.left true 351333007812500000000000000
(.stop 127 t22817 t22699)
(.left false 843750000000000000000000000
(.stop 127 t22881 t22699)
(.stop 127 t22816 t22699))))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22817 t22702)
(.left false 843750000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t22881 t22961)
(.stop 127 t22881 t22960))
(.right true 28457031250000000000000000
(.stop 159 t22816 t22961)
(.stop 127 t22816 t22960))))
(.left true 351333007812500000000000000
(.stop 127 t22817 t22701)
(.stop 127 t22893 t22701)))))
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22818 t22700)
(.left true 431602783203125000000000000
(.stop 127 t22787 t22700)
(.stop 127 t22788 t22700)))
(.left false 781250000000000000000000000
(.stop 127 t22818 t22699)
(.stop 127 t22890 t22699)))
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t22791 t22700)
(.stop 127 t22819 t22700))
(.left false 781250000000000000000000000
(.stop 127 t22791 t22699)
(.stop 127 t22819 t22699))))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22818 t22702)
(.left true 431602783203125000000000000
(.stop 127 t22787 t22702)
(.stop 127 t22788 t22702)))
(.stop 127 t22895 t22701))
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t22791 t22702)
(.stop 127 t22819 t22702))
(.stop 127 t22896 t22701))))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22796 t22959)
(.stop 127 t22796 t22958))
(.right true 28457031250000000000000000
(.stop 127 t22799 t22959)
(.stop 127 t22799 t22958)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22802 t22959)
(.stop 127 t22802 t22958))
(.right true 28457031250000000000000000
(.stop 127 t22805 t22959)
(.stop 127 t22805 t22958))))
(.left false 843750000000000000000000000
(.stop 127 t22888 t22699)
(.stop 127 t22889 t22699)))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22700)
(.stop 95 t22809 t22700))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22810 t22959)
(.stop 95 t22810 t22958))
(.stop 127 t22811 t22700)))
(.left false 843750000000000000000000000
(.stop 127 t22886 t22699)
(.stop 127 t22887 t22699))))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22796 t22961)
(.stop 95 t22796 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22799 t22961)
(.stop 95 t22799 t22960)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22802 t22961)
(.stop 95 t22802 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22805 t22961)
(.stop 95 t22805 t22960))))
(.stop 159 t22897 t22701))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22702)
(.stop 95 t22809 t22702))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22810 t22961)
(.stop 95 t22810 t22960))
(.stop 127 t22811 t22702)))
(.stop 159 t22898 t22701))))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22815 t22697)
(.stop 127 t22815 t22696))
(.right true 143203125000000000000000000
(.stop 159 t22891 t22697)
(.stop 159 t22891 t22696)))
(.left true 351333007812500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22817 t22697)
(.stop 127 t22817 t22696))
(.right true 143203125000000000000000000
(.stop 159 t22893 t22697)
(.stop 159 t22893 t22696))))
(.left false 812500000000000000000000000
(.right true 143203125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22815 t22704)
(.stop 127 t22891 t22704))
(.stop 159 t22892 t22703))
(.right true 143203125000000000000000000
(.stop 159 t22894 t22704)
(.stop 159 t22894 t22703))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22895 t22694)
(.stop 159 t22895 t22695))
(.left false 781250000000000000000000000
(.stop 159 t22791 t22285)
(.stop 159 t22819 t22285)))
(.left true 463012695312500000000000000
(.right true 143203125000000000000000000
(.stop 159 t22897 t22697)
(.stop 127 t22897 t22696))
(.left false 843750000000000000000000000
(.stop 159 t22886 t22285)
(.stop 159 t22887 t22285))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22895 t22704)
(.stop 127 t22895 t22703))
(.stop 191 t22896 t22277))
(.left true 463012695312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22897 t22704)
(.stop 127 t22897 t22703))
(.right true 143203125000000000000000000
(.stop 127 t22898 t22704)
(.stop 127 t22898 t22703))))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 319 t22749 t22282)
(.stop 191 t22753 t22282))
(.left false 812500000000000000000000000
(.stop 255 t22749 t22280)
(.stop 191 t22753 t22280)))
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t22749 t22274)
(.stop 159 t22753 t22274))
(.left false 812500000000000000000000000
(.stop 159 t22749 t22273)
(.stop 159 t22753 t22273))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22815 t22550)
(.stop 159 t22891 t22550))
(.stop 255 t22892 t22551))
(.right false 424687500000000000000000000
(.stop 191 t22892 t22332)
(.stop 191 t22892 t22333)))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 191 t22894 t22550)
(.stop 159 t22894 t22551))
(.right false 424687500000000000000000000
(.stop 159 t22894 t22332)
(.stop 159 t22894 t22333))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22895 t22550)
(.stop 159 t22895 t22551))
(.stop 255 t22895 t22280))
(.right true 220312500000000000000000000
(.stop 255 t22896 t22282)
(.stop 191 t22896 t22280)))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t22897 t22282)
(.stop 159 t22897 t22280))
(.right true 220312500000000000000000000
(.stop 191 t22898 t22282)
(.stop 159 t22898 t22280)))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22815 t22274)
(.stop 191 t22891 t22274))
(.stop 319 t22894 t22274))
(.left false 812500000000000000000000000
(.stop 255 t22892 t22273)
(.stop 191 t22894 t22273)))
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t22895 t22274)
(.stop 159 t22896 t22274))
(.left true 463012695312500000000000000
(.stop 159 t22895 t22273)
(.stop 159 t22896 t22273)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22897 t22274)
(.stop 159 t22898 t22274))
(.stop 191 t22957 t22273)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22822 t22700)
(.stop 127 t22822 t22699))
(.right true 55078125000000000000000000
(.stop 95 t22825 t22700)
(.stop 95 t22825 t22699)))
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t22822 t22702)
(.stop 95 t22822 t22701))
(.right true 55078125000000000000000000
(.stop 95 t22825 t22702)
(.stop 95 t22825 t22701))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t22822 t22285)
(.stop 127 t22825 t22285))
(.left false 937500000000000000000000000
(.stop 127 t22822 t22277)
(.stop 127 t22825 t22277))))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22871 t22700)
(.left false 906250000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t22700)
(.right true 28457031250000000000000000
(.stop 127 t22829 t22959)
(.stop 127 t22829 t22958)))
(.left true 375762939453125000000000000
(.stop 127 t22832 t22700)
(.right true 28457031250000000000000000
(.stop 127 t22833 t22959)
(.stop 127 t22833 t22958)))))
(.left true 351333007812500000000000000
(.stop 127 t22871 t22699)
(.left false 906250000000000000000000000
(.stop 127 t22870 t22699)
(.stop 127 t22869 t22699))))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22871 t22702)
(.left false 906250000000000000000000000
(.right true 28457031250000000000000000
(.stop 159 t22870 t22961)
(.stop 127 t22870 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22869 t22961)
(.stop 127 t22869 t22960))))
(.left true 351333007812500000000000000
(.stop 127 t22871 t22701)
(.stop 127 t22912 t22701))))
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22700)
(.left false 968750000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22836 t22700)
(.stop 127 t22837 t22700))
(.left true 375762939453125000000000000
(.stop 127 t22841 t22700)
(.stop 127 t22842 t22700))))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22699)
(.stop 127 t22905 t22699)))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22702)
(.left false 968750000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t22835 t22961)
(.stop 95 t22835 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22838 t22961)
(.stop 95 t22838 t22960))))
(.left true 351333007812500000000000000
(.stop 95 t22834 t22701)
(.stop 127 t22905 t22701)))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22843 t22959)
(.stop 127 t22843 t22958))
(.right true 28457031250000000000000000
(.stop 127 t22846 t22959)
(.stop 127 t22846 t22958)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22849 t22959)
(.stop 127 t22849 t22958))
(.right true 28457031250000000000000000
(.stop 127 t22852 t22959)
(.stop 127 t22852 t22958))))
(.left false 906250000000000000000000000
(.stop 127 t22906 t22699)
(.stop 127 t22907 t22699)))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22855 t22959)
(.stop 95 t22855 t22958))
(.stop 127 t22856 t22700))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22857 t22959)
(.stop 127 t22857 t22958))
(.stop 127 t22858 t22700)))
(.left false 906250000000000000000000000
(.stop 127 t22908 t22699)
(.stop 127 t22909 t22699))))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22843 t22961)
(.stop 127 t22843 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22846 t22961)
(.stop 95 t22846 t22960)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22849 t22961)
(.stop 127 t22849 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22852 t22961)
(.stop 95 t22852 t22960))))
(.stop 127 t22915 t22701))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22855 t22961)
(.stop 95 t22855 t22960))
(.stop 127 t22856 t22702))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22857 t22961)
(.stop 95 t22857 t22960))
(.stop 127 t22858 t22702)))
(.left false 906250000000000000000000000
(.stop 127 t22908 t22701)
(.stop 127 t22909 t22701)))))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22859 t22959)
(.stop 127 t22859 t22958))
(.right true 28457031250000000000000000
(.stop 127 t22860 t22959)
(.stop 127 t22860 t22958)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22861 t22959)
(.stop 95 t22861 t22958))
(.right true 28457031250000000000000000
(.stop 127 t22862 t22959)
(.stop 95 t22862 t22958))))
(.left false 968750000000000000000000000
(.stop 127 t22873 t22699)
(.stop 127 t22872 t22699)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22863 t22959)
(.stop 95 t22863 t22958))
(.stop 127 t22864 t22700))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22865 t22959)
(.stop 95 t22865 t22958))
(.stop 127 t22866 t22700)))
(.left false 968750000000000000000000000
(.stop 127 t22874 t22699)
(.stop 127 t22875 t22699))))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22859 t22961)
(.stop 95 t22859 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22860 t22961)
(.stop 95 t22860 t22960)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22861 t22961)
(.stop 95 t22861 t22960))
(.right true 28457031250000000000000000
(.stop 127 t22862 t22961)
(.stop 95 t22862 t22960))))
(.stop 127 t22910 t22701))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22863 t22961)
(.stop 95 t22863 t22960))
(.stop 127 t22864 t22702))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22865 t22961)
(.stop 95 t22865 t22960))
(.stop 127 t22866 t22702)))
(.stop 127 t22911 t22701))))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.right true 143203125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22871 t22697)
(.stop 127 t22912 t22697))
(.stop 159 t22913 t22696))
(.right true 143203125000000000000000000
(.stop 127 t22914 t22697)
(.stop 127 t22914 t22696)))
(.left false 937500000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t22913 t22704)
(.stop 127 t22913 t22703))
(.right true 143203125000000000000000000
(.stop 127 t22914 t22704)
(.stop 127 t22914 t22703))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22915 t22697)
(.stop 127 t22915 t22696))
(.left false 906250000000000000000000000
(.stop 159 t22908 t22285)
(.stop 159 t22909 t22285)))
(.left true 463012695312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t22910 t22697)
(.stop 127 t22910 t22696))
(.left false 968750000000000000000000000
(.stop 127 t22874 t22285)
(.stop 127 t22875 t22285))))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t22915 t22277)
(.stop 191 t22916 t22277))
(.left true 463012695312500000000000000
(.stop 159 t22910 t22277)
(.stop 159 t22911 t22277)))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22822 t22282)
(.stop 159 t22825 t22282))
(.left false 937500000000000000000000000
(.stop 159 t22822 t22280)
(.stop 159 t22825 t22280)))
(.right true 220312500000000000000000000
(.stop 191 t22962 t22274)
(.stop 191 t22962 t22273)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22913 t22550)
(.stop 159 t22913 t22551))
(.stop 191 t22914 t22282))
(.left false 937500000000000000000000000
(.stop 191 t22913 t22280)
(.stop 159 t22914 t22280)))
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22915 t22282)
(.stop 159 t22916 t22282))
(.stop 255 t22963 t22280))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22910 t22282)
(.stop 159 t22911 t22282))
(.stop 159 t22964 t22280))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t22913 t22274)
(.stop 159 t22914 t22274))
(.left false 937500000000000000000000000
(.stop 159 t22913 t22273)
(.stop 159 t22914 t22273)))
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t22963 t22274)
(.stop 159 t22963 t22273))
(.right true 220312500000000000000000000
(.stop 159 t22964 t22274)
(.stop 127 t22964 t22273))))))))
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t22749 t22711)
(.stop 127 t22749 t22710))
(.right true 55078125000000000000000000
(.stop 127 t22749 t22709)
(.stop 95 t22749 t22708)))
(.right true 55078125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22753 t22711)
(.stop 127 t22753 t22709))
(.stop 159 t22753 t22340)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t22749 t22264)
(.stop 127 t22753 t22264))
(.left false 812500000000000000000000000
(.stop 127 t22749 t22265)
(.stop 127 t22753 t22265))))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22815 t22711)
(.left false 781250000000000000000000000
(.stop 127 t22812 t22711)
(.right true 28457031250000000000000000
(.stop 127 t22880 t22968)
(.stop 95 t22880 t22967))))
(.left true 351333007812500000000000000
(.stop 127 t22815 t22710)
(.stop 127 t22891 t22710)))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22815 t22709)
(.left false 781250000000000000000000000
(.stop 127 t22812 t22709)
(.right true 28457031250000000000000000
(.stop 127 t22880 t22970)
(.stop 95 t22880 t22969))))
(.stop 159 t22892 t22708)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22817 t22711)
(.left false 843750000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t22881 t22968)
(.stop 95 t22881 t22967))
(.right true 28457031250000000000000000
(.stop 159 t22816 t22968)
(.stop 127 t22816 t22967))))
(.left true 351333007812500000000000000
(.stop 127 t22817 t22710)
(.stop 127 t22893 t22710)))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22817 t22709)
(.left false 843750000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t22881 t22970)
(.stop 95 t22881 t22969))
(.right true 28457031250000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22779 t22970)
(.stop 127 t22780 t22970))
(.stop 95 t22816 t22969))))
(.stop 159 t22894 t22708))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22818 t22711)
(.left true 431602783203125000000000000
(.stop 127 t22787 t22711)
(.stop 127 t22788 t22711)))
(.stop 127 t22895 t22710))
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22791 t22711)
(.stop 159 t22819 t22711))
(.stop 127 t22896 t22710)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22818 t22709)
(.left true 431602783203125000000000000
(.stop 127 t22787 t22709)
(.stop 127 t22788 t22709)))
(.stop 127 t22895 t22708))
(.right true 55078125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t22791 t22709)
(.left true 496749267578125000000000000
(.stop 127 t22792 t22709)
(.stop 95 t22793 t22709)))
(.stop 127 t22896 t22708))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22796 t22968)
(.stop 95 t22796 t22967))
(.right true 28457031250000000000000000
(.stop 127 t22799 t22968)
(.stop 95 t22799 t22967)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22802 t22968)
(.stop 95 t22802 t22967))
(.right true 28457031250000000000000000
(.stop 127 t22805 t22968)
(.stop 95 t22805 t22967))))
(.stop 127 t22897 t22710))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22711)
(.stop 95 t22809 t22711))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22810 t22968)
(.stop 95 t22810 t22967))
(.stop 127 t22811 t22711)))
(.stop 127 t22898 t22710)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22796 t22970)
(.stop 95 t22796 t22969))
(.right true 28457031250000000000000000
(.stop 127 t22799 t22970)
(.stop 95 t22799 t22969)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22802 t22970)
(.stop 95 t22802 t22969))
(.right true 28457031250000000000000000
(.stop 127 t22805 t22970)
(.stop 95 t22805 t22969))))
(.stop 127 t22897 t22708))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22709)
(.stop 95 t22809 t22709))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22810 t22970)
(.stop 95 t22810 t22969))
(.stop 127 t22811 t22709)))
(.stop 127 t22898 t22708))))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t22892 t22713)
(.stop 127 t22892 t22712))
(.right true 143203125000000000000000000
(.stop 127 t22894 t22713)
(.stop 127 t22894 t22712)))
(.left false 812500000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t22892 t22715)
(.stop 127 t22892 t22714))
(.right true 143203125000000000000000000
(.stop 127 t22894 t22715)
(.stop 127 t22894 t22714))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t22895 t22264)
(.stop 159 t22896 t22264))
(.left true 463012695312500000000000000
(.stop 159 t22895 t22265)
(.stop 127 t22896 t22265)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22897 t22264)
(.stop 159 t22898 t22264))
(.left true 463012695312500000000000000
(.stop 159 t22897 t22265)
(.stop 127 t22898 t22265)))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 319 t22965 t22288)
(.stop 191 t22965 t22290))
(.right false 660625000000000000000000000
(.stop 191 t22965 t22287)
(.stop 191 t22965 t22289)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 359 t22892 t22288)
(.stop 191 t22894 t22288))
(.left false 812500000000000000000000000
(.stop 191 t22892 t22290)
(.stop 159 t22894 t22290)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t22892 t22287)
(.stop 159 t22894 t22287))
(.left false 812500000000000000000000000
(.stop 191 t22892 t22289)
(.stop 159 t22894 t22289))))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22895 t22288)
(.stop 159 t22896 t22288))
(.stop 191 t22966 t22287))
(.right true 220312500000000000000000000
(.stop 191 t22957 t22288)
(.stop 159 t22957 t22287)))
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t22966 t22290)
(.stop 159 t22957 t22290))
(.left false 812500000000000000000000000
(.stop 191 t22966 t22289)
(.stop 159 t22957 t22289)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22822 t22711)
(.stop 127 t22822 t22709))
(.stop 127 t22822 t22340))
(.right true 55078125000000000000000000
(.stop 127 t22825 t22341)
(.stop 127 t22825 t22340)))
(.right false 660625000000000000000000000
(.stop 191 t22962 t22264)
(.stop 159 t22962 t22265)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22871 t22711)
(.left false 906250000000000000000000000
(.right true 28457031250000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22828 t22968)
(.stop 127 t22829 t22968))
(.stop 127 t22870 t22967))
(.right true 28457031250000000000000000
(.stop 127 t22869 t22968)
(.stop 95 t22869 t22967))))
(.left true 351333007812500000000000000
(.stop 127 t22871 t22710)
(.stop 127 t22912 t22710)))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22871 t22709)
(.left false 906250000000000000000000000
(.right true 28457031250000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22828 t22970)
(.stop 127 t22829 t22970))
(.stop 95 t22870 t22969))
(.right true 28457031250000000000000000
(.stop 159 t22869 t22970)
(.stop 95 t22869 t22969))))
(.stop 127 t22913 t22708)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22711)
(.left false 968750000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t22835 t22968)
(.stop 95 t22835 t22967))
(.right true 28457031250000000000000000
(.stop 127 t22838 t22968)
(.stop 95 t22838 t22967))))
(.stop 127 t22914 t22710))
(.right true 55078125000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22834 t22709)
(.left false 968750000000000000000000000
(.right true 28457031250000000000000000
(.stop 127 t22835 t22970)
(.stop 95 t22835 t22969))
(.right true 28457031250000000000000000
(.stop 127 t22838 t22970)
(.stop 95 t22838 t22969))))
(.stop 127 t22914 t22708))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22843 t22968)
(.stop 95 t22843 t22967))
(.right true 28457031250000000000000000
(.stop 127 t22846 t22968)
(.stop 95 t22846 t22967)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22849 t22968)
(.stop 95 t22849 t22967))
(.right true 28457031250000000000000000
(.stop 159 t22852 t22968)
(.stop 95 t22852 t22967))))
(.stop 127 t22915 t22710))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22855 t22968)
(.stop 95 t22855 t22967))
(.stop 127 t22856 t22711))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22857 t22968)
(.stop 95 t22857 t22967))
(.stop 127 t22858 t22711)))
(.stop 127 t22916 t22710)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22843 t22970)
(.stop 95 t22843 t22969))
(.right true 28457031250000000000000000
(.stop 159 t22846 t22970)
(.stop 95 t22846 t22969)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22849 t22970)
(.stop 95 t22849 t22969))
(.right true 28457031250000000000000000
(.stop 159 t22852 t22970)
(.stop 95 t22852 t22969))))
(.stop 127 t22915 t22708))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22855 t22970)
(.stop 95 t22855 t22969))
(.stop 127 t22856 t22709))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22857 t22970)
(.stop 95 t22857 t22969))
(.stop 127 t22858 t22709)))
(.stop 127 t22916 t22708))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22859 t22968)
(.stop 95 t22859 t22967))
(.right true 28457031250000000000000000
(.stop 127 t22860 t22968)
(.stop 95 t22860 t22967)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22861 t22968)
(.stop 95 t22861 t22967))
(.right true 28457031250000000000000000
(.stop 127 t22862 t22968)
(.stop 95 t22862 t22967))))
(.stop 127 t22910 t22710))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22863 t22968)
(.stop 95 t22863 t22967))
(.stop 127 t22864 t22711))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22865 t22968)
(.stop 95 t22865 t22967))
(.stop 127 t22866 t22711)))
(.stop 127 t22911 t22710)))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22859 t22970)
(.stop 95 t22859 t22969))
(.right true 28457031250000000000000000
(.stop 127 t22860 t22970)
(.stop 95 t22860 t22969)))
(.left true 431602783203125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22861 t22970)
(.stop 95 t22861 t22969))
(.right true 28457031250000000000000000
(.stop 127 t22862 t22970)
(.stop 95 t22862 t22969))))
(.stop 127 t22910 t22708))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22863 t22970)
(.stop 95 t22863 t22969))
(.stop 127 t22864 t22709))
(.left true 496749267578125000000000000
(.right true 28457031250000000000000000
(.stop 127 t22865 t22970)
(.stop 95 t22865 t22969))
(.stop 127 t22866 t22709)))
(.stop 127 t22911 t22708))))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t22913 t22713)
(.stop 127 t22913 t22712))
(.stop 159 t22914 t22264))
(.left false 937500000000000000000000000
(.stop 159 t22913 t22265)
(.stop 159 t22914 t22265)))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22915 t22264)
(.stop 159 t22916 t22264))
(.left true 463012695312500000000000000
(.stop 127 t22915 t22265)
(.stop 127 t22916 t22265)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22910 t22264)
(.stop 127 t22911 t22264))
(.stop 159 t22964 t22265))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t22962 t22288)
(.stop 159 t22962 t22290))
(.right false 660625000000000000000000000
(.stop 159 t22962 t22287)
(.stop 159 t22962 t22289)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22913 t22288)
(.stop 159 t22914 t22288))
(.stop 319 t22971 t22290))
(.right false 660625000000000000000000000
(.stop 191 t22971 t22287)
(.stop 191 t22971 t22289)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22963 t22288)
(.stop 159 t22964 t22288))
(.left false 937500000000000000000000000
(.stop 159 t22963 t22290)
(.stop 127 t22964 t22290)))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22963 t22287)
(.stop 127 t22964 t22287))
(.left false 937500000000000000000000000
(.stop 127 t22963 t22289)
(.stop 127 t22964 t22289)))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 127 t22919 t22286)
(.stop 127 t22919 t22278))
(.stop 95 t22920 t22338))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22919 t22285)
(.stop 95 t22920 t22285))
(.left true 611918945312500000000000000
(.stop 127 t22919 t22277)
(.stop 95 t22920 t22277))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t22921 t22286)
(.stop 159 t22922 t22286))
(.right true 55078125000000000000000000
(.stop 127 t22924 t22702)
(.stop 95 t22924 t22701)))
(.stop 159 t22923 t22338))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22924 t22285)
(.stop 95 t22923 t22285))
(.left true 611918945312500000000000000
(.stop 127 t22924 t22277)
(.stop 95 t22923 t22277)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22919 t22251)
(.stop 95 t22920 t22251))
(.left true 611918945312500000000000000
(.stop 159 t22924 t22251)
(.stop 95 t22923 t22251)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22919 t22253)
(.stop 95 t22920 t22253))
(.left true 611918945312500000000000000
(.stop 159 t22924 t22253)
(.stop 95 t22923 t22253)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22972 t22339)
(.stop 63 t22973 t22339))
(.left true 798051757812500000000000000
(.stop 127 t22927 t22339)
(.stop 63 t22928 t22339)))
(.left false 812500000000000000000000000
(.stop 127 t22925 t22737)
(.right false 471875000000000000000000000
(.stop 95 t22926 t22251)
(.stop 95 t22926 t22253)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22919 t22711)
(.stop 95 t22919 t22710))
(.right true 55078125000000000000000000
(.stop 95 t22919 t22709)
(.stop 95 t22919 t22708)))
(.stop 95 t22920 t22266))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 159 t22924 t22711)
(.stop 95 t22924 t22710))
(.right true 55078125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t22921 t22709)
(.stop 95 t22922 t22709))
(.stop 95 t22924 t22708)))
(.stop 127 t22923 t22266)))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22919 t22264)
(.stop 95 t22920 t22264))
(.left true 611918945312500000000000000
(.stop 127 t22919 t22265)
(.stop 95 t22920 t22265)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22924 t22264)
(.stop 95 t22923 t22264))
(.left true 611918945312500000000000000
(.stop 127 t22924 t22265)
(.stop 95 t22923 t22265)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22919 t22260)
(.stop 95 t22920 t22260))
(.left true 611918945312500000000000000
(.stop 159 t22919 t22262)
(.stop 95 t22920 t22262)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22924 t22260)
(.stop 95 t22923 t22260))
(.left true 611918945312500000000000000
(.stop 159 t22924 t22262)
(.stop 95 t22923 t22262)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22972 t22263)
(.stop 63 t22973 t22263))
(.left true 798051757812500000000000000
(.stop 159 t22927 t22263)
(.stop 63 t22928 t22263)))
(.left false 812500000000000000000000000
(.stop 95 t22925 t22739)
(.stop 127 t22926 t22739)))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22931 t22700)
(.stop 95 t22931 t22699))
(.right true 55078125000000000000000000
(.stop 127 t22932 t22700)
(.stop 95 t22932 t22699)))
(.left false 906250000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t22931 t22702)
(.stop 95 t22931 t22701))
(.right true 55078125000000000000000000
(.stop 127 t22932 t22702)
(.stop 95 t22932 t22701))))
(.right false 471875000000000000000000000
(.stop 95 t22933 t22286)
(.stop 95 t22933 t22278)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22934 t22285)
(.stop 95 t22933 t22285))
(.left true 611918945312500000000000000
(.stop 127 t22934 t22277)
(.stop 95 t22933 t22277))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t22935 t22700)
(.stop 95 t22935 t22699))
(.right true 55078125000000000000000000
(.stop 127 t22936 t22700)
(.stop 95 t22936 t22699)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t22935 t22702)
(.stop 95 t22935 t22701))
(.right true 55078125000000000000000000
(.stop 127 t22936 t22702)
(.stop 95 t22936 t22701))))
(.right false 471875000000000000000000000
(.stop 95 t22937 t22286)
(.stop 127 t22937 t22278)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22938 t22285)
(.stop 95 t22937 t22285))
(.left true 611918945312500000000000000
(.stop 127 t22938 t22277)
(.stop 95 t22937 t22277)))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22934 t22251)
(.stop 95 t22933 t22251))
(.left true 611918945312500000000000000
(.stop 159 t22938 t22251)
(.stop 95 t22937 t22251)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22934 t22253)
(.stop 95 t22933 t22253))
(.left true 611918945312500000000000000
(.stop 159 t22938 t22253)
(.stop 95 t22937 t22253)))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t22939 t22252)
(.stop 95 t22939 t22254))
(.stop 63 t22940 t22339))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22950 t22338)
(.stop 63 t22951 t22338))
(.stop 191 t22941 t22337)))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t22952 t22251)
(.stop 95 t22952 t22253))
(.right false 471875000000000000000000000
(.stop 95 t22941 t22251)
(.stop 95 t22941 t22253)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t22931 t22711)
(.stop 127 t22932 t22711))
(.stop 95 t22934 t22710))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t22931 t22709)
(.stop 127 t22932 t22709))
(.stop 95 t22934 t22708)))
(.right false 660625000000000000000000000
(.stop 95 t22933 t22335)
(.stop 127 t22933 t22336)))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t22935 t22711)
(.stop 127 t22936 t22711))
(.stop 95 t22938 t22710))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t22935 t22709)
(.stop 127 t22936 t22709))
(.stop 95 t22938 t22708)))
(.right false 660625000000000000000000000
(.stop 127 t22937 t22335)
(.stop 127 t22937 t22336))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22934 t22264)
(.stop 95 t22933 t22264))
(.left true 611918945312500000000000000
(.stop 127 t22934 t22265)
(.stop 95 t22933 t22265)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22938 t22264)
(.stop 95 t22937 t22264))
(.stop 255 t22974 t22265))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22934 t22260)
(.stop 95 t22933 t22260))
(.left true 611918945312500000000000000
(.stop 159 t22934 t22262)
(.stop 95 t22933 t22262)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22938 t22260)
(.stop 95 t22937 t22260))
(.right true 220312500000000000000000000
(.stop 127 t22974 t22290)
(.stop 127 t22974 t22289)))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t22952 t22266)
(.stop 95 t22952 t22291))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22950 t22266)
(.stop 63 t22951 t22266))
(.stop 127 t22941 t22291)))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t22939 t22739)
(.stop 63 t22940 t22739))
(.left true 798051757812500000000000000
(.stop 95 t22950 t22739)
(.stop 63 t22951 t22739)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 95 t22929 t22474)
(.stop 47 t22930 t22474))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 47 t22975 t22476)
(.stop 63 t22976 t22476))
(.stop 47 t22930 t22476)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.stop 63 t22954 t22474)
(.stop 95 t22955 t22474))
(.stop 47 t22956 t22474))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.stop 63 t22954 t22476)
(.right true 176250000000000000000000000
(.stop 63 t22955 t22263)
(.stop 47 t22955 t22739)))
(.stop 47 t22956 t22476)))))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t22977 t22428)
(.left true 1742675781250000000000000000
(.stop 31 t22978 t22585)
(.stop 23 t22979 t22585)))
(.stop 31 t22980 t22587))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t22981 t22428)
(.stop 23 t22982 t22428))
(.left true 1742675781250000000000000000
(.stop 31 t22981 t22585)
(.stop 23 t22982 t22585)))
(.right false 377500000000000000000000000
(.stop 23 t22983 t22428)
(.stop 23 t22983 t22585))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t22984 t22587)
(.stop 15 t22985 t22587))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t22986 t22587)
(.stop 15 t22987 t22587))
(.left true 4422988281250000000000000000
(.stop 11 t22988 t22587)
(.stop 11 t22989 t22587))))))))

theorem tree01_ok : Route.test 92 359 63305132506792 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t22411 t22342)
(.stop 63 t22412 t22342))
(.left true 309453125000000000000000000
(.stop 127 t22413 t22342)
(.left true 402519531250000000000000000
(.stop 63 t22414 t22342)
(.stop 63 t22415 t22342))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t22411 t22343)
(.stop 95 t22411 t22344))
(.right false 283125000000000000000000000
(.stop 63 t22412 t22343)
(.left true 402519531250000000000000000
(.stop 63 t22416 t22344)
(.stop 63 t22417 t22344))))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 159 t22413 t22343)
(.left false 187500000000000000000000000
(.stop 95 t22419 t22344)
(.stop 127 t22420 t22344)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t22414 t22343)
(.stop 63 t22415 t22343))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t22421 t22344)
(.stop 95 t22422 t22344))
(.stop 63 t22415 t22344))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t22423 t22342)
(.stop 47 t22423 t22990))
(.right false 188750000000000000000000000
(.stop 63 t22424 t22342)
(.left true 700332031250000000000000000
(.stop 47 t22425 t22990)
(.stop 47 t22426 t22990))))
(.stop 63 t22427 t22991)))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t22429 t22351)
(.stop 95 t22430 t22351))
(.left false 62500000000000000000000000
(.stop 95 t22429 t22352)
(.right false 519062500000000000000000000
(.stop 95 t22430 t22355)
(.stop 95 t22430 t22356))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t22416 t22351)
(.stop 63 t22417 t22351))
(.left true 402519531250000000000000000
(.left false 62500000000000000000000000
(.stop 63 t22431 t22352)
(.stop 95 t22433 t22352))
(.stop 63 t22417 t22352))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.right false 424687500000000000000000000
(.stop 95 t22419 t22353)
(.stop 95 t22419 t22354))
(.right false 424687500000000000000000000
(.stop 127 t22420 t22353)
(.left true 253613281250000000000000000
(.stop 127 t22435 t22354)
(.stop 95 t22436 t22354))))
(.left false 187500000000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22419 t22355)
(.left true 253613281250000000000000000
(.stop 127 t22437 t22356)
(.stop 95 t22438 t22356)))
(.left true 253613281250000000000000000
(.right false 519062500000000000000000000
(.stop 127 t22435 t22355)
(.stop 159 t22435 t22356))
(.right false 519062500000000000000000000
(.stop 127 t22436 t22355)
(.stop 159 t22436 t22356)))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t22421 t22351)
(.left true 351333007812500000000000000
(.stop 95 t22441 t22351)
(.stop 95 t22442 t22351)))
(.left false 187500000000000000000000000
(.stop 127 t22421 t22352)
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 95 t22441 t22355)
(.stop 95 t22441 t22356))
(.stop 95 t22442 t22352))))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t22443 t22351)
(.stop 63 t22444 t22351))
(.left false 187500000000000000000000000
(.stop 63 t22443 t22352)
(.stop 95 t22444 t22352))))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.right false 613437500000000000000000000
(.stop 95 t22429 t22366)
(.stop 95 t22429 t22367))
(.left true 253613281250000000000000000
(.right false 613437500000000000000000000
(.stop 95 t22992 t22366)
(.stop 95 t22992 t22367))
(.right false 613437500000000000000000000
(.stop 95 t22993 t22366)
(.stop 95 t22993 t22367))))
(.left false 62500000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t22429 t22370)
(.stop 127 t22429 t22372))
(.left true 253613281250000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22992 t22370)
(.stop 127 t22992 t22372))
(.right false 707812500000000000000000000
(.stop 95 t22993 t22370)
(.stop 127 t22993 t22372)))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t22431 t22365)
(.stop 95 t22433 t22365))
(.left false 62500000000000000000000000
(.stop 95 t22431 t22368)
(.stop 127 t22433 t22368)))
(.right false 660625000000000000000000000
(.stop 95 t22417 t22365)
(.stop 95 t22417 t22368))))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.right false 613437500000000000000000000
(.stop 127 t22437 t22366)
(.stop 127 t22437 t22367))
(.right false 613437500000000000000000000
(.stop 127 t22438 t22366)
(.left false 156250000000000000000000000
(.stop 95 t22451 t22367)
(.stop 127 t22452 t22367))))
(.left false 156250000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22994 t22368)
(.stop 159 t22451 t22368))
(.left true 253613281250000000000000000
(.stop 191 t22454 t22368)
(.right false 707812500000000000000000000
(.stop 127 t22452 t22370)
(.stop 127 t22452 t22372)))))
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22435 t22366)
(.stop 255 t22435 t22367))
(.left false 218750000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t22439 t22366)
(.stop 127 t22439 t22367))
(.right false 613437500000000000000000000
(.stop 127 t22440 t22366)
(.stop 127 t22440 t22367))))
(.left false 218750000000000000000000000
(.left true 253613281250000000000000000
(.stop 255 t22455 t22368)
(.right false 707812500000000000000000000
(.stop 127 t22439 t22370)
(.stop 127 t22439 t22372)))
(.left true 253613281250000000000000000
(.stop 319 t22456 t22368)
(.right false 707812500000000000000000000
(.stop 159 t22440 t22370)
(.stop 159 t22440 t22372))))))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22463 t22365)
(.stop 95 t22464 t22365))
(.left true 351333007812500000000000000
(.right false 707812500000000000000000000
(.stop 95 t22463 t22370)
(.stop 95 t22463 t22372))
(.stop 95 t22464 t22368)))
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.stop 127 t22441 t22366)
(.stop 159 t22441 t22367))
(.right false 613437500000000000000000000
(.stop 95 t22442 t22366)
(.stop 95 t22442 t22367)))
(.left true 351333007812500000000000000
(.left false 218750000000000000000000000
(.stop 127 t22467 t22368)
(.right false 707812500000000000000000000
(.stop 127 t22468 t22370)
(.stop 127 t22468 t22372)))
(.left false 218750000000000000000000000
(.stop 95 t22469 t22368)
(.stop 127 t22470 t22368)))))
(.right false 660625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t22443 t22365)
(.stop 159 t22444 t22365))
(.left false 187500000000000000000000000
(.stop 95 t22443 t22368)
(.left true 463012695312500000000000000
(.stop 95 t22471 t22368)
(.stop 63 t22472 t22368))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t22473 t22995)
(.stop 47 t22475 t22995))
(.left true 700332031250000000000000000
(.stop 63 t22425 t22995)
(.stop 47 t22426 t22995)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t22473 t22996)
(.stop 47 t22475 t22996))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.stop 63 t22425 t22365)
(.stop 63 t22425 t22368))
(.stop 47 t22426 t22996))))
(.right false 566250000000000000000000000
(.stop 47 t22427 t22995)
(.stop 63 t22427 t22996)))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22481 t22345)
(.left false 312500000000000000000000000
(.stop 95 t22482 t22346)
(.stop 95 t22483 t22346)))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22997 t22345)
(.left false 312500000000000000000000000
(.stop 63 t22484 t22346)
(.stop 95 t22485 t22346)))
(.left false 312500000000000000000000000
(.stop 63 t22486 t22342)
(.stop 63 t22487 t22342))))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22482 t22343)
(.right false 235937500000000000000000000
(.stop 95 t22483 t22349)
(.stop 95 t22483 t22350)))
(.left false 312500000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t22482 t22347)
(.stop 127 t22482 t22348))
(.right false 330312500000000000000000000
(.stop 127 t22483 t22347)
(.stop 191 t22483 t22348))))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22484 t22343)
(.stop 127 t22485 t22343))
(.left false 312500000000000000000000000
(.stop 63 t22486 t22343)
(.stop 95 t22487 t22343)))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 159 t22484 t22344)
(.right false 330312500000000000000000000
(.stop 127 t22485 t22347)
(.left true 351333007812500000000000000
(.stop 127 t22488 t22348)
(.stop 95 t22489 t22348))))
(.left false 312500000000000000000000000
(.stop 95 t22486 t22344)
(.stop 95 t22487 t22344))))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22490 t22345)
(.stop 95 t22491 t22345))
(.left false 437500000000000000000000000
(.stop 95 t22490 t22346)
(.right false 141562500000000000000000000
(.stop 95 t22491 t22379)
(.stop 127 t22491 t22380))))
(.left true 402519531250000000000000000
(.right false 94375000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t22494 t22345)
(.stop 95 t22495 t22345))
(.left false 437500000000000000000000000
(.stop 95 t22494 t22346)
(.right false 141562500000000000000000000
(.stop 95 t22495 t22379)
(.stop 127 t22495 t22380))))
(.right false 94375000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t22499 t22345)
(.stop 95 t22500 t22345))
(.left false 437500000000000000000000000
(.stop 95 t22499 t22346)
(.stop 95 t22500 t22346)))))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.left false 437500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t22490 t22349)
(.stop 127 t22490 t22350))
(.right false 235937500000000000000000000
(.stop 191 t22491 t22349)
(.left true 253613281250000000000000000
(.stop 127 t22501 t22350)
(.stop 191 t22502 t22350))))
(.left false 437500000000000000000000000
(.right false 330312500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22503 t22347)
(.stop 159 t22504 t22347))
(.left true 253613281250000000000000000
(.stop 159 t22503 t22348)
(.stop 255 t22504 t22348)))
(.right false 330312500000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22501 t22347)
(.left false 468750000000000000000000000
(.stop 159 t22998 t22347)
(.stop 159 t22999 t22347)))
(.left true 253613281250000000000000000
(.stop 159 t22501 t22348)
(.left false 468750000000000000000000000
(.stop 159 t22998 t22348)
(.stop 191 t22999 t22348))))))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t22494 t22349)
(.stop 127 t22494 t22350))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22496 t22349)
(.stop 95 t22498 t22349))
(.left true 351333007812500000000000000
(.stop 127 t22496 t22350)
(.stop 127 t22498 t22350))))
(.left false 437500000000000000000000000
(.stop 95 t22499 t22343)
(.left true 463012695312500000000000000
(.stop 127 t22509 t22343)
(.stop 95 t22510 t22343))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t22511 t22347)
(.stop 95 t22512 t22347))
(.left true 351333007812500000000000000
(.stop 127 t22511 t22348)
(.stop 127 t22512 t22348)))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22496 t22347)
(.stop 159 t22498 t22347))
(.left true 351333007812500000000000000
(.stop 191 t22496 t22348)
(.stop 159 t22498 t22348))))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22507 t22344)
(.stop 95 t22508 t22344))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 95 t22509 t22347)
(.stop 127 t22509 t22348))
(.stop 95 t22510 t22344))))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t22575 t22342)
(.stop 47 t22576 t22342))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t22577 t22990)
(.stop 63 t22578 t22990))
(.stop 47 t22576 t22990)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t22579 t22342)
(.stop 63 t22580 t22342))
(.stop 47 t22581 t22342))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 95 t23000 t22343)
(.left false 437500000000000000000000000
(.stop 63 t22579 t22344)
(.stop 63 t22580 t22344)))
(.stop 47 t22581 t22990))))
(.left false 375000000000000000000000000
(.stop 47 t22582 t22991)
(.stop 47 t22583 t22991))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.right false 424687500000000000000000000
(.stop 255 t22482 t22353)
(.left true 253613281250000000000000000
(.stop 127 t22513 t22354)
(.stop 159 t22514 t22354)))
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22515 t22353)
(.stop 191 t22516 t22353))
(.left true 253613281250000000000000000
(.stop 159 t22515 t22354)
(.left false 343750000000000000000000000
(.stop 127 t22517 t22354)
(.stop 159 t22518 t22354)))))
(.left false 312500000000000000000000000
(.left true 253613281250000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22513 t22355)
(.stop 191 t22513 t22356))
(.right false 519062500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t22519 t22355)
(.stop 127 t22520 t22355))
(.left false 281250000000000000000000000
(.stop 127 t22519 t22356)
(.stop 159 t22520 t22356))))
(.left true 253613281250000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22515 t22355)
(.stop 191 t22515 t22356))
(.right false 519062500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t22517 t22355)
(.stop 191 t22518 t22355))
(.left false 343750000000000000000000000
(.stop 255 t22517 t22356)
(.stop 319 t22518 t22356))))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 95 t22525 t22353)
(.stop 127 t22525 t22354))
(.stop 95 t22526 t22351))
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t22488 t22353)
(.stop 159 t22488 t22354))
(.right false 424687500000000000000000000
(.stop 95 t22489 t22353)
(.stop 127 t22489 t22354))))
(.left false 312500000000000000000000000
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 127 t22525 t22355)
(.stop 255 t22525 t22356))
(.right false 519062500000000000000000000
(.stop 95 t22526 t22355)
(.stop 127 t22526 t22356)))
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 191 t22488 t22355)
(.left false 343750000000000000000000000
(.stop 127 t22531 t22356)
(.stop 159 t22532 t22356)))
(.right false 519062500000000000000000000
(.stop 191 t22489 t22355)
(.left false 343750000000000000000000000
(.stop 127 t22533 t22356)
(.stop 127 t22534 t22356))))))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22486 t22351)
(.left true 463012695312500000000000000
(.stop 95 t22537 t22351)
(.stop 63 t22538 t22351)))
(.left false 312500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t22535 t22352)
(.stop 63 t22536 t22352))
(.left true 463012695312500000000000000
(.stop 159 t22537 t22352)
(.stop 95 t22538 t22352))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22503 t22353)
(.left false 406250000000000000000000000
(.stop 159 t22552 t22353)
(.stop 159 t22553 t22353)))
(.left true 253613281250000000000000000
(.stop 159 t22503 t22354)
(.left false 406250000000000000000000000
(.stop 191 t22552 t22354)
(.stop 191 t22553 t22354))))
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22501 t22353)
(.left true 276879882812500000000000000
(.stop 159 t22554 t22353)
(.stop 191 t22555 t22353)))
(.left true 253613281250000000000000000
(.stop 191 t22501 t22354)
(.left true 276879882812500000000000000
(.stop 159 t22554 t22354)
(.stop 255 t22555 t22354)))))
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.right false 519062500000000000000000000
(.stop 191 t22503 t22355)
(.stop 191 t22503 t22356))
(.right false 519062500000000000000000000
(.left false 406250000000000000000000000
(.stop 255 t22552 t22355)
(.stop 255 t22553 t22355))
(.left false 406250000000000000000000000
(.stop 319 t22552 t22356)
(.stop 255 t22553 t22356))))
(.right false 519062500000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22501 t22355)
(.left true 276879882812500000000000000
(.stop 159 t22554 t22355)
(.stop 255 t22555 t22355)))
(.left true 253613281250000000000000000
(.stop 159 t22501 t22356)
(.left true 276879882812500000000000000
(.stop 159 t22554 t22356)
(.stop 255 t22555 t22356))))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22511 t22353)
(.stop 255 t22511 t22354))
(.right false 424687500000000000000000000
(.stop 159 t22512 t22353)
(.stop 255 t22512 t22354)))
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22496 t22353)
(.stop 191 t22498 t22353))
(.left true 351333007812500000000000000
(.left false 468750000000000000000000000
(.stop 159 t22571 t22354)
(.stop 159 t22572 t22354))
(.left false 468750000000000000000000000
(.stop 159 t22573 t22354)
(.stop 159 t22574 t22354)))))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 95 t22507 t22353)
(.stop 127 t22507 t22354))
(.stop 95 t22508 t22351))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t22509 t22353)
(.stop 159 t22509 t22354))
(.stop 95 t22510 t22351))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t22556 t22355)
(.stop 159 t22557 t22355))
(.left false 406250000000000000000000000
(.stop 159 t22556 t22356)
(.stop 191 t22557 t22356)))
(.right false 519062500000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t22558 t22355)
(.stop 159 t22559 t22355))
(.left false 406250000000000000000000000
(.stop 159 t22558 t22356)
(.stop 159 t22559 t22356))))
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t22571 t22355)
(.stop 191 t22572 t22355))
(.left false 468750000000000000000000000
(.stop 191 t22571 t22356)
(.stop 191 t22572 t22356)))
(.right false 519062500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t22573 t22355)
(.stop 159 t22574 t22355))
(.left false 468750000000000000000000000
(.stop 159 t22573 t22356)
(.stop 159 t22574 t22356)))))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.right false 519062500000000000000000000
(.stop 127 t22507 t22355)
(.stop 159 t22507 t22356))
(.stop 95 t22508 t22352))
(.left true 463012695312500000000000000
(.right false 519062500000000000000000000
(.stop 159 t22509 t22355)
(.stop 255 t22509 t22356))
(.stop 127 t22510 t22352)))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.right false 613437500000000000000000000
(.stop 191 t22513 t22366)
(.stop 255 t22513 t22367))
(.left false 281250000000000000000000000
(.right false 613437500000000000000000000
(.stop 159 t22519 t22366)
(.stop 191 t22519 t22367))
(.right false 613437500000000000000000000
(.stop 255 t22520 t22366)
(.stop 359 t22520 t22367))))
(.left true 253613281250000000000000000
(.right false 707812500000000000000000000
(.stop 255 t22513 t22370)
(.stop 191 t22513 t22372))
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t22519 t22370)
(.stop 255 t22519 t22372))
(.right false 707812500000000000000000000
(.left true 276879882812500000000000000
(.stop 127 t23001 t22370)
(.stop 159 t23002 t22370))
(.left true 276879882812500000000000000
(.stop 127 t23001 t22372)
(.stop 159 t23002 t22372))))))
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.right false 613437500000000000000000000
(.stop 191 t22515 t22366)
(.stop 191 t22515 t22367))
(.right false 613437500000000000000000000
(.left false 343750000000000000000000000
(.stop 319 t22517 t22366)
(.left true 276879882812500000000000000
(.stop 159 t23003 t22366)
(.stop 159 t23004 t22366)))
(.left false 343750000000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t23005 t22367)
(.stop 159 t23006 t22367))
(.left true 276879882812500000000000000
(.stop 159 t23003 t22367)
(.stop 191 t23004 t22367)))))
(.left true 253613281250000000000000000
(.right false 707812500000000000000000000
(.stop 191 t22515 t22370)
(.stop 159 t22515 t22372))
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t23005 t22370)
(.stop 159 t23006 t22370))
(.left true 276879882812500000000000000
(.stop 159 t23005 t22372)
(.stop 159 t23006 t22372)))
(.right false 707812500000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t23003 t22370)
(.stop 191 t23004 t22370))
(.left true 276879882812500000000000000
(.stop 159 t23003 t22372)
(.stop 191 t23004 t22372)))))))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t22527 t22366)
(.stop 127 t22528 t22366))
(.left false 281250000000000000000000000
(.stop 127 t22527 t22367)
(.stop 127 t22528 t22367)))
(.right false 613437500000000000000000000
(.stop 191 t22526 t22366)
(.left false 281250000000000000000000000
(.stop 95 t22529 t22367)
(.stop 127 t22530 t22367))))
(.left true 351333007812500000000000000
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22527 t22370)
(.stop 127 t22527 t22372))
(.right false 707812500000000000000000000
(.stop 159 t22528 t22370)
(.stop 159 t22528 t22372)))
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22529 t22370)
(.stop 127 t22529 t22372))
(.right false 707812500000000000000000000
(.stop 127 t22530 t22370)
(.stop 127 t22530 t22372)))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t22535 t22365)
(.stop 95 t22536 t22365))
(.left true 463012695312500000000000000
(.left false 281250000000000000000000000
(.stop 95 t22546 t22368)
(.stop 127 t22547 t22368))
(.stop 95 t22536 t22368))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t22531 t22366)
(.stop 159 t22532 t22366))
(.left false 343750000000000000000000000
(.stop 159 t22531 t22367)
(.stop 191 t22532 t22367)))
(.right false 613437500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t22533 t22366)
(.stop 159 t22534 t22366))
(.left false 343750000000000000000000000
(.stop 159 t22533 t22367)
(.stop 159 t22534 t22367))))
(.left true 351333007812500000000000000
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t22531 t22370)
(.stop 191 t22531 t22372))
(.right false 707812500000000000000000000
(.stop 191 t22532 t22370)
(.stop 255 t22532 t22372)))
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 159 t22533 t22370)
(.stop 159 t22533 t22372))
(.right false 707812500000000000000000000
(.stop 191 t22534 t22370)
(.stop 191 t22534 t22372)))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.left false 343750000000000000000000000
(.stop 127 t22548 t22365)
(.stop 159 t22549 t22365))
(.stop 95 t22538 t22365))
(.left true 463012695312500000000000000
(.left false 343750000000000000000000000
(.stop 159 t22548 t22368)
(.right false 707812500000000000000000000
(.stop 127 t22549 t22370)
(.stop 127 t22549 t22372)))
(.stop 95 t22538 t22368))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.stop 319 t22503 t22365)
(.right false 613437500000000000000000000
(.left false 406250000000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t23007 t22366)
(.stop 191 t23008 t22366))
(.stop 255 t22553 t22366))
(.left false 406250000000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t23007 t22367)
(.stop 191 t23008 t22367))
(.stop 255 t22553 t22367))))
(.left true 253613281250000000000000000
(.stop 191 t22501 t22365)
(.right false 613437500000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t22554 t22366)
(.stop 255 t22555 t22366))
(.left true 276879882812500000000000000
(.stop 159 t22554 t22367)
(.stop 255 t22555 t22367)))))
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22503 t22368)
(.right false 707812500000000000000000000
(.left false 406250000000000000000000000
(.stop 319 t22552 t22370)
(.stop 255 t22553 t22370))
(.left false 406250000000000000000000000
(.stop 255 t22552 t22372)
(.stop 255 t22553 t22372))))
(.left true 253613281250000000000000000
(.stop 159 t22501 t22368)
(.right false 707812500000000000000000000
(.left true 276879882812500000000000000
(.stop 159 t22554 t22370)
(.stop 191 t22555 t22370))
(.stop 319 t22502 t22372)))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t22556 t22366)
(.stop 191 t22557 t22366))
(.left false 406250000000000000000000000
(.stop 255 t22556 t22367)
(.stop 255 t22557 t22367)))
(.right false 613437500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t22558 t22366)
(.stop 191 t22559 t22366))
(.left false 406250000000000000000000000
(.stop 191 t22558 t22367)
(.stop 191 t22559 t22367))))
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t22571 t22366)
(.stop 191 t22572 t22366))
(.left false 468750000000000000000000000
(.stop 255 t22571 t22367)
(.stop 191 t22572 t22367)))
(.right false 613437500000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t22573 t22366)
(.stop 159 t22574 t22366))
(.left false 468750000000000000000000000
(.stop 191 t22573 t22367)
(.stop 191 t22574 t22367)))))
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.right false 707812500000000000000000000
(.left false 406250000000000000000000000
(.stop 255 t22556 t22370)
(.stop 255 t22557 t22370))
(.left false 406250000000000000000000000
(.stop 255 t22556 t22372)
(.stop 255 t22557 t22372)))
(.right false 707812500000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t22558 t22370)
(.stop 191 t22559 t22370))
(.left false 406250000000000000000000000
(.stop 255 t22558 t22372)
(.stop 191 t22559 t22372))))
(.left true 351333007812500000000000000
(.right false 707812500000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t22571 t22370)
(.stop 191 t22572 t22370))
(.left false 468750000000000000000000000
(.stop 191 t22571 t22372)
(.stop 191 t22572 t22372)))
(.right false 707812500000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t22573 t22370)
(.stop 191 t22574 t22370))
(.left false 468750000000000000000000000
(.stop 191 t22573 t22372)
(.stop 191 t22574 t22372))))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right false 613437500000000000000000000
(.stop 255 t22507 t22366)
(.left false 406250000000000000000000000
(.stop 127 t22560 t22367)
(.stop 127 t22561 t22367)))
(.stop 127 t22508 t22365))
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t22560 t22370)
(.stop 127 t22560 t22372))
(.right false 707812500000000000000000000
(.stop 159 t22561 t22370)
(.stop 159 t22561 t22372)))
(.stop 127 t22508 t22368)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right false 613437500000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t22562 t22366)
(.stop 159 t22563 t22366))
(.left false 468750000000000000000000000
(.stop 159 t22562 t22367)
(.stop 159 t22563 t22367)))
(.stop 127 t22510 t22365))
(.left true 463012695312500000000000000
(.right false 707812500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t22562 t22370)
(.stop 159 t22563 t22370))
(.left false 468750000000000000000000000
(.stop 159 t22562 t22372)
(.stop 159 t22563 t22372)))
(.stop 159 t22510 t22368))))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t22577 t22995)
(.stop 95 t22578 t22995))
(.stop 47 t22576 t22995))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t22577 t22996)
(.right false 660625000000000000000000000
(.stop 63 t22578 t22365)
(.stop 95 t22578 t22368)))
(.stop 47 t22576 t22996)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t22579 t22351)
(.stop 95 t22580 t22351))
(.left false 437500000000000000000000000
(.stop 95 t22579 t22352)
(.stop 95 t22580 t22352)))
(.stop 63 t22581 t22995))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22579 t22365)
(.stop 95 t22579 t22368))
(.right false 660625000000000000000000000
(.stop 95 t22580 t22365)
(.stop 95 t22580 t22368)))
(.stop 63 t22581 t22996))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t22582 t22995)
(.stop 47 t22582 t22996))
(.right false 566250000000000000000000000
(.stop 47 t22583 t22995)
(.stop 47 t22583 t22996)))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t22584 t22991)
(.stop 31 t22584 t23009))
(.stop 31 t22586 t23010))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t22588 t22991)
(.stop 31 t22588 t23009))
(.right false 377500000000000000000000000
(.stop 23 t22589 t22991)
(.stop 23 t22589 t23009))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t22590 t23010)
(.stop 15 t22591 t23010))
(.left true 3883203125000000000000000000
(.stop 23 t22592 t23010)
(.stop 15 t22593 t23010)))))
(.left false 750000000000000000000000000
(.left true 1426250000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t22594 t22345)
(.right false 47187500000000000000000000
(.stop 95 t22595 t22381)
(.stop 127 t22595 t22382)))
(.left false 562500000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t22594 t22379)
(.left true 253613281250000000000000000
(.stop 95 t22663 t22380)
(.stop 159 t22664 t22380)))
(.right false 141562500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22598 t22379)
(.right true 247500000000000000000000000
(.stop 127 t22673 t23011)
(.stop 95 t22673 t23012)))
(.left true 253613281250000000000000000
(.stop 127 t22598 t22380)
(.right false 165156250000000000000000000
(.stop 159 t22673 t23013)
(.right true 247500000000000000000000000
(.stop 127 t22673 t23014)
(.stop 127 t22673 t23015)))))))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t22604 t22345)
(.right false 47187500000000000000000000
(.stop 95 t22605 t22381)
(.stop 127 t22605 t22382)))
(.left false 562500000000000000000000000
(.stop 95 t22614 t22345)
(.left true 463012695312500000000000000
(.stop 127 t22615 t22345)
(.stop 95 t22616 t22345))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 141562500000000000000000000
(.stop 127 t22604 t22379)
(.left true 351333007812500000000000000
(.stop 127 t22606 t22380)
(.stop 127 t22607 t22380)))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 593750000000000000000000000
(.stop 95 t22610 t22379)
(.stop 127 t22611 t22379))
(.left false 593750000000000000000000000
(.stop 95 t22612 t22379)
(.stop 127 t22613 t22379)))
(.left true 351333007812500000000000000
(.left false 593750000000000000000000000
(.stop 127 t22610 t22380)
(.right true 247500000000000000000000000
(.stop 127 t22611 t23016)
(.stop 95 t22611 t23017)))
(.left false 593750000000000000000000000
(.stop 127 t22612 t22380)
(.right true 247500000000000000000000000
(.stop 127 t22613 t23016)
(.stop 95 t22613 t23017))))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t22617 t22379)
(.stop 95 t22617 t22380))
(.stop 95 t22618 t22346))
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 127 t22615 t22379)
(.left false 593750000000000000000000000
(.stop 95 t22680 t22380)
(.stop 127 t22681 t22380)))
(.stop 95 t22616 t22346))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t22619 t22381)
(.left true 253613281250000000000000000
(.stop 95 t22620 t22382)
(.stop 127 t22621 t22382)))
(.right false 47187500000000000000000000
(.stop 127 t22622 t22381)
(.left true 253613281250000000000000000
(.stop 95 t22623 t22382)
(.right true 247500000000000000000000000
(.stop 127 t22628 t23018)
(.stop 95 t22628 t23019)))))
(.right false 141562500000000000000000000
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22620 t22379)
(.right true 247500000000000000000000000
(.stop 159 t22621 t23011)
(.stop 127 t22621 t23012)))
(.left true 253613281250000000000000000
(.stop 95 t22623 t22379)
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22628 t23020)
(.stop 95 t22628 t23021))
(.right true 247500000000000000000000000
(.stop 127 t22628 t23022)
(.stop 127 t22628 t23023)))))
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22620 t22380)
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22621 t23024)
(.stop 127 t22621 t23025))
(.right true 247500000000000000000000000
(.stop 127 t22621 t23014)
(.stop 127 t22621 t23015))))
(.left true 253613281250000000000000000
(.stop 127 t22623 t22380)
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22628 t23024)
(.stop 127 t22628 t23025))
(.right true 247500000000000000000000000
(.stop 159 t22628 t23014)
(.stop 127 t22628 t23015)))))))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t22629 t22381)
(.stop 95 t22630 t22381))
(.left true 351333007812500000000000000
(.left false 656250000000000000000000000
(.stop 95 t22631 t22382)
(.stop 127 t22632 t22382))
(.left false 656250000000000000000000000
(.stop 95 t22633 t22382)
(.stop 127 t22634 t22382))))
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.stop 95 t22638 t22381)
(.stop 127 t22641 t22381))
(.left false 718750000000000000000000000
(.stop 127 t22636 t22381)
(.right true 247500000000000000000000000
(.stop 127 t22637 t23026)
(.stop 95 t22637 t23027))))
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22638 t23018)
(.stop 95 t22638 t23019))
(.right true 247500000000000000000000000
(.stop 127 t22641 t23018)
(.stop 95 t22641 t23019)))
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22636 t23018)
(.stop 95 t22636 t23019))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22637 t23028)
(.stop 127 t22637 t23029))
(.stop 95 t22637 t23019))))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t22650 t22381)
(.left false 656250000000000000000000000
(.stop 95 t22651 t22382)
(.stop 127 t22652 t22382)))
(.right false 47187500000000000000000000
(.stop 95 t22653 t22381)
(.stop 95 t22653 t22382)))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t22654 t22381)
(.left true 431602783203125000000000000
(.stop 127 t22658 t22381)
(.stop 95 t22659 t22381)))
(.left false 718750000000000000000000000
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t22656 t23018)
(.stop 95 t22656 t23019))
(.stop 95 t22657 t22382))
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22658 t23018)
(.stop 95 t22658 t23019))
(.right true 247500000000000000000000000
(.stop 95 t22659 t23018)
(.stop 95 t22659 t23019)))))
(.right false 47187500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t22661 t22381)
(.stop 95 t22662 t22381))
(.left false 718750000000000000000000000
(.stop 95 t22661 t22382)
(.stop 127 t22662 t22382))))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 656250000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22631 t23011)
(.stop 95 t22631 t23012))
(.right true 247500000000000000000000000
(.stop 127 t22632 t23011)
(.stop 95 t22632 t23012)))
(.left false 656250000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22633 t23011)
(.stop 95 t22633 t23012))
(.right true 247500000000000000000000000
(.stop 127 t22634 t23011)
(.stop 95 t22634 t23012))))
(.left true 351333007812500000000000000
(.left false 656250000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22631 t23016)
(.stop 95 t22631 t23017))
(.right true 247500000000000000000000000
(.stop 191 t22632 t23016)
(.stop 127 t22632 t23017)))
(.left false 656250000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22633 t23016)
(.stop 95 t22633 t23017))
(.right true 247500000000000000000000000
(.right false 165156250000000000000000000
(.stop 127 t22634 t23024)
(.stop 127 t22634 t23014))
(.stop 127 t22634 t23017)))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22638 t23020)
(.stop 127 t22638 t23022))
(.stop 95 t22638 t23012))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22641 t23020)
(.stop 127 t22641 t23022))
(.stop 127 t22641 t23012)))
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22636 t23020)
(.stop 127 t22636 t23022))
(.stop 95 t22636 t23012))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22642 t23020)
(.stop 127 t22643 t23020))
(.left true 375762939453125000000000000
(.stop 127 t22642 t23022)
(.stop 127 t22643 t23022)))
(.stop 95 t22637 t23012))))
(.left true 351333007812500000000000000
(.right false 165156250000000000000000000
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22638 t23024)
(.stop 95 t22638 t23025))
(.right true 247500000000000000000000000
(.stop 127 t22641 t23024)
(.stop 95 t22641 t23025)))
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22638 t23014)
(.stop 127 t22638 t23015))
(.right true 247500000000000000000000000
(.stop 159 t22641 t23014)
(.stop 127 t22641 t23015))))
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.right false 165156250000000000000000000
(.stop 127 t22636 t23024)
(.stop 159 t22636 t23014))
(.stop 127 t22636 t23017))
(.right true 247500000000000000000000000
(.right false 165156250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22642 t23024)
(.stop 127 t22643 t23024))
(.stop 191 t22637 t23014))
(.stop 127 t22637 t23017))))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t22651 t22379)
(.left true 431602783203125000000000000
(.stop 127 t22686 t22379)
(.stop 95 t22687 t22379)))
(.left false 656250000000000000000000000
(.stop 191 t22651 t22380)
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22686 t23016)
(.stop 95 t22686 t23017))
(.stop 127 t22687 t22380))))
(.right false 141562500000000000000000000
(.stop 95 t22653 t22379)
(.stop 127 t22653 t22380)))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 718750000000000000000000000
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22656 t23011)
(.stop 95 t22656 t23012))
(.stop 127 t22657 t22379))
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22658 t23020)
(.stop 127 t22658 t23022))
(.stop 95 t22658 t23012))
(.right true 247500000000000000000000000
(.stop 127 t22659 t23011)
(.stop 95 t22659 t23012))))
(.left false 718750000000000000000000000
(.stop 95 t22661 t22379)
(.stop 127 t22662 t22379)))
(.left true 463012695312500000000000000
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22656 t23016)
(.stop 127 t22657 t23016))
(.stop 95 t22654 t23017))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 127 t22658 t23024)
(.stop 127 t22658 t23014))
(.stop 127 t22659 t23016))
(.stop 95 t22655 t23017)))
(.left false 718750000000000000000000000
(.stop 127 t22661 t22380)
(.stop 159 t22662 t22380)))))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22663 t22349)
(.right true 247500000000000000000000000
(.stop 159 t22664 t23030)
(.stop 127 t22664 t23031)))
(.left true 253613281250000000000000000
(.stop 127 t22598 t22349)
(.right true 247500000000000000000000000
(.stop 255 t22673 t23030)
(.stop 159 t22673 t23031))))
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22663 t22350)
(.right true 247500000000000000000000000
(.stop 159 t22664 t23032)
(.stop 127 t22664 t23033)))
(.left true 253613281250000000000000000
(.stop 159 t22598 t22350)
(.right true 247500000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t22599 t23032)
(.stop 159 t22600 t23032))
(.stop 191 t22673 t23033)))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22606 t22349)
(.stop 191 t22607 t22349))
(.left true 351333007812500000000000000
(.left false 531250000000000000000000000
(.stop 127 t22676 t22350)
(.stop 159 t22677 t22350))
(.left false 531250000000000000000000000
(.stop 127 t22678 t22350)
(.stop 127 t22679 t22350))))
(.right false 235937500000000000000000000
(.left true 351333007812500000000000000
(.left false 593750000000000000000000000
(.stop 159 t22610 t22349)
(.right true 247500000000000000000000000
(.stop 127 t22611 t23030)
(.stop 127 t22611 t23031)))
(.left false 593750000000000000000000000
(.stop 159 t22612 t22349)
(.right true 247500000000000000000000000
(.stop 127 t22613 t23030)
(.stop 95 t22613 t23031))))
(.left true 351333007812500000000000000
(.left false 593750000000000000000000000
(.stop 191 t22610 t22350)
(.right true 247500000000000000000000000
(.stop 159 t22611 t23032)
(.stop 127 t22611 t23033)))
(.left false 593750000000000000000000000
(.stop 191 t22612 t22350)
(.right true 247500000000000000000000000
(.stop 159 t22613 t23032)
(.stop 127 t22613 t23033))))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t22617 t22349)
(.stop 127 t22617 t22350))
(.stop 95 t22618 t22343))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 593750000000000000000000000
(.stop 127 t22680 t22349)
(.stop 127 t22681 t22349))
(.stop 95 t22616 t22349))
(.left true 463012695312500000000000000
(.left false 593750000000000000000000000
(.stop 127 t22680 t22350)
(.stop 159 t22681 t22350))
(.stop 95 t22616 t22350))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22663 t22347)
(.right true 247500000000000000000000000
(.stop 191 t22664 t23034)
(.stop 159 t22664 t23035)))
(.left true 253613281250000000000000000
(.stop 255 t22598 t22347)
(.right true 247500000000000000000000000
(.stop 255 t22673 t23034)
(.stop 191 t22673 t23035))))
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22663 t22348)
(.right true 247500000000000000000000000
(.stop 191 t22664 t23036)
(.stop 159 t22664 t23037)))
(.left true 253613281250000000000000000
(.stop 255 t22598 t22348)
(.right true 247500000000000000000000000
(.stop 191 t22673 t23036)
(.stop 191 t22673 t23037)))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.left false 531250000000000000000000000
(.stop 159 t22676 t22347)
(.stop 159 t22677 t22347))
(.left false 531250000000000000000000000
(.stop 127 t22678 t22347)
(.stop 159 t22679 t22347)))
(.left true 351333007812500000000000000
(.stop 319 t22606 t22348)
(.left false 531250000000000000000000000
(.stop 159 t22678 t22348)
(.stop 159 t22679 t22348))))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.stop 191 t22608 t23034)
(.stop 159 t22608 t23035))
(.left false 593750000000000000000000000
(.stop 191 t22612 t22347)
(.stop 255 t22613 t22347)))
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.stop 191 t22608 t23036)
(.stop 159 t22608 t23037))
(.left false 593750000000000000000000000
(.stop 159 t22612 t22348)
(.stop 191 t22613 t22348)))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t22617 t22347)
(.stop 159 t22617 t22348))
(.stop 127 t22618 t22344))
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t22680 t22347)
(.stop 159 t22681 t22347))
(.stop 191 t22615 t22348))
(.right false 330312500000000000000000000
(.stop 127 t22616 t22347)
(.stop 127 t22616 t22348)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22620 t22349)
(.right true 247500000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22621 t23038)
(.stop 159 t22621 t23039))
(.stop 191 t22621 t23031)))
(.left true 253613281250000000000000000
(.stop 159 t22623 t22349)
(.right false 212343750000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22628 t23038)
(.stop 127 t22628 t23040))
(.right true 247500000000000000000000000
(.stop 159 t22628 t23039)
(.stop 127 t22628 t23041)))))
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22620 t22350)
(.right true 247500000000000000000000000
(.right false 259531250000000000000000000
(.stop 159 t22621 t23042)
(.stop 159 t22621 t23043))
(.stop 255 t22621 t23033)))
(.left true 253613281250000000000000000
(.stop 191 t22623 t22350)
(.right true 247500000000000000000000000
(.stop 359 t22628 t23032)
(.stop 255 t22628 t23033)))))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t22631 t23030)
(.right false 212343750000000000000000000
(.stop 127 t22632 t23038)
(.stop 127 t22632 t23039)))
(.stop 127 t22629 t23031))
(.left false 656250000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22633 t23030)
(.stop 127 t22633 t23031))
(.right true 247500000000000000000000000
(.right false 212343750000000000000000000
(.stop 127 t22634 t23038)
(.stop 159 t22634 t23039))
(.stop 127 t22634 t23031))))
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.left false 718750000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22638 t23038)
(.stop 159 t22638 t23039))
(.right false 212343750000000000000000000
(.stop 159 t22641 t23038)
(.stop 159 t22641 t23039)))
(.stop 159 t22635 t23031))
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22636 t23038)
(.stop 159 t22636 t23039))
(.stop 127 t22636 t23031))
(.right true 247500000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22637 t23038)
(.stop 159 t22637 t23039))
(.stop 127 t22637 t23031)))))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t22631 t23032)
(.stop 191 t22632 t23032))
(.stop 159 t22629 t23033))
(.left false 656250000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22633 t23032)
(.stop 127 t22633 t23033))
(.right true 247500000000000000000000000
(.stop 191 t22634 t23032)
(.stop 127 t22634 t23033))))
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t22638 t23032)
(.stop 191 t22641 t23032))
(.stop 159 t22635 t23033))
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.stop 191 t22636 t23032)
(.stop 127 t22636 t23033))
(.right true 247500000000000000000000000
(.stop 191 t22637 t23032)
(.stop 127 t22637 t23033))))))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 656250000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t23044 t22349)
(.stop 127 t23045 t22349))
(.right true 247500000000000000000000000
(.stop 159 t22652 t23030)
(.stop 95 t22652 t23031)))
(.stop 127 t22653 t22349))
(.left true 463012695312500000000000000
(.left false 656250000000000000000000000
(.stop 319 t22651 t22350)
(.right true 247500000000000000000000000
(.stop 159 t22652 t23032)
(.stop 127 t22652 t23033)))
(.stop 127 t22653 t22350)))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22656 t23030)
(.stop 127 t22657 t23030))
(.stop 95 t22654 t23031))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22658 t23030)
(.stop 127 t22659 t23030))
(.stop 127 t22655 t23031)))
(.left false 718750000000000000000000000
(.stop 127 t22661 t22349)
(.stop 127 t22662 t22349)))
(.left true 463012695312500000000000000
(.left false 718750000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22654 t23032)
(.stop 127 t22654 t23033))
(.right true 247500000000000000000000000
(.stop 159 t22655 t23032)
(.stop 127 t22655 t23033)))
(.stop 191 t22660 t22350))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 255 t22620 t22347)
(.right true 247500000000000000000000000
(.stop 255 t22621 t23034)
(.stop 191 t22621 t23035)))
(.left true 253613281250000000000000000
(.stop 255 t22623 t22347)
(.right true 247500000000000000000000000
(.stop 191 t22628 t23034)
(.stop 191 t22628 t23035))))
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 255 t22620 t22348)
(.right true 247500000000000000000000000
(.stop 191 t22621 t23036)
(.stop 191 t22621 t23037)))
(.left true 253613281250000000000000000
(.stop 255 t22623 t22348)
(.stop 255 t22628 t22348))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.stop 255 t22629 t23034)
(.stop 159 t22629 t23035))
(.left false 656250000000000000000000000
(.stop 255 t22633 t22347)
(.stop 255 t22634 t22347)))
(.left true 351333007812500000000000000
(.stop 319 t22629 t22348)
(.left false 656250000000000000000000000
(.stop 159 t22633 t22348)
(.stop 159 t22634 t22348))))
(.right false 330312500000000000000000000
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.stop 191 t22635 t23034)
(.stop 159 t22635 t23035))
(.left false 718750000000000000000000000
(.stop 255 t22636 t22347)
(.stop 191 t22637 t22347)))
(.left true 351333007812500000000000000
(.stop 191 t22635 t22348)
(.stop 255 t22688 t22348))))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 330312500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t22651 t22347)
(.stop 191 t22652 t22347))
(.stop 255 t22650 t22348))
(.right false 330312500000000000000000000
(.stop 127 t22653 t22347)
(.stop 127 t22653 t22348)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.left false 718750000000000000000000000
(.stop 191 t22654 t22347)
(.stop 191 t22655 t22347))
(.stop 159 t22660 t22347))
(.left true 463012695312500000000000000
(.stop 191 t22689 t22348)
(.stop 127 t22660 t22348)))))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22716 t22342)
(.right false 94375000000000000000000000
(.stop 95 t22717 t22345)
(.stop 95 t22717 t22346)))
(.stop 63 t22718 t22342))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22716 t22343)
(.stop 95 t22717 t22343))
(.left false 562500000000000000000000000
(.stop 95 t22716 t22344)
(.stop 127 t22717 t22344)))
(.stop 63 t22718 t22990)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t22723 t22345)
(.left true 611918945312500000000000000
(.stop 95 t22726 t22345)
(.stop 63 t22727 t22345)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22346)
(.stop 63 t22725 t22346))
(.left true 611918945312500000000000000
(.stop 95 t22726 t22346)
(.stop 63 t22727 t22346))))
(.left false 687500000000000000000000000
(.stop 63 t22729 t22342)
(.stop 63 t22730 t22342)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22343)
(.stop 63 t22725 t22343))
(.left true 611918945312500000000000000
(.stop 159 t22726 t22343)
(.stop 95 t22727 t22343)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22344)
(.stop 63 t22725 t22344))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22344)
(.stop 95 t22727 t22344))))
(.right false 283125000000000000000000000
(.stop 95 t22728 t22343)
(.stop 95 t22728 t22344)))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t22731 t22991)
(.stop 31 t22732 t22991))
(.left true 1147050781250000000000000000
(.stop 63 t22733 t22991)
(.stop 31 t22734 t22991)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22663 t22353)
(.left true 276879882812500000000000000
(.stop 159 t23046 t22353)
(.stop 191 t23047 t22353)))
(.left true 253613281250000000000000000
(.stop 191 t22663 t22354)
(.stop 359 t22664 t22354)))
(.right false 424687500000000000000000000
(.left true 253613281250000000000000000
(.stop 255 t22598 t22353)
(.stop 255 t22673 t22353))
(.left true 253613281250000000000000000
(.stop 191 t22598 t22354)
(.stop 191 t22673 t22354))))
(.left false 562500000000000000000000000
(.right false 519062500000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22663 t22355)
(.stop 255 t22664 t22355))
(.left true 253613281250000000000000000
(.stop 159 t22663 t22356)
(.stop 255 t22664 t22356)))
(.right false 519062500000000000000000000
(.stop 255 t22595 t22355)
(.stop 191 t22595 t22356))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 255 t22606 t22353)
(.stop 255 t22607 t22353))
(.left true 351333007812500000000000000
(.stop 319 t22606 t22354)
(.stop 319 t22607 t22354)))
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 255 t22608 t22353)
(.stop 255 t22609 t22353))
(.left true 351333007812500000000000000
(.stop 255 t22608 t22354)
(.stop 255 t22609 t22354))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22617 t22353)
(.stop 159 t22617 t22354))
(.stop 127 t22618 t22351))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 191 t22615 t22353)
(.stop 191 t22615 t22354))
(.stop 191 t22616 t22351))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 319 t22606 t22355)
(.stop 319 t22606 t22356))
(.right false 519062500000000000000000000
(.stop 319 t22607 t22355)
(.stop 255 t22607 t22356)))
(.left true 351333007812500000000000000
(.right false 519062500000000000000000000
(.stop 191 t22608 t22355)
(.stop 191 t22608 t22356))
(.right false 519062500000000000000000000
(.stop 255 t22609 t22355)
(.stop 255 t22609 t22356))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 519062500000000000000000000
(.stop 191 t22617 t22355)
(.stop 255 t22617 t22356))
(.stop 159 t22618 t22352))
(.left true 463012695312500000000000000
(.right false 519062500000000000000000000
(.stop 191 t22615 t22355)
(.stop 191 t22615 t22356))
(.stop 191 t22616 t22352))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.right false 424687500000000000000000000
(.left false 687500000000000000000000000
(.left true 253613281250000000000000000
(.stop 255 t22620 t22353)
(.stop 255 t22621 t22353))
(.left true 253613281250000000000000000
(.stop 191 t22623 t22353)
(.stop 191 t22628 t22353)))
(.left false 687500000000000000000000000
(.stop 319 t22619 t22354)
(.stop 255 t22622 t22354)))
(.left false 687500000000000000000000000
(.right false 519062500000000000000000000
(.stop 191 t22619 t22355)
(.stop 159 t22619 t22356))
(.right false 519062500000000000000000000
(.stop 191 t22622 t22355)
(.stop 159 t22622 t22356))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22629 t22353)
(.stop 191 t22630 t22353))
(.left true 351333007812500000000000000
(.stop 159 t22629 t22354)
(.stop 191 t22630 t22354)))
(.right false 424687500000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22635 t22353)
(.stop 159 t22688 t22353))
(.stop 255 t22698 t22354)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 191 t22650 t22353)
(.stop 159 t22650 t22354))
(.right false 424687500000000000000000000
(.stop 127 t22653 t22353)
(.stop 127 t22653 t22354)))
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22689 t22353)
(.stop 159 t22689 t22354))
(.right false 424687500000000000000000000
(.stop 127 t22660 t22353)
(.stop 127 t22660 t22354)))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 255 t22629 t22352)
(.right false 519062500000000000000000000
(.stop 159 t22630 t22355)
(.stop 159 t22630 t22356)))
(.left true 351333007812500000000000000
(.stop 191 t22635 t22352)
(.stop 255 t22688 t22352)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.right false 519062500000000000000000000
(.stop 159 t22650 t22355)
(.stop 159 t22650 t22356))
(.stop 191 t22653 t22352))
(.left true 463012695312500000000000000
(.stop 191 t22689 t22352)
(.stop 159 t22660 t22352)))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22663 t22365)
(.right false 613437500000000000000000000
(.stop 255 t22664 t22366)
(.stop 191 t22664 t22367)))
(.left true 253613281250000000000000000
(.stop 159 t22598 t22365)
(.stop 255 t22673 t22365)))
(.left false 562500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22663 t22368)
(.stop 319 t22664 t22368))
(.stop 255 t22595 t22368)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.stop 255 t22606 t22366)
(.stop 255 t22606 t22367))
(.right false 613437500000000000000000000
(.stop 319 t22607 t22366)
(.stop 319 t22607 t22367)))
(.left true 351333007812500000000000000
(.stop 319 t22608 t22365)
(.right false 613437500000000000000000000
(.stop 191 t22609 t22366)
(.stop 191 t22609 t22367))))
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.right false 707812500000000000000000000
(.stop 255 t22606 t22370)
(.stop 191 t22606 t22372))
(.right false 707812500000000000000000000
(.stop 319 t22607 t22370)
(.stop 319 t22607 t22372)))
(.left true 351333007812500000000000000
(.stop 191 t22608 t22368)
(.right false 707812500000000000000000000
(.stop 191 t22609 t22370)
(.stop 191 t22609 t22372)))))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 613437500000000000000000000
(.stop 319 t22617 t22366)
(.stop 319 t22617 t22367))
(.stop 159 t22618 t22365))
(.left true 463012695312500000000000000
(.right false 613437500000000000000000000
(.stop 191 t22615 t22366)
(.stop 191 t22615 t22367))
(.stop 191 t22616 t22365)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 707812500000000000000000000
(.stop 255 t22617 t22370)
(.stop 255 t22617 t22372))
(.stop 191 t22618 t22368))
(.left true 463012695312500000000000000
(.stop 319 t22615 t22368)
(.stop 191 t22616 t22368))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t22619 t22365)
(.stop 159 t22622 t22365))
(.left false 687500000000000000000000000
(.stop 159 t22619 t22368)
(.stop 159 t22622 t22368)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 191 t22629 t22365)
(.stop 255 t22630 t22365))
(.left true 351333007812500000000000000
(.stop 159 t22635 t22365)
(.stop 159 t22688 t22365)))
(.left false 687500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22629 t22368)
(.stop 191 t22630 t22368))
(.stop 255 t22698 t22368)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 255 t22650 t22365)
(.stop 159 t22653 t22365))
(.left true 463012695312500000000000000
(.stop 159 t22689 t22365)
(.stop 159 t22660 t22365)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t22650 t22368)
(.stop 159 t22653 t22368))
(.stop 255 t23048 t22368)))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t22716 t22351)
(.stop 127 t22717 t22351))
(.left false 562500000000000000000000000
(.stop 127 t22716 t22352)
(.stop 159 t22717 t22352)))
(.stop 95 t22718 t22995))
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t22716 t22365)
(.stop 159 t22716 t22368))
(.right false 660625000000000000000000000
(.stop 191 t22717 t22365)
(.left true 611918945312500000000000000
(.stop 95 t22719 t22368)
(.stop 63 t22720 t22368))))
(.stop 95 t22718 t22996)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22351)
(.stop 63 t22725 t22351))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22351)
(.stop 95 t22727 t22351)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t22724 t22352)
(.stop 95 t22725 t22352))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22352)
(.stop 95 t22727 t22352))))
(.right false 471875000000000000000000000
(.stop 95 t22728 t22351)
(.stop 95 t22728 t22352)))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22724 t22365)
(.stop 95 t22725 t22365))
(.left true 611918945312500000000000000
(.stop 127 t22726 t22365)
(.stop 95 t22727 t22365)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22724 t22368)
(.stop 95 t22725 t22368))
(.stop 255 t22738 t22368)))
(.left false 687500000000000000000000000
(.stop 95 t22729 t22996)
(.stop 95 t22730 t22996)))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.stop 63 t22740 t22995)
(.stop 63 t22740 t22996))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t22733 t22995)
(.stop 31 t22734 t22995))
(.left true 1147050781250000000000000000
(.stop 47 t22733 t22996)
(.stop 31 t22734 t22996)))))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t22741 t22991)
(.stop 31 t22742 t22991))
(.left false 625000000000000000000000000
(.stop 31 t22741 t23009)
(.stop 31 t22742 t23009)))
(.left false 625000000000000000000000000
(.stop 23 t22743 t23010)
(.stop 23 t22744 t23010)))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t22745 t23010)
(.stop 15 t22746 t23010))
(.left false 625000000000000000000000000
(.stop 15 t22747 t23010)
(.stop 15 t22748 t23010)))))
(.left true 1426250000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.right false 47187500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22750 t22381)
(.stop 127 t22758 t22381))
(.left true 253613281250000000000000000
(.stop 95 t22750 t22382)
(.right true 247500000000000000000000000
(.stop 127 t22758 t23018)
(.stop 95 t22758 t23019))))
(.right false 47187500000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22754 t22381)
(.stop 127 t22757 t22381))
(.left true 253613281250000000000000000
(.stop 95 t22754 t22382)
(.right true 247500000000000000000000000
(.stop 127 t22757 t23018)
(.stop 95 t22757 t23019)))))
(.right false 141562500000000000000000000
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22750 t22379)
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22758 t23020)
(.stop 95 t22758 t23021))
(.right true 247500000000000000000000000
(.stop 127 t22758 t23022)
(.stop 127 t22758 t23023))))
(.left true 253613281250000000000000000
(.stop 95 t22754 t22379)
(.right false 117968750000000000000000000
(.stop 127 t22757 t23049)
(.stop 159 t22757 t23050))))
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22750 t22380)
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22758 t23024)
(.stop 127 t22758 t23025))
(.right true 247500000000000000000000000
(.stop 127 t22758 t23014)
(.stop 127 t22758 t23015))))
(.left true 253613281250000000000000000
(.stop 127 t22754 t22380)
(.right false 165156250000000000000000000
(.stop 191 t22757 t23013)
(.stop 159 t22757 t23051))))))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.stop 95 t22759 t23026)
(.stop 95 t22759 t23027))
(.right true 247500000000000000000000000
(.stop 127 t22760 t23026)
(.stop 95 t22760 t23027)))
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22761 t23026)
(.stop 127 t22762 t23026))
(.stop 95 t22812 t23027))
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22763 t23026)
(.right false 23593750000000000000000000
(.stop 95 t22764 t23052)
(.stop 127 t22764 t23053)))
(.stop 95 t22880 t23027))))
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 95 t22759 t23028)
(.stop 127 t22759 t23029))
(.stop 95 t22759 t23019))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22760 t23028)
(.stop 127 t22760 t23029))
(.stop 95 t22760 t23019)))
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22761 t23028)
(.stop 127 t22762 t23028))
(.left true 375762939453125000000000000
(.stop 127 t22761 t23029)
(.stop 127 t22762 t23029)))
(.stop 95 t22812 t23019))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22763 t23028)
(.stop 159 t22764 t23028))
(.left true 375762939453125000000000000
(.stop 127 t22763 t23029)
(.left false 796875000000000000000000000
(.stop 127 t22769 t23029)
(.stop 127 t22770 t23029))))
(.stop 95 t22880 t23019)))))
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22773 t23026)
(.stop 95 t22773 t23027))
(.right true 247500000000000000000000000
(.stop 127 t22774 t23026)
(.stop 95 t22774 t23027)))
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t23026)
(.right false 23593750000000000000000000
(.stop 127 t22776 t23052)
(.stop 127 t22776 t23053)))
(.stop 95 t22881 t23027))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22779 t23052)
(.stop 127 t22780 t23052))
(.left true 375762939453125000000000000
(.stop 127 t22779 t23053)
(.stop 127 t22780 t23053)))
(.stop 95 t22816 t23027))))
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22773 t23028)
(.stop 127 t22773 t23029))
(.stop 95 t22773 t23019))
(.right true 247500000000000000000000000
(.stop 127 t22774 t23018)
(.stop 95 t22774 t23019)))
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t23028)
(.left false 828125000000000000000000000
(.stop 127 t22777 t23028)
(.stop 127 t22778 t23028)))
(.left true 375762939453125000000000000
(.stop 127 t22775 t23029)
(.left false 828125000000000000000000000
(.stop 127 t22777 t23029)
(.stop 127 t22778 t23029))))
(.stop 95 t22881 t23019))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22779 t23028)
(.left false 859375000000000000000000000
(.stop 127 t22781 t23028)
(.stop 127 t22782 t23028)))
(.left true 375762939453125000000000000
(.stop 127 t22779 t23029)
(.left false 859375000000000000000000000
(.stop 127 t22781 t23029)
(.stop 127 t22782 t23029))))
(.stop 95 t22816 t23019))))))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22785 t23026)
(.stop 95 t22785 t23027))
(.right true 247500000000000000000000000
(.stop 95 t22786 t23026)
(.stop 95 t22786 t23027)))
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 95 t22787 t23052)
(.stop 127 t22787 t23053))
(.stop 95 t22787 t23027))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 95 t22788 t23052)
(.stop 127 t22788 t23053))
(.stop 95 t22788 t23027))))
(.left false 781250000000000000000000000
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22785 t23028)
(.stop 127 t22785 t23029))
(.stop 95 t22785 t23019))
(.right true 247500000000000000000000000
(.stop 127 t22786 t23018)
(.stop 95 t22786 t23019)))
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left false 796875000000000000000000000
(.stop 127 t22789 t23028)
(.stop 127 t22790 t23028))
(.left false 796875000000000000000000000
(.stop 127 t22789 t23029)
(.stop 127 t22790 t23029)))
(.stop 95 t22787 t23019))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22788 t23028)
(.stop 127 t22788 t23029))
(.stop 95 t22788 t23019)))))
(.right false 47187500000000000000000000
(.left false 781250000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t22794 t22381)
(.stop 95 t22795 t22381))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t22792 t23026)
(.stop 95 t22792 t23027))
(.stop 95 t22793 t22381)))
(.left false 781250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22794 t22382)
(.stop 95 t22795 t22382))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t22792 t23018)
(.stop 95 t22792 t23019))
(.stop 95 t22793 t22382)))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22796 t23052)
(.stop 127 t22796 t23053))
(.stop 95 t22796 t23027))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22799 t23052)
(.stop 127 t22799 t23053))
(.stop 95 t22799 t23027)))
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22802 t23052)
(.left false 859375000000000000000000000
(.stop 127 t22803 t23053)
(.stop 127 t22804 t23053)))
(.stop 95 t22802 t23027))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22805 t23052)
(.left false 859375000000000000000000000
(.stop 127 t22806 t23053)
(.stop 127 t22807 t23053)))
(.stop 95 t22805 t23027))))
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 70781250000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t22797 t23028)
(.stop 127 t22798 t23028))
(.left false 828125000000000000000000000
(.stop 127 t22797 t23029)
(.stop 127 t22798 t23029)))
(.right false 70781250000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t22800 t23028)
(.stop 127 t22801 t23028))
(.left false 828125000000000000000000000
(.stop 127 t22800 t23029)
(.stop 127 t22801 t23029))))
(.stop 95 t22888 t23019))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 70781250000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22803 t23028)
(.stop 127 t22804 t23028))
(.left false 859375000000000000000000000
(.stop 127 t22803 t23029)
(.stop 127 t22804 t23029)))
(.right false 70781250000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22806 t23028)
(.stop 127 t22807 t23028))
(.left false 859375000000000000000000000
(.stop 127 t22806 t23029)
(.stop 127 t22807 t23029))))
(.stop 95 t22889 t23019))))
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22808 t23026)
(.stop 95 t22808 t23027))
(.stop 95 t22809 t22381))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22810 t23052)
(.stop 127 t22810 t23053))
(.stop 95 t22810 t23027))
(.stop 127 t22811 t22381)))
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22808 t23018)
(.stop 95 t22808 t23019))
(.stop 95 t22809 t22382))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22810 t23028)
(.stop 127 t22810 t23029))
(.stop 95 t22810 t23019))
(.stop 127 t22811 t22382)))))))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22759 t23020)
(.stop 127 t22759 t23022))
(.stop 127 t22759 t23012))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t22760 t23020)
(.stop 127 t22760 t23022))
(.stop 127 t22760 t23012)))
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22761 t23020)
(.stop 127 t22762 t23020))
(.left true 375762939453125000000000000
(.stop 127 t22761 t23022)
(.stop 159 t22762 t23022)))
(.stop 127 t22812 t23012))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22763 t23020)
(.left false 796875000000000000000000000
(.stop 127 t22769 t23020)
(.stop 127 t22770 t23020)))
(.left true 375762939453125000000000000
(.stop 159 t22763 t23022)
(.left false 796875000000000000000000000
(.stop 127 t22769 t23022)
(.stop 127 t22770 t23022))))
(.stop 127 t22880 t23012))))
(.left true 351333007812500000000000000
(.right false 165156250000000000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22759 t23024)
(.stop 127 t22759 t23025))
(.right true 247500000000000000000000000
(.stop 127 t22760 t23024)
(.stop 127 t22760 t23025)))
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22759 t23014)
(.stop 127 t22759 t23015))
(.right true 247500000000000000000000000
(.stop 159 t22760 t23014)
(.stop 127 t22760 t23015))))
(.left false 781250000000000000000000000
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22761 t23024)
(.stop 159 t22762 t23024))
(.stop 95 t22812 t23025))
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22761 t23014)
(.stop 159 t22762 t23014))
(.stop 127 t22812 t23015)))
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22763 t23024)
(.stop 159 t22764 t23024))
(.stop 127 t22880 t23025))
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22763 t23014)
(.stop 159 t22764 t23014))
(.stop 127 t22880 t23015))))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 843750000000000000000000000
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22773 t23020)
(.stop 95 t22773 t23021))
(.right true 247500000000000000000000000
(.stop 127 t22773 t23022)
(.stop 95 t22773 t23023)))
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22774 t23020)
(.stop 95 t22774 t23021))
(.right true 247500000000000000000000000
(.stop 127 t22774 t23022)
(.stop 95 t22774 t23023))))
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22775 t23020)
(.left false 828125000000000000000000000
(.stop 159 t22777 t23020)
(.stop 159 t22778 t23020)))
(.left true 375762939453125000000000000
(.stop 159 t22775 t23022)
(.left false 828125000000000000000000000
(.stop 127 t22777 t23022)
(.stop 127 t22778 t23022))))
(.stop 127 t22881 t23012))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22779 t23020)
(.left false 859375000000000000000000000
(.stop 159 t22781 t23020)
(.stop 127 t22782 t23020)))
(.left true 375762939453125000000000000
(.stop 127 t22779 t23022)
(.left false 859375000000000000000000000
(.stop 127 t22781 t23022)
(.stop 127 t22782 t23022))))
(.stop 127 t22816 t23012))))
(.left true 351333007812500000000000000
(.right false 165156250000000000000000000
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22773 t23024)
(.stop 127 t22773 t23025))
(.right true 247500000000000000000000000
(.stop 127 t22774 t23024)
(.stop 127 t22774 t23025)))
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22773 t23014)
(.stop 127 t22773 t23015))
(.stop 159 t22774 t23051)))
(.left false 843750000000000000000000000
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 159 t22775 t23024)
(.stop 159 t22776 t23024))
(.stop 127 t22881 t23025))
(.right true 247500000000000000000000000
(.stop 255 t22881 t23014)
(.stop 127 t22881 t23015)))
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22779 t23024)
(.stop 127 t22780 t23024))
(.stop 127 t22816 t23025))
(.right true 247500000000000000000000000
(.stop 159 t22816 t23014)
(.stop 127 t22816 t23015)))))))
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 159 t22785 t23020)
(.stop 159 t22785 t23022))
(.stop 159 t22786 t23011))
(.stop 95 t22818 t23012))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 796875000000000000000000000
(.stop 127 t22789 t23020)
(.stop 127 t22790 t23020))
(.left false 796875000000000000000000000
(.stop 127 t22789 t23022)
(.stop 127 t22790 t23022)))
(.right false 117968750000000000000000000
(.stop 127 t22788 t23020)
(.stop 127 t22788 t23022)))
(.stop 95 t22890 t23012)))
(.left false 781250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22794 t22379)
(.stop 95 t22795 t22379))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22792 t23011)
(.stop 95 t22792 t23012))
(.stop 95 t22793 t22379))))
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 159 t22785 t23024)
(.stop 127 t22785 t23014))
(.stop 159 t22786 t23016))
(.stop 127 t22818 t23017))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 165156250000000000000000000
(.stop 159 t22787 t23024)
(.stop 127 t22787 t23014))
(.right false 165156250000000000000000000
(.stop 127 t22788 t23024)
(.stop 127 t22788 t23014)))
(.stop 127 t22890 t23017)))
(.left false 781250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22794 t22380)
(.stop 95 t22795 t22380))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22792 t23016)
(.stop 95 t22792 t23017))
(.stop 95 t22793 t22380)))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 828125000000000000000000000
(.stop 159 t22797 t23020)
(.stop 159 t22798 t23020))
(.left false 828125000000000000000000000
(.stop 159 t22797 t23022)
(.stop 159 t22798 t23022)))
(.right false 117968750000000000000000000
(.left false 828125000000000000000000000
(.stop 127 t22800 t23020)
(.stop 127 t22801 t23020))
(.stop 127 t22799 t23022)))
(.stop 95 t22888 t23012))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 859375000000000000000000000
(.stop 159 t22803 t23020)
(.stop 127 t22804 t23020))
(.left false 859375000000000000000000000
(.stop 127 t22803 t23022)
(.stop 127 t22804 t23022)))
(.right false 117968750000000000000000000
(.left false 859375000000000000000000000
(.stop 127 t22806 t23020)
(.stop 127 t22807 t23020))
(.stop 127 t22805 t23022)))
(.stop 127 t22889 t23012)))
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22808 t23011)
(.stop 95 t22808 t23012))
(.stop 127 t22809 t22379))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 159 t22810 t23011)
(.stop 95 t22810 t23012))
(.stop 127 t22811 t22379))))
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22796 t23024)
(.stop 127 t22799 t23024))
(.stop 95 t22888 t23025))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22796 t23014)
(.stop 127 t22799 t23014))
(.stop 95 t22888 t23015)))
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22802 t23024)
(.stop 127 t22805 t23024))
(.stop 95 t22889 t23025))
(.right true 247500000000000000000000000
(.stop 191 t22889 t23014)
(.stop 95 t22889 t23015))))
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22808 t23016)
(.stop 95 t22808 t23017))
(.stop 127 t22809 t22380))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22810 t23016)
(.stop 95 t22810 t23017))
(.stop 127 t22811 t22380)))))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.stop 127 t22822 t22381)
(.left true 253613281250000000000000000
(.stop 95 t22823 t22382)
(.stop 127 t22824 t22382)))
(.right false 47187500000000000000000000
(.stop 95 t22825 t22381)
(.stop 127 t22825 t22382)))
(.right false 141562500000000000000000000
(.left false 937500000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t22823 t22379)
(.right false 117968750000000000000000000
(.stop 127 t22824 t23049)
(.stop 127 t22824 t23050)))
(.stop 127 t22825 t22379))
(.left false 937500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t22823 t22380)
(.right false 165156250000000000000000000
(.stop 127 t22824 t23013)
(.stop 127 t22824 t23051)))
(.stop 159 t22825 t22380))))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22826 t23026)
(.stop 95 t22826 t23027))
(.stop 127 t22827 t22381))
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22828 t23052)
(.stop 127 t22829 t23052))
(.left true 375762939453125000000000000
(.stop 127 t22828 t23053)
(.stop 127 t22829 t23053)))
(.stop 95 t22870 t23027))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left true 375762939453125000000000000
(.stop 95 t22832 t23052)
(.stop 127 t22833 t23052))
(.left true 375762939453125000000000000
(.stop 95 t22832 t23053)
(.stop 127 t22833 t23053)))
(.stop 95 t22869 t23027))))
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22826 t23018)
(.stop 95 t22826 t23019))
(.right true 247500000000000000000000000
(.stop 127 t22827 t23018)
(.stop 95 t22827 t23019)))
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t23028)
(.left false 890625000000000000000000000
(.stop 127 t22830 t23028)
(.stop 127 t22831 t23028)))
(.left true 375762939453125000000000000
(.stop 127 t22828 t23029)
(.left false 890625000000000000000000000
(.stop 127 t22830 t23029)
(.stop 127 t22831 t23029))))
(.stop 95 t22870 t23019))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22832 t23028)
(.stop 127 t22833 t23028))
(.left true 375762939453125000000000000
(.stop 127 t22832 t23029)
(.stop 127 t22833 t23029)))
(.stop 95 t22869 t23019)))))
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t22839 t22381)
(.stop 95 t22840 t22381))
(.left false 968750000000000000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22835 t23052)
(.stop 127 t22835 t23053))
(.stop 95 t22835 t23027))
(.right true 247500000000000000000000000
(.stop 127 t22838 t23026)
(.stop 95 t22838 t23027))))
(.left true 351333007812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t22839 t22382)
(.stop 127 t22840 t22382))
(.left false 968750000000000000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22835 t23028)
(.stop 127 t22835 t23029))
(.stop 95 t22835 t23019))
(.right true 247500000000000000000000000
(.stop 159 t22838 t23018)
(.stop 95 t22838 t23019))))))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22843 t23052)
(.left false 890625000000000000000000000
(.stop 127 t22844 t23053)
(.stop 127 t22845 t23053)))
(.right false 23593750000000000000000000
(.stop 159 t22846 t23052)
(.left false 890625000000000000000000000
(.stop 127 t22847 t23053)
(.stop 127 t22848 t23053))))
(.stop 95 t22906 t23027))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22849 t23052)
(.left false 921875000000000000000000000
(.stop 127 t22850 t23053)
(.stop 127 t22851 t23053)))
(.right false 23593750000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22853 t23052)
(.stop 127 t22854 t23052))
(.left false 921875000000000000000000000
(.stop 127 t22853 t23053)
(.stop 127 t22854 t23053))))
(.stop 95 t22907 t23027)))
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 70781250000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22844 t23028)
(.stop 127 t22845 t23028))
(.left false 890625000000000000000000000
(.stop 127 t22844 t23029)
(.stop 127 t22845 t23029)))
(.right false 70781250000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22847 t23028)
(.stop 127 t22848 t23028))
(.left false 890625000000000000000000000
(.stop 127 t22847 t23029)
(.stop 127 t22848 t23029))))
(.stop 95 t22906 t23019))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 70781250000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22850 t23028)
(.stop 127 t22851 t23028))
(.stop 159 t22849 t23029))
(.right false 70781250000000000000000000
(.left false 921875000000000000000000000
(.stop 127 t22853 t23028)
(.stop 127 t22854 t23028))
(.left false 921875000000000000000000000
(.stop 127 t22853 t23029)
(.stop 127 t22854 t23029))))
(.stop 95 t22907 t23019))))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22855 t23052)
(.stop 127 t22855 t23053))
(.stop 95 t22855 t23027))
(.stop 127 t22856 t22381))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22857 t23052)
(.stop 127 t22857 t23053))
(.stop 95 t22857 t23027))
(.right true 247500000000000000000000000
(.stop 95 t22858 t23026)
(.stop 95 t22858 t23027))))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22855 t23028)
(.stop 127 t22855 t23029))
(.stop 95 t22855 t23019))
(.stop 127 t22856 t22382))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22857 t23028)
(.stop 127 t22857 t23029))
(.stop 95 t22857 t23019))
(.right true 247500000000000000000000000
(.stop 95 t22858 t23018)
(.stop 95 t22858 t23019))))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 23593750000000000000000000
(.stop 127 t22859 t23052)
(.stop 127 t22859 t23053))
(.right false 23593750000000000000000000
(.stop 127 t22860 t23052)
(.stop 127 t22860 t23053)))
(.stop 95 t22873 t23027))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22861 t23026)
(.stop 127 t22862 t23026))
(.stop 95 t22872 t23027)))
(.left false 968750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 70781250000000000000000000
(.stop 127 t22859 t23028)
(.stop 127 t22859 t23029))
(.right false 70781250000000000000000000
(.stop 127 t22860 t23028)
(.stop 127 t22860 t23029)))
(.stop 95 t22873 t23019))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22861 t23018)
(.stop 127 t22862 t23018))
(.stop 95 t22872 t23019))))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.stop 127 t22863 t23052)
(.stop 127 t22863 t23053))
(.stop 95 t22863 t23027))
(.right true 247500000000000000000000000
(.stop 95 t22864 t23026)
(.stop 95 t22864 t23027)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22865 t23026)
(.stop 95 t22865 t23027))
(.right true 247500000000000000000000000
(.stop 95 t22866 t23026)
(.stop 95 t22866 t23027))))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 127 t22863 t23028)
(.stop 127 t22863 t23029))
(.stop 95 t22863 t23019))
(.right true 247500000000000000000000000
(.stop 95 t22864 t23018)
(.stop 95 t22864 t23019)))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22865 t23018)
(.stop 95 t22865 t23019))
(.stop 127 t22866 t22382)))))))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 906250000000000000000000000
(.right false 117968750000000000000000000
(.stop 159 t22826 t23049)
(.stop 159 t22826 t23050))
(.right false 117968750000000000000000000
(.stop 127 t22827 t23049)
(.stop 127 t22827 t23050)))
(.left false 906250000000000000000000000
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t23020)
(.left false 890625000000000000000000000
(.stop 127 t22830 t23020)
(.stop 127 t22831 t23020)))
(.stop 95 t22870 t23021))
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22828 t23022)
(.stop 127 t22829 t23022))
(.stop 95 t22870 t23023)))
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.left true 375762939453125000000000000
(.stop 127 t22832 t23020)
(.stop 127 t22833 t23020))
(.stop 95 t22869 t23021))
(.right true 247500000000000000000000000
(.stop 159 t22869 t23022)
(.stop 95 t22869 t23023)))))
(.left true 351333007812500000000000000
(.right false 165156250000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t22826 t23013)
(.stop 127 t22827 t23013))
(.left false 906250000000000000000000000
(.stop 127 t22826 t23051)
(.stop 127 t22827 t23051)))
(.left false 906250000000000000000000000
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22870 t23024)
(.stop 95 t22870 t23025))
(.right true 247500000000000000000000000
(.stop 127 t22870 t23014)
(.stop 127 t22870 t23015)))
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22869 t23024)
(.stop 95 t22869 t23025))
(.stop 159 t22869 t23051)))))
(.right false 141562500000000000000000000
(.left true 351333007812500000000000000
(.left false 968750000000000000000000000
(.stop 159 t22839 t22379)
(.stop 127 t22840 t22379))
(.left false 968750000000000000000000000
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22835 t23020)
(.stop 95 t22835 t23021))
(.right true 247500000000000000000000000
(.stop 127 t22835 t23022)
(.stop 95 t22835 t23023)))
(.right false 117968750000000000000000000
(.stop 159 t22838 t23049)
(.stop 127 t22838 t23050))))
(.left true 351333007812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t22839 t22380)
(.stop 127 t22840 t22380))
(.left false 968750000000000000000000000
(.right false 165156250000000000000000000
(.stop 159 t22835 t23013)
(.stop 127 t22835 t23051))
(.right false 165156250000000000000000000
(.stop 127 t22838 t23013)
(.stop 127 t22838 t23051))))))
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22844 t23020)
(.stop 127 t22845 t23020))
(.stop 127 t22843 t23022))
(.right false 117968750000000000000000000
(.left false 890625000000000000000000000
(.stop 127 t22847 t23020)
(.stop 127 t22848 t23020))
(.stop 127 t22846 t23022)))
(.stop 127 t22906 t23012))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22849 t23020)
(.stop 127 t22849 t23022))
(.right false 117968750000000000000000000
(.stop 127 t22852 t23020)
(.stop 127 t22852 t23022)))
(.stop 127 t22907 t23012)))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 159 t22855 t23011)
(.stop 95 t22855 t23012))
(.stop 127 t22856 t22379))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 159 t22857 t23011)
(.stop 95 t22857 t23012))
(.stop 127 t22858 t22379))))
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t22843 t23024)
(.stop 127 t22846 t23024))
(.stop 95 t22906 t23025))
(.right true 247500000000000000000000000
(.stop 127 t22906 t23014)
(.stop 95 t22906 t23015)))
(.right false 165156250000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22907 t23024)
(.stop 95 t22907 t23025))
(.stop 159 t22907 t23051)))
(.left false 906250000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22855 t23016)
(.stop 95 t22855 t23017))
(.stop 127 t22856 t22380))
(.left true 496749267578125000000000000
(.stop 191 t22857 t22380)
(.stop 127 t22858 t22380)))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t22859 t23020)
(.stop 127 t22859 t23022))
(.right false 117968750000000000000000000
(.stop 127 t22860 t23020)
(.stop 127 t22860 t23022)))
(.stop 95 t22873 t23012))
(.right false 117968750000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22872 t23020)
(.stop 95 t22872 t23021))
(.stop 127 t22872 t23050)))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22863 t23011)
(.stop 95 t22863 t23012))
(.stop 127 t22864 t22379))
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t22865 t23011)
(.stop 95 t22865 t23012))
(.stop 127 t22866 t22379))))
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.right false 165156250000000000000000000
(.stop 159 t22873 t23013)
(.stop 127 t22873 t23051))
(.right false 165156250000000000000000000
(.stop 127 t22872 t23013)
(.stop 127 t22872 t23051)))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22863 t22380)
(.stop 127 t22864 t22380))
(.stop 159 t22875 t22380)))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 159 t22750 t22349)
(.right false 212343750000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22758 t23038)
(.stop 127 t22758 t23040))
(.right true 247500000000000000000000000
(.stop 159 t22758 t23039)
(.stop 127 t22758 t23041))))
(.left true 253613281250000000000000000
(.stop 159 t22754 t22349)
(.right false 212343750000000000000000000
(.stop 159 t22757 t23054)
(.stop 159 t22757 t23055))))
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 191 t22750 t22350)
(.right true 247500000000000000000000000
(.stop 191 t22758 t23032)
(.stop 191 t22758 t23033)))
(.left true 253613281250000000000000000
(.stop 191 t22754 t22350)
(.stop 255 t22757 t22350))))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.left false 781250000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22759 t23038)
(.stop 159 t22759 t23039))
(.stop 255 t22760 t23030))
(.stop 191 t22815 t23031))
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22812 t23038)
(.stop 159 t22812 t23039))
(.stop 127 t22812 t23031))
(.right true 247500000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22880 t23038)
(.stop 159 t22880 t23039))
(.stop 127 t22880 t23031))))
(.left true 351333007812500000000000000
(.right false 212343750000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t22773 t23054)
(.stop 159 t22774 t23054))
(.right true 247500000000000000000000000
(.stop 159 t22817 t23039)
(.stop 127 t22817 t23041)))
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22881 t23038)
(.stop 127 t22881 t23039))
(.stop 127 t22881 t23031))
(.right true 247500000000000000000000000
(.stop 191 t22816 t23030)
(.stop 127 t22816 t23031)))))
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t22759 t23032)
(.stop 159 t22760 t23032))
(.stop 159 t22815 t23033))
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22812 t23032)
(.stop 127 t22812 t23033))
(.right true 247500000000000000000000000
(.stop 159 t22880 t23032)
(.stop 127 t22880 t23033))))
(.left true 351333007812500000000000000
(.right true 247500000000000000000000000
(.stop 159 t22817 t23032)
(.stop 159 t22817 t23033))
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22881 t23032)
(.stop 127 t22881 t23033))
(.stop 191 t22816 t22350)))))
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 191 t22785 t23030)
(.stop 127 t22786 t23030))
(.stop 127 t22818 t23031))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 191 t22787 t23030)
(.stop 127 t22788 t23030))
(.stop 127 t22890 t23031)))
(.left false 781250000000000000000000000
(.stop 159 t22791 t22349)
(.stop 255 t22819 t22349)))
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22818 t23032)
(.stop 127 t22818 t23033))
(.right true 247500000000000000000000000
(.stop 159 t22890 t23032)
(.stop 127 t22890 t23033)))
(.left false 781250000000000000000000000
(.stop 127 t22791 t22350)
(.stop 127 t22819 t22350))))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22796 t23030)
(.stop 127 t22799 t23030))
(.stop 127 t22888 t23031))
(.right true 247500000000000000000000000
(.left true 431602783203125000000000000
(.stop 159 t22802 t23030)
(.stop 127 t22805 t23030))
(.stop 127 t22889 t23031)))
(.left false 843750000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t22808 t22349)
(.stop 95 t22809 t22349))
(.left true 496749267578125000000000000
(.stop 127 t22810 t22349)
(.stop 127 t22811 t22349))))
(.left true 463012695312500000000000000
(.left false 843750000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22888 t23032)
(.stop 127 t22888 t23033))
(.stop 159 t22889 t22350))
(.left false 843750000000000000000000000
(.stop 127 t22886 t22350)
(.stop 127 t22887 t22350)))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 255 t22750 t22347)
(.right true 247500000000000000000000000
(.stop 159 t22758 t23034)
(.stop 191 t22758 t23035)))
(.right true 247500000000000000000000000
(.stop 159 t22753 t23034)
(.stop 255 t22753 t23035)))
(.left false 812500000000000000000000000
(.left true 253613281250000000000000000
(.stop 255 t22750 t22348)
(.stop 255 t22758 t22348))
(.left true 253613281250000000000000000
(.stop 191 t22754 t22348)
(.stop 191 t22757 t22348))))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.stop 255 t22815 t22347)
(.right true 247500000000000000000000000
(.stop 159 t22891 t23034)
(.stop 159 t22891 t23035)))
(.left true 351333007812500000000000000
(.stop 159 t22817 t22347)
(.stop 191 t22893 t22347)))
(.left false 812500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22815 t22348)
(.stop 159 t22891 t22348))
(.stop 191 t22894 t22348)))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.left false 781250000000000000000000000
(.stop 159 t22818 t22347)
(.stop 159 t22890 t22347))
(.stop 159 t22896 t22347))
(.left true 463012695312500000000000000
(.stop 159 t22895 t22348)
(.stop 127 t22896 t22348)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t22897 t22347)
(.stop 159 t22898 t22347))
(.left true 463012695312500000000000000
(.stop 159 t22897 t22348)
(.stop 127 t22898 t22348)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22822 t23054)
(.stop 159 t22822 t23055))
(.stop 159 t22825 t22349))
(.left false 937500000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22822 t23032)
(.stop 191 t22822 t23033))
(.stop 191 t22825 t22350)))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.right false 212343750000000000000000000
(.stop 159 t22871 t23054)
(.stop 159 t22871 t23055))
(.left false 906250000000000000000000000
(.right false 212343750000000000000000000
(.stop 159 t22870 t23054)
(.stop 127 t22870 t23055))
(.right false 212343750000000000000000000
(.stop 127 t22869 t23054)
(.stop 127 t22869 t23055))))
(.left true 351333007812500000000000000
(.stop 159 t22834 t22349)
(.left false 968750000000000000000000000
(.stop 159 t22835 t22349)
(.stop 127 t22838 t22349))))
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t22871 t22350)
(.left false 906250000000000000000000000
(.stop 159 t22870 t22350)
(.stop 127 t22869 t22350)))
(.left true 351333007812500000000000000
(.stop 127 t22834 t22350)
(.stop 159 t22905 t22350))))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.right true 247500000000000000000000000
(.stop 159 t22906 t23030)
(.stop 127 t22906 t23031))
(.right true 247500000000000000000000000
(.stop 127 t22907 t23030)
(.stop 127 t22907 t23031)))
(.left false 906250000000000000000000000
(.stop 159 t22908 t22349)
(.stop 159 t22909 t22349)))
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 159 t22906 t22350)
(.stop 127 t22907 t22350))
(.stop 159 t22916 t22350)))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 159 t22873 t22349)
(.stop 127 t22872 t22349))
(.left false 968750000000000000000000000
(.stop 127 t22874 t22349)
(.stop 127 t22875 t22349)))
(.left true 463012695312500000000000000
(.stop 159 t22910 t22350)
(.stop 127 t22911 t22350))))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.right true 247500000000000000000000000
(.stop 127 t22822 t23034)
(.stop 191 t22822 t23035))
(.stop 191 t22825 t22347))
(.left false 937500000000000000000000000
(.stop 255 t22822 t22348)
(.stop 191 t22825 t22348)))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t22913 t22347)
(.stop 159 t22914 t22347))
(.left false 937500000000000000000000000
(.stop 159 t22913 t22348)
(.stop 127 t22914 t22348)))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22915 t22347)
(.stop 127 t22916 t22347))
(.stop 191 t22963 t22348))
(.right false 330312500000000000000000000
(.stop 191 t22964 t22347)
(.stop 159 t22964 t22348))))))))
(.left false 875000000000000000000000000
(.left true 905078125000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t22919 t22381)
(.stop 95 t22919 t22382))
(.stop 95 t22920 t22345))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t22921 t22381)
(.stop 95 t22922 t22381))
(.left false 843750000000000000000000000
(.stop 95 t22921 t22382)
(.stop 95 t22922 t22382)))
(.stop 95 t22923 t22345)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t22919 t22379)
(.stop 95 t22919 t22380))
(.stop 95 t22920 t22346))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 127 t22924 t22379)
(.stop 127 t22924 t22380))
(.stop 95 t22923 t22346))))
(.left false 812500000000000000000000000
(.stop 95 t22925 t22342)
(.right false 94375000000000000000000000
(.stop 63 t22926 t22345)
(.stop 63 t22926 t22346))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t22919 t22349)
(.stop 95 t22919 t22350))
(.stop 95 t22920 t22343))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t22924 t22349)
(.stop 95 t22924 t22350))
(.stop 95 t22923 t22343)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22919 t22344)
(.stop 95 t22920 t22344))
(.left true 611918945312500000000000000
(.stop 159 t22924 t22344)
(.stop 95 t22923 t22344))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t22925 t22343)
(.stop 63 t22926 t22343))
(.left false 812500000000000000000000000
(.stop 63 t22925 t22344)
(.stop 95 t22926 t22344)))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t22929 t22342)
(.stop 47 t22929 t22990))
(.stop 47 t22930 t22991)))
(.left true 905078125000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t22931 t22381)
(.stop 127 t22932 t22381))
(.left false 906250000000000000000000000
(.stop 95 t22931 t22382)
(.stop 95 t22932 t22382)))
(.stop 95 t22933 t22345))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t22931 t22379)
(.stop 95 t22932 t22379))
(.stop 127 t22934 t22380))
(.stop 95 t22933 t22346)))
(.right false 94375000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t22935 t22381)
(.stop 127 t22936 t22381))
(.left false 968750000000000000000000000
(.stop 127 t22935 t22382)
(.stop 127 t22936 t22382)))
(.stop 95 t22937 t22345))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t22935 t22379)
(.stop 95 t22936 t22379))
(.stop 127 t22938 t22380))
(.stop 95 t22937 t22346))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22952 t22345)
(.stop 95 t22952 t22346))
(.right false 94375000000000000000000000
(.stop 95 t22941 t22345)
(.stop 95 t22941 t22346))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t22934 t22349)
(.stop 127 t22934 t22350))
(.stop 95 t22933 t22343))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t22938 t22349)
(.stop 127 t22938 t22350))
(.stop 95 t22937 t22343)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t22934 t22344)
(.stop 95 t22933 t22344))
(.left true 611918945312500000000000000
(.stop 159 t22938 t22344)
(.stop 95 t22937 t22344))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t22952 t22343)
(.stop 95 t22941 t22343))
(.left false 937500000000000000000000000
(.stop 95 t22952 t22344)
(.stop 95 t22941 t22344)))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 95 t22953 t22342)
(.stop 127 t22953 t22990))
(.stop 47 t22956 t22991)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.left false 812500000000000000000000000
(.stop 319 t22749 t22353)
(.stop 255 t22753 t22353))
(.left false 812500000000000000000000000
(.stop 191 t22749 t22354)
(.stop 191 t22753 t22354)))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.right false 424687500000000000000000000
(.stop 191 t22892 t22353)
(.stop 159 t22892 t22354))
(.right false 424687500000000000000000000
(.stop 159 t22894 t22353)
(.stop 159 t22894 t22354)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t22895 t22353)
(.stop 127 t22895 t22354))
(.stop 255 t22896 t22351))
(.left true 463012695312500000000000000
(.stop 191 t22897 t22351)
(.stop 159 t22898 t22351)))))
(.left true 309453125000000000000000000
(.left false 812500000000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t22749 t22355)
(.stop 159 t22749 t22356))
(.stop 255 t22753 t22352))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 255 t22892 t22352)
(.stop 191 t22894 t22352))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22895 t22352)
(.stop 159 t22896 t22352))
(.stop 191 t22957 t22352)))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t22822 t22353)
(.stop 159 t22825 t22353))
(.left false 937500000000000000000000000
(.stop 159 t22822 t22354)
(.stop 159 t22825 t22354)))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t22913 t22353)
(.stop 127 t22913 t22354))
(.stop 255 t22914 t22351))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t22915 t22351)
(.stop 159 t22916 t22351))
(.stop 191 t22964 t22351))))
(.left true 309453125000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t22822 t22352)
(.stop 191 t22825 t22352))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 159 t22913 t22352)
(.stop 159 t22914 t22352))
(.left false 937500000000000000000000000
(.stop 159 t22963 t22352)
(.stop 127 t22964 t22352))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 255 t22965 t22365)
(.stop 159 t22965 t22368))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t22892 t22365)
(.stop 159 t22894 t22365))
(.left false 812500000000000000000000000
(.stop 159 t22892 t22368)
(.stop 159 t22894 t22368)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t22966 t22365)
(.stop 159 t22957 t22365))
(.left false 812500000000000000000000000
(.stop 191 t22966 t22368)
(.stop 159 t22957 t22368)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 191 t22962 t22365)
(.stop 159 t22962 t22368))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 191 t22971 t22365)
(.stop 159 t22971 t22368))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t22963 t22365)
(.stop 127 t22964 t22365))
(.left false 937500000000000000000000000
(.stop 127 t22963 t22368)
(.stop 127 t22964 t22368)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22919 t22351)
(.stop 95 t22920 t22351))
(.left true 611918945312500000000000000
(.stop 127 t22924 t22351)
(.stop 95 t22923 t22351)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22919 t22352)
(.stop 95 t22920 t22352))
(.stop 159 t23056 t22352)))
(.right false 471875000000000000000000000
(.stop 127 t23057 t22351)
(.stop 127 t23057 t22352)))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t22934 t22351)
(.stop 95 t22933 t22351))
(.stop 159 t22974 t22351))
(.left false 937500000000000000000000000
(.stop 127 t23058 t22352)
(.stop 127 t22974 t22352)))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t22952 t22351)
(.stop 95 t22941 t22351))
(.left false 937500000000000000000000000
(.stop 95 t22952 t22352)
(.stop 95 t22941 t22352)))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t23059 t22365)
(.stop 127 t23056 t22365))
(.left false 812500000000000000000000000
(.stop 159 t23059 t22368)
(.stop 127 t23056 t22368)))
(.left false 812500000000000000000000000
(.stop 95 t22925 t22996)
(.stop 95 t22926 t22996)))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t23058 t22365)
(.stop 127 t22974 t22365))
(.left false 937500000000000000000000000
(.stop 127 t23058 t22368)
(.stop 127 t22974 t22368)))
(.left false 937500000000000000000000000
(.stop 95 t22952 t22996)
(.stop 95 t22941 t22996)))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t22929 t22995)
(.stop 31 t22930 t22995))
(.left true 1147050781250000000000000000
(.stop 47 t22929 t22996)
(.stop 31 t22930 t22996)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t22953 t22995)
(.stop 47 t22956 t22995))
(.left true 1147050781250000000000000000
(.stop 63 t22953 t22996)
(.stop 47 t22956 t22996)))))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t22977 t22991)
(.stop 47 t22977 t23009))
(.right false 377500000000000000000000000
(.stop 23 t22980 t22991)
(.stop 23 t22980 t23009)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t22981 t22991)
(.stop 23 t22982 t22991))
(.left true 1742675781250000000000000000
(.stop 31 t22981 t23009)
(.stop 23 t22982 t23009)))
(.right false 377500000000000000000000000
(.stop 23 t22983 t22991)
(.stop 23 t22983 t23009))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t22984 t23010)
(.stop 15 t22985 t23010))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t22986 t23010)
(.stop 15 t22987 t23010))
(.left true 4422988281250000000000000000
(.stop 15 t22988 t23010)
(.stop 15 t22989 t23010))))))))

theorem tree00_ok : Route.test 92 359 63305132506792 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R044
