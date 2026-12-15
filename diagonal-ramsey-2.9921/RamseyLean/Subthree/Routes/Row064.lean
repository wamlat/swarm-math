import Subthree.CheckedTree
import Subthree.Sides.Part395
import Subthree.Sides.Part396
import Subthree.Sides.Part397
import Subthree.Sides.Part398
import Subthree.Sides.Part399
import Subthree.Sides.Part400

/-! All 3829 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R064
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b5,18,13,18,90866468,63941603937671⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨360,92,180,0⟩
def gy : Grid := ⟨260,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,340000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨340000000000000000000000000,0,0,340000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,340000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨340000000000000000000000000,0,0,340000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t33281 : Card gx false := ⟨Group395.side33281,Group395.side33281_sound⟩
def t33282 : Card gy true := ⟨Group395.side33282,Group395.side33282_sound⟩
def t33283 : Card gy true := ⟨Group395.side33283,Group395.side33283_sound⟩
def t33284 : Card gx false := ⟨Group395.side33284,Group395.side33284_sound⟩
def t33285 : Card gx false := ⟨Group395.side33285,Group395.side33285_sound⟩
def t33286 : Card gx false := ⟨Group395.side33286,Group395.side33286_sound⟩
def t33287 : Card gx false := ⟨Group395.side33287,Group395.side33287_sound⟩
def t33288 : Card gx false := ⟨Group395.side33288,Group395.side33288_sound⟩
def t33289 : Card gy true := ⟨Group395.side33289,Group395.side33289_sound⟩
def t33290 : Card gx false := ⟨Group395.side33290,Group395.side33290_sound⟩
def t33291 : Card gy true := ⟨Group395.side33291,Group395.side33291_sound⟩
def t33292 : Card gy true := ⟨Group395.side33292,Group395.side33292_sound⟩
def t33293 : Card gy true := ⟨Group395.side33293,Group395.side33293_sound⟩
def t33294 : Card gy true := ⟨Group395.side33294,Group395.side33294_sound⟩
def t33295 : Card gy true := ⟨Group395.side33295,Group395.side33295_sound⟩
def t33296 : Card gy true := ⟨Group395.side33296,Group395.side33296_sound⟩
def t33297 : Card gy true := ⟨Group395.side33297,Group395.side33297_sound⟩
def t33298 : Card gy true := ⟨Group395.side33298,Group395.side33298_sound⟩
def t33299 : Card gy true := ⟨Group395.side33299,Group395.side33299_sound⟩
def t33300 : Card gy true := ⟨Group395.side33300,Group395.side33300_sound⟩
def t33301 : Card gx false := ⟨Group395.side33301,Group395.side33301_sound⟩
def t33302 : Card gx false := ⟨Group395.side33302,Group395.side33302_sound⟩
def t33303 : Card gy true := ⟨Group395.side33303,Group395.side33303_sound⟩
def t33304 : Card gy true := ⟨Group395.side33304,Group395.side33304_sound⟩
def t33305 : Card gy true := ⟨Group395.side33305,Group395.side33305_sound⟩
def t33306 : Card gy true := ⟨Group395.side33306,Group395.side33306_sound⟩
def t33307 : Card gy true := ⟨Group395.side33307,Group395.side33307_sound⟩
def t33308 : Card gy true := ⟨Group395.side33308,Group395.side33308_sound⟩
def t33309 : Card gy true := ⟨Group395.side33309,Group395.side33309_sound⟩
def t33310 : Card gy true := ⟨Group395.side33310,Group395.side33310_sound⟩
def t33311 : Card gy true := ⟨Group395.side33311,Group395.side33311_sound⟩
def t33312 : Card gy true := ⟨Group395.side33312,Group395.side33312_sound⟩
def t33313 : Card gy true := ⟨Group395.side33313,Group395.side33313_sound⟩
def t33314 : Card gy true := ⟨Group396.side33314,Group396.side33314_sound⟩
def t33315 : Card gx false := ⟨Group396.side33315,Group396.side33315_sound⟩
def t33316 : Card gx false := ⟨Group396.side33316,Group396.side33316_sound⟩
def t33317 : Card gy true := ⟨Group396.side33317,Group396.side33317_sound⟩
def t33318 : Card gy true := ⟨Group396.side33318,Group396.side33318_sound⟩
def t33319 : Card gx false := ⟨Group396.side33319,Group396.side33319_sound⟩
def t33320 : Card gx false := ⟨Group396.side33320,Group396.side33320_sound⟩
def t33321 : Card gx false := ⟨Group396.side33321,Group396.side33321_sound⟩
def t33322 : Card gx false := ⟨Group396.side33322,Group396.side33322_sound⟩
def t33323 : Card gy true := ⟨Group396.side33323,Group396.side33323_sound⟩
def t33324 : Card gy true := ⟨Group396.side33324,Group396.side33324_sound⟩
def t33325 : Card gy true := ⟨Group396.side33325,Group396.side33325_sound⟩
def t33326 : Card gy true := ⟨Group396.side33326,Group396.side33326_sound⟩
def t33327 : Card gy true := ⟨Group396.side33327,Group396.side33327_sound⟩
def t33328 : Card gy true := ⟨Group396.side33328,Group396.side33328_sound⟩
def t33329 : Card gy true := ⟨Group396.side33329,Group396.side33329_sound⟩
def t33330 : Card gy true := ⟨Group396.side33330,Group396.side33330_sound⟩
def t33331 : Card gy true := ⟨Group396.side33331,Group396.side33331_sound⟩
def t33332 : Card gy true := ⟨Group396.side33332,Group396.side33332_sound⟩
def t33333 : Card gy true := ⟨Group396.side33333,Group396.side33333_sound⟩
def t33334 : Card gy true := ⟨Group396.side33334,Group396.side33334_sound⟩
def t33335 : Card gx false := ⟨Group396.side33335,Group396.side33335_sound⟩
def t33336 : Card gy true := ⟨Group396.side33336,Group396.side33336_sound⟩
def t33337 : Card gy true := ⟨Group396.side33337,Group396.side33337_sound⟩
def t33338 : Card gx false := ⟨Group396.side33338,Group396.side33338_sound⟩
def t33339 : Card gx false := ⟨Group396.side33339,Group396.side33339_sound⟩
def t33340 : Card gx false := ⟨Group396.side33340,Group396.side33340_sound⟩
def t33341 : Card gy true := ⟨Group396.side33341,Group396.side33341_sound⟩
def t33342 : Card gy true := ⟨Group396.side33342,Group396.side33342_sound⟩
def t33343 : Card gx false := ⟨Group396.side33343,Group396.side33343_sound⟩
def t33344 : Card gy true := ⟨Group396.side33344,Group396.side33344_sound⟩
def t33345 : Card gy true := ⟨Group396.side33345,Group396.side33345_sound⟩
def t33346 : Card gy true := ⟨Group396.side33346,Group396.side33346_sound⟩
def t33347 : Card gy true := ⟨Group396.side33347,Group396.side33347_sound⟩
def t33348 : Card gy true := ⟨Group396.side33348,Group396.side33348_sound⟩
def t33349 : Card gy true := ⟨Group396.side33349,Group396.side33349_sound⟩
def t33350 : Card gx false := ⟨Group396.side33350,Group396.side33350_sound⟩
def t33351 : Card gx false := ⟨Group396.side33351,Group396.side33351_sound⟩
def t33352 : Card gx false := ⟨Group396.side33352,Group396.side33352_sound⟩
def t33353 : Card gy true := ⟨Group396.side33353,Group396.side33353_sound⟩
def t33354 : Card gy true := ⟨Group396.side33354,Group396.side33354_sound⟩
def t33355 : Card gx false := ⟨Group396.side33355,Group396.side33355_sound⟩
def t33356 : Card gx false := ⟨Group396.side33356,Group396.side33356_sound⟩
def t33357 : Card gx false := ⟨Group396.side33357,Group396.side33357_sound⟩
def t33358 : Card gx false := ⟨Group396.side33358,Group396.side33358_sound⟩
def t33359 : Card gx false := ⟨Group396.side33359,Group396.side33359_sound⟩
def t33360 : Card gy true := ⟨Group396.side33360,Group396.side33360_sound⟩
def t33361 : Card gy true := ⟨Group396.side33361,Group396.side33361_sound⟩
def t33362 : Card gy true := ⟨Group396.side33362,Group396.side33362_sound⟩
def t33363 : Card gy true := ⟨Group396.side33363,Group396.side33363_sound⟩
def t33364 : Card gx false := ⟨Group396.side33364,Group396.side33364_sound⟩
def t33365 : Card gx false := ⟨Group396.side33365,Group396.side33365_sound⟩
def t33366 : Card gx false := ⟨Group396.side33366,Group396.side33366_sound⟩
def t33367 : Card gx false := ⟨Group396.side33367,Group396.side33367_sound⟩
def t33368 : Card gx false := ⟨Group396.side33368,Group396.side33368_sound⟩
def t33369 : Card gy true := ⟨Group396.side33369,Group396.side33369_sound⟩
def t33370 : Card gy true := ⟨Group396.side33370,Group396.side33370_sound⟩
def t33371 : Card gx false := ⟨Group396.side33371,Group396.side33371_sound⟩
def t33372 : Card gy true := ⟨Group396.side33372,Group396.side33372_sound⟩
def t33373 : Card gy true := ⟨Group396.side33373,Group396.side33373_sound⟩
def t33374 : Card gx false := ⟨Group396.side33374,Group396.side33374_sound⟩
def t33375 : Card gx false := ⟨Group396.side33375,Group396.side33375_sound⟩
def t33376 : Card gy true := ⟨Group396.side33376,Group396.side33376_sound⟩
def t33377 : Card gy true := ⟨Group396.side33377,Group396.side33377_sound⟩
def t33378 : Card gx false := ⟨Group396.side33378,Group396.side33378_sound⟩
def t33379 : Card gx false := ⟨Group396.side33379,Group396.side33379_sound⟩
def t33380 : Card gy true := ⟨Group396.side33380,Group396.side33380_sound⟩
def t33381 : Card gy true := ⟨Group396.side33381,Group396.side33381_sound⟩
def t33382 : Card gy true := ⟨Group396.side33382,Group396.side33382_sound⟩
def t33383 : Card gy true := ⟨Group396.side33383,Group396.side33383_sound⟩
def t33384 : Card gx false := ⟨Group396.side33384,Group396.side33384_sound⟩
def t33385 : Card gy true := ⟨Group396.side33385,Group396.side33385_sound⟩
def t33386 : Card gy true := ⟨Group396.side33386,Group396.side33386_sound⟩
def t33387 : Card gx false := ⟨Group396.side33387,Group396.side33387_sound⟩
def t33388 : Card gx false := ⟨Group396.side33388,Group396.side33388_sound⟩
def t33389 : Card gy true := ⟨Group396.side33389,Group396.side33389_sound⟩
def t33390 : Card gy true := ⟨Group396.side33390,Group396.side33390_sound⟩
def t33391 : Card gy true := ⟨Group396.side33391,Group396.side33391_sound⟩
def t33392 : Card gy true := ⟨Group396.side33392,Group396.side33392_sound⟩
def t33393 : Card gy true := ⟨Group396.side33393,Group396.side33393_sound⟩
def t33394 : Card gy true := ⟨Group396.side33394,Group396.side33394_sound⟩
def t33395 : Card gy true := ⟨Group396.side33395,Group396.side33395_sound⟩
def t33396 : Card gy true := ⟨Group396.side33396,Group396.side33396_sound⟩
def t33397 : Card gy true := ⟨Group396.side33397,Group396.side33397_sound⟩
def t33398 : Card gy true := ⟨Group396.side33398,Group396.side33398_sound⟩
def t33399 : Card gy true := ⟨Group396.side33399,Group396.side33399_sound⟩
def t33400 : Card gy true := ⟨Group396.side33400,Group396.side33400_sound⟩
def t33401 : Card gy true := ⟨Group396.side33401,Group396.side33401_sound⟩
def t33402 : Card gy true := ⟨Group396.side33402,Group396.side33402_sound⟩
def t33403 : Card gy true := ⟨Group396.side33403,Group396.side33403_sound⟩
def t33404 : Card gy true := ⟨Group396.side33404,Group396.side33404_sound⟩
def t33405 : Card gy true := ⟨Group396.side33405,Group396.side33405_sound⟩
def t33406 : Card gy true := ⟨Group396.side33406,Group396.side33406_sound⟩
def t33407 : Card gy true := ⟨Group396.side33407,Group396.side33407_sound⟩
def t33408 : Card gy true := ⟨Group396.side33408,Group396.side33408_sound⟩
def t33409 : Card gy true := ⟨Group396.side33409,Group396.side33409_sound⟩
def t33410 : Card gy true := ⟨Group396.side33410,Group396.side33410_sound⟩
def t33411 : Card gy true := ⟨Group396.side33411,Group396.side33411_sound⟩
def t33412 : Card gy true := ⟨Group396.side33412,Group396.side33412_sound⟩
def t33413 : Card gy true := ⟨Group396.side33413,Group396.side33413_sound⟩
def t33414 : Card gy true := ⟨Group396.side33414,Group396.side33414_sound⟩
def t33415 : Card gy true := ⟨Group396.side33415,Group396.side33415_sound⟩
def t33416 : Card gy true := ⟨Group396.side33416,Group396.side33416_sound⟩
def t33417 : Card gy true := ⟨Group396.side33417,Group396.side33417_sound⟩
def t33418 : Card gy true := ⟨Group396.side33418,Group396.side33418_sound⟩
def t33419 : Card gy true := ⟨Group396.side33419,Group396.side33419_sound⟩
def t33420 : Card gy true := ⟨Group396.side33420,Group396.side33420_sound⟩
def t33421 : Card gy true := ⟨Group396.side33421,Group396.side33421_sound⟩
def t33422 : Card gy true := ⟨Group396.side33422,Group396.side33422_sound⟩
def t33423 : Card gy true := ⟨Group396.side33423,Group396.side33423_sound⟩
def t33424 : Card gy true := ⟨Group397.side33424,Group397.side33424_sound⟩
def t33425 : Card gx false := ⟨Group397.side33425,Group397.side33425_sound⟩
def t33426 : Card gx false := ⟨Group397.side33426,Group397.side33426_sound⟩
def t33427 : Card gx false := ⟨Group397.side33427,Group397.side33427_sound⟩
def t33428 : Card gx false := ⟨Group397.side33428,Group397.side33428_sound⟩
def t33429 : Card gx false := ⟨Group397.side33429,Group397.side33429_sound⟩
def t33430 : Card gx false := ⟨Group397.side33430,Group397.side33430_sound⟩
def t33431 : Card gy true := ⟨Group397.side33431,Group397.side33431_sound⟩
def t33432 : Card gy true := ⟨Group397.side33432,Group397.side33432_sound⟩
def t33433 : Card gy true := ⟨Group397.side33433,Group397.side33433_sound⟩
def t33434 : Card gy true := ⟨Group397.side33434,Group397.side33434_sound⟩
def t33435 : Card gy true := ⟨Group397.side33435,Group397.side33435_sound⟩
def t33436 : Card gy true := ⟨Group397.side33436,Group397.side33436_sound⟩
def t33437 : Card gy true := ⟨Group397.side33437,Group397.side33437_sound⟩
def t33438 : Card gy true := ⟨Group397.side33438,Group397.side33438_sound⟩
def t33439 : Card gy true := ⟨Group397.side33439,Group397.side33439_sound⟩
def t33440 : Card gy true := ⟨Group397.side33440,Group397.side33440_sound⟩
def t33441 : Card gy true := ⟨Group397.side33441,Group397.side33441_sound⟩
def t33442 : Card gy true := ⟨Group397.side33442,Group397.side33442_sound⟩
def t33443 : Card gy true := ⟨Group397.side33443,Group397.side33443_sound⟩
def t33444 : Card gy true := ⟨Group397.side33444,Group397.side33444_sound⟩
def t33445 : Card gy true := ⟨Group397.side33445,Group397.side33445_sound⟩
def t33446 : Card gy true := ⟨Group397.side33446,Group397.side33446_sound⟩
def t33447 : Card gy true := ⟨Group397.side33447,Group397.side33447_sound⟩
def t33448 : Card gy true := ⟨Group397.side33448,Group397.side33448_sound⟩
def t33449 : Card gy true := ⟨Group397.side33449,Group397.side33449_sound⟩
def t33450 : Card gy true := ⟨Group397.side33450,Group397.side33450_sound⟩
def t33451 : Card gy true := ⟨Group397.side33451,Group397.side33451_sound⟩
def t33452 : Card gy true := ⟨Group397.side33452,Group397.side33452_sound⟩
def t33453 : Card gy true := ⟨Group397.side33453,Group397.side33453_sound⟩
def t33454 : Card gy true := ⟨Group397.side33454,Group397.side33454_sound⟩
def t33455 : Card gy true := ⟨Group397.side33455,Group397.side33455_sound⟩
def t33456 : Card gy true := ⟨Group397.side33456,Group397.side33456_sound⟩
def t33457 : Card gy true := ⟨Group397.side33457,Group397.side33457_sound⟩
def t33458 : Card gy true := ⟨Group397.side33458,Group397.side33458_sound⟩
def t33459 : Card gy true := ⟨Group397.side33459,Group397.side33459_sound⟩
def t33460 : Card gy true := ⟨Group397.side33460,Group397.side33460_sound⟩
def t33461 : Card gy true := ⟨Group397.side33461,Group397.side33461_sound⟩
def t33462 : Card gy true := ⟨Group397.side33462,Group397.side33462_sound⟩
def t33463 : Card gy true := ⟨Group397.side33463,Group397.side33463_sound⟩
def t33464 : Card gy true := ⟨Group397.side33464,Group397.side33464_sound⟩
def t33465 : Card gy true := ⟨Group397.side33465,Group397.side33465_sound⟩
def t33466 : Card gx false := ⟨Group397.side33466,Group397.side33466_sound⟩
def t33467 : Card gy true := ⟨Group397.side33467,Group397.side33467_sound⟩
def t33468 : Card gy true := ⟨Group397.side33468,Group397.side33468_sound⟩
def t33469 : Card gy true := ⟨Group397.side33469,Group397.side33469_sound⟩
def t33470 : Card gy true := ⟨Group397.side33470,Group397.side33470_sound⟩
def t33471 : Card gy true := ⟨Group397.side33471,Group397.side33471_sound⟩
def t33472 : Card gy true := ⟨Group397.side33472,Group397.side33472_sound⟩
def t33473 : Card gy true := ⟨Group397.side33473,Group397.side33473_sound⟩
def t33474 : Card gy true := ⟨Group397.side33474,Group397.side33474_sound⟩
def t33475 : Card gy true := ⟨Group397.side33475,Group397.side33475_sound⟩
def t33476 : Card gy true := ⟨Group397.side33476,Group397.side33476_sound⟩
def t33477 : Card gy true := ⟨Group397.side33477,Group397.side33477_sound⟩
def t33478 : Card gy true := ⟨Group397.side33478,Group397.side33478_sound⟩
def t33479 : Card gy true := ⟨Group397.side33479,Group397.side33479_sound⟩
def t33480 : Card gy true := ⟨Group397.side33480,Group397.side33480_sound⟩
def t33481 : Card gy true := ⟨Group397.side33481,Group397.side33481_sound⟩
def t33482 : Card gy true := ⟨Group397.side33482,Group397.side33482_sound⟩
def t33483 : Card gy true := ⟨Group397.side33483,Group397.side33483_sound⟩
def t33484 : Card gy true := ⟨Group397.side33484,Group397.side33484_sound⟩
def t33485 : Card gy true := ⟨Group397.side33485,Group397.side33485_sound⟩
def t33486 : Card gy true := ⟨Group397.side33486,Group397.side33486_sound⟩
def t33487 : Card gy true := ⟨Group397.side33487,Group397.side33487_sound⟩
def t33488 : Card gy true := ⟨Group397.side33488,Group397.side33488_sound⟩
def t33489 : Card gy true := ⟨Group397.side33489,Group397.side33489_sound⟩
def t33490 : Card gy true := ⟨Group397.side33490,Group397.side33490_sound⟩
def t33491 : Card gy true := ⟨Group397.side33491,Group397.side33491_sound⟩
def t33492 : Card gy true := ⟨Group397.side33492,Group397.side33492_sound⟩
def t33493 : Card gy true := ⟨Group397.side33493,Group397.side33493_sound⟩
def t33494 : Card gy true := ⟨Group397.side33494,Group397.side33494_sound⟩
def t33495 : Card gy true := ⟨Group397.side33495,Group397.side33495_sound⟩
def t33496 : Card gy true := ⟨Group397.side33496,Group397.side33496_sound⟩
def t33497 : Card gy true := ⟨Group397.side33497,Group397.side33497_sound⟩
def t33498 : Card gy true := ⟨Group397.side33498,Group397.side33498_sound⟩
def t33499 : Card gy true := ⟨Group397.side33499,Group397.side33499_sound⟩
def t33500 : Card gx false := ⟨Group397.side33500,Group397.side33500_sound⟩
def t33501 : Card gy true := ⟨Group397.side33501,Group397.side33501_sound⟩
def t33502 : Card gy true := ⟨Group397.side33502,Group397.side33502_sound⟩
def t33503 : Card gy true := ⟨Group397.side33503,Group397.side33503_sound⟩
def t33504 : Card gy true := ⟨Group397.side33504,Group397.side33504_sound⟩
def t33505 : Card gx false := ⟨Group397.side33505,Group397.side33505_sound⟩
def t33506 : Card gy true := ⟨Group397.side33506,Group397.side33506_sound⟩
def t33507 : Card gy true := ⟨Group397.side33507,Group397.side33507_sound⟩
def t33508 : Card gy true := ⟨Group397.side33508,Group397.side33508_sound⟩
def t33509 : Card gy true := ⟨Group397.side33509,Group397.side33509_sound⟩
def t33510 : Card gx false := ⟨Group397.side33510,Group397.side33510_sound⟩
def t33511 : Card gy true := ⟨Group397.side33511,Group397.side33511_sound⟩
def t33512 : Card gy true := ⟨Group397.side33512,Group397.side33512_sound⟩
def t33513 : Card gy true := ⟨Group397.side33513,Group397.side33513_sound⟩
def t33514 : Card gy true := ⟨Group397.side33514,Group397.side33514_sound⟩
def t33515 : Card gy true := ⟨Group397.side33515,Group397.side33515_sound⟩
def t33516 : Card gy true := ⟨Group397.side33516,Group397.side33516_sound⟩
def t33517 : Card gy true := ⟨Group397.side33517,Group397.side33517_sound⟩
def t33518 : Card gy true := ⟨Group397.side33518,Group397.side33518_sound⟩
def t33519 : Card gy true := ⟨Group397.side33519,Group397.side33519_sound⟩
def t33520 : Card gy true := ⟨Group397.side33520,Group397.side33520_sound⟩
def t33521 : Card gy true := ⟨Group397.side33521,Group397.side33521_sound⟩
def t33522 : Card gy true := ⟨Group397.side33522,Group397.side33522_sound⟩
def t33523 : Card gy true := ⟨Group397.side33523,Group397.side33523_sound⟩
def t33524 : Card gy true := ⟨Group397.side33524,Group397.side33524_sound⟩
def t33525 : Card gy true := ⟨Group397.side33525,Group397.side33525_sound⟩
def t33526 : Card gy true := ⟨Group397.side33526,Group397.side33526_sound⟩
def t33527 : Card gx false := ⟨Group397.side33527,Group397.side33527_sound⟩
def t33528 : Card gx false := ⟨Group397.side33528,Group397.side33528_sound⟩
def t33529 : Card gy true := ⟨Group397.side33529,Group397.side33529_sound⟩
def t33530 : Card gy true := ⟨Group397.side33530,Group397.side33530_sound⟩
def t33531 : Card gy true := ⟨Group397.side33531,Group397.side33531_sound⟩
def t33532 : Card gy true := ⟨Group397.side33532,Group397.side33532_sound⟩
def t33533 : Card gy true := ⟨Group397.side33533,Group397.side33533_sound⟩
def t33534 : Card gy true := ⟨Group397.side33534,Group397.side33534_sound⟩
def t33535 : Card gy true := ⟨Group397.side33535,Group397.side33535_sound⟩
def t33536 : Card gy true := ⟨Group397.side33536,Group397.side33536_sound⟩
def t33537 : Card gy true := ⟨Group397.side33537,Group397.side33537_sound⟩
def t33538 : Card gy true := ⟨Group397.side33538,Group397.side33538_sound⟩
def t33539 : Card gx false := ⟨Group397.side33539,Group397.side33539_sound⟩
def t33540 : Card gy true := ⟨Group397.side33540,Group397.side33540_sound⟩
def t33541 : Card gy true := ⟨Group397.side33541,Group397.side33541_sound⟩
def t33542 : Card gy true := ⟨Group397.side33542,Group397.side33542_sound⟩
def t33543 : Card gy true := ⟨Group397.side33543,Group397.side33543_sound⟩
def t33544 : Card gy true := ⟨Group397.side33544,Group397.side33544_sound⟩
def t33545 : Card gy true := ⟨Group397.side33545,Group397.side33545_sound⟩
def t33546 : Card gy true := ⟨Group397.side33546,Group397.side33546_sound⟩
def t33547 : Card gy true := ⟨Group397.side33547,Group397.side33547_sound⟩
def t33548 : Card gy true := ⟨Group397.side33548,Group397.side33548_sound⟩
def t33549 : Card gy true := ⟨Group397.side33549,Group397.side33549_sound⟩
def t33550 : Card gy true := ⟨Group397.side33550,Group397.side33550_sound⟩
def t33551 : Card gy true := ⟨Group397.side33551,Group397.side33551_sound⟩
def t33552 : Card gy true := ⟨Group397.side33552,Group397.side33552_sound⟩
def t33553 : Card gx false := ⟨Group397.side33553,Group397.side33553_sound⟩
def t33554 : Card gy true := ⟨Group397.side33554,Group397.side33554_sound⟩
def t33555 : Card gy true := ⟨Group397.side33555,Group397.side33555_sound⟩
def t33556 : Card gy true := ⟨Group397.side33556,Group397.side33556_sound⟩
def t33557 : Card gy true := ⟨Group397.side33557,Group397.side33557_sound⟩
def t33558 : Card gy true := ⟨Group397.side33558,Group397.side33558_sound⟩
def t33559 : Card gy true := ⟨Group397.side33559,Group397.side33559_sound⟩
def t33560 : Card gy true := ⟨Group397.side33560,Group397.side33560_sound⟩
def t33561 : Card gy true := ⟨Group397.side33561,Group397.side33561_sound⟩
def t33562 : Card gy true := ⟨Group397.side33562,Group397.side33562_sound⟩
def t33563 : Card gy true := ⟨Group398.side33563,Group398.side33563_sound⟩
def t33564 : Card gy true := ⟨Group398.side33564,Group398.side33564_sound⟩
def t33565 : Card gx false := ⟨Group398.side33565,Group398.side33565_sound⟩
def t33566 : Card gx false := ⟨Group398.side33566,Group398.side33566_sound⟩
def t33567 : Card gy true := ⟨Group398.side33567,Group398.side33567_sound⟩
def t33568 : Card gx false := ⟨Group398.side33568,Group398.side33568_sound⟩
def t33569 : Card gx false := ⟨Group398.side33569,Group398.side33569_sound⟩
def t33570 : Card gy true := ⟨Group398.side33570,Group398.side33570_sound⟩
def t33571 : Card gx false := ⟨Group398.side33571,Group398.side33571_sound⟩
def t33572 : Card gx false := ⟨Group398.side33572,Group398.side33572_sound⟩
def t33573 : Card gy true := ⟨Group398.side33573,Group398.side33573_sound⟩
def t33574 : Card gy true := ⟨Group398.side33574,Group398.side33574_sound⟩
def t33575 : Card gy true := ⟨Group398.side33575,Group398.side33575_sound⟩
def t33576 : Card gy true := ⟨Group398.side33576,Group398.side33576_sound⟩
def t33577 : Card gy true := ⟨Group398.side33577,Group398.side33577_sound⟩
def t33578 : Card gy true := ⟨Group398.side33578,Group398.side33578_sound⟩
def t33579 : Card gy true := ⟨Group398.side33579,Group398.side33579_sound⟩
def t33580 : Card gy true := ⟨Group398.side33580,Group398.side33580_sound⟩
def t33581 : Card gy true := ⟨Group398.side33581,Group398.side33581_sound⟩
def t33582 : Card gy true := ⟨Group398.side33582,Group398.side33582_sound⟩
def t33583 : Card gy true := ⟨Group398.side33583,Group398.side33583_sound⟩
def t33584 : Card gy true := ⟨Group398.side33584,Group398.side33584_sound⟩
def t33585 : Card gy true := ⟨Group398.side33585,Group398.side33585_sound⟩
def t33586 : Card gy true := ⟨Group398.side33586,Group398.side33586_sound⟩
def t33587 : Card gy true := ⟨Group398.side33587,Group398.side33587_sound⟩
def t33588 : Card gy true := ⟨Group398.side33588,Group398.side33588_sound⟩
def t33589 : Card gy true := ⟨Group398.side33589,Group398.side33589_sound⟩
def t33590 : Card gy true := ⟨Group398.side33590,Group398.side33590_sound⟩
def t33591 : Card gy true := ⟨Group398.side33591,Group398.side33591_sound⟩
def t33592 : Card gy true := ⟨Group398.side33592,Group398.side33592_sound⟩
def t33593 : Card gy true := ⟨Group398.side33593,Group398.side33593_sound⟩
def t33594 : Card gy true := ⟨Group398.side33594,Group398.side33594_sound⟩
def t33595 : Card gy true := ⟨Group398.side33595,Group398.side33595_sound⟩
def t33596 : Card gy true := ⟨Group398.side33596,Group398.side33596_sound⟩
def t33597 : Card gy true := ⟨Group398.side33597,Group398.side33597_sound⟩
def t33598 : Card gy true := ⟨Group398.side33598,Group398.side33598_sound⟩
def t33599 : Card gy true := ⟨Group398.side33599,Group398.side33599_sound⟩
def t33600 : Card gy true := ⟨Group398.side33600,Group398.side33600_sound⟩
def t33601 : Card gx false := ⟨Group398.side33601,Group398.side33601_sound⟩
def t33602 : Card gx false := ⟨Group398.side33602,Group398.side33602_sound⟩
def t33603 : Card gy true := ⟨Group398.side33603,Group398.side33603_sound⟩
def t33604 : Card gy true := ⟨Group398.side33604,Group398.side33604_sound⟩
def t33605 : Card gx false := ⟨Group398.side33605,Group398.side33605_sound⟩
def t33606 : Card gx false := ⟨Group398.side33606,Group398.side33606_sound⟩
def t33607 : Card gy true := ⟨Group398.side33607,Group398.side33607_sound⟩
def t33608 : Card gy true := ⟨Group398.side33608,Group398.side33608_sound⟩
def t33609 : Card gy true := ⟨Group398.side33609,Group398.side33609_sound⟩
def t33610 : Card gy true := ⟨Group398.side33610,Group398.side33610_sound⟩
def t33611 : Card gy true := ⟨Group398.side33611,Group398.side33611_sound⟩
def t33612 : Card gx false := ⟨Group398.side33612,Group398.side33612_sound⟩
def t33613 : Card gx false := ⟨Group398.side33613,Group398.side33613_sound⟩
def t33614 : Card gy true := ⟨Group398.side33614,Group398.side33614_sound⟩
def t33615 : Card gx false := ⟨Group398.side33615,Group398.side33615_sound⟩
def t33616 : Card gx false := ⟨Group398.side33616,Group398.side33616_sound⟩
def t33617 : Card gx false := ⟨Group398.side33617,Group398.side33617_sound⟩
def t33618 : Card gy true := ⟨Group398.side33618,Group398.side33618_sound⟩
def t33619 : Card gy true := ⟨Group398.side33619,Group398.side33619_sound⟩
def t33620 : Card gy true := ⟨Group398.side33620,Group398.side33620_sound⟩
def t33621 : Card gy true := ⟨Group398.side33621,Group398.side33621_sound⟩
def t33622 : Card gy true := ⟨Group398.side33622,Group398.side33622_sound⟩
def t33623 : Card gy true := ⟨Group398.side33623,Group398.side33623_sound⟩
def t33624 : Card gy true := ⟨Group398.side33624,Group398.side33624_sound⟩
def t33625 : Card gy true := ⟨Group398.side33625,Group398.side33625_sound⟩
def t33626 : Card gy true := ⟨Group398.side33626,Group398.side33626_sound⟩
def t33627 : Card gy true := ⟨Group398.side33627,Group398.side33627_sound⟩
def t33628 : Card gy true := ⟨Group398.side33628,Group398.side33628_sound⟩
def t33629 : Card gy true := ⟨Group398.side33629,Group398.side33629_sound⟩
def t33630 : Card gy true := ⟨Group398.side33630,Group398.side33630_sound⟩
def t33631 : Card gy true := ⟨Group398.side33631,Group398.side33631_sound⟩
def t33632 : Card gy true := ⟨Group398.side33632,Group398.side33632_sound⟩
def t33633 : Card gy true := ⟨Group398.side33633,Group398.side33633_sound⟩
def t33634 : Card gy true := ⟨Group398.side33634,Group398.side33634_sound⟩
def t33635 : Card gy true := ⟨Group398.side33635,Group398.side33635_sound⟩
def t33636 : Card gy true := ⟨Group398.side33636,Group398.side33636_sound⟩
def t33637 : Card gy true := ⟨Group398.side33637,Group398.side33637_sound⟩
def t33638 : Card gy true := ⟨Group398.side33638,Group398.side33638_sound⟩
def t33639 : Card gy true := ⟨Group398.side33639,Group398.side33639_sound⟩
def t33640 : Card gy true := ⟨Group398.side33640,Group398.side33640_sound⟩
def t33641 : Card gy true := ⟨Group398.side33641,Group398.side33641_sound⟩
def t33642 : Card gy true := ⟨Group398.side33642,Group398.side33642_sound⟩
def t33643 : Card gy true := ⟨Group398.side33643,Group398.side33643_sound⟩
def t33644 : Card gy true := ⟨Group398.side33644,Group398.side33644_sound⟩
def t33645 : Card gy true := ⟨Group398.side33645,Group398.side33645_sound⟩
def t33646 : Card gy true := ⟨Group398.side33646,Group398.side33646_sound⟩
def t33647 : Card gy true := ⟨Group398.side33647,Group398.side33647_sound⟩
def t33648 : Card gy true := ⟨Group398.side33648,Group398.side33648_sound⟩
def t33649 : Card gy true := ⟨Group398.side33649,Group398.side33649_sound⟩
def t33650 : Card gy true := ⟨Group398.side33650,Group398.side33650_sound⟩
def t33651 : Card gy true := ⟨Group398.side33651,Group398.side33651_sound⟩
def t33652 : Card gy true := ⟨Group398.side33652,Group398.side33652_sound⟩
def t33653 : Card gy true := ⟨Group398.side33653,Group398.side33653_sound⟩
def t33654 : Card gy true := ⟨Group398.side33654,Group398.side33654_sound⟩
def t33655 : Card gx false := ⟨Group398.side33655,Group398.side33655_sound⟩
def t33656 : Card gx false := ⟨Group398.side33656,Group398.side33656_sound⟩
def t33657 : Card gy true := ⟨Group398.side33657,Group398.side33657_sound⟩
def t33658 : Card gy true := ⟨Group398.side33658,Group398.side33658_sound⟩
def t33659 : Card gy true := ⟨Group398.side33659,Group398.side33659_sound⟩
def t33660 : Card gy true := ⟨Group398.side33660,Group398.side33660_sound⟩
def t33661 : Card gy true := ⟨Group398.side33661,Group398.side33661_sound⟩
def t33662 : Card gy true := ⟨Group398.side33662,Group398.side33662_sound⟩
def t33663 : Card gy true := ⟨Group398.side33663,Group398.side33663_sound⟩
def t33664 : Card gy true := ⟨Group398.side33664,Group398.side33664_sound⟩
def t33665 : Card gy true := ⟨Group398.side33665,Group398.side33665_sound⟩
def t33666 : Card gy true := ⟨Group398.side33666,Group398.side33666_sound⟩
def t33667 : Card gy true := ⟨Group398.side33667,Group398.side33667_sound⟩
def t33668 : Card gy true := ⟨Group398.side33668,Group398.side33668_sound⟩
def t33669 : Card gy true := ⟨Group398.side33669,Group398.side33669_sound⟩
def t33670 : Card gy true := ⟨Group398.side33670,Group398.side33670_sound⟩
def t33671 : Card gy true := ⟨Group398.side33671,Group398.side33671_sound⟩
def t33672 : Card gy true := ⟨Group398.side33672,Group398.side33672_sound⟩
def t33673 : Card gy true := ⟨Group398.side33673,Group398.side33673_sound⟩
def t33674 : Card gy true := ⟨Group398.side33674,Group398.side33674_sound⟩
def t33675 : Card gy true := ⟨Group398.side33675,Group398.side33675_sound⟩
def t33676 : Card gy true := ⟨Group398.side33676,Group398.side33676_sound⟩
def t33677 : Card gy true := ⟨Group398.side33677,Group398.side33677_sound⟩
def t33678 : Card gy true := ⟨Group398.side33678,Group398.side33678_sound⟩
def t33679 : Card gy true := ⟨Group398.side33679,Group398.side33679_sound⟩
def t33680 : Card gy true := ⟨Group398.side33680,Group398.side33680_sound⟩
def t33681 : Card gy true := ⟨Group398.side33681,Group398.side33681_sound⟩
def t33682 : Card gy true := ⟨Group398.side33682,Group398.side33682_sound⟩
def t33683 : Card gy true := ⟨Group398.side33683,Group398.side33683_sound⟩
def t33684 : Card gy true := ⟨Group398.side33684,Group398.side33684_sound⟩
def t33685 : Card gy true := ⟨Group398.side33685,Group398.side33685_sound⟩
def t33686 : Card gy true := ⟨Group398.side33686,Group398.side33686_sound⟩
def t33687 : Card gy true := ⟨Group398.side33687,Group398.side33687_sound⟩
def t33688 : Card gy true := ⟨Group398.side33688,Group398.side33688_sound⟩
def t33689 : Card gy true := ⟨Group398.side33689,Group398.side33689_sound⟩
def t33690 : Card gy true := ⟨Group398.side33690,Group398.side33690_sound⟩
def t33691 : Card gy true := ⟨Group398.side33691,Group398.side33691_sound⟩
def t33692 : Card gy true := ⟨Group398.side33692,Group398.side33692_sound⟩
def t33693 : Card gy true := ⟨Group398.side33693,Group398.side33693_sound⟩
def t33694 : Card gy true := ⟨Group399.side33694,Group399.side33694_sound⟩
def t33695 : Card gy true := ⟨Group399.side33695,Group399.side33695_sound⟩
def t33696 : Card gy true := ⟨Group399.side33696,Group399.side33696_sound⟩
def t33697 : Card gy true := ⟨Group399.side33697,Group399.side33697_sound⟩
def t33698 : Card gy true := ⟨Group399.side33698,Group399.side33698_sound⟩
def t33699 : Card gy true := ⟨Group399.side33699,Group399.side33699_sound⟩
def t33700 : Card gy true := ⟨Group399.side33700,Group399.side33700_sound⟩
def t33701 : Card gy true := ⟨Group399.side33701,Group399.side33701_sound⟩
def t33702 : Card gx false := ⟨Group399.side33702,Group399.side33702_sound⟩
def t33703 : Card gx false := ⟨Group399.side33703,Group399.side33703_sound⟩
def t33704 : Card gx false := ⟨Group399.side33704,Group399.side33704_sound⟩
def t33705 : Card gx false := ⟨Group399.side33705,Group399.side33705_sound⟩
def t33706 : Card gx false := ⟨Group399.side33706,Group399.side33706_sound⟩
def t33707 : Card gx false := ⟨Group399.side33707,Group399.side33707_sound⟩
def t33708 : Card gy true := ⟨Group399.side33708,Group399.side33708_sound⟩
def t33709 : Card gy true := ⟨Group399.side33709,Group399.side33709_sound⟩
def t33710 : Card gy true := ⟨Group399.side33710,Group399.side33710_sound⟩
def t33711 : Card gy true := ⟨Group399.side33711,Group399.side33711_sound⟩
def t33712 : Card gy true := ⟨Group399.side33712,Group399.side33712_sound⟩
def t33713 : Card gy true := ⟨Group399.side33713,Group399.side33713_sound⟩
def t33714 : Card gy true := ⟨Group399.side33714,Group399.side33714_sound⟩
def t33715 : Card gy true := ⟨Group399.side33715,Group399.side33715_sound⟩
def t33716 : Card gy true := ⟨Group399.side33716,Group399.side33716_sound⟩
def t33717 : Card gy true := ⟨Group399.side33717,Group399.side33717_sound⟩
def t33718 : Card gy true := ⟨Group399.side33718,Group399.side33718_sound⟩
def t33719 : Card gy true := ⟨Group399.side33719,Group399.side33719_sound⟩
def t33720 : Card gy true := ⟨Group399.side33720,Group399.side33720_sound⟩
def t33721 : Card gy true := ⟨Group399.side33721,Group399.side33721_sound⟩
def t33722 : Card gy true := ⟨Group399.side33722,Group399.side33722_sound⟩
def t33723 : Card gy true := ⟨Group399.side33723,Group399.side33723_sound⟩
def t33724 : Card gy true := ⟨Group399.side33724,Group399.side33724_sound⟩
def t33725 : Card gy true := ⟨Group399.side33725,Group399.side33725_sound⟩
def t33726 : Card gy true := ⟨Group399.side33726,Group399.side33726_sound⟩
def t33727 : Card gy true := ⟨Group399.side33727,Group399.side33727_sound⟩
def t33728 : Card gy true := ⟨Group399.side33728,Group399.side33728_sound⟩
def t33729 : Card gy true := ⟨Group399.side33729,Group399.side33729_sound⟩
def t33730 : Card gy true := ⟨Group399.side33730,Group399.side33730_sound⟩
def t33731 : Card gx false := ⟨Group399.side33731,Group399.side33731_sound⟩
def t33732 : Card gy true := ⟨Group399.side33732,Group399.side33732_sound⟩
def t33733 : Card gx false := ⟨Group399.side33733,Group399.side33733_sound⟩
def t33734 : Card gx false := ⟨Group399.side33734,Group399.side33734_sound⟩
def t33735 : Card gx false := ⟨Group399.side33735,Group399.side33735_sound⟩
def t33736 : Card gx false := ⟨Group399.side33736,Group399.side33736_sound⟩
def t33737 : Card gx false := ⟨Group399.side33737,Group399.side33737_sound⟩
def t33738 : Card gx false := ⟨Group399.side33738,Group399.side33738_sound⟩
def t33739 : Card gy true := ⟨Group399.side33739,Group399.side33739_sound⟩
def t33740 : Card gx false := ⟨Group399.side33740,Group399.side33740_sound⟩
def t33741 : Card gx false := ⟨Group399.side33741,Group399.side33741_sound⟩
def t33742 : Card gx false := ⟨Group399.side33742,Group399.side33742_sound⟩
def t33743 : Card gx false := ⟨Group399.side33743,Group399.side33743_sound⟩
def t33744 : Card gx false := ⟨Group399.side33744,Group399.side33744_sound⟩
def t33745 : Card gx false := ⟨Group399.side33745,Group399.side33745_sound⟩
def t33746 : Card gx false := ⟨Group399.side33746,Group399.side33746_sound⟩
def t33747 : Card gx false := ⟨Group399.side33747,Group399.side33747_sound⟩
def t33748 : Card gy true := ⟨Group399.side33748,Group399.side33748_sound⟩
def t33749 : Card gy true := ⟨Group399.side33749,Group399.side33749_sound⟩
def t33750 : Card gy true := ⟨Group399.side33750,Group399.side33750_sound⟩
def t33751 : Card gx false := ⟨Group399.side33751,Group399.side33751_sound⟩
def t33752 : Card gx false := ⟨Group399.side33752,Group399.side33752_sound⟩
def t33753 : Card gx false := ⟨Group399.side33753,Group399.side33753_sound⟩
def t33754 : Card gy true := ⟨Group399.side33754,Group399.side33754_sound⟩
def t33755 : Card gx false := ⟨Group399.side33755,Group399.side33755_sound⟩
def t33756 : Card gx false := ⟨Group399.side33756,Group399.side33756_sound⟩
def t33757 : Card gx false := ⟨Group399.side33757,Group399.side33757_sound⟩
def t33758 : Card gx false := ⟨Group399.side33758,Group399.side33758_sound⟩
def t33759 : Card gx false := ⟨Group399.side33759,Group399.side33759_sound⟩
def t33760 : Card gx false := ⟨Group399.side33760,Group399.side33760_sound⟩
def t33761 : Card gx false := ⟨Group399.side33761,Group399.side33761_sound⟩
def t33762 : Card gx false := ⟨Group399.side33762,Group399.side33762_sound⟩
def t33763 : Card gx false := ⟨Group399.side33763,Group399.side33763_sound⟩
def t33764 : Card gx false := ⟨Group399.side33764,Group399.side33764_sound⟩
def t33765 : Card gx false := ⟨Group399.side33765,Group399.side33765_sound⟩
def t33766 : Card gx false := ⟨Group399.side33766,Group399.side33766_sound⟩
def t33767 : Card gx false := ⟨Group399.side33767,Group399.side33767_sound⟩
def t33768 : Card gx false := ⟨Group399.side33768,Group399.side33768_sound⟩
def t33769 : Card gx false := ⟨Group399.side33769,Group399.side33769_sound⟩
def t33770 : Card gx false := ⟨Group399.side33770,Group399.side33770_sound⟩
def t33771 : Card gx false := ⟨Group399.side33771,Group399.side33771_sound⟩
def t33772 : Card gx false := ⟨Group399.side33772,Group399.side33772_sound⟩
def t33773 : Card gx false := ⟨Group399.side33773,Group399.side33773_sound⟩
def t33774 : Card gx false := ⟨Group399.side33774,Group399.side33774_sound⟩
def t33775 : Card gx false := ⟨Group399.side33775,Group399.side33775_sound⟩
def t33776 : Card gx false := ⟨Group399.side33776,Group399.side33776_sound⟩
def t33777 : Card gx false := ⟨Group399.side33777,Group399.side33777_sound⟩
def t33778 : Card gx false := ⟨Group399.side33778,Group399.side33778_sound⟩
def t33779 : Card gx false := ⟨Group399.side33779,Group399.side33779_sound⟩
def t33780 : Card gx false := ⟨Group399.side33780,Group399.side33780_sound⟩
def t33781 : Card gx false := ⟨Group399.side33781,Group399.side33781_sound⟩
def t33782 : Card gx false := ⟨Group399.side33782,Group399.side33782_sound⟩
def t33783 : Card gx false := ⟨Group399.side33783,Group399.side33783_sound⟩
def t33784 : Card gx false := ⟨Group399.side33784,Group399.side33784_sound⟩
def t33785 : Card gx false := ⟨Group399.side33785,Group399.side33785_sound⟩
def t33786 : Card gx false := ⟨Group399.side33786,Group399.side33786_sound⟩
def t33787 : Card gx false := ⟨Group399.side33787,Group399.side33787_sound⟩
def t33788 : Card gx false := ⟨Group399.side33788,Group399.side33788_sound⟩
def t33789 : Card gx false := ⟨Group399.side33789,Group399.side33789_sound⟩
def t33790 : Card gx false := ⟨Group399.side33790,Group399.side33790_sound⟩
def t33791 : Card gx false := ⟨Group399.side33791,Group399.side33791_sound⟩
def t33792 : Card gx false := ⟨Group399.side33792,Group399.side33792_sound⟩
def t33793 : Card gx false := ⟨Group399.side33793,Group399.side33793_sound⟩
def t33794 : Card gx false := ⟨Group399.side33794,Group399.side33794_sound⟩
def t33795 : Card gx false := ⟨Group399.side33795,Group399.side33795_sound⟩
def t33796 : Card gx false := ⟨Group399.side33796,Group399.side33796_sound⟩
def t33797 : Card gx false := ⟨Group399.side33797,Group399.side33797_sound⟩
def t33798 : Card gx false := ⟨Group399.side33798,Group399.side33798_sound⟩
def t33799 : Card gx false := ⟨Group399.side33799,Group399.side33799_sound⟩
def t33800 : Card gx false := ⟨Group399.side33800,Group399.side33800_sound⟩
def t33801 : Card gx false := ⟨Group399.side33801,Group399.side33801_sound⟩
def t33802 : Card gx false := ⟨Group399.side33802,Group399.side33802_sound⟩
def t33803 : Card gy true := ⟨Group399.side33803,Group399.side33803_sound⟩
def t33804 : Card gx false := ⟨Group399.side33804,Group399.side33804_sound⟩
def t33805 : Card gx false := ⟨Group399.side33805,Group399.side33805_sound⟩
def t33806 : Card gx false := ⟨Group399.side33806,Group399.side33806_sound⟩
def t33807 : Card gx false := ⟨Group399.side33807,Group399.side33807_sound⟩
def t33808 : Card gx false := ⟨Group399.side33808,Group399.side33808_sound⟩
def t33809 : Card gy true := ⟨Group399.side33809,Group399.side33809_sound⟩
def t33810 : Card gx false := ⟨Group399.side33810,Group399.side33810_sound⟩
def t33811 : Card gx false := ⟨Group399.side33811,Group399.side33811_sound⟩
def t33812 : Card gx false := ⟨Group399.side33812,Group399.side33812_sound⟩
def t33813 : Card gx false := ⟨Group399.side33813,Group399.side33813_sound⟩
def t33814 : Card gx false := ⟨Group399.side33814,Group399.side33814_sound⟩
def t33815 : Card gx false := ⟨Group399.side33815,Group399.side33815_sound⟩
def t33816 : Card gx false := ⟨Group399.side33816,Group399.side33816_sound⟩
def t33817 : Card gx false := ⟨Group399.side33817,Group399.side33817_sound⟩
def t33818 : Card gx false := ⟨Group399.side33818,Group399.side33818_sound⟩
def t33819 : Card gx false := ⟨Group399.side33819,Group399.side33819_sound⟩
def t33820 : Card gx false := ⟨Group399.side33820,Group399.side33820_sound⟩
def t33821 : Card gx false := ⟨Group399.side33821,Group399.side33821_sound⟩
def t33822 : Card gy true := ⟨Group399.side33822,Group399.side33822_sound⟩
def t33823 : Card gx false := ⟨Group399.side33823,Group399.side33823_sound⟩
def t33824 : Card gy true := ⟨Group399.side33824,Group399.side33824_sound⟩
def t33825 : Card gy true := ⟨Group399.side33825,Group399.side33825_sound⟩
def t33826 : Card gx false := ⟨Group399.side33826,Group399.side33826_sound⟩
def t33827 : Card gx false := ⟨Group399.side33827,Group399.side33827_sound⟩
def t33828 : Card gy true := ⟨Group399.side33828,Group399.side33828_sound⟩
def t33829 : Card gy true := ⟨Group399.side33829,Group399.side33829_sound⟩
def t33830 : Card gy true := ⟨Group399.side33830,Group399.side33830_sound⟩
def t33831 : Card gy true := ⟨Group399.side33831,Group399.side33831_sound⟩
def t33832 : Card gy true := ⟨Group399.side33832,Group399.side33832_sound⟩
def t33833 : Card gx false := ⟨Group399.side33833,Group399.side33833_sound⟩
def t33834 : Card gy true := ⟨Group399.side33834,Group399.side33834_sound⟩
def t33835 : Card gy true := ⟨Group399.side33835,Group399.side33835_sound⟩
def t33836 : Card gx false := ⟨Group399.side33836,Group399.side33836_sound⟩
def t33837 : Card gy true := ⟨Group399.side33837,Group399.side33837_sound⟩
def t33838 : Card gy true := ⟨Group399.side33838,Group399.side33838_sound⟩
def t33839 : Card gx false := ⟨Group399.side33839,Group399.side33839_sound⟩
def t33840 : Card gy true := ⟨Group399.side33840,Group399.side33840_sound⟩
def t33841 : Card gx false := ⟨Group399.side33841,Group399.side33841_sound⟩
def t33842 : Card gy true := ⟨Group399.side33842,Group399.side33842_sound⟩
def t33843 : Card gx false := ⟨Group399.side33843,Group399.side33843_sound⟩
def t33844 : Card gy true := ⟨Group399.side33844,Group399.side33844_sound⟩
def t33845 : Card gx false := ⟨Group399.side33845,Group399.side33845_sound⟩
def t33846 : Card gx false := ⟨Group399.side33846,Group399.side33846_sound⟩
def t33847 : Card gy true := ⟨Group399.side33847,Group399.side33847_sound⟩
def t33848 : Card gy true := ⟨Group399.side33848,Group399.side33848_sound⟩
def t33849 : Card gy true := ⟨Group399.side33849,Group399.side33849_sound⟩
def t33850 : Card gy true := ⟨Group399.side33850,Group399.side33850_sound⟩
def t33851 : Card gy true := ⟨Group399.side33851,Group399.side33851_sound⟩
def t33852 : Card gy true := ⟨Group399.side33852,Group399.side33852_sound⟩
def t33853 : Card gy true := ⟨Group399.side33853,Group399.side33853_sound⟩
def t33854 : Card gy true := ⟨Group399.side33854,Group399.side33854_sound⟩
def t33855 : Card gy true := ⟨Group399.side33855,Group399.side33855_sound⟩
def t33856 : Card gy true := ⟨Group399.side33856,Group399.side33856_sound⟩
def t33857 : Card gy true := ⟨Group399.side33857,Group399.side33857_sound⟩
def t33858 : Card gy true := ⟨Group399.side33858,Group399.side33858_sound⟩
def t33859 : Card gy true := ⟨Group399.side33859,Group399.side33859_sound⟩
def t33860 : Card gy true := ⟨Group399.side33860,Group399.side33860_sound⟩
def t33861 : Card gy true := ⟨Group399.side33861,Group399.side33861_sound⟩
def t33862 : Card gy true := ⟨Group399.side33862,Group399.side33862_sound⟩
def t33863 : Card gy true := ⟨Group399.side33863,Group399.side33863_sound⟩
def t33864 : Card gy true := ⟨Group399.side33864,Group399.side33864_sound⟩
def t33865 : Card gy true := ⟨Group399.side33865,Group399.side33865_sound⟩
def t33866 : Card gy true := ⟨Group399.side33866,Group399.side33866_sound⟩
def t33867 : Card gy true := ⟨Group399.side33867,Group399.side33867_sound⟩
def t33868 : Card gy true := ⟨Group399.side33868,Group399.side33868_sound⟩
def t33869 : Card gy true := ⟨Group399.side33869,Group399.side33869_sound⟩
def t33870 : Card gy true := ⟨Group399.side33870,Group399.side33870_sound⟩
def t33871 : Card gy true := ⟨Group399.side33871,Group399.side33871_sound⟩
def t33872 : Card gy true := ⟨Group399.side33872,Group399.side33872_sound⟩
def t33873 : Card gy true := ⟨Group399.side33873,Group399.side33873_sound⟩
def t33874 : Card gy true := ⟨Group399.side33874,Group399.side33874_sound⟩
def t33875 : Card gy true := ⟨Group399.side33875,Group399.side33875_sound⟩
def t33876 : Card gy true := ⟨Group399.side33876,Group399.side33876_sound⟩
def t33877 : Card gy true := ⟨Group399.side33877,Group399.side33877_sound⟩
def t33878 : Card gy true := ⟨Group399.side33878,Group399.side33878_sound⟩
def t33879 : Card gx false := ⟨Group399.side33879,Group399.side33879_sound⟩
def t33880 : Card gy true := ⟨Group399.side33880,Group399.side33880_sound⟩
def t33881 : Card gy true := ⟨Group399.side33881,Group399.side33881_sound⟩
def t33882 : Card gx false := ⟨Group399.side33882,Group399.side33882_sound⟩
def t33883 : Card gx false := ⟨Group399.side33883,Group399.side33883_sound⟩
def t33884 : Card gx false := ⟨Group399.side33884,Group399.side33884_sound⟩
def t33885 : Card gy true := ⟨Group399.side33885,Group399.side33885_sound⟩
def t33886 : Card gy true := ⟨Group399.side33886,Group399.side33886_sound⟩
def t33887 : Card gy true := ⟨Group399.side33887,Group399.side33887_sound⟩
def t33888 : Card gy true := ⟨Group399.side33888,Group399.side33888_sound⟩
def t33889 : Card gy true := ⟨Group399.side33889,Group399.side33889_sound⟩
def t33890 : Card gy true := ⟨Group399.side33890,Group399.side33890_sound⟩
def t33891 : Card gy true := ⟨Group399.side33891,Group399.side33891_sound⟩
def t33892 : Card gy true := ⟨Group399.side33892,Group399.side33892_sound⟩
def t33893 : Card gy true := ⟨Group399.side33893,Group399.side33893_sound⟩
def t33894 : Card gy true := ⟨Group399.side33894,Group399.side33894_sound⟩
def t33895 : Card gy true := ⟨Group399.side33895,Group399.side33895_sound⟩
def t33896 : Card gy true := ⟨Group399.side33896,Group399.side33896_sound⟩
def t33897 : Card gy true := ⟨Group399.side33897,Group399.side33897_sound⟩
def t33898 : Card gy true := ⟨Group399.side33898,Group399.side33898_sound⟩
def t33899 : Card gy true := ⟨Group399.side33899,Group399.side33899_sound⟩
def t33900 : Card gy true := ⟨Group399.side33900,Group399.side33900_sound⟩
def t33901 : Card gy true := ⟨Group399.side33901,Group399.side33901_sound⟩
def t33902 : Card gy true := ⟨Group399.side33902,Group399.side33902_sound⟩
def t33903 : Card gx false := ⟨Group399.side33903,Group399.side33903_sound⟩
def t33904 : Card gx false := ⟨Group399.side33904,Group399.side33904_sound⟩
def t33905 : Card gx false := ⟨Group399.side33905,Group399.side33905_sound⟩
def t33906 : Card gy true := ⟨Group399.side33906,Group399.side33906_sound⟩
def t33907 : Card gy true := ⟨Group399.side33907,Group399.side33907_sound⟩
def t33908 : Card gy true := ⟨Group399.side33908,Group399.side33908_sound⟩
def t33909 : Card gx false := ⟨Group399.side33909,Group399.side33909_sound⟩
def t33910 : Card gx false := ⟨Group399.side33910,Group399.side33910_sound⟩
def t33911 : Card gx false := ⟨Group399.side33911,Group399.side33911_sound⟩
def t33912 : Card gx false := ⟨Group399.side33912,Group399.side33912_sound⟩
def t33913 : Card gx false := ⟨Group399.side33913,Group399.side33913_sound⟩
def t33914 : Card gx false := ⟨Group399.side33914,Group399.side33914_sound⟩
def t33915 : Card gx false := ⟨Group399.side33915,Group399.side33915_sound⟩
def t33916 : Card gx false := ⟨Group399.side33916,Group399.side33916_sound⟩
def t33917 : Card gx false := ⟨Group399.side33917,Group399.side33917_sound⟩
def t33918 : Card gy true := ⟨Group399.side33918,Group399.side33918_sound⟩
def t33919 : Card gy true := ⟨Group400.side33919,Group400.side33919_sound⟩
def t33920 : Card gx false := ⟨Group400.side33920,Group400.side33920_sound⟩
def t33921 : Card gx false := ⟨Group400.side33921,Group400.side33921_sound⟩
def t33922 : Card gx false := ⟨Group400.side33922,Group400.side33922_sound⟩
def t33923 : Card gx false := ⟨Group400.side33923,Group400.side33923_sound⟩
def t33924 : Card gx false := ⟨Group400.side33924,Group400.side33924_sound⟩
def t33925 : Card gx false := ⟨Group400.side33925,Group400.side33925_sound⟩
def t33926 : Card gx false := ⟨Group400.side33926,Group400.side33926_sound⟩
def t33927 : Card gx false := ⟨Group400.side33927,Group400.side33927_sound⟩
def t33928 : Card gx false := ⟨Group400.side33928,Group400.side33928_sound⟩
def t33929 : Card gx false := ⟨Group400.side33929,Group400.side33929_sound⟩
def t33930 : Card gx false := ⟨Group400.side33930,Group400.side33930_sound⟩
def t33931 : Card gy true := ⟨Group400.side33931,Group400.side33931_sound⟩
def t33932 : Card gx false := ⟨Group400.side33932,Group400.side33932_sound⟩
def t33933 : Card gx false := ⟨Group400.side33933,Group400.side33933_sound⟩
def t33934 : Card gy true := ⟨Group400.side33934,Group400.side33934_sound⟩
def t33935 : Card gy true := ⟨Group400.side33935,Group400.side33935_sound⟩
def t33936 : Card gy true := ⟨Group400.side33936,Group400.side33936_sound⟩
def t33937 : Card gy true := ⟨Group400.side33937,Group400.side33937_sound⟩
def t33938 : Card gy true := ⟨Group400.side33938,Group400.side33938_sound⟩
def t33939 : Card gx false := ⟨Group400.side33939,Group400.side33939_sound⟩
def t33940 : Card gx false := ⟨Group400.side33940,Group400.side33940_sound⟩
def t33941 : Card gx false := ⟨Group400.side33941,Group400.side33941_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33281 t33282)
(.stop 63 t33281 t33283))
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t33284 t33282)
(.stop 63 t33284 t33283))
(.right false 125000000000000000000000000
(.stop 63 t33285 t33282)
(.left true 255000000000000000000000000
(.stop 63 t33287 t33283)
(.stop 95 t33286 t33283)))))
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33288 t33289)
(.stop 63 t33290 t33289))
(.left false 125000000000000000000000000
(.stop 63 t33288 t33291)
(.stop 95 t33290 t33291)))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33284 t33293)
(.stop 63 t33284 t33292))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33287 t33293)
(.stop 63 t33286 t33293))
(.left true 255000000000000000000000000
(.stop 63 t33287 t33292)
(.stop 95 t33286 t33292))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33284 t33295)
(.stop 95 t33284 t33294))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33287 t33295)
(.stop 95 t33286 t33295))
(.left true 255000000000000000000000000
(.stop 63 t33287 t33294)
(.stop 95 t33286 t33294)))))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33288 t33296)
(.right true 255000000000000000000000000
(.stop 63 t33290 t33298)
(.stop 63 t33290 t33297)))
(.right true 255000000000000000000000000
(.stop 95 t33281 t33300)
(.left false 125000000000000000000000000
(.stop 63 t33288 t33299)
(.stop 63 t33290 t33299))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33284 t33298)
(.stop 95 t33284 t33297))
(.right true 255000000000000000000000000
(.stop 95 t33284 t33300)
(.left true 255000000000000000000000000
(.stop 63 t33302 t33299)
(.stop 95 t33301 t33299))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33285 t33304)
(.stop 95 t33285 t33303))
(.right true 148750000000000000000000000
(.stop 63 t33285 t33306)
(.stop 95 t33285 t33305)))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33297)
(.stop 95 t33286 t33297))
(.left true 255000000000000000000000000
(.stop 95 t33287 t33299)
(.stop 95 t33286 t33299))))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33281 t33308)
(.left false 125000000000000000000000000
(.stop 63 t33288 t33307)
(.stop 63 t33290 t33307)))
(.right true 255000000000000000000000000
(.stop 95 t33281 t33310)
(.left false 125000000000000000000000000
(.stop 63 t33288 t33309)
(.stop 63 t33290 t33309))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t33284 t33308)
(.stop 127 t33284 t33310))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33302 t33307)
(.stop 95 t33301 t33307))
(.left true 255000000000000000000000000
(.stop 63 t33302 t33309)
(.stop 95 t33301 t33309))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33285 t33312)
(.stop 95 t33285 t33311))
(.right true 148750000000000000000000000
(.stop 63 t33285 t33314)
(.stop 95 t33285 t33313)))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33307)
(.stop 95 t33286 t33307))
(.left true 255000000000000000000000000
(.stop 95 t33287 t33309)
(.stop 95 t33286 t33309))))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33316 t33282)
(.stop 95 t33315 t33282))
(.left true 255000000000000000000000000
(.stop 63 t33316 t33283)
(.right false 187500000000000000000000000
(.stop 95 t33315 t33317)
(.stop 95 t33315 t33318))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33321 t33282)
(.left false 687500000000000000000000000
(.stop 95 t33319 t33282)
(.stop 95 t33320 t33282)))
(.left true 255000000000000000000000000
(.stop 95 t33321 t33283)
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33319 t33317)
(.stop 95 t33320 t33317))
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33319 t33324)
(.stop 95 t33320 t33324))
(.stop 95 t33322 t33323))))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33316 t33293)
(.right true 148750000000000000000000000
(.stop 63 t33315 t33328)
(.stop 95 t33315 t33327)))
(.left true 255000000000000000000000000
(.stop 63 t33316 t33292)
(.right false 312500000000000000000000000
(.stop 95 t33315 t33325)
(.stop 95 t33315 t33326))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33321 t33293)
(.stop 95 t33321 t33292))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33319 t33328)
(.stop 95 t33320 t33328))
(.right false 312500000000000000000000000
(.stop 95 t33322 t33329)
(.stop 95 t33322 t33330)))
(.right false 312500000000000000000000000
(.stop 95 t33322 t33325)
(.stop 95 t33322 t33326)))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33295)
(.right true 148750000000000000000000000
(.stop 95 t33315 t33334)
(.stop 95 t33315 t33333)))
(.left true 255000000000000000000000000
(.stop 95 t33316 t33294)
(.right false 437500000000000000000000000
(.stop 95 t33315 t33331)
(.stop 95 t33315 t33332))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33321 t33295)
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33319 t33334)
(.stop 95 t33320 t33334))
(.left false 687500000000000000000000000
(.stop 95 t33319 t33333)
(.stop 95 t33320 t33333))))
(.left true 255000000000000000000000000
(.stop 95 t33321 t33294)
(.right false 437500000000000000000000000
(.stop 95 t33322 t33331)
(.stop 127 t33322 t33332)))))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33343 t33282)
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t33335 t33336)
(.stop 95 t33335 t33337))
(.right false 62500000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33338 t33336)
(.stop 95 t33339 t33336))
(.right true 255000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33338 t33342)
(.stop 95 t33339 t33342))
(.stop 95 t33340 t33341)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33351 t33283)
(.stop 95 t33350 t33283))
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33335 t33345)
(.stop 95 t33335 t33344))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33340 t33347)
(.stop 95 t33340 t33346))
(.stop 95 t33340 t33344)))
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33335 t33349)
(.stop 95 t33335 t33348))
(.stop 95 t33335 t33323))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33338 t33349)
(.stop 95 t33339 t33349))
(.stop 95 t33340 t33348))
(.stop 95 t33340 t33323))))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33378 t33282)
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left false 906250000000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t33352 t33353)
(.stop 95 t33352 t33354))
(.right false 31250000000000000000000000
(.stop 95 t33355 t33353)
(.left true 318750000000000000000000000
(.stop 63 t33357 t33354)
(.stop 95 t33356 t33354))))
(.left false 906250000000000000000000000
(.right true 255000000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33359 t33342)
(.stop 95 t33358 t33342))
(.stop 95 t33352 t33341))
(.right true 255000000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33357 t33342)
(.right false 93750000000000000000000000
(.stop 95 t33356 t33362)
(.stop 95 t33356 t33363)))
(.right false 93750000000000000000000000
(.stop 95 t33355 t33360)
(.stop 95 t33355 t33361)))))
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.right false 31250000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33365 t33353)
(.stop 95 t33364 t33353))
(.left true 318750000000000000000000000
(.stop 63 t33365 t33354)
(.stop 127 t33364 t33354)))
(.right false 31250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33353)
(.left false 984375000000000000000000000
(.stop 95 t33366 t33353)
(.stop 95 t33367 t33353)))
(.left true 318750000000000000000000000
(.stop 95 t33368 t33354)
(.left false 984375000000000000000000000
(.stop 127 t33366 t33354)
(.right true 255000000000000000000000000
(.stop 95 t33367 t33370)
(.stop 95 t33367 t33369))))))
(.left false 968750000000000000000000000
(.right true 255000000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33342)
(.right false 93750000000000000000000000
(.stop 127 t33364 t33362)
(.right true 148750000000000000000000000
(.stop 95 t33364 t33373)
(.stop 95 t33364 t33372))))
(.right false 93750000000000000000000000
(.stop 95 t33371 t33360)
(.stop 95 t33371 t33361)))
(.right true 255000000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33342)
(.right false 93750000000000000000000000
(.right true 148750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33377)
(.stop 95 t33367 t33377))
(.stop 95 t33374 t33376))
(.right true 148750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33373)
(.stop 127 t33367 t33373))
(.stop 95 t33374 t33372))))
(.right false 93750000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33368 t33360)
(.stop 95 t33374 t33360))
(.stop 95 t33375 t33361)))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33283)
(.stop 95 t33387 t33283))
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t33352 t33347)
(.left true 318750000000000000000000000
(.stop 95 t33357 t33347)
(.stop 95 t33356 t33347)))
(.left false 906250000000000000000000000
(.stop 95 t33352 t33346)
(.stop 95 t33355 t33346)))
(.left false 906250000000000000000000000
(.stop 95 t33352 t33344)
(.stop 95 t33355 t33344)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 906250000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33352 t33381)
(.stop 95 t33352 t33380))
(.right true 79687500000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33357 t33381)
(.stop 95 t33356 t33381))
(.stop 95 t33355 t33380)))
(.stop 127 t33379 t33348))
(.stop 95 t33379 t33323)))
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33347)
(.right true 79687500000000000000000000
(.stop 95 t33364 t33383)
(.stop 95 t33364 t33382)))
(.left true 318750000000000000000000000
(.stop 95 t33368 t33347)
(.right true 79687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33383)
(.stop 127 t33367 t33383))
(.stop 95 t33374 t33382))))
(.left false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33346)
(.stop 95 t33364 t33346))
(.left true 318750000000000000000000000
(.stop 95 t33368 t33346)
(.stop 95 t33374 t33346))))
(.left false 968750000000000000000000000
(.stop 127 t33371 t33344)
(.stop 127 t33375 t33344)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.right true 79687500000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33381)
(.stop 127 t33364 t33381))
(.stop 95 t33371 t33380))
(.left true 318750000000000000000000000
(.stop 95 t33368 t33349)
(.right true 79687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33381)
(.right true 41171875000000000000000000
(.stop 95 t33367 t33386)
(.stop 95 t33367 t33385)))
(.stop 95 t33374 t33380))))
(.left false 968750000000000000000000000
(.stop 95 t33371 t33348)
(.stop 95 t33375 t33348)))
(.stop 127 t33384 t33323)))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33343 t33293)
(.stop 127 t33343 t33292))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33335 t33389)
(.stop 95 t33335 t33390))
(.right false 312500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33340 t33392)
(.stop 95 t33340 t33391))
(.right true 79687500000000000000000000
(.stop 95 t33340 t33394)
(.stop 95 t33340 t33393))))
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33335 t33329)
(.stop 95 t33335 t33330))
(.right false 312500000000000000000000000
(.stop 95 t33340 t33329)
(.stop 95 t33340 t33330))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33335 t33325)
(.stop 95 t33340 t33325))
(.left false 812500000000000000000000000
(.stop 95 t33335 t33326)
(.stop 95 t33340 t33326)))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33293)
(.stop 95 t33387 t33293))
(.left true 148750000000000000000000000
(.stop 63 t33388 t33292)
(.stop 95 t33387 t33292)))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.right false 312500000000000000000000000
(.left false 906250000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33352 t33392)
(.stop 95 t33352 t33391))
(.right true 79687500000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33357 t33392)
(.stop 95 t33356 t33392))
(.stop 95 t33355 t33391)))
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t33352 t33394)
(.left true 318750000000000000000000000
(.stop 95 t33357 t33394)
(.stop 95 t33356 t33394)))
(.stop 95 t33379 t33393)))
(.right false 312500000000000000000000000
(.stop 95 t33379 t33329)
(.stop 95 t33379 t33330)))
(.right true 148750000000000000000000000
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.right true 79687500000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33392)
(.stop 127 t33364 t33392))
(.stop 95 t33371 t33391))
(.right true 79687500000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33392)
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33396)
(.stop 95 t33367 t33396))
(.stop 95 t33374 t33395)))
(.stop 95 t33375 t33391)))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33394)
(.right true 41171875000000000000000000
(.stop 95 t33364 t33398)
(.stop 95 t33364 t33397)))
(.left true 318750000000000000000000000
(.stop 95 t33368 t33394)
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33398)
(.stop 95 t33367 t33398))
(.stop 95 t33374 t33397))))
(.stop 127 t33384 t33393)))
(.right false 312500000000000000000000000
(.stop 127 t33384 t33329)
(.stop 95 t33384 t33330))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33379 t33325)
(.stop 95 t33384 t33325))
(.left false 937500000000000000000000000
(.stop 95 t33379 t33326)
(.stop 95 t33384 t33326))))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33351 t33295)
(.stop 95 t33350 t33295))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33335 t33402)
(.stop 95 t33335 t33401))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33338 t33402)
(.stop 95 t33339 t33402))
(.stop 95 t33340 t33401)))
(.left false 812500000000000000000000000
(.stop 127 t33335 t33333)
(.right false 437500000000000000000000000
(.stop 95 t33340 t33399)
(.stop 95 t33340 t33400)))))
(.left true 255000000000000000000000000
(.stop 127 t33343 t33294)
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33335 t33331)
(.stop 95 t33340 t33331))
(.left false 812500000000000000000000000
(.stop 95 t33335 t33332)
(.stop 95 t33340 t33332)))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33295)
(.stop 95 t33387 t33295))
(.left true 148750000000000000000000000
(.stop 63 t33388 t33294)
(.stop 95 t33387 t33294)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33352 t33405)
(.stop 95 t33352 t33406))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33357 t33405)
(.stop 95 t33356 t33405))
(.left true 318750000000000000000000000
(.stop 95 t33357 t33406)
(.stop 95 t33356 t33406))))
(.right false 437500000000000000000000000
(.stop 95 t33379 t33403)
(.stop 95 t33379 t33404)))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33405)
(.right true 41171875000000000000000000
(.stop 95 t33364 t33408)
(.stop 95 t33364 t33407)))
(.left true 318750000000000000000000000
(.stop 95 t33365 t33406)
(.right true 41171875000000000000000000
(.stop 95 t33364 t33410)
(.stop 95 t33364 t33409))))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33405)
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33408)
(.stop 95 t33367 t33408))
(.stop 95 t33374 t33407)))
(.left true 318750000000000000000000000
(.stop 95 t33368 t33406)
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33410)
(.stop 95 t33367 t33410))
(.stop 95 t33374 t33409)))))
(.right false 437500000000000000000000000
(.stop 95 t33384 t33403)
(.stop 95 t33384 t33404))))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33379 t33399)
(.stop 95 t33379 t33400))
(.right false 437500000000000000000000000
(.stop 95 t33384 t33399)
(.stop 95 t33384 t33400))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33379 t33331)
(.stop 95 t33384 t33331))
(.left false 937500000000000000000000000
(.stop 95 t33379 t33332)
(.stop 95 t33384 t33332)))))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33298)
(.right true 148750000000000000000000000
(.stop 95 t33315 t33304)
(.stop 95 t33315 t33303)))
(.right true 148750000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33316 t33306)
(.stop 95 t33315 t33306))
(.left true 255000000000000000000000000
(.stop 63 t33316 t33305)
(.stop 95 t33315 t33305))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33321 t33298)
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33319 t33304)
(.stop 95 t33320 t33304))
(.stop 159 t33322 t33303)))
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33321 t33306)
(.stop 95 t33321 t33305))
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33319 t33306)
(.stop 95 t33320 t33306))
(.stop 127 t33322 t33305)))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33297)
(.right false 562500000000000000000000000
(.stop 95 t33315 t33411)
(.stop 95 t33315 t33412)))
(.left true 255000000000000000000000000
(.stop 95 t33321 t33297)
(.right true 318750000000000000000000000
(.stop 127 t33322 t33414)
(.stop 127 t33322 t33413))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t33316 t33299)
(.stop 95 t33321 t33299))
(.left false 625000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t33315 t33416)
(.stop 95 t33315 t33415))
(.right true 318750000000000000000000000
(.stop 127 t33322 t33416)
(.stop 127 t33322 t33415))))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33316 t33312)
(.stop 95 t33315 t33312))
(.left true 255000000000000000000000000
(.stop 63 t33316 t33311)
(.stop 95 t33315 t33311)))
(.right true 148750000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33316 t33314)
(.stop 95 t33315 t33314))
(.left true 255000000000000000000000000
(.stop 63 t33316 t33313)
(.stop 95 t33315 t33313))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33321 t33312)
(.stop 95 t33321 t33311))
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33319 t33312)
(.right true 79687500000000000000000000
(.stop 95 t33320 t33422)
(.stop 95 t33320 t33421)))
(.stop 127 t33322 t33311)))
(.right true 148750000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33321 t33314)
(.right true 79687500000000000000000000
(.stop 95 t33322 t33424)
(.stop 95 t33322 t33423)))
(.left true 255000000000000000000000000
(.stop 95 t33321 t33313)
(.stop 127 t33322 t33313)))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t33316 t33307)
(.stop 95 t33321 t33307))
(.left false 625000000000000000000000000
(.stop 95 t33316 t33309)
(.stop 95 t33321 t33309)))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t33315 t33418)
(.stop 95 t33315 t33417))
(.right true 318750000000000000000000000
(.stop 95 t33315 t33420)
(.stop 95 t33315 t33419)))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33322 t33418)
(.stop 127 t33322 t33417))
(.right true 318750000000000000000000000
(.stop 127 t33322 t33420)
(.stop 127 t33322 t33419)))))))
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33343 t33304)
(.stop 95 t33343 t33303))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33335 t33432)
(.stop 95 t33335 t33431))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33338 t33432)
(.stop 127 t33339 t33432))
(.stop 95 t33340 t33431)))
(.left false 812500000000000000000000000
(.stop 127 t33335 t33303)
(.stop 127 t33340 t33303))))
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33343 t33306)
(.stop 95 t33343 t33305))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33335 t33434)
(.stop 95 t33335 t33433))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33338 t33434)
(.stop 127 t33339 t33434))
(.stop 95 t33340 t33433)))
(.left false 812500000000000000000000000
(.stop 95 t33335 t33305)
(.stop 127 t33340 t33305)))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33378 t33304)
(.stop 95 t33378 t33303))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t33352 t33435)
(.stop 127 t33352 t33436))
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33357 t33435)
(.stop 95 t33356 t33435))
(.left true 318750000000000000000000000
(.stop 95 t33357 t33436)
(.stop 127 t33356 t33436))))
(.stop 95 t33379 t33431))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33432)
(.right false 562500000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33364 t33438)
(.stop 95 t33364 t33437))
(.right true 41171875000000000000000000
(.stop 95 t33364 t33440)
(.stop 95 t33364 t33439))))
(.left true 318750000000000000000000000
(.stop 95 t33368 t33432)
(.right false 562500000000000000000000000
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33438)
(.stop 95 t33367 t33438))
(.stop 95 t33374 t33437))
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33440)
(.stop 127 t33367 t33440))
(.stop 95 t33374 t33439)))))
(.stop 95 t33384 t33431)))
(.left false 937500000000000000000000000
(.stop 127 t33379 t33303)
(.stop 127 t33384 t33303))))
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33378 t33306)
(.stop 95 t33378 t33305))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33352 t33442)
(.stop 95 t33352 t33441))
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33357 t33442)
(.stop 95 t33356 t33442))
(.stop 95 t33355 t33441)))
(.stop 95 t33379 t33433))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33442)
(.right false 687500000000000000000000000
(.stop 95 t33364 t33443)
(.stop 95 t33364 t33444)))
(.stop 95 t33371 t33441))
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33442)
(.right false 687500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33443)
(.stop 127 t33367 t33443))
(.left false 984375000000000000000000000
(.stop 95 t33366 t33444)
(.stop 127 t33367 t33444))))
(.stop 95 t33375 t33441)))
(.stop 95 t33384 t33433)))
(.left false 937500000000000000000000000
(.stop 127 t33379 t33305)
(.stop 127 t33384 t33305))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t33343 t33297)
(.stop 95 t33343 t33299))
(.right false 625000000000000000000000000
(.stop 159 t33378 t33297)
(.stop 127 t33378 t33299)))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t33335 t33414)
(.stop 127 t33340 t33414))
(.left true 318750000000000000000000000
(.stop 95 t33426 t33413)
(.stop 127 t33425 t33413)))
(.right true 318750000000000000000000000
(.stop 159 t33427 t33416)
(.stop 127 t33427 t33415)))
(.right false 625000000000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t33379 t33414)
(.stop 127 t33384 t33414))
(.left true 318750000000000000000000000
(.stop 95 t33429 t33413)
(.stop 127 t33428 t33413)))
(.right true 318750000000000000000000000
(.stop 191 t33430 t33416)
(.stop 127 t33430 t33415))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t33343 t33312)
(.stop 95 t33343 t33314))
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33335 t33422)
(.stop 95 t33335 t33421))
(.right true 79687500000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33340 t33446)
(.stop 95 t33340 t33445))
(.stop 95 t33340 t33421)))
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33335 t33424)
(.stop 95 t33335 t33423))
(.right true 79687500000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33340 t33448)
(.stop 95 t33340 t33447))
(.stop 95 t33340 t33423)))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t33343 t33311)
(.stop 95 t33343 t33313))
(.right false 875000000000000000000000000
(.stop 159 t33427 t33311)
(.stop 127 t33427 t33313))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 127 t33378 t33312)
(.stop 95 t33378 t33311))
(.right true 148750000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33314)
(.stop 95 t33387 t33314))
(.stop 95 t33378 t33313)))
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33352 t33446)
(.stop 95 t33352 t33445))
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33357 t33446)
(.stop 95 t33356 t33446))
(.stop 95 t33355 t33445)))
(.stop 95 t33379 t33421))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33446)
(.right false 812500000000000000000000000
(.stop 95 t33364 t33449)
(.stop 95 t33364 t33450)))
(.stop 95 t33371 t33445))
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33446)
(.right false 812500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33449)
(.stop 127 t33367 t33449))
(.left false 984375000000000000000000000
(.stop 95 t33366 t33450)
(.stop 127 t33367 t33450))))
(.stop 95 t33375 t33445)))
(.stop 95 t33384 t33421)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33352 t33448)
(.stop 95 t33352 t33447))
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33357 t33448)
(.stop 95 t33356 t33448))
(.stop 95 t33355 t33447)))
(.stop 95 t33379 t33423))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33365 t33448)
(.right false 937500000000000000000000000
(.stop 95 t33364 t33451)
(.stop 95 t33364 t33452)))
(.stop 95 t33371 t33447))
(.right true 41171875000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33448)
(.right false 937500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33366 t33451)
(.stop 127 t33367 t33451))
(.left false 984375000000000000000000000
(.stop 95 t33366 t33452)
(.right true 20917968750000000000000000
(.stop 95 t33367 t33454)
(.stop 95 t33367 t33453)))))
(.stop 95 t33375 t33447)))
(.stop 95 t33384 t33423))))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t33379 t33311)
(.stop 127 t33384 t33311))
(.left false 937500000000000000000000000
(.stop 95 t33379 t33313)
(.stop 95 t33384 t33313))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t33343 t33307)
(.stop 95 t33343 t33309))
(.right false 875000000000000000000000000
(.stop 127 t33378 t33307)
(.stop 127 t33378 t33309)))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33427 t33418)
(.stop 127 t33427 t33417))
(.right true 318750000000000000000000000
(.stop 127 t33427 t33420)
(.stop 127 t33427 t33419)))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33430 t33418)
(.stop 127 t33430 t33417))
(.right true 318750000000000000000000000
(.stop 127 t33430 t33420)
(.stop 127 t33430 t33419))))))))))

theorem tree11_ok : Route.test 92 359 63941603937671 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t33281 t33455)
(.right true 412812500000000000000000000
(.stop 63 t33281 t33456)
(.stop 63 t33281 t33457)))
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33284 t33458)
(.stop 63 t33284 t33459))
(.right true 412812500000000000000000000
(.stop 63 t33285 t33458)
(.stop 95 t33285 t33459)))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33284 t33456)
(.stop 95 t33284 t33457))
(.right true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t33285 t33460)
(.stop 63 t33285 t33461))
(.right true 503828125000000000000000000
(.stop 63 t33285 t33462)
(.stop 63 t33285 t33463))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33281 t33464)
(.stop 63 t33281 t33465))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33466 t33467)
(.stop 47 t33466 t33468))
(.right true 795078125000000000000000000
(.stop 47 t33466 t33469)
(.stop 47 t33466 t33470))))
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33281 t33471)
(.stop 47 t33281 t33472))
(.right false 125000000000000000000000000
(.stop 47 t33466 t33471)
(.stop 47 t33466 t33472)))))
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33281 t33473)
(.left false 125000000000000000000000000
(.stop 63 t33288 t33474)
(.stop 95 t33290 t33474)))
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33288 t33475)
(.stop 63 t33290 t33475))
(.left false 125000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33288 t33476)
(.stop 63 t33288 t33477))
(.right true 503828125000000000000000000
(.stop 63 t33290 t33476)
(.stop 63 t33290 t33477)))))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33284 t33473)
(.right false 312500000000000000000000000
(.stop 63 t33284 t33478)
(.stop 95 t33284 t33479)))
(.right true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33285 t33480)
(.stop 95 t33285 t33481))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33285 t33482)
(.stop 63 t33285 t33483))
(.right true 503828125000000000000000000
(.stop 63 t33285 t33484)
(.stop 63 t33285 t33485)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33284 t33475)
(.right true 503828125000000000000000000
(.stop 95 t33284 t33476)
(.right false 437500000000000000000000000
(.stop 63 t33284 t33486)
(.stop 63 t33284 t33487))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33475)
(.stop 95 t33286 t33475))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33476)
(.stop 95 t33286 t33476))
(.right false 437500000000000000000000000
(.stop 63 t33285 t33486)
(.stop 95 t33285 t33487)))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t33281 t33488)
(.stop 47 t33281 t33489))
(.right true 795078125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t33284 t33488)
(.stop 47 t33285 t33488))
(.stop 63 t33466 t33489)))
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33288 t33490)
(.stop 63 t33290 t33490))
(.right false 437500000000000000000000000
(.stop 47 t33281 t33491)
(.stop 47 t33281 t33492)))
(.right true 795078125000000000000000000
(.left false 375000000000000000000000000
(.right false 437500000000000000000000000
(.stop 47 t33284 t33493)
(.stop 63 t33284 t33494))
(.right false 437500000000000000000000000
(.stop 63 t33285 t33493)
(.stop 63 t33285 t33494)))
(.left false 375000000000000000000000000
(.stop 63 t33284 t33495)
(.right false 437500000000000000000000000
(.stop 47 t33285 t33491)
(.stop 47 t33285 t33492))))))
(.right false 375000000000000000000000000
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33281 t33496)
(.stop 31 t33281 t33497))
(.right true 1231953125000000000000000000
(.stop 47 t33466 t33496)
(.stop 31 t33466 t33497)))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33281 t33498)
(.stop 31 t33281 t33499))
(.right true 1231953125000000000000000000
(.stop 47 t33466 t33498)
(.stop 31 t33466 t33499)))))))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33316 t33458)
(.stop 95 t33315 t33458))
(.right true 503828125000000000000000000
(.stop 95 t33500 t33501)
(.stop 63 t33500 t33502)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33321 t33458)
(.right false 62500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t33319 t33503)
(.stop 95 t33320 t33503))
(.left false 687500000000000000000000000
(.stop 63 t33319 t33504)
(.stop 95 t33320 t33504))))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33321 t33501)
(.stop 95 t33322 t33501))
(.stop 63 t33505 t33502))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33316 t33456)
(.right false 187500000000000000000000000
(.stop 63 t33315 t33460)
(.stop 95 t33315 t33461)))
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t33500 t33506)
(.stop 95 t33500 t33507))
(.stop 63 t33500 t33463)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33321 t33456)
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t33319 t33460)
(.stop 95 t33320 t33460))
(.left false 687500000000000000000000000
(.stop 95 t33319 t33461)
(.stop 95 t33320 t33461))))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33321 t33462)
(.right false 187500000000000000000000000
(.stop 63 t33322 t33506)
(.stop 63 t33322 t33507)))
(.right false 187500000000000000000000000
(.stop 63 t33505 t33508)
(.stop 63 t33505 t33509))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t33500 t33464)
(.stop 63 t33505 t33464))
(.left false 625000000000000000000000000
(.stop 95 t33500 t33465)
(.right true 795078125000000000000000000
(.stop 47 t33505 t33469)
(.stop 47 t33505 t33470))))
(.right false 125000000000000000000000000
(.stop 47 t33510 t33471)
(.right true 1231953125000000000000000000
(.stop 47 t33510 t33511)
(.stop 31 t33510 t33512)))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33343 t33458)
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t33335 t33503)
(.stop 95 t33335 t33504))
(.right false 62500000000000000000000000
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33340 t33513)
(.stop 95 t33340 t33514))
(.right true 358203125000000000000000000
(.stop 95 t33340 t33515)
(.stop 95 t33340 t33516)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33340 t33517)
(.stop 95 t33340 t33518))
(.stop 95 t33340 t33519)))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33343 t33501)
(.stop 63 t33343 t33502))
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t33335 t33501)
(.stop 95 t33340 t33501))
(.stop 63 t33427 t33502))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33343 t33456)
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33335 t33460)
(.right false 156250000000000000000000000
(.stop 95 t33340 t33520)
(.stop 95 t33340 t33521)))
(.left false 812500000000000000000000000
(.stop 95 t33335 t33461)
(.stop 95 t33340 t33461))))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33343 t33462)
(.right false 187500000000000000000000000
(.stop 95 t33427 t33506)
(.stop 95 t33427 t33507)))
(.left true 255000000000000000000000000
(.stop 63 t33343 t33463)
(.stop 63 t33427 t33463)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t33388 t33458)
(.stop 63 t33387 t33458))
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left false 906250000000000000000000000
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33352 t33513)
(.stop 95 t33352 t33514))
(.right true 358203125000000000000000000
(.stop 95 t33352 t33515)
(.stop 95 t33352 t33516)))
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t33355 t33513)
(.stop 95 t33355 t33514))
(.right true 358203125000000000000000000
(.stop 95 t33355 t33515)
(.stop 95 t33355 t33516))))
(.right false 93750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t33352 t33522)
(.right true 358203125000000000000000000
(.stop 95 t33355 t33517)
(.stop 95 t33355 t33518)))
(.left false 906250000000000000000000000
(.stop 95 t33352 t33519)
(.stop 95 t33355 t33519))))
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33365 t33513)
(.stop 95 t33364 t33513))
(.stop 95 t33371 t33514))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33365 t33515)
(.stop 95 t33364 t33515))
(.stop 95 t33371 t33516)))
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t33368 t33513)
(.left false 984375000000000000000000000
(.stop 95 t33366 t33513)
(.stop 95 t33367 t33513)))
(.stop 95 t33375 t33514))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t33368 t33515)
(.stop 95 t33374 t33515))
(.stop 95 t33375 t33516))))
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33371 t33517)
(.stop 95 t33371 t33518))
(.right true 358203125000000000000000000
(.stop 95 t33371 t33523)
(.stop 95 t33371 t33524)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33375 t33517)
(.stop 95 t33375 t33518))
(.right true 358203125000000000000000000
(.stop 95 t33375 t33523)
(.stop 95 t33375 t33524)))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33378 t33501)
(.stop 63 t33378 t33502))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t33379 t33525)
(.stop 63 t33379 t33526))
(.right false 62500000000000000000000000
(.stop 63 t33384 t33525)
(.stop 63 t33384 t33526)))
(.stop 63 t33430 t33502))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33456)
(.stop 95 t33387 t33456))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right false 156250000000000000000000000
(.stop 127 t33379 t33520)
(.stop 95 t33379 t33521))
(.right false 156250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t33371 t33520)
(.stop 95 t33375 t33520))
(.stop 95 t33384 t33521)))
(.left false 937500000000000000000000000
(.stop 127 t33379 t33461)
(.stop 159 t33384 t33461))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t33378 t33506)
(.stop 63 t33378 t33507))
(.stop 63 t33378 t33463))
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33379 t33506)
(.stop 63 t33384 t33506))
(.stop 63 t33430 t33508))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33379 t33507)
(.stop 95 t33384 t33507))
(.stop 63 t33430 t33509)))))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33527 t33467)
(.stop 47 t33527 t33468))
(.right true 795078125000000000000000000
(.stop 47 t33527 t33469)
(.stop 47 t33527 t33470)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33528 t33467)
(.stop 47 t33528 t33468))
(.right true 795078125000000000000000000
(.stop 63 t33528 t33469)
(.stop 47 t33528 t33470))))
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33527 t33471)
(.stop 47 t33527 t33472))
(.right false 125000000000000000000000000
(.stop 47 t33528 t33471)
(.stop 47 t33528 t33472))))))
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33473)
(.right false 312500000000000000000000000
(.stop 95 t33315 t33480)
(.stop 95 t33315 t33481)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33500 t33482)
(.stop 63 t33500 t33483))
(.right true 503828125000000000000000000
(.stop 191 t33500 t33484)
(.stop 63 t33500 t33485))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33321 t33473)
(.right false 312500000000000000000000000
(.stop 127 t33322 t33480)
(.stop 95 t33322 t33481)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33321 t33482)
(.stop 95 t33322 t33482))
(.stop 63 t33505 t33483))
(.left true 255000000000000000000000000
(.stop 95 t33321 t33479)
(.right true 503828125000000000000000000
(.stop 95 t33322 t33484)
(.stop 63 t33322 t33485))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33475)
(.right false 437500000000000000000000000
(.stop 95 t33315 t33529)
(.stop 95 t33315 t33530)))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33476)
(.stop 127 t33315 t33476))
(.right false 437500000000000000000000000
(.stop 63 t33500 t33486)
(.left true 255000000000000000000000000
(.stop 63 t33316 t33487)
(.stop 63 t33315 t33487)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 127 t33321 t33475)
(.right false 437500000000000000000000000
(.stop 95 t33322 t33529)
(.stop 95 t33322 t33530)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33321 t33476)
(.right false 437500000000000000000000000
(.stop 63 t33321 t33486)
(.stop 95 t33321 t33487)))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33322 t33531)
(.stop 95 t33322 t33532))
(.stop 95 t33322 t33477))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t33500 t33488)
(.stop 47 t33500 t33489))
(.right true 795078125000000000000000000
(.stop 63 t33505 t33488)
(.stop 47 t33505 t33489)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t33500 t33493)
(.stop 95 t33500 t33494))
(.right false 437500000000000000000000000
(.stop 47 t33500 t33491)
(.stop 63 t33500 t33492)))
(.right true 795078125000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t33505 t33493)
(.left true 255000000000000000000000000
(.stop 63 t33321 t33494)
(.stop 63 t33322 t33494)))
(.right false 437500000000000000000000000
(.stop 47 t33505 t33491)
(.stop 63 t33505 t33492)))))
(.right false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33510 t33496)
(.stop 31 t33510 t33497))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t33500 t33498)
(.stop 47 t33505 t33498))
(.stop 47 t33510 t33499)))))
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33343 t33480)
(.stop 95 t33343 t33481))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33335 t33480)
(.stop 95 t33340 t33480))
(.stop 127 t33427 t33481)))
(.right false 312500000000000000000000000
(.left true 255000000000000000000000000
(.stop 127 t33343 t33478)
(.right true 503828125000000000000000000
(.stop 95 t33427 t33482)
(.stop 63 t33427 t33483)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33343 t33484)
(.stop 63 t33343 t33485))
(.right true 503828125000000000000000000
(.stop 95 t33427 t33484)
(.stop 63 t33427 t33485)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33473)
(.stop 95 t33387 t33473))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33379 t33480)
(.stop 95 t33384 t33480))
(.left false 937500000000000000000000000
(.stop 95 t33379 t33481)
(.stop 95 t33384 t33481))))
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33378 t33482)
(.stop 63 t33378 t33483))
(.right true 503828125000000000000000000
(.stop 95 t33378 t33484)
(.stop 63 t33378 t33485)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33379 t33482)
(.stop 95 t33384 t33482))
(.stop 63 t33430 t33483))
(.right true 503828125000000000000000000
(.stop 95 t33430 t33484)
(.stop 63 t33430 t33485))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33351 t33475)
(.stop 95 t33350 t33475))
(.right false 437500000000000000000000000
(.stop 127 t33427 t33529)
(.stop 95 t33427 t33530)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33351 t33476)
(.stop 95 t33350 t33476))
(.right false 437500000000000000000000000
(.stop 63 t33343 t33486)
(.stop 95 t33343 t33487)))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33427 t33531)
(.stop 95 t33427 t33532))
(.stop 127 t33427 t33477))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33475)
(.stop 95 t33387 t33475))
(.right false 437500000000000000000000000
(.stop 127 t33430 t33529)
(.stop 127 t33430 t33530)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33476)
(.stop 95 t33387 t33476))
(.right false 437500000000000000000000000
(.stop 95 t33378 t33486)
(.left true 148750000000000000000000000
(.stop 63 t33388 t33487)
(.stop 63 t33387 t33487))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33430 t33531)
(.stop 95 t33430 t33532))
(.right false 437500000000000000000000000
(.stop 63 t33430 t33486)
(.stop 95 t33430 t33487)))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 47 t33527 t33533)
(.stop 63 t33527 t33534))
(.stop 47 t33527 t33489))
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t33528 t33533)
(.stop 95 t33528 t33534))
(.right false 312500000000000000000000000
(.stop 47 t33528 t33535)
(.stop 47 t33528 t33536))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33527 t33493)
(.left true 255000000000000000000000000
(.stop 95 t33343 t33494)
(.stop 63 t33427 t33494)))
(.right false 437500000000000000000000000
(.stop 63 t33527 t33491)
(.left true 255000000000000000000000000
(.stop 63 t33343 t33492)
(.stop 47 t33427 t33492))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t33378 t33493)
(.left true 148750000000000000000000000
(.stop 63 t33388 t33494)
(.stop 63 t33387 t33494)))
(.stop 63 t33430 t33490))
(.right false 437500000000000000000000000
(.stop 95 t33528 t33491)
(.left true 255000000000000000000000000
(.stop 95 t33378 t33492)
(.stop 47 t33430 t33492))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33527 t33496)
(.stop 31 t33527 t33497))
(.right true 1231953125000000000000000000
(.stop 47 t33528 t33496)
(.stop 31 t33528 t33497)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33527 t33498)
(.stop 31 t33527 t33499))
(.right true 1231953125000000000000000000
(.right false 437500000000000000000000000
(.stop 47 t33528 t33537)
(.stop 47 t33528 t33538))
(.stop 47 t33528 t33499)))))))))
(.left false 500000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 125000000000000000000000000
(.stop 31 t33539 t33540)
(.stop 31 t33539 t33541))
(.stop 31 t33539 t33542))
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t33539 t33543)
(.right true 1814453125000000000000000000
(.stop 31 t33539 t33544)
(.stop 23 t33539 t33545)))
(.right false 375000000000000000000000000
(.stop 23 t33539 t33546)
(.stop 23 t33539 t33547))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t33539 t33548)
(.stop 23 t33539 t33549))
(.right true 3907812500000000000000000000
(.stop 23 t33539 t33550)
(.stop 23 t33539 t33551))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 125000000000000000000000000
(.stop 31 t33510 t33540)
(.stop 31 t33510 t33541))
(.stop 23 t33510 t33542))
(.right true 2160312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33527 t33552)
(.stop 47 t33528 t33552))
(.stop 31 t33553 t33542)))
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t33510 t33543)
(.stop 47 t33510 t33554))
(.right false 375000000000000000000000000
(.stop 23 t33510 t33546)
(.stop 23 t33510 t33547)))
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t33527 t33543)
(.stop 31 t33528 t33543))
(.left false 875000000000000000000000000
(.stop 31 t33527 t33554)
(.stop 31 t33528 t33554)))
(.right false 375000000000000000000000000
(.stop 23 t33553 t33546)
(.stop 23 t33553 t33547)))))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t33510 t33548)
(.stop 15 t33510 t33549))
(.right true 3907812500000000000000000000
(.stop 23 t33553 t33548)
(.stop 23 t33553 t33549)))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t33510 t33550)
(.right false 375000000000000000000000000
(.stop 23 t33553 t33555)
(.stop 23 t33553 t33556)))
(.left false 750000000000000000000000000
(.stop 23 t33510 t33551)
(.stop 23 t33553 t33551)))))))
(.right false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33288 t33557)
(.stop 95 t33290 t33557))
(.left false 125000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33288 t33558)
(.right false 562500000000000000000000000
(.stop 63 t33288 t33559)
(.stop 63 t33288 t33560)))
(.right true 503828125000000000000000000
(.stop 95 t33290 t33558)
(.right false 562500000000000000000000000
(.stop 63 t33290 t33559)
(.stop 95 t33290 t33560)))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33288 t33561)
(.right true 503828125000000000000000000
(.stop 95 t33288 t33562)
(.right false 687500000000000000000000000
(.stop 95 t33288 t33563)
(.stop 95 t33288 t33564))))
(.right true 412812500000000000000000000
(.stop 95 t33290 t33561)
(.right true 503828125000000000000000000
(.stop 95 t33290 t33562)
(.right false 687500000000000000000000000
(.stop 95 t33290 t33563)
(.left false 187500000000000000000000000
(.stop 95 t33565 t33564)
(.stop 95 t33566 t33564)))))))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33302 t33557)
(.stop 95 t33301 t33557))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33302 t33558)
(.stop 95 t33301 t33558))
(.right false 562500000000000000000000000
(.stop 95 t33284 t33559)
(.left true 255000000000000000000000000
(.stop 95 t33302 t33560)
(.stop 63 t33301 t33560)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33557)
(.stop 95 t33286 t33557))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33287 t33558)
(.right false 562500000000000000000000000
(.stop 95 t33287 t33559)
(.stop 95 t33287 t33560)))
(.right true 503828125000000000000000000
(.stop 95 t33286 t33558)
(.stop 95 t33286 t33567)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33302 t33561)
(.stop 95 t33301 t33561))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33302 t33562)
(.stop 95 t33301 t33562))
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.stop 127 t33302 t33563)
(.stop 95 t33301 t33563))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33564)
(.stop 95 t33568 t33564))
(.stop 95 t33301 t33564)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33561)
(.stop 95 t33286 t33561))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33287 t33562)
(.right false 687500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33563)
(.stop 95 t33571 t33563))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33564)
(.stop 95 t33571 t33564))))
(.right true 503828125000000000000000000
(.stop 95 t33286 t33562)
(.stop 95 t33286 t33570)))))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t33288 t33573)
(.stop 63 t33288 t33574))
(.right false 562500000000000000000000000
(.stop 63 t33290 t33573)
(.stop 95 t33290 t33574)))
(.right false 562500000000000000000000000
(.stop 63 t33281 t33575)
(.left false 125000000000000000000000000
(.stop 63 t33288 t33576)
(.stop 63 t33290 t33576))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t33284 t33573)
(.right true 708613281250000000000000000
(.stop 95 t33284 t33577)
(.stop 63 t33284 t33578)))
(.right false 562500000000000000000000000
(.stop 63 t33284 t33575)
(.stop 95 t33284 t33576)))
(.right true 795078125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t33285 t33573)
(.left true 255000000000000000000000000
(.stop 95 t33287 t33574)
(.stop 63 t33286 t33574)))
(.right false 562500000000000000000000000
(.stop 63 t33285 t33575)
(.right true 890644531250000000000000000
(.stop 63 t33285 t33579)
(.stop 47 t33285 t33580))))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 562500000000000000000000000
(.stop 47 t33281 t33581)
(.stop 47 t33281 t33582))
(.stop 47 t33281 t33583))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t33284 t33584)
(.stop 95 t33285 t33584))
(.stop 47 t33466 t33583))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t33288 t33585)
(.stop 127 t33288 t33586))
(.right false 687500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33290 t33587)
(.stop 63 t33290 t33588))
(.right true 708613281250000000000000000
(.stop 95 t33290 t33589)
(.stop 95 t33290 t33590))))
(.right false 687500000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t33288 t33591)
(.right true 890644531250000000000000000
(.stop 63 t33290 t33592)
(.stop 63 t33290 t33593)))
(.left false 125000000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t33288 t33594)
(.stop 63 t33288 t33595))
(.right true 890644531250000000000000000
(.stop 95 t33290 t33594)
(.stop 63 t33290 t33595)))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33302 t33587)
(.stop 95 t33302 t33588))
(.stop 63 t33301 t33585))
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33302 t33589)
(.stop 95 t33302 t33590))
(.stop 95 t33301 t33586)))
(.right false 687500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33284 t33592)
(.stop 63 t33284 t33593))
(.right true 890644531250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33302 t33594)
(.stop 63 t33301 t33594))
(.stop 63 t33284 t33595))))
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33287 t33587)
(.stop 95 t33287 t33588))
(.stop 63 t33286 t33585))
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33589)
(.stop 63 t33571 t33589))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33590)
(.stop 63 t33571 t33590)))
(.stop 63 t33286 t33586)))
(.right false 687500000000000000000000000
(.right true 890644531250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33592)
(.stop 47 t33286 t33592))
(.stop 63 t33285 t33593))
(.right true 890644531250000000000000000
(.left true 255000000000000000000000000
(.stop 127 t33287 t33594)
(.stop 47 t33286 t33594))
(.stop 127 t33285 t33595))))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t33281 t33596)
(.left false 125000000000000000000000000
(.stop 63 t33288 t33597)
(.stop 63 t33290 t33597)))
(.stop 47 t33281 t33598))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 687500000000000000000000000
(.stop 47 t33284 t33596)
(.stop 63 t33284 t33597))
(.right false 687500000000000000000000000
(.stop 63 t33285 t33596)
(.stop 95 t33285 t33597)))
(.right false 687500000000000000000000000
(.stop 47 t33466 t33599)
(.stop 47 t33466 t33600)))))))
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33557)
(.stop 127 t33315 t33557))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33558)
(.stop 95 t33601 t33558))
(.right false 562500000000000000000000000
(.stop 95 t33316 t33559)
(.left true 148750000000000000000000000
(.stop 95 t33602 t33560)
(.stop 63 t33601 t33560))))
(.right true 503828125000000000000000000
(.stop 127 t33315 t33558)
(.stop 95 t33315 t33567))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 127 t33321 t33557)
(.right false 562500000000000000000000000
(.stop 95 t33322 t33603)
(.stop 95 t33322 t33604)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33606 t33558)
(.stop 95 t33605 t33558))
(.right false 562500000000000000000000000
(.stop 127 t33321 t33559)
(.left true 148750000000000000000000000
(.stop 95 t33606 t33560)
(.stop 63 t33605 t33560))))
(.right true 503828125000000000000000000
(.stop 127 t33322 t33558)
(.stop 95 t33322 t33567)))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33316 t33561)
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33562)
(.stop 95 t33601 t33562))
(.right false 687500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33563)
(.stop 95 t33601 t33563))
(.left true 148750000000000000000000000
(.stop 95 t33602 t33564)
(.stop 95 t33601 t33564)))))
(.right true 412812500000000000000000000
(.stop 127 t33321 t33561)
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33606 t33562)
(.stop 95 t33605 t33562))
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t33606 t33563)
(.stop 95 t33606 t33564))
(.stop 95 t33605 t33570)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33315 t33561)
(.right true 503828125000000000000000000
(.stop 95 t33315 t33562)
(.stop 95 t33315 t33570)))
(.right true 412812500000000000000000000
(.stop 127 t33322 t33561)
(.right true 503828125000000000000000000
(.stop 95 t33322 t33562)
(.stop 95 t33322 t33570))))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 562500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33573)
(.stop 63 t33315 t33573))
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33316 t33577)
(.stop 95 t33316 t33578))
(.stop 63 t33315 t33574)))
(.right false 562500000000000000000000000
(.stop 95 t33500 t33575)
(.left true 255000000000000000000000000
(.stop 127 t33316 t33576)
(.stop 47 t33315 t33576))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33321 t33573)
(.left true 148750000000000000000000000
(.stop 95 t33606 t33574)
(.stop 63 t33605 t33574)))
(.stop 63 t33322 t33607))
(.right false 562500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33321 t33575)
(.stop 47 t33322 t33575))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33321 t33579)
(.stop 63 t33321 t33580))
(.stop 47 t33322 t33576)))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 562500000000000000000000000
(.stop 47 t33500 t33581)
(.stop 47 t33500 t33582))
(.right false 562500000000000000000000000
(.stop 47 t33505 t33581)
(.stop 63 t33505 t33582)))
(.left false 625000000000000000000000000
(.stop 47 t33500 t33583)
(.stop 47 t33505 t33583))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33585)
(.stop 63 t33601 t33585))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33602 t33589)
(.stop 95 t33602 t33590))
(.stop 63 t33601 t33586)))
(.stop 95 t33315 t33608))
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33316 t33592)
(.stop 63 t33316 t33593))
(.stop 47 t33315 t33591))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33594)
(.stop 63 t33601 t33594))
(.stop 95 t33316 t33595))
(.stop 47 t33315 t33609))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33606 t33585)
(.stop 63 t33605 t33585))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33606 t33589)
(.stop 95 t33606 t33590))
(.stop 63 t33605 t33586)))
(.stop 95 t33322 t33608))
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33606 t33592)
(.stop 47 t33605 t33592))
(.stop 63 t33321 t33593))
(.stop 47 t33322 t33591))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33606 t33594)
(.stop 47 t33605 t33594))
(.stop 95 t33321 t33595))
(.stop 47 t33322 t33609)))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t33500 t33596)
(.right true 1109082031250000000000000000
(.stop 63 t33500 t33610)
(.stop 47 t33500 t33611)))
(.right false 687500000000000000000000000
(.stop 127 t33505 t33596)
(.right true 1109082031250000000000000000
(.stop 95 t33505 t33610)
(.stop 47 t33505 t33611))))
(.left false 625000000000000000000000000
(.stop 47 t33500 t33598)
(.stop 63 t33505 t33598))))))
(.right true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33343 t33557)
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33351 t33558)
(.stop 95 t33350 t33558))
(.left true 148750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33351 t33559)
(.stop 95 t33351 t33560))
(.stop 95 t33350 t33567))))
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33427 t33603)
(.stop 95 t33427 t33604))
(.right true 503828125000000000000000000
(.stop 127 t33427 t33558)
(.stop 95 t33427 t33567))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33557)
(.stop 95 t33387 t33557))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33388 t33558)
(.right false 562500000000000000000000000
(.stop 95 t33388 t33559)
(.stop 95 t33388 t33560)))
(.right true 503828125000000000000000000
(.stop 95 t33387 t33558)
(.stop 95 t33387 t33567))))
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t33430 t33603)
(.stop 95 t33430 t33604))
(.right true 503828125000000000000000000
(.stop 127 t33430 t33558)
(.stop 95 t33430 t33567)))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33351 t33561)
(.stop 95 t33350 t33561))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33351 t33562)
(.right false 687500000000000000000000000
(.stop 95 t33351 t33563)
(.stop 127 t33351 t33564)))
(.right true 503828125000000000000000000
(.stop 95 t33350 t33562)
(.stop 95 t33350 t33570))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33561)
(.stop 95 t33387 t33561))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33388 t33562)
(.right false 687500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33563)
(.stop 95 t33613 t33563))
(.left false 937500000000000000000000000
(.stop 95 t33612 t33564)
(.stop 95 t33613 t33564))))
(.right true 503828125000000000000000000
(.stop 95 t33387 t33562)
(.stop 95 t33387 t33570)))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33427 t33561)
(.right true 503828125000000000000000000
(.stop 95 t33427 t33562)
(.stop 95 t33427 t33570)))
(.right true 412812500000000000000000000
(.stop 127 t33430 t33561)
(.right true 503828125000000000000000000
(.stop 95 t33430 t33562)
(.stop 95 t33430 t33570))))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33351 t33573)
(.stop 63 t33350 t33573))
(.left true 148750000000000000000000000
(.stop 95 t33351 t33574)
(.stop 63 t33350 t33574)))
(.stop 63 t33427 t33607))
(.right false 562500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33343 t33575)
(.stop 47 t33427 t33575))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33343 t33579)
(.stop 63 t33343 t33580))
(.stop 47 t33427 t33576))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33573)
(.stop 63 t33387 t33573))
(.left true 148750000000000000000000000
(.stop 127 t33388 t33574)
(.stop 63 t33387 t33574)))
(.stop 63 t33430 t33607))
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33615 t33575)
(.stop 95 t33616 t33575))
(.left false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33615 t33579)
(.stop 63 t33615 t33580))
(.left true 148750000000000000000000000
(.stop 63 t33613 t33576)
(.stop 47 t33617 t33576))))
(.stop 47 t33430 t33614))))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 562500000000000000000000000
(.stop 47 t33527 t33581)
(.stop 95 t33527 t33582))
(.stop 47 t33527 t33583))
(.right true 1231953125000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t33528 t33581)
(.left true 255000000000000000000000000
(.stop 63 t33378 t33582)
(.stop 31 t33430 t33582)))
(.stop 47 t33528 t33583))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33351 t33587)
(.stop 95 t33351 t33588))
(.stop 63 t33350 t33585))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33351 t33589)
(.stop 95 t33351 t33590))
(.stop 63 t33350 t33586)))
(.stop 95 t33427 t33608))
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33351 t33592)
(.stop 47 t33350 t33592))
(.stop 95 t33343 t33593))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33351 t33594)
(.stop 63 t33351 t33595))
(.stop 63 t33350 t33609)))
(.stop 63 t33427 t33618)))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33388 t33587)
(.stop 95 t33388 t33588))
(.right true 708613281250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33589)
(.stop 95 t33613 t33589))
(.left false 937500000000000000000000000
(.stop 95 t33612 t33590)
(.stop 95 t33613 t33590))))
(.stop 95 t33387 t33608))
(.stop 95 t33430 t33608))
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33388 t33592)
(.stop 63 t33388 t33593))
(.stop 47 t33387 t33591))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33594)
(.stop 95 t33613 t33594))
(.stop 95 t33388 t33595))
(.stop 63 t33387 t33609)))
(.stop 47 t33430 t33618))))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t33343 t33596)
(.stop 31 t33427 t33596))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33343 t33610)
(.stop 47 t33343 t33611))
(.stop 47 t33427 t33597)))
(.right false 687500000000000000000000000
(.stop 47 t33527 t33599)
(.stop 47 t33527 t33600)))
(.right true 1231953125000000000000000000
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33378 t33619)
(.stop 47 t33378 t33620))
(.stop 31 t33430 t33596))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t33378 t33610)
(.stop 47 t33378 t33611))
(.stop 31 t33430 t33597)))
(.right false 687500000000000000000000000
(.stop 47 t33528 t33599)
(.stop 47 t33528 t33600)))))))))
(.left false 500000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t33539 t33621)
(.stop 23 t33539 t33622))
(.right true 1814453125000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t33281 t33623)
(.stop 31 t33466 t33623))
(.stop 31 t33539 t33624)))
(.right false 625000000000000000000000000
(.stop 23 t33539 t33625)
(.stop 31 t33539 t33626)))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33539 t33627)
(.stop 23 t33539 t33628))
(.right false 625000000000000000000000000
(.stop 15 t33539 t33629)
(.stop 15 t33539 t33630))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t33510 t33621)
(.stop 23 t33510 t33622))
(.right true 1814453125000000000000000000
(.stop 47 t33510 t33623)
(.stop 23 t33510 t33624)))
(.right false 625000000000000000000000000
(.stop 23 t33510 t33625)
(.stop 23 t33510 t33626)))
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33527 t33631)
(.right true 1814453125000000000000000000
(.stop 31 t33528 t33621)
(.stop 23 t33528 t33622)))
(.left false 875000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t33527 t33623)
(.stop 23 t33527 t33624))
(.right true 1814453125000000000000000000
(.stop 31 t33528 t33623)
(.stop 23 t33528 t33624))))
(.right false 625000000000000000000000000
(.stop 31 t33553 t33625)
(.right true 2542578125000000000000000000
(.stop 23 t33553 t33632)
(.stop 23 t33553 t33633)))))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t33510 t33627)
(.stop 23 t33510 t33628))
(.right false 625000000000000000000000000
(.stop 23 t33553 t33627)
(.stop 23 t33553 t33628)))
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t33510 t33629)
(.stop 15 t33510 t33630))
(.right false 625000000000000000000000000
(.stop 15 t33553 t33629)
(.stop 15 t33553 t33630)))))))
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33288 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33288 t33635)
(.right false 812500000000000000000000000
(.stop 95 t33288 t33636)
(.stop 95 t33288 t33637))))
(.right true 412812500000000000000000000
(.stop 95 t33290 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33290 t33635)
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33636)
(.stop 95 t33566 t33636))
(.left false 187500000000000000000000000
(.stop 95 t33565 t33637)
(.stop 95 t33566 t33637))))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33288 t33638)
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33288 t33639)
(.stop 95 t33288 t33640))
(.right true 503828125000000000000000000
(.stop 63 t33288 t33641)
(.stop 95 t33288 t33642))))
(.right true 412812500000000000000000000
(.stop 95 t33290 t33638)
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33290 t33639)
(.left false 187500000000000000000000000
(.stop 95 t33565 t33640)
(.stop 95 t33566 t33640)))
(.right true 503828125000000000000000000
(.stop 95 t33290 t33641)
(.left false 187500000000000000000000000
(.stop 95 t33565 t33642)
(.stop 95 t33566 t33642)))))))
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33302 t33634)
(.stop 95 t33301 t33634))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33302 t33635)
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33636)
(.stop 95 t33568 t33636))
(.left true 148750000000000000000000000
(.stop 95 t33569 t33637)
(.stop 95 t33568 t33637))))
(.right true 503828125000000000000000000
(.stop 95 t33301 t33635)
(.right false 812500000000000000000000000
(.stop 95 t33301 t33636)
(.stop 95 t33301 t33637)))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33287 t33634)
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33635)
(.stop 95 t33571 t33635))
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33636)
(.stop 95 t33571 t33636))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33637)
(.stop 95 t33571 t33637)))))
(.right true 412812500000000000000000000
(.stop 95 t33286 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33286 t33635)
(.stop 127 t33286 t33643)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33302 t33638)
(.stop 95 t33301 t33638))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33302 t33639)
(.left true 148750000000000000000000000
(.stop 95 t33569 t33640)
(.stop 95 t33568 t33640)))
(.right true 503828125000000000000000000
(.stop 95 t33302 t33641)
(.left true 148750000000000000000000000
(.stop 95 t33569 t33642)
(.stop 95 t33568 t33642))))
(.right true 503828125000000000000000000
(.stop 95 t33301 t33644)
(.right false 937500000000000000000000000
(.stop 95 t33301 t33640)
(.stop 95 t33301 t33642)))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33287 t33638)
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33644)
(.stop 95 t33571 t33644))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33640)
(.stop 95 t33571 t33640))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33642)
(.stop 95 t33571 t33642)))))
(.right true 412812500000000000000000000
(.stop 95 t33286 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33286 t33644)
(.stop 127 t33286 t33645)))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33288 t33646)
(.stop 95 t33288 t33647))
(.right true 708613281250000000000000000
(.stop 95 t33288 t33648)
(.stop 95 t33288 t33649)))
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33646)
(.stop 95 t33566 t33646))
(.left false 187500000000000000000000000
(.stop 95 t33565 t33647)
(.stop 95 t33566 t33647)))
(.right true 708613281250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33648)
(.stop 95 t33566 t33648))
(.left false 187500000000000000000000000
(.stop 95 t33565 t33649)
(.stop 95 t33566 t33649)))))
(.right false 812500000000000000000000000
(.left false 125000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33288 t33650)
(.stop 63 t33288 t33651))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t33565 t33650)
(.stop 95 t33566 t33650))
(.stop 63 t33290 t33651)))
(.left false 125000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33288 t33652)
(.stop 63 t33288 t33653))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33652)
(.stop 95 t33566 t33652))
(.stop 95 t33290 t33653)))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33646)
(.stop 63 t33568 t33646))
(.left false 312500000000000000000000000
(.stop 95 t33655 t33647)
(.stop 95 t33656 t33647)))
(.stop 95 t33301 t33654))
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33648)
(.stop 95 t33568 t33648))
(.left true 148750000000000000000000000
(.stop 95 t33569 t33649)
(.stop 63 t33568 t33649)))
(.stop 95 t33301 t33657)))
(.right false 812500000000000000000000000
(.right true 890644531250000000000000000
(.left true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t33655 t33650)
(.stop 95 t33656 t33650))
(.stop 63 t33301 t33650))
(.stop 159 t33284 t33651))
(.right true 890644531250000000000000000
(.left true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t33655 t33652)
(.stop 95 t33656 t33652))
(.stop 63 t33301 t33652))
(.left true 255000000000000000000000000
(.stop 95 t33302 t33653)
(.stop 47 t33301 t33653)))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33646)
(.stop 63 t33571 t33646))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33647)
(.stop 63 t33571 t33647)))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33572 t33648)
(.stop 95 t33572 t33649))
(.stop 95 t33571 t33657)))
(.right false 812500000000000000000000000
(.stop 95 t33286 t33654)
(.stop 95 t33286 t33657)))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33650)
(.stop 63 t33571 t33650))
(.stop 95 t33287 t33651))
(.stop 63 t33286 t33658))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33652)
(.stop 63 t33571 t33652))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33653)
(.stop 63 t33571 t33653)))
(.stop 63 t33286 t33659))))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33288 t33660)
(.stop 63 t33290 t33660))
(.left false 125000000000000000000000000
(.stop 95 t33288 t33661)
(.right true 1109082031250000000000000000
(.stop 63 t33290 t33662)
(.stop 47 t33290 t33663))))
(.right false 812500000000000000000000000
(.stop 47 t33281 t33664)
(.stop 47 t33281 t33665)))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 812500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33284 t33666)
(.stop 47 t33284 t33667))
(.right true 1109082031250000000000000000
(.stop 63 t33284 t33662)
(.stop 47 t33284 t33663)))
(.right false 812500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33285 t33666)
(.stop 47 t33285 t33667))
(.right true 1109082031250000000000000000
(.stop 95 t33285 t33662)
(.stop 47 t33285 t33663))))
(.right false 812500000000000000000000000
(.stop 47 t33466 t33664)
(.stop 95 t33466 t33665)))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33288 t33668)
(.stop 95 t33288 t33669))
(.right true 708613281250000000000000000
(.stop 95 t33288 t33670)
(.stop 95 t33288 t33671)))
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33668)
(.stop 95 t33566 t33668))
(.left false 187500000000000000000000000
(.stop 95 t33565 t33669)
(.stop 95 t33566 t33669)))
(.right true 708613281250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33670)
(.stop 95 t33566 t33670))
(.left false 187500000000000000000000000
(.stop 95 t33565 t33671)
(.stop 95 t33566 t33671)))))
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33288 t33672)
(.stop 95 t33288 t33673))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33672)
(.stop 95 t33566 t33672))
(.stop 95 t33290 t33673)))
(.left false 125000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33288 t33674)
(.stop 95 t33288 t33675))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t33565 t33674)
(.stop 95 t33566 t33674))
(.right false 968750000000000000000000000
(.stop 95 t33290 t33676)
(.stop 95 t33290 t33677))))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33668)
(.stop 95 t33568 t33668))
(.left true 148750000000000000000000000
(.stop 95 t33569 t33669)
(.stop 95 t33568 t33669)))
(.stop 95 t33301 t33678))
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33670)
(.stop 95 t33568 t33670))
(.left true 148750000000000000000000000
(.stop 95 t33569 t33671)
(.stop 95 t33568 t33671)))
(.stop 95 t33301 t33679)))
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33672)
(.stop 63 t33568 t33672))
(.stop 63 t33301 t33672))
(.left true 255000000000000000000000000
(.stop 127 t33302 t33673)
(.stop 63 t33301 t33673)))
(.right true 890644531250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33569 t33674)
(.stop 63 t33568 t33674))
(.stop 63 t33301 t33674))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t33302 t33676)
(.stop 95 t33302 t33677))
(.stop 63 t33301 t33675)))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33572 t33668)
(.stop 95 t33572 t33669))
(.stop 95 t33571 t33678))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33572 t33670)
(.stop 95 t33572 t33671))
(.stop 95 t33571 t33679)))
(.right false 937500000000000000000000000
(.stop 95 t33286 t33678)
(.stop 95 t33286 t33679)))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33672)
(.stop 63 t33571 t33672))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33673)
(.stop 63 t33571 t33673)))
(.stop 63 t33286 t33680))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33572 t33674)
(.stop 63 t33571 t33674))
(.left true 148750000000000000000000000
(.stop 95 t33572 t33675)
(.stop 63 t33571 t33675)))
(.stop 63 t33286 t33681))))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33288 t33682)
(.stop 47 t33288 t33683))
(.right true 1109082031250000000000000000
(.stop 63 t33290 t33682)
(.stop 47 t33290 t33683)))
(.left false 125000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33288 t33684)
(.stop 47 t33288 t33685))
(.right true 1109082031250000000000000000
(.stop 63 t33290 t33684)
(.stop 63 t33290 t33685))))
(.right false 937500000000000000000000000
(.stop 47 t33281 t33686)
(.stop 63 t33281 t33687)))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t33284 t33682)
(.stop 47 t33284 t33683))
(.right true 1109082031250000000000000000
(.stop 127 t33284 t33684)
(.stop 63 t33284 t33685)))
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33682)
(.stop 47 t33286 t33682))
(.stop 63 t33285 t33683))
(.right true 1109082031250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33287 t33684)
(.stop 47 t33286 t33684))
(.stop 63 t33285 t33685))))
(.right false 937500000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t33284 t33686)
(.stop 47 t33285 t33686))
(.left false 375000000000000000000000000
(.stop 47 t33284 t33687)
(.stop 63 t33285 t33687))))))))
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33316 t33634)
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33635)
(.stop 95 t33601 t33635))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t33602 t33636)
(.stop 95 t33602 t33637))
(.stop 95 t33601 t33643))))
(.right true 412812500000000000000000000
(.stop 127 t33321 t33634)
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33606 t33635)
(.right false 812500000000000000000000000
(.stop 95 t33606 t33636)
(.stop 95 t33606 t33637)))
(.right true 503828125000000000000000000
(.stop 95 t33605 t33635)
(.stop 95 t33605 t33643)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33315 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33315 t33635)
(.stop 95 t33315 t33643)))
(.right true 412812500000000000000000000
(.stop 127 t33322 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33322 t33635)
(.stop 95 t33322 t33643)))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33316 t33638)
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33602 t33639)
(.stop 95 t33602 t33640))
(.right true 503828125000000000000000000
(.stop 95 t33602 t33641)
(.stop 95 t33602 t33642)))
(.right true 503828125000000000000000000
(.stop 95 t33601 t33644)
(.stop 95 t33601 t33645))))
(.right true 412812500000000000000000000
(.stop 127 t33321 t33638)
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33606 t33639)
(.stop 95 t33606 t33640))
(.right true 503828125000000000000000000
(.stop 95 t33606 t33641)
(.stop 95 t33606 t33642)))
(.stop 191 t33605 t33688))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33315 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33315 t33644)
(.stop 95 t33315 t33645)))
(.right true 412812500000000000000000000
(.stop 127 t33322 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33322 t33644)
(.stop 95 t33322 t33645))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33602 t33646)
(.stop 95 t33602 t33647))
(.stop 95 t33601 t33654))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33602 t33648)
(.stop 95 t33602 t33649))
(.stop 95 t33601 t33657)))
(.stop 95 t33315 t33689))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33650)
(.stop 63 t33601 t33650))
(.stop 159 t33316 t33651))
(.stop 63 t33315 t33658))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33652)
(.stop 63 t33601 t33652))
(.left true 148750000000000000000000000
(.stop 95 t33602 t33653)
(.stop 47 t33601 t33653)))
(.stop 63 t33315 t33659))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33606 t33646)
(.stop 95 t33606 t33647))
(.stop 63 t33605 t33654))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33606 t33648)
(.stop 127 t33606 t33649))
(.stop 95 t33605 t33657)))
(.stop 95 t33322 t33689))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33606 t33650)
(.stop 63 t33605 t33650))
(.left true 148750000000000000000000000
(.stop 95 t33606 t33651)
(.stop 47 t33605 t33651)))
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 127 t33606 t33652)
(.stop 63 t33605 t33652))
(.left true 148750000000000000000000000
(.stop 95 t33606 t33653)
(.stop 47 t33605 t33653))))
(.stop 63 t33322 t33690))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t33500 t33666)
(.stop 47 t33500 t33667))
(.right true 1109082031250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33316 t33662)
(.stop 47 t33315 t33662))
(.stop 63 t33500 t33663)))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33321 t33666)
(.stop 47 t33321 t33667))
(.stop 47 t33322 t33660))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t33321 t33662)
(.stop 63 t33321 t33663))
(.stop 47 t33322 t33661))))
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t33500 t33664)
(.stop 47 t33500 t33665))
(.right false 812500000000000000000000000
(.stop 47 t33505 t33664)
(.stop 47 t33505 t33665)))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33602 t33668)
(.stop 95 t33602 t33669))
(.stop 95 t33601 t33678))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33602 t33670)
(.stop 95 t33602 t33671))
(.stop 95 t33601 t33679)))
(.stop 95 t33315 t33691))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33672)
(.stop 63 t33601 t33672))
(.left true 148750000000000000000000000
(.stop 95 t33602 t33673)
(.stop 63 t33601 t33673)))
(.stop 63 t33315 t33680))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33602 t33674)
(.stop 63 t33601 t33674))
(.left true 148750000000000000000000000
(.stop 95 t33602 t33675)
(.stop 63 t33601 t33675)))
(.stop 63 t33315 t33681))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33606 t33668)
(.stop 127 t33606 t33669))
(.stop 95 t33605 t33678))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33606 t33670)
(.stop 127 t33606 t33671))
(.stop 95 t33605 t33679)))
(.stop 95 t33322 t33691))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t33606 t33693)
(.stop 95 t33606 t33694))
(.stop 95 t33606 t33673))
(.stop 63 t33605 t33680))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t33606 t33695)
(.stop 95 t33606 t33696))
(.stop 95 t33606 t33675))
(.stop 63 t33605 t33681)))
(.stop 95 t33322 t33692))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t33316 t33682)
(.stop 63 t33316 t33683))
(.stop 47 t33315 t33697))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 127 t33316 t33684)
(.stop 63 t33316 t33685))
(.stop 47 t33315 t33698)))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 127 t33321 t33682)
(.stop 63 t33321 t33683))
(.stop 47 t33322 t33697))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33606 t33684)
(.stop 47 t33605 t33684))
(.stop 63 t33321 t33685))
(.stop 47 t33322 t33698))))
(.right false 937500000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t33500 t33686)
(.stop 63 t33505 t33686))
(.left false 625000000000000000000000000
(.stop 63 t33500 t33687)
(.right true 1363925781250000000000000000
(.stop 63 t33505 t33699)
(.stop 47 t33505 t33700))))))))
(.right true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33351 t33634)
(.stop 95 t33350 t33634))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33351 t33635)
(.right false 812500000000000000000000000
(.stop 127 t33351 t33636)
(.stop 159 t33351 t33637)))
(.stop 159 t33350 t33701)))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33634)
(.stop 95 t33387 t33634))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33388 t33635)
(.right false 812500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33636)
(.stop 95 t33613 t33636))
(.left true 79687500000000000000000000
(.stop 95 t33703 t33637)
(.stop 95 t33702 t33637))))
(.stop 127 t33387 t33701))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33427 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33427 t33635)
(.stop 95 t33427 t33643)))
(.right true 412812500000000000000000000
(.stop 95 t33430 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33430 t33635)
(.stop 95 t33430 t33643)))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33351 t33638)
(.stop 95 t33350 t33638))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33351 t33639)
(.stop 127 t33351 t33640))
(.right true 503828125000000000000000000
(.stop 95 t33351 t33641)
(.stop 95 t33351 t33642)))
(.stop 127 t33350 t33688)))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33388 t33638)
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33388 t33639)
(.left true 79687500000000000000000000
(.stop 95 t33703 t33640)
(.stop 95 t33702 t33640)))
(.right true 503828125000000000000000000
(.stop 95 t33388 t33641)
(.left true 79687500000000000000000000
(.stop 95 t33703 t33642)
(.stop 63 t33702 t33642)))))
(.right true 412812500000000000000000000
(.stop 95 t33387 t33638)
(.stop 127 t33387 t33688))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33427 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33427 t33644)
(.stop 95 t33427 t33645)))
(.right true 412812500000000000000000000
(.stop 95 t33430 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33430 t33644)
(.stop 95 t33430 t33645))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 127 t33351 t33646)
(.left false 812500000000000000000000000
(.stop 95 t33704 t33647)
(.stop 95 t33705 t33647)))
(.stop 63 t33350 t33654))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t33707 t33648)
(.stop 63 t33706 t33648))
(.left false 812500000000000000000000000
(.stop 95 t33704 t33649)
(.stop 95 t33705 t33649)))
(.stop 63 t33350 t33657)))
(.stop 95 t33427 t33689))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33704 t33650)
(.stop 95 t33705 t33650))
(.stop 95 t33351 t33651))
(.stop 63 t33350 t33658))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33704 t33652)
(.stop 95 t33705 t33652))
(.stop 95 t33351 t33653))
(.stop 63 t33350 t33659)))
(.stop 63 t33427 t33690)))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33646)
(.stop 95 t33613 t33646))
(.left false 937500000000000000000000000
(.stop 95 t33612 t33647)
(.stop 95 t33613 t33647)))
(.right true 708613281250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33648)
(.stop 95 t33613 t33648))
(.left false 937500000000000000000000000
(.stop 95 t33612 t33649)
(.stop 127 t33613 t33649))))
(.stop 95 t33387 t33689))
(.stop 95 t33430 t33689))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33650)
(.stop 95 t33613 t33650))
(.stop 127 t33388 t33651))
(.stop 63 t33387 t33658))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33652)
(.stop 127 t33613 t33652))
(.left false 937500000000000000000000000
(.stop 95 t33612 t33653)
(.stop 95 t33613 t33653)))
(.stop 63 t33387 t33659)))
(.stop 63 t33430 t33690))))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t33343 t33666)
(.stop 63 t33343 t33667))
(.stop 47 t33427 t33660))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33351 t33662)
(.stop 47 t33350 t33662))
(.stop 63 t33343 t33663))
(.stop 47 t33427 t33661)))
(.right false 812500000000000000000000000
(.stop 47 t33527 t33664)
(.stop 63 t33527 t33665)))
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t33388 t33666)
(.stop 47 t33387 t33666))
(.stop 63 t33378 t33667))
(.stop 47 t33430 t33660))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33662)
(.stop 47 t33387 t33662))
(.stop 95 t33378 t33663))
(.stop 47 t33430 t33661)))
(.right false 812500000000000000000000000
(.stop 95 t33528 t33664)
(.left true 255000000000000000000000000
(.stop 63 t33378 t33665)
(.stop 31 t33430 t33665))))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 159 t33351 t33668)
(.left true 79687500000000000000000000
(.stop 95 t33707 t33669)
(.stop 63 t33706 t33669)))
(.stop 63 t33350 t33678))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 127 t33351 t33670)
(.left true 79687500000000000000000000
(.stop 95 t33707 t33671)
(.stop 63 t33706 t33671)))
(.stop 63 t33350 t33679)))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t33351 t33693)
(.stop 95 t33351 t33694))
(.stop 127 t33351 t33673))
(.stop 63 t33350 t33680))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t33351 t33695)
(.stop 95 t33351 t33696))
(.right false 968750000000000000000000000
(.stop 95 t33351 t33676)
(.stop 95 t33351 t33677)))
(.stop 63 t33350 t33681))))
(.right true 795078125000000000000000000
(.stop 95 t33427 t33691)
(.stop 63 t33427 t33692)))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33668)
(.stop 95 t33613 t33668))
(.left false 937500000000000000000000000
(.stop 127 t33612 t33669)
(.stop 127 t33613 t33669)))
(.right true 708613281250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33612 t33670)
(.stop 95 t33613 t33670))
(.left false 937500000000000000000000000
(.stop 127 t33612 t33671)
(.stop 127 t33613 t33671))))
(.stop 95 t33387 t33691))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left false 937500000000000000000000000
(.stop 127 t33612 t33672)
(.stop 159 t33613 t33672))
(.left false 937500000000000000000000000
(.stop 95 t33612 t33673)
(.stop 95 t33613 t33673)))
(.stop 63 t33387 t33680))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left false 937500000000000000000000000
(.stop 127 t33612 t33674)
(.stop 127 t33613 t33674))
(.left false 937500000000000000000000000
(.stop 95 t33612 t33675)
(.stop 95 t33613 t33675)))
(.stop 63 t33387 t33681))))
(.right true 795078125000000000000000000
(.stop 95 t33430 t33691)
(.stop 63 t33430 t33692))))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33351 t33682)
(.stop 47 t33350 t33682))
(.stop 63 t33343 t33683))
(.stop 47 t33427 t33697))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33351 t33684)
(.stop 47 t33350 t33684))
(.stop 95 t33343 t33685))
(.stop 47 t33427 t33698)))
(.right false 937500000000000000000000000
(.right true 1363925781250000000000000000
(.stop 63 t33527 t33708)
(.stop 47 t33527 t33709))
(.left true 255000000000000000000000000
(.stop 95 t33343 t33687)
(.stop 31 t33427 t33687))))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33682)
(.stop 47 t33387 t33682))
(.stop 95 t33378 t33683))
(.stop 47 t33430 t33697))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t33388 t33684)
(.stop 47 t33387 t33684))
(.left true 148750000000000000000000000
(.stop 63 t33388 t33685)
(.stop 47 t33387 t33685)))
(.stop 47 t33430 t33698)))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t33378 t33686)
(.stop 31 t33430 t33686))
(.left true 255000000000000000000000000
(.right true 1363925781250000000000000000
(.stop 63 t33378 t33699)
(.stop 47 t33378 t33700))
(.stop 31 t33430 t33687))))))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t33281 t33710)
(.stop 47 t33466 t33710))
(.stop 31 t33539 t33711))
(.right true 2542578125000000000000000000
(.stop 23 t33539 t33712)
(.stop 23 t33539 t33713)))
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t33281 t33714)
(.right false 937500000000000000000000000
(.stop 31 t33466 t33715)
(.stop 47 t33466 t33716)))
(.left false 250000000000000000000000000
(.stop 31 t33281 t33717)
(.stop 31 t33466 t33717)))
(.right true 2542578125000000000000000000
(.stop 31 t33539 t33718)
(.stop 23 t33539 t33719))))
(.right false 875000000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.stop 63 t33510 t33710)
(.stop 31 t33510 t33711))
(.stop 47 t33510 t33720))
(.right true 2160312500000000000000000000
(.left false 875000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t33527 t33710)
(.stop 31 t33527 t33711))
(.right true 1814453125000000000000000000
(.stop 47 t33528 t33710)
(.stop 31 t33528 t33711)))
(.right true 2542578125000000000000000000
(.stop 31 t33553 t33712)
(.stop 23 t33553 t33713))))
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t33510 t33715)
(.stop 47 t33510 t33716))
(.stop 47 t33510 t33717))
(.right true 2542578125000000000000000000
(.stop 23 t33510 t33718)
(.stop 23 t33510 t33719)))
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 31 t33527 t33715)
(.stop 47 t33527 t33716))
(.right false 937500000000000000000000000
(.stop 47 t33528 t33715)
(.stop 47 t33528 t33716)))
(.left false 875000000000000000000000000
(.stop 31 t33527 t33717)
(.stop 47 t33528 t33717)))
(.right true 2542578125000000000000000000
(.left false 875000000000000000000000000
(.stop 23 t33527 t33718)
(.stop 23 t33528 t33718))
(.stop 31 t33553 t33719))))))
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t33539 t33721)
(.stop 23 t33539 t33722))
(.right true 3907812500000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t33539 t33723)
(.stop 15 t33539 t33724))
(.right true 4435703125000000000000000000
(.stop 15 t33539 t33725)
(.stop 15 t33539 t33726))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t33510 t33721)
(.right true 3416328125000000000000000000
(.stop 15 t33553 t33727)
(.stop 15 t33553 t33728)))
(.left false 750000000000000000000000000
(.stop 15 t33510 t33722)
(.right true 4435703125000000000000000000
(.stop 15 t33553 t33729)
(.stop 11 t33553 t33730))))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 15 t33510 t33723)
(.stop 15 t33510 t33724))
(.right true 3416328125000000000000000000
(.stop 23 t33553 t33723)
(.stop 23 t33553 t33724)))
(.left false 750000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 15 t33510 t33725)
(.stop 15 t33510 t33726))
(.right true 4435703125000000000000000000
(.stop 15 t33553 t33725)
(.stop 15 t33553 t33726))))))))))

theorem tree10_ok : Route.test 92 359 63941603937671 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33731 t33732)
(.right false 125000000000000000000000000
(.stop 63 t33733 t33282)
(.stop 63 t33733 t33283)))
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33731 t33289)
(.left true 412812500000000000000000000
(.stop 63 t33734 t33289)
(.stop 47 t33735 t33289)))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33291)
(.stop 47 t33737 t33291))
(.left true 412812500000000000000000000
(.stop 95 t33734 t33291)
(.stop 47 t33735 t33291)))))
(.left true 995312500000000000000000000
(.stop 47 t33738 t33739)
(.stop 23 t33740 t33739)))
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t33741 t33282)
(.left true 412812500000000000000000000
(.stop 63 t33742 t33283)
(.stop 47 t33743 t33283)))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33744 t33282)
(.stop 47 t33745 t33282))
(.left true 412812500000000000000000000
(.stop 95 t33744 t33283)
(.stop 47 t33745 t33283))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33742 t33289)
(.stop 47 t33743 t33289))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33742 t33295)
(.stop 95 t33742 t33294))
(.stop 47 t33743 t33291)))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33744 t33293)
(.stop 95 t33744 t33292))
(.stop 47 t33745 t33289))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33744 t33295)
(.stop 95 t33744 t33294))
(.stop 47 t33745 t33291)))))
(.left true 995312500000000000000000000
(.stop 47 t33746 t33739)
(.stop 23 t33747 t33739))))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33296)
(.stop 47 t33737 t33296))
(.right true 255000000000000000000000000
(.stop 63 t33731 t33300)
(.stop 95 t33731 t33299)))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33734 t33298)
(.stop 63 t33734 t33297))
(.stop 47 t33735 t33296))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33734 t33300)
(.stop 63 t33734 t33299))
(.stop 47 t33735 t33748))))
(.left true 995312500000000000000000000
(.stop 47 t33738 t33749)
(.stop 23 t33740 t33749)))
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33731 t33308)
(.stop 95 t33731 t33307))
(.right true 255000000000000000000000000
(.stop 63 t33731 t33310)
(.stop 95 t33731 t33309)))
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33734 t33308)
(.stop 47 t33735 t33308))
(.left true 412812500000000000000000000
(.stop 63 t33734 t33307)
(.stop 47 t33735 t33307)))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33734 t33310)
(.stop 47 t33735 t33310))
(.left true 412812500000000000000000000
(.stop 63 t33734 t33309)
(.stop 47 t33735 t33309)))))
(.left true 995312500000000000000000000
(.stop 47 t33738 t33750)
(.stop 23 t33740 t33750))))
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33742 t33298)
(.stop 95 t33742 t33297))
(.stop 47 t33743 t33296))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33742 t33300)
(.stop 47 t33743 t33300))
(.left true 412812500000000000000000000
(.stop 95 t33742 t33299)
(.stop 47 t33743 t33299))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33298)
(.stop 47 t33745 t33298))
(.left true 412812500000000000000000000
(.stop 127 t33744 t33300)
(.stop 47 t33745 t33300)))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33297)
(.stop 47 t33745 t33297))
(.left true 412812500000000000000000000
(.stop 95 t33744 t33299)
(.stop 63 t33745 t33299)))))
(.left true 995312500000000000000000000
(.stop 47 t33746 t33749)
(.stop 23 t33747 t33749)))
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33742 t33308)
(.stop 47 t33743 t33308))
(.left true 412812500000000000000000000
(.stop 95 t33742 t33310)
(.stop 47 t33743 t33310)))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33742 t33307)
(.stop 47 t33743 t33307))
(.left true 412812500000000000000000000
(.stop 95 t33742 t33309)
(.stop 63 t33743 t33309))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33744 t33312)
(.stop 95 t33744 t33311))
(.stop 47 t33745 t33308))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33744 t33314)
(.stop 95 t33744 t33313))
(.stop 63 t33745 t33310)))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33307)
(.stop 63 t33745 t33307))
(.left true 412812500000000000000000000
(.stop 127 t33744 t33309)
(.stop 63 t33745 t33309)))))
(.left true 995312500000000000000000000
(.stop 47 t33746 t33750)
(.stop 23 t33747 t33750))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t33751 t33739)
(.stop 23 t33752 t33739))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t33751 t33749)
(.stop 23 t33751 t33750))
(.left true 2160312500000000000000000000
(.stop 23 t33753 t33754)
(.stop 15 t33755 t33754))))
(.left false 250000000000000000000000000
(.right false 500000000000000000000000000
(.stop 15 t33756 t33739)
(.stop 23 t33756 t33754))
(.right false 500000000000000000000000000
(.stop 23 t33757 t33739)
(.left true 3907812500000000000000000000
(.stop 15 t33758 t33754)
(.stop 15 t33759 t33754))))))
(.left false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33760 t33282)
(.stop 47 t33761 t33282))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t33760 t33317)
(.stop 95 t33760 t33318))
(.stop 47 t33761 t33283)))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33282)
(.stop 127 t33763 t33282))
(.stop 47 t33764 t33282))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33317)
(.stop 95 t33763 t33317))
(.left false 687500000000000000000000000
(.stop 95 t33762 t33318)
(.right true 255000000000000000000000000
(.stop 95 t33763 t33324)
(.stop 95 t33763 t33323))))
(.stop 47 t33764 t33283))))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33760 t33328)
(.stop 95 t33760 t33327))
(.right false 312500000000000000000000000
(.stop 95 t33760 t33325)
(.stop 95 t33760 t33326)))
(.stop 47 t33761 t33289))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33760 t33334)
(.stop 95 t33760 t33333))
(.stop 47 t33761 t33295))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33760 t33331)
(.stop 95 t33760 t33332))
(.stop 63 t33761 t33294))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33328)
(.stop 95 t33763 t33328))
(.left false 687500000000000000000000000
(.stop 95 t33762 t33327)
(.stop 127 t33763 t33327)))
(.right false 312500000000000000000000000
(.stop 127 t33765 t33325)
(.stop 127 t33765 t33326)))
(.stop 63 t33764 t33289))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33334)
(.stop 95 t33763 t33334))
(.left false 687500000000000000000000000
(.stop 95 t33762 t33333)
(.stop 95 t33763 t33333)))
(.stop 63 t33764 t33295))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t33765 t33331)
(.stop 127 t33765 t33332))
(.stop 63 t33764 t33294))))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33766 t33739)
(.stop 23 t33767 t33739))
(.left true 995312500000000000000000000
(.stop 47 t33768 t33739)
(.stop 23 t33769 t33739))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33760 t33304)
(.stop 95 t33760 t33303))
(.stop 63 t33761 t33298))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33760 t33306)
(.stop 95 t33760 t33305))
(.stop 63 t33761 t33300)))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t33770 t33297)
(.stop 95 t33771 t33297))
(.stop 63 t33761 t33297))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t33760 t33416)
(.stop 127 t33760 t33415))
(.stop 63 t33761 t33299))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33304)
(.stop 95 t33763 t33304))
(.left false 687500000000000000000000000
(.stop 95 t33762 t33303)
(.stop 95 t33763 t33303)))
(.stop 63 t33764 t33298))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33306)
(.stop 127 t33763 t33306))
(.stop 127 t33765 t33305))
(.stop 63 t33764 t33300)))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33765 t33414)
(.stop 127 t33765 t33413))
(.stop 63 t33764 t33297))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33765 t33416)
(.stop 127 t33765 t33415))
(.stop 63 t33764 t33299)))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33760 t33312)
(.stop 95 t33760 t33311))
(.stop 63 t33761 t33308))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33760 t33314)
(.stop 95 t33760 t33313))
(.stop 63 t33761 t33310)))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t33760 t33418)
(.stop 95 t33760 t33417))
(.stop 63 t33761 t33307))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t33760 t33420)
(.stop 95 t33760 t33419))
(.stop 63 t33761 t33309))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33312)
(.right true 79687500000000000000000000
(.stop 95 t33763 t33422)
(.stop 95 t33763 t33421)))
(.stop 63 t33764 t33312))
(.left true 412812500000000000000000000
(.stop 127 t33765 t33311)
(.stop 63 t33764 t33311)))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33314)
(.right true 79687500000000000000000000
(.stop 95 t33763 t33424)
(.stop 95 t33763 t33423)))
(.stop 63 t33764 t33314))
(.left true 412812500000000000000000000
(.stop 127 t33765 t33313)
(.stop 63 t33764 t33313))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33765 t33418)
(.stop 127 t33765 t33417))
(.stop 63 t33764 t33307))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33765 t33420)
(.stop 127 t33765 t33419))
(.stop 63 t33764 t33309))))))
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33766 t33749)
(.stop 23 t33767 t33749))
(.left true 995312500000000000000000000
(.stop 31 t33768 t33749)
(.stop 23 t33769 t33749)))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33766 t33750)
(.stop 23 t33767 t33750))
(.left true 995312500000000000000000000
(.stop 47 t33768 t33750)
(.stop 23 t33769 t33750))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t33772 t33739)
(.stop 15 t33773 t33739))
(.left true 2160312500000000000000000000
(.stop 23 t33772 t33754)
(.stop 23 t33773 t33754)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33774 t33739)
(.stop 15 t33775 t33739))
(.left true 3907812500000000000000000000
(.stop 15 t33774 t33754)
(.stop 23 t33775 t33754)))))
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t33776 t33336)
(.stop 95 t33776 t33337))
(.right false 62500000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33336)
(.stop 95 t33778 t33336))
(.left false 843750000000000000000000000
(.stop 95 t33777 t33337)
(.right true 255000000000000000000000000
(.stop 95 t33778 t33342)
(.stop 95 t33778 t33341)))))
(.stop 63 t33779 t33282))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t33776 t33345)
(.stop 95 t33776 t33344))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33347)
(.stop 95 t33778 t33347))
(.stop 95 t33780 t33346))
(.stop 127 t33780 t33344)))
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33776 t33349)
(.stop 95 t33776 t33348))
(.stop 95 t33776 t33323))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33349)
(.stop 95 t33778 t33349))
(.stop 95 t33780 t33348))
(.stop 95 t33780 t33323))))
(.stop 63 t33779 t33283)))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33781 t33336)
(.stop 63 t33782 t33336))
(.left true 358203125000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t33783 t33353)
(.stop 95 t33783 t33354))
(.stop 63 t33784 t33336)))
(.left false 906250000000000000000000000
(.right true 255000000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33781 t33342)
(.stop 63 t33782 t33342))
(.stop 127 t33785 t33341))
(.right true 255000000000000000000000000
(.left true 358203125000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t33783 t33362)
(.stop 95 t33783 t33363))
(.stop 63 t33784 t33342))
(.right false 93750000000000000000000000
(.stop 95 t33786 t33360)
(.stop 95 t33786 t33361)))))
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t33787 t33353)
(.stop 127 t33787 t33354))
(.stop 63 t33788 t33336))
(.left true 358203125000000000000000000
(.right false 31250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33353)
(.stop 95 t33790 t33353))
(.left false 984375000000000000000000000
(.stop 127 t33789 t33354)
(.right true 255000000000000000000000000
(.stop 95 t33790 t33370)
(.stop 95 t33790 t33369))))
(.stop 63 t33791 t33336)))
(.left false 968750000000000000000000000
(.right true 255000000000000000000000000
(.left true 358203125000000000000000000
(.right false 93750000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33787 t33377)
(.stop 95 t33787 t33376))
(.right true 148750000000000000000000000
(.stop 95 t33787 t33373)
(.stop 95 t33787 t33372)))
(.stop 63 t33788 t33342))
(.right false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33787 t33360)
(.stop 63 t33788 t33360))
(.stop 95 t33792 t33361)))
(.right true 255000000000000000000000000
(.left true 358203125000000000000000000
(.right false 93750000000000000000000000
(.right true 148750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33377)
(.stop 95 t33790 t33377))
(.stop 95 t33793 t33376))
(.right true 148750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33373)
(.stop 127 t33790 t33373))
(.stop 95 t33793 t33372)))
(.stop 63 t33791 t33342))
(.right false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33793 t33360)
(.stop 63 t33791 t33360))
(.stop 95 t33794 t33361))))))
(.stop 63 t33795 t33282))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33781 t33347)
(.stop 63 t33782 t33347))
(.left true 358203125000000000000000000
(.stop 95 t33783 t33347)
(.stop 63 t33784 t33347)))
(.left false 906250000000000000000000000
(.stop 95 t33785 t33346)
(.stop 127 t33786 t33346)))
(.left false 906250000000000000000000000
(.stop 95 t33785 t33344)
(.stop 95 t33786 t33344)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33781 t33349)
(.stop 63 t33782 t33349))
(.left true 358203125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33783 t33381)
(.stop 95 t33783 t33380))
(.stop 63 t33784 t33349)))
(.left false 906250000000000000000000000
(.stop 95 t33785 t33348)
(.stop 95 t33786 t33348)))
(.stop 127 t33796 t33323)))
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.right true 148750000000000000000000000
(.left true 358203125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33787 t33383)
(.stop 95 t33787 t33382))
(.stop 63 t33788 t33347))
(.left true 358203125000000000000000000
(.stop 95 t33787 t33346)
(.stop 63 t33788 t33346)))
(.right true 148750000000000000000000000
(.left true 358203125000000000000000000
(.right true 79687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33383)
(.stop 127 t33790 t33383))
(.stop 95 t33793 t33382))
(.stop 63 t33791 t33347))
(.left true 358203125000000000000000000
(.stop 95 t33793 t33346)
(.stop 63 t33791 t33346))))
(.left false 968750000000000000000000000
(.stop 127 t33792 t33344)
(.stop 159 t33794 t33344)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 79687500000000000000000000
(.stop 127 t33787 t33381)
(.stop 95 t33787 t33380))
(.stop 63 t33788 t33349))
(.left true 358203125000000000000000000
(.right true 79687500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t33789 t33381)
(.right true 41171875000000000000000000
(.stop 95 t33790 t33386)
(.stop 95 t33790 t33385)))
(.stop 95 t33793 t33380))
(.stop 63 t33791 t33349)))
(.left false 968750000000000000000000000
(.stop 95 t33792 t33348)
(.stop 127 t33794 t33348)))
(.stop 127 t33797 t33323))))
(.stop 63 t33795 t33283))))
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33776 t33389)
(.stop 95 t33776 t33390))
(.right false 312500000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33389)
(.stop 127 t33778 t33389))
(.right true 79687500000000000000000000
(.stop 127 t33780 t33394)
(.stop 95 t33780 t33393))))
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33776 t33329)
(.stop 95 t33776 t33330))
(.right false 312500000000000000000000000
(.stop 95 t33780 t33329)
(.stop 95 t33780 t33330))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33776 t33325)
(.stop 95 t33780 t33325))
(.left false 812500000000000000000000000
(.stop 95 t33776 t33326)
(.stop 95 t33780 t33326))))
(.stop 63 t33779 t33289))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33776 t33402)
(.stop 95 t33776 t33401))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33402)
(.stop 127 t33778 t33402))
(.stop 95 t33780 t33401)))
(.left false 812500000000000000000000000
(.stop 127 t33776 t33333)
(.right false 437500000000000000000000000
(.stop 95 t33780 t33399)
(.stop 95 t33780 t33400))))
(.stop 63 t33779 t33295))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33776 t33331)
(.stop 95 t33780 t33331))
(.left false 812500000000000000000000000
(.stop 95 t33776 t33332)
(.stop 95 t33780 t33332)))
(.stop 63 t33779 t33294))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.right false 312500000000000000000000000
(.left false 906250000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33785 t33392)
(.stop 95 t33785 t33391))
(.right true 79687500000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33783 t33392)
(.stop 63 t33784 t33392))
(.stop 95 t33786 t33391)))
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t33785 t33394)
(.left true 358203125000000000000000000
(.stop 95 t33783 t33394)
(.stop 63 t33784 t33394)))
(.stop 95 t33796 t33393)))
(.right false 312500000000000000000000000
(.stop 127 t33796 t33329)
(.stop 95 t33796 t33330)))
(.right true 148750000000000000000000000
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.right true 79687500000000000000000000
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33787 t33396)
(.stop 95 t33787 t33395))
(.stop 63 t33788 t33392))
(.stop 95 t33792 t33391))
(.right true 79687500000000000000000000
(.left true 358203125000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t33789 t33392)
(.right true 41171875000000000000000000
(.stop 95 t33790 t33396)
(.stop 95 t33790 t33395)))
(.stop 63 t33791 t33392))
(.stop 95 t33794 t33391)))
(.left false 968750000000000000000000000
(.right true 79687500000000000000000000
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33787 t33398)
(.stop 95 t33787 t33397))
(.stop 63 t33788 t33394))
(.stop 95 t33792 t33393))
(.right true 79687500000000000000000000
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33398)
(.stop 95 t33790 t33398))
(.stop 95 t33793 t33397))
(.stop 63 t33791 t33394))
(.stop 95 t33794 t33393))))
(.right false 312500000000000000000000000
(.stop 159 t33797 t33329)
(.stop 127 t33797 t33330))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33796 t33325)
(.stop 127 t33797 t33325))
(.left false 937500000000000000000000000
(.stop 95 t33796 t33326)
(.stop 95 t33797 t33326))))
(.left false 937500000000000000000000000
(.stop 63 t33798 t33289)
(.stop 63 t33799 t33289)))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t33785 t33405)
(.stop 127 t33785 t33406))
(.right false 437500000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33783 t33405)
(.stop 63 t33784 t33405))
(.left true 358203125000000000000000000
(.stop 95 t33783 t33406)
(.stop 63 t33784 t33406))))
(.right false 437500000000000000000000000
(.stop 95 t33796 t33403)
(.stop 95 t33796 t33404)))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right false 437500000000000000000000000
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33787 t33408)
(.stop 95 t33787 t33407))
(.stop 63 t33788 t33405))
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33787 t33410)
(.stop 95 t33787 t33409))
(.stop 63 t33788 t33406)))
(.left true 358203125000000000000000000
(.right false 437500000000000000000000000
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33408)
(.stop 95 t33790 t33408))
(.stop 95 t33793 t33407))
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33410)
(.stop 95 t33790 t33410))
(.stop 95 t33793 t33409)))
(.stop 63 t33791 t33402)))
(.right false 437500000000000000000000000
(.stop 95 t33797 t33403)
(.stop 95 t33797 t33404))))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33796 t33399)
(.stop 95 t33796 t33400))
(.right false 437500000000000000000000000
(.stop 95 t33797 t33399)
(.stop 95 t33797 t33400))))
(.stop 95 t33795 t33295))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33796 t33331)
(.stop 95 t33796 t33332))
(.right false 437500000000000000000000000
(.stop 95 t33797 t33331)
(.stop 95 t33797 t33332)))
(.stop 95 t33795 t33294))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33800 t33739)
(.stop 23 t33801 t33739))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t33802 t33732)
(.stop 47 t33802 t33803))
(.stop 23 t33804 t33739))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33776 t33432)
(.stop 95 t33776 t33431))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33432)
(.left true 358203125000000000000000000
(.stop 95 t33806 t33432)
(.stop 63 t33807 t33432)))
(.stop 95 t33780 t33431)))
(.left false 812500000000000000000000000
(.stop 127 t33776 t33303)
(.stop 127 t33780 t33303)))
(.stop 95 t33779 t33298))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33776 t33434)
(.stop 95 t33776 t33433))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33434)
(.left true 358203125000000000000000000
(.stop 95 t33806 t33434)
(.stop 63 t33807 t33434)))
(.stop 95 t33780 t33433)))
(.left false 812500000000000000000000000
(.stop 95 t33776 t33305)
(.stop 127 t33780 t33305)))
(.stop 95 t33779 t33300)))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 255 t33805 t33414)
(.stop 127 t33805 t33413))
(.stop 63 t33779 t33297))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33805 t33416)
(.stop 127 t33805 t33415))
(.stop 63 t33779 t33299))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t33781 t33432)
(.stop 63 t33782 t33432))
(.left true 358203125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t33783 t33435)
(.stop 127 t33783 t33436))
(.stop 63 t33784 t33432)))
(.stop 95 t33796 t33431))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right false 562500000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33787 t33438)
(.stop 95 t33787 t33437))
(.right true 41171875000000000000000000
(.stop 95 t33787 t33440)
(.stop 95 t33787 t33439)))
(.stop 63 t33788 t33432))
(.left true 358203125000000000000000000
(.right false 562500000000000000000000000
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33438)
(.stop 95 t33790 t33438))
(.stop 95 t33793 t33437))
(.right true 41171875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33440)
(.stop 127 t33790 t33440))
(.stop 95 t33793 t33439)))
(.stop 63 t33791 t33432)))
(.stop 127 t33797 t33431)))
(.left false 937500000000000000000000000
(.stop 127 t33796 t33303)
(.stop 127 t33797 t33303)))
(.stop 127 t33795 t33298))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33781 t33442)
(.stop 95 t33781 t33441))
(.stop 63 t33782 t33434))
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t33783 t33442)
(.stop 95 t33783 t33441))
(.stop 63 t33784 t33434)))
(.stop 95 t33796 t33433))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t33787 t33443)
(.stop 95 t33787 t33444))
(.stop 95 t33787 t33441))
(.stop 63 t33788 t33434))
(.left true 358203125000000000000000000
(.right true 41171875000000000000000000
(.right false 687500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33443)
(.stop 127 t33790 t33443))
(.left false 984375000000000000000000000
(.stop 95 t33789 t33444)
(.stop 127 t33790 t33444)))
(.stop 95 t33793 t33441))
(.stop 63 t33791 t33434)))
(.stop 95 t33797 t33433)))
(.stop 63 t33795 t33306))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t33796 t33305)
(.stop 127 t33797 t33305))
(.stop 63 t33795 t33305))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t33796 t33414)
(.stop 127 t33797 t33414))
(.stop 159 t33808 t33413))
(.stop 95 t33795 t33297))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t33808 t33416)
(.stop 127 t33808 t33415))
(.stop 95 t33795 t33299)))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33776 t33422)
(.stop 95 t33776 t33421))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33422)
(.right true 41171875000000000000000000
(.stop 95 t33778 t33446)
(.stop 95 t33778 t33445)))
(.stop 95 t33780 t33421)))
(.left false 812500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t33776 t33424)
(.stop 95 t33776 t33423))
(.right true 79687500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33424)
(.right true 41171875000000000000000000
(.stop 95 t33778 t33448)
(.stop 95 t33778 t33447)))
(.stop 95 t33780 t33423))))
(.stop 95 t33779 t33809))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33776 t33311)
(.stop 95 t33780 t33311))
(.stop 63 t33779 t33311))
(.left true 412812500000000000000000000
(.stop 159 t33805 t33313)
(.stop 63 t33779 t33313))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33805 t33418)
(.stop 127 t33805 t33417))
(.stop 95 t33779 t33307))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33805 t33420)
(.stop 127 t33805 t33419))
(.stop 95 t33779 t33309))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right true 41171875000000000000000000
(.stop 127 t33785 t33446)
(.stop 95 t33785 t33445))
(.right true 41171875000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33783 t33446)
(.stop 63 t33784 t33446))
(.stop 95 t33786 t33445)))
(.stop 95 t33796 t33421))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right true 41171875000000000000000000
(.left true 358203125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t33787 t33449)
(.stop 95 t33787 t33450))
(.stop 63 t33788 t33446))
(.stop 95 t33792 t33445))
(.right true 41171875000000000000000000
(.left true 358203125000000000000000000
(.right false 812500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33449)
(.stop 127 t33790 t33449))
(.left false 984375000000000000000000000
(.stop 95 t33789 t33450)
(.stop 127 t33790 t33450)))
(.stop 63 t33791 t33446))
(.stop 95 t33794 t33445)))
(.stop 95 t33797 t33421)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left false 906250000000000000000000000
(.right true 41171875000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33781 t33448)
(.stop 63 t33782 t33448))
(.stop 95 t33785 t33447))
(.right true 41171875000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33783 t33448)
(.stop 63 t33784 t33448))
(.stop 95 t33786 t33447)))
(.stop 95 t33796 t33423))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right true 41171875000000000000000000
(.left true 358203125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33787 t33451)
(.stop 127 t33787 t33452))
(.stop 63 t33788 t33448))
(.stop 95 t33792 t33447))
(.right true 41171875000000000000000000
(.left true 358203125000000000000000000
(.right false 937500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33451)
(.stop 127 t33790 t33451))
(.left false 984375000000000000000000000
(.stop 95 t33789 t33452)
(.right true 20917968750000000000000000
(.stop 95 t33790 t33454)
(.stop 95 t33790 t33453))))
(.stop 63 t33791 t33448))
(.stop 95 t33794 t33447)))
(.stop 95 t33797 t33423))))
(.left false 937500000000000000000000000
(.stop 63 t33798 t33809)
(.stop 95 t33799 t33809)))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t33796 t33311)
(.stop 127 t33797 t33311))
(.stop 95 t33795 t33311))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33796 t33313)
(.stop 95 t33797 t33313))
(.stop 95 t33795 t33313))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33808 t33418)
(.stop 127 t33808 t33417))
(.stop 95 t33795 t33307))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t33808 t33420)
(.stop 127 t33808 t33419))
(.stop 95 t33795 t33309))))))
(.left false 875000000000000000000000000
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33800 t33749)
(.stop 23 t33801 t33749))
(.left true 995312500000000000000000000
(.stop 47 t33800 t33750)
(.stop 23 t33801 t33750)))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33802 t33749)
(.stop 23 t33804 t33749))
(.left true 995312500000000000000000000
(.stop 47 t33802 t33750)
(.stop 23 t33804 t33750))))))
(.left true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.stop 31 t33810 t33739)
(.left true 2160312500000000000000000000
(.stop 23 t33811 t33754)
(.stop 15 t33812 t33754)))
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t33813 t33739)
(.stop 15 t33814 t33739))
(.left true 2160312500000000000000000000
(.stop 23 t33813 t33754)
(.stop 15 t33814 t33754))))
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33815 t33739)
(.stop 11 t33816 t33739))
(.left true 3907812500000000000000000000
(.stop 11 t33815 t33754)
(.stop 11 t33816 t33754)))
(.left true 3907812500000000000000000000
(.right false 500000000000000000000000000
(.stop 11 t33817 t33739)
(.stop 15 t33817 t33754))
(.right false 500000000000000000000000000
(.stop 15 t33818 t33739)
(.left false 937500000000000000000000000
(.stop 11 t33819 t33754)
(.stop 11 t33820 t33754)))))))))

theorem tree01_ok : Route.test 92 359 63941603937671 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33731 t33455)
(.right true 412812500000000000000000000
(.stop 63 t33733 t33458)
(.stop 63 t33733 t33459)))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33731 t33456)
(.stop 63 t33731 t33457))
(.right true 412812500000000000000000000
(.stop 63 t33733 t33456)
(.left true 412812500000000000000000000
(.stop 63 t33734 t33457)
(.stop 47 t33735 t33457)))))
(.stop 47 t33821 t33822))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33823 t33467)
(.stop 47 t33823 t33468))
(.right true 795078125000000000000000000
(.stop 63 t33823 t33469)
(.stop 47 t33823 t33470)))
(.right false 125000000000000000000000000
(.stop 47 t33823 t33471)
(.stop 47 t33823 t33472)))
(.right true 995312500000000000000000000
(.stop 31 t33821 t33824)
(.stop 23 t33821 t33825))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33741 t33458)
(.left true 412812500000000000000000000
(.stop 47 t33742 t33459)
(.stop 47 t33743 t33459)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33742 t33456)
(.stop 47 t33743 t33456))
(.left true 412812500000000000000000000
(.stop 63 t33742 t33457)
(.stop 47 t33743 t33457))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33744 t33458)
(.stop 47 t33745 t33458))
(.left true 412812500000000000000000000
(.stop 63 t33744 t33459)
(.stop 47 t33745 t33459)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33456)
(.stop 47 t33745 t33456))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33744 t33462)
(.stop 47 t33744 t33463))
(.stop 47 t33745 t33457)))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t33741 t33464)
(.stop 63 t33826 t33464))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33741 t33469)
(.stop 47 t33741 t33470))
(.right true 795078125000000000000000000
(.stop 47 t33826 t33469)
(.stop 47 t33826 t33470))))
(.right false 125000000000000000000000000
(.stop 47 t33827 t33471)
(.stop 47 t33827 t33472))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33746 t33822)
(.stop 23 t33747 t33822))
(.left true 995312500000000000000000000
(.stop 31 t33746 t33828)
(.stop 23 t33747 t33828)))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33731 t33473)
(.left true 412812500000000000000000000
(.stop 63 t33736 t33474)
(.stop 47 t33737 t33474)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33734 t33473)
(.stop 47 t33735 t33473))
(.left true 412812500000000000000000000
(.stop 95 t33734 t33474)
(.stop 47 t33735 t33474))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33475)
(.stop 47 t33737 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33736 t33476)
(.stop 63 t33736 t33477))
(.stop 47 t33737 t33829)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33734 t33475)
(.stop 47 t33735 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33734 t33476)
(.stop 63 t33734 t33477))
(.stop 47 t33735 t33829)))))
(.left true 995312500000000000000000000
(.stop 31 t33738 t33830)
(.stop 23 t33740 t33830)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33731 t33488)
(.stop 63 t33733 t33488))
(.left false 125000000000000000000000000
(.stop 47 t33731 t33489)
(.stop 47 t33733 t33489)))
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33490)
(.stop 47 t33737 t33490))
(.left true 412812500000000000000000000
(.stop 63 t33734 t33490)
(.stop 47 t33735 t33490)))
(.left false 125000000000000000000000000
(.right false 437500000000000000000000000
(.stop 47 t33731 t33491)
(.stop 63 t33731 t33492))
(.right false 437500000000000000000000000
(.stop 47 t33733 t33491)
(.stop 47 t33733 t33492)))))
(.right false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33823 t33496)
(.stop 31 t33823 t33497))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t33731 t33498)
(.stop 47 t33733 t33498))
(.stop 47 t33823 t33499))))
(.right true 995312500000000000000000000
(.stop 31 t33821 t33831)
(.stop 31 t33821 t33832))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33742 t33473)
(.stop 47 t33743 t33473))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t33742 t33478)
(.stop 63 t33742 t33479))
(.stop 47 t33743 t33474)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33473)
(.stop 47 t33745 t33473))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33744 t33478)
(.stop 95 t33744 t33479))
(.stop 47 t33745 t33474))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33742 t33475)
(.stop 47 t33743 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33742 t33476)
(.stop 63 t33742 t33477))
(.stop 47 t33743 t33829)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33744 t33475)
(.stop 47 t33745 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33744 t33476)
(.stop 95 t33744 t33477))
(.stop 47 t33745 t33829)))))
(.left true 995312500000000000000000000
(.stop 47 t33746 t33830)
(.stop 23 t33747 t33830)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t33741 t33488)
(.stop 47 t33741 t33489))
(.right true 795078125000000000000000000
(.stop 95 t33826 t33488)
(.stop 47 t33826 t33489)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33742 t33490)
(.stop 47 t33743 t33490))
(.stop 63 t33741 t33495))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33744 t33490)
(.stop 47 t33745 t33490))
(.stop 47 t33826 t33495))))
(.right false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33827 t33496)
(.stop 31 t33827 t33497))
(.right true 1231953125000000000000000000
(.stop 95 t33827 t33498)
(.stop 31 t33827 t33499))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33746 t33831)
(.stop 23 t33747 t33831))
(.stop 31 t33833 t33832))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 125000000000000000000000000
(.stop 31 t33823 t33540)
(.stop 31 t33823 t33541))
(.stop 23 t33821 t33552))
(.left true 631250000000000000000000000
(.stop 23 t33823 t33542)
(.stop 23 t33821 t33542)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t33827 t33552)
(.stop 23 t33833 t33552))
(.left true 631250000000000000000000000
(.stop 23 t33827 t33542)
(.stop 23 t33833 t33542))))
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t33823 t33543)
(.stop 31 t33823 t33554))
(.stop 23 t33821 t33834))
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t33823 t33546)
(.stop 23 t33823 t33547))
(.stop 23 t33821 t33835)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t33827 t33543)
(.stop 31 t33827 t33554))
(.stop 23 t33833 t33834))
(.left true 631250000000000000000000000
(.stop 23 t33827 t33835)
(.stop 23 t33833 t33835)))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33823 t33548)
(.stop 15 t33821 t33548))
(.left true 631250000000000000000000000
(.stop 23 t33827 t33548)
(.stop 15 t33833 t33548)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33823 t33549)
(.stop 15 t33821 t33549))
(.left true 631250000000000000000000000
(.stop 15 t33827 t33549)
(.stop 15 t33833 t33549))))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t33836 t33555)
(.left true 631250000000000000000000000
(.stop 15 t33823 t33556)
(.stop 15 t33821 t33556)))
(.left true 631250000000000000000000000
(.stop 23 t33827 t33550)
(.stop 15 t33833 t33550)))
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t33836 t33837)
(.stop 23 t33836 t33838))
(.right false 375000000000000000000000000
(.stop 23 t33839 t33837)
(.stop 23 t33839 t33838)))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t33751 t33840)
(.left true 2160312500000000000000000000
(.stop 23 t33841 t33842)
(.stop 15 t33843 t33842)))
(.left true 2160312500000000000000000000
(.stop 31 t33753 t33844)
(.stop 23 t33755 t33844)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33845 t33844)
(.stop 15 t33846 t33844))
(.left true 3907812500000000000000000000
(.stop 15 t33758 t33844)
(.stop 15 t33759 t33844))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t33751 t33847)
(.stop 15 t33751 t33848))
(.right false 250000000000000000000000000
(.stop 15 t33752 t33847)
(.stop 15 t33752 t33848)))
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t33751 t33849)
(.stop 15 t33752 t33849))
(.left false 250000000000000000000000000
(.stop 15 t33751 t33850)
(.stop 15 t33752 t33850))))
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t33756 t33851)
(.left true 3907812500000000000000000000
(.stop 11 t33758 t33851)
(.stop 11 t33759 t33851)))
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t33756 t33849)
(.stop 11 t33756 t33850))
(.right false 250000000000000000000000000
(.stop 15 t33757 t33849)
(.left true 3907812500000000000000000000
(.stop 11 t33758 t33850)
(.stop 11 t33759 t33850))))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33557)
(.stop 47 t33737 t33557))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33736 t33558)
(.right false 562500000000000000000000000
(.stop 63 t33736 t33559)
(.stop 63 t33736 t33560)))
(.stop 47 t33737 t33852)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33734 t33557)
(.stop 47 t33735 t33557))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33734 t33558)
(.right false 562500000000000000000000000
(.stop 63 t33734 t33559)
(.stop 63 t33734 t33560)))
(.stop 47 t33735 t33852))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33561)
(.stop 47 t33737 t33561))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33736 t33562)
(.right false 687500000000000000000000000
(.stop 95 t33736 t33563)
(.stop 95 t33736 t33564)))
(.stop 47 t33737 t33853)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33734 t33561)
(.right true 503828125000000000000000000
(.stop 95 t33734 t33562)
(.right false 687500000000000000000000000
(.stop 95 t33734 t33563)
(.stop 95 t33734 t33564))))
(.stop 63 t33735 t33854))))
(.left true 995312500000000000000000000
(.stop 47 t33738 t33855)
(.stop 23 t33740 t33855)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t33736 t33573)
(.stop 63 t33736 t33574))
(.stop 47 t33737 t33607))
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t33734 t33573)
(.stop 63 t33734 t33574))
(.stop 47 t33735 t33607)))
(.left false 125000000000000000000000000
(.right false 562500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33575)
(.stop 31 t33737 t33575))
(.left true 412812500000000000000000000
(.stop 63 t33736 t33576)
(.stop 47 t33737 t33576)))
(.left true 412812500000000000000000000
(.stop 95 t33734 t33614)
(.stop 31 t33735 t33614))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 562500000000000000000000000
(.stop 47 t33731 t33581)
(.stop 47 t33731 t33582))
(.stop 63 t33733 t33584))
(.stop 47 t33823 t33583)))
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t33736 t33585)
(.right true 708613281250000000000000000
(.stop 95 t33736 t33589)
(.stop 95 t33736 t33590)))
(.stop 47 t33737 t33608))
(.right false 687500000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33736 t33591)
(.stop 47 t33737 t33591))
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t33736 t33594)
(.stop 63 t33736 t33595))
(.stop 47 t33737 t33609))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t33734 t33585)
(.stop 95 t33734 t33586))
(.stop 47 t33735 t33608))
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t33734 t33591)
(.stop 63 t33734 t33609))
(.stop 47 t33735 t33618))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t33731 t33596)
(.left true 412812500000000000000000000
(.stop 63 t33736 t33597)
(.stop 31 t33737 t33597)))
(.right false 687500000000000000000000000
(.stop 47 t33733 t33596)
(.stop 63 t33733 t33597)))
(.right false 687500000000000000000000000
(.stop 47 t33823 t33599)
(.stop 47 t33823 t33600)))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33738 t33856)
(.stop 23 t33740 t33856))
(.stop 47 t33821 t33857))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33742 t33557)
(.right true 503828125000000000000000000
(.stop 95 t33742 t33558)
(.stop 95 t33742 t33567)))
(.stop 63 t33743 t33858))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33742 t33561)
(.right true 503828125000000000000000000
(.stop 127 t33742 t33562)
(.stop 159 t33742 t33570)))
(.stop 63 t33743 t33854)))
(.right false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33557)
(.stop 47 t33745 t33557))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33744 t33558)
(.stop 95 t33744 t33567))
(.stop 47 t33745 t33852)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33744 t33561)
(.right true 503828125000000000000000000
(.stop 127 t33744 t33562)
(.stop 127 t33744 t33570)))
(.stop 63 t33745 t33854))))
(.left true 995312500000000000000000000
(.stop 47 t33746 t33855)
(.stop 23 t33747 t33855)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33742 t33607)
(.stop 47 t33743 t33607))
(.left true 412812500000000000000000000
(.stop 63 t33742 t33614)
(.stop 31 t33743 t33614)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33607)
(.stop 47 t33745 t33607))
(.stop 95 t33826 t33614)))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t33741 t33584)
(.stop 47 t33826 t33584))
(.stop 47 t33827 t33583)))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t33742 t33585)
(.stop 63 t33742 t33586))
(.stop 47 t33743 t33608))
(.left true 412812500000000000000000000
(.stop 95 t33742 t33618)
(.stop 47 t33743 t33618)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33744 t33608)
(.stop 47 t33745 t33608))
(.left true 412812500000000000000000000
(.stop 63 t33744 t33618)
(.stop 31 t33745 t33618))))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t33741 t33859)
(.stop 47 t33826 t33859))
(.stop 47 t33827 t33598))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33746 t33856)
(.stop 23 t33747 t33856))
(.right false 625000000000000000000000000
(.stop 23 t33833 t33860)
(.stop 23 t33833 t33861))))))
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t33823 t33621)
(.stop 23 t33823 t33622))
(.stop 23 t33821 t33631))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t33823 t33623)
(.stop 23 t33823 t33624))
(.stop 23 t33821 t33862)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t33827 t33631)
(.right true 1814453125000000000000000000
(.stop 31 t33827 t33623)
(.stop 23 t33827 t33624)))
(.stop 23 t33833 t33863)))
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33823 t33625)
(.stop 15 t33821 t33625))
(.left true 631250000000000000000000000
(.stop 23 t33823 t33626)
(.stop 15 t33821 t33626)))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33827 t33625)
(.stop 15 t33833 t33625))
(.left true 631250000000000000000000000
(.stop 23 t33827 t33626)
(.stop 15 t33833 t33626)))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33823 t33627)
(.stop 15 t33821 t33627))
(.left true 631250000000000000000000000
(.stop 15 t33827 t33627)
(.stop 15 t33833 t33627)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33823 t33628)
(.stop 15 t33821 t33628))
(.left true 631250000000000000000000000
(.stop 15 t33827 t33628)
(.stop 15 t33833 t33628))))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 15 t33836 t33864)
(.stop 15 t33836 t33865))
(.left true 631250000000000000000000000
(.stop 15 t33827 t33629)
(.stop 11 t33833 t33629)))
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 15 t33836 t33866)
(.stop 15 t33836 t33867))
(.left true 631250000000000000000000000
(.stop 15 t33827 t33630)
(.stop 11 t33833 t33630)))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t33841 t33868)
(.stop 23 t33843 t33868))
(.left true 2160312500000000000000000000
(.stop 23 t33753 t33868)
(.stop 15 t33755 t33868)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33845 t33868)
(.stop 15 t33846 t33868))
(.left true 3907812500000000000000000000
(.stop 15 t33758 t33868)
(.stop 15 t33759 t33868))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t33751 t33869)
(.stop 23 t33752 t33869))
(.left false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33751 t33870)
(.stop 11 t33751 t33871))
(.right true 3907812500000000000000000000
(.stop 11 t33752 t33870)
(.stop 11 t33752 t33871))))
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t33756 t33869)
(.left true 3907812500000000000000000000
(.stop 11 t33758 t33869)
(.stop 11 t33759 t33869)))
(.left false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33756 t33870)
(.stop 11 t33756 t33871))
(.right true 3907812500000000000000000000
(.stop 11 t33757 t33870)
(.stop 11 t33757 t33871)))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33634)
(.stop 47 t33737 t33634))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33736 t33635)
(.right false 812500000000000000000000000
(.stop 95 t33736 t33636)
(.stop 95 t33736 t33637)))
(.stop 47 t33737 t33701)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33734 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33734 t33635)
(.right false 812500000000000000000000000
(.stop 95 t33734 t33636)
(.stop 95 t33734 t33637))))
(.stop 63 t33735 t33872)))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33736 t33638)
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33736 t33639)
(.stop 95 t33736 t33640))
(.right true 503828125000000000000000000
(.stop 63 t33736 t33641)
(.stop 95 t33736 t33642))))
(.stop 63 t33737 t33873))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33734 t33638)
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33734 t33639)
(.stop 95 t33734 t33640))
(.right true 503828125000000000000000000
(.stop 63 t33734 t33641)
(.stop 95 t33734 t33642))))
(.stop 63 t33735 t33873))))
(.left true 995312500000000000000000000
(.stop 47 t33738 t33874)
(.stop 31 t33740 t33874)))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33736 t33646)
(.stop 95 t33736 t33647))
(.right true 708613281250000000000000000
(.stop 95 t33736 t33648)
(.stop 95 t33736 t33649)))
(.stop 47 t33737 t33689))
(.right false 812500000000000000000000000
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33736 t33650)
(.stop 63 t33736 t33651))
(.stop 47 t33737 t33658))
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t33736 t33652)
(.stop 95 t33736 t33653))
(.stop 47 t33737 t33659))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t33734 t33654)
(.stop 95 t33734 t33657))
(.stop 47 t33735 t33689))
(.right false 812500000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33734 t33658)
(.stop 47 t33735 t33658))
(.left true 412812500000000000000000000
(.stop 95 t33734 t33659)
(.stop 47 t33735 t33659)))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33736 t33660)
(.stop 31 t33737 t33660))
(.left true 412812500000000000000000000
(.stop 95 t33736 t33661)
(.stop 47 t33737 t33661)))
(.right false 812500000000000000000000000
(.stop 63 t33733 t33660)
(.left true 412812500000000000000000000
(.stop 47 t33734 t33661)
(.stop 31 t33735 t33661))))
(.right false 812500000000000000000000000
(.stop 95 t33823 t33664)
(.left false 125000000000000000000000000
(.stop 47 t33731 t33665)
(.stop 47 t33733 t33665)))))
(.right true 995312500000000000000000000
(.stop 47 t33821 t33875)
(.stop 31 t33821 t33876)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t33736 t33668)
(.stop 95 t33736 t33669))
(.right true 708613281250000000000000000
(.stop 95 t33736 t33670)
(.stop 95 t33736 t33671)))
(.stop 47 t33737 t33691))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.stop 127 t33736 t33672)
(.stop 95 t33736 t33673))
(.stop 47 t33737 t33680))
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.stop 127 t33736 t33674)
(.stop 95 t33736 t33675))
(.stop 47 t33737 t33681))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33734 t33678)
(.stop 95 t33734 t33679))
(.stop 47 t33735 t33691))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33734 t33680)
(.stop 47 t33735 t33680))
(.left true 412812500000000000000000000
(.stop 95 t33734 t33681)
(.stop 47 t33735 t33681)))))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33736 t33682)
(.stop 47 t33736 t33683))
(.stop 47 t33737 t33697))
(.left true 412812500000000000000000000
(.stop 63 t33734 t33697)
(.stop 31 t33735 t33697)))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t33736 t33684)
(.stop 63 t33736 t33685))
(.stop 47 t33737 t33698))
(.left true 412812500000000000000000000
(.stop 63 t33734 t33698)
(.stop 31 t33735 t33698))))
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t33731 t33686)
(.stop 47 t33733 t33686))
(.left false 125000000000000000000000000
(.stop 63 t33731 t33687)
(.stop 47 t33733 t33687)))))
(.right true 995312500000000000000000000
(.stop 47 t33821 t33877)
(.stop 31 t33821 t33878)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33742 t33634)
(.right true 503828125000000000000000000
(.stop 127 t33742 t33635)
(.right false 812500000000000000000000000
(.stop 95 t33742 t33636)
(.stop 95 t33742 t33637))))
(.stop 63 t33743 t33872))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33742 t33638)
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33879 t33880)
(.stop 95 t33879 t33881))
(.stop 127 t33882 t33688)))
(.stop 63 t33743 t33873)))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33744 t33634)
(.right true 503828125000000000000000000
(.stop 127 t33744 t33635)
(.stop 127 t33744 t33643)))
(.stop 63 t33745 t33872))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33744 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33744 t33644)
(.stop 127 t33744 t33645)))
(.stop 95 t33745 t33873))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t33883 t33874)
(.stop 47 t33884 t33874))
(.stop 23 t33747 t33874)))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t33742 t33654)
(.stop 95 t33742 t33657))
(.stop 47 t33743 t33689))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t33742 t33658)
(.stop 63 t33742 t33659))
(.stop 47 t33743 t33690)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33744 t33689)
(.stop 47 t33745 t33689))
(.left true 412812500000000000000000000
(.stop 95 t33744 t33690)
(.stop 47 t33745 t33690))))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t33741 t33660)
(.stop 63 t33741 t33661))
(.stop 63 t33826 t33885))
(.left false 375000000000000000000000000
(.stop 47 t33741 t33886)
(.stop 47 t33826 t33886))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33742 t33678)
(.stop 95 t33742 t33679))
(.stop 47 t33743 t33691))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33742 t33680)
(.stop 47 t33743 t33680))
(.left true 412812500000000000000000000
(.stop 63 t33742 t33681)
(.stop 47 t33743 t33681))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33744 t33691)
(.stop 47 t33745 t33691))
(.right false 937500000000000000000000000
(.stop 95 t33826 t33680)
(.stop 127 t33826 t33681))))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t33741 t33697)
(.stop 63 t33741 t33698))
(.right false 937500000000000000000000000
(.stop 47 t33826 t33697)
(.stop 63 t33826 t33698)))
(.left false 375000000000000000000000000
(.stop 63 t33741 t33887)
(.stop 47 t33826 t33887)))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33746 t33888)
(.stop 23 t33747 t33888))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33746 t33877)
(.stop 23 t33747 t33877))
(.stop 31 t33833 t33878))))))
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33751 t33874)
(.left true 2160312500000000000000000000
(.stop 23 t33841 t33889)
(.stop 15 t33843 t33889)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33753 t33874)
(.stop 23 t33753 t33889))
(.stop 23 t33755 t33890)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33845 t33890)
(.stop 15 t33846 t33890))
(.left true 3907812500000000000000000000
(.stop 23 t33758 t33890)
(.stop 15 t33759 t33890)))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t33823 t33710)
(.stop 31 t33823 t33711))
(.stop 23 t33821 t33891))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t33827 t33710)
(.stop 23 t33827 t33711))
(.stop 23 t33833 t33891)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 47 t33823 t33720)
(.stop 15 t33821 t33720))
(.left true 631250000000000000000000000
(.stop 23 t33827 t33720)
(.stop 15 t33833 t33720))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t33823 t33715)
(.stop 47 t33823 t33716))
(.stop 31 t33823 t33717))
(.stop 23 t33821 t33892))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t33827 t33714)
(.stop 31 t33827 t33717))
(.stop 23 t33833 t33892)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t33823 t33718)
(.stop 23 t33823 t33719))
(.stop 23 t33821 t33893))
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t33827 t33718)
(.stop 23 t33827 t33719))
(.stop 23 t33833 t33893)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 31 t33836 t33727)
(.stop 23 t33836 t33728))
(.left true 631250000000000000000000000
(.stop 23 t33827 t33721)
(.stop 15 t33833 t33721)))
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 23 t33836 t33729)
(.stop 15 t33836 t33730))
(.right true 4435703125000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t33827 t33729)
(.stop 11 t33833 t33729))
(.left true 631250000000000000000000000
(.stop 11 t33827 t33730)
(.stop 11 t33833 t33730)))))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33823 t33723)
(.stop 15 t33821 t33723))
(.left true 631250000000000000000000000
(.stop 15 t33823 t33724)
(.stop 11 t33821 t33724)))
(.left true 631250000000000000000000000
(.right true 3416328125000000000000000000
(.stop 15 t33827 t33723)
(.stop 15 t33827 t33724))
(.stop 15 t33833 t33894)))
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.right false 937500000000000000000000000
(.stop 15 t33836 t33895)
(.stop 15 t33836 t33896))
(.right false 937500000000000000000000000
(.stop 15 t33836 t33897)
(.stop 15 t33836 t33898)))
(.right true 4435703125000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33827 t33725)
(.stop 11 t33833 t33725))
(.left true 631250000000000000000000000
(.stop 11 t33827 t33726)
(.stop 11 t33833 t33726)))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t33751 t33899)
(.stop 23 t33751 t33900))
(.right false 875000000000000000000000000
(.stop 23 t33752 t33899)
(.right true 2160312500000000000000000000
(.stop 15 t33752 t33892)
(.stop 11 t33752 t33893))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t33756 t33899)
(.stop 15 t33756 t33900))
(.left true 3907812500000000000000000000
(.stop 15 t33758 t33901)
(.stop 15 t33759 t33901))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t33751 t33721)
(.stop 11 t33752 t33721))
(.left false 250000000000000000000000000
(.stop 11 t33751 t33722)
(.stop 11 t33752 t33722)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t33751 t33894)
(.stop 11 t33752 t33894))
(.left false 250000000000000000000000000
(.stop 11 t33751 t33902)
(.stop 11 t33752 t33902))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33756 t33721)
(.stop 11 t33756 t33722))
(.right true 3907812500000000000000000000
(.stop 11 t33756 t33894)
(.stop 11 t33756 t33902)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33757 t33721)
(.stop 11 t33757 t33722))
(.right true 3907812500000000000000000000
(.stop 11 t33757 t33894)
(.left true 3907812500000000000000000000
(.stop 7 t33758 t33902)
(.stop 7 t33759 t33902)))))))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33760 t33458)
(.stop 47 t33761 t33458))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33760 t33501)
(.stop 47 t33760 t33502))
(.stop 47 t33761 t33459)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t33760 t33460)
(.stop 95 t33760 t33461))
(.stop 47 t33761 t33456))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33760 t33462)
(.stop 63 t33760 t33463))
(.stop 47 t33761 t33457))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33458)
(.right false 62500000000000000000000000
(.stop 95 t33763 t33503)
(.stop 95 t33763 t33504)))
(.stop 47 t33764 t33458))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t33762 t33501)
(.stop 63 t33763 t33501))
(.stop 63 t33765 t33502))
(.stop 47 t33764 t33459)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t33762 t33460)
(.stop 95 t33763 t33460))
(.left false 687500000000000000000000000
(.stop 95 t33762 t33461)
(.stop 95 t33763 t33461)))
(.stop 47 t33764 t33456))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t33765 t33506)
(.stop 95 t33765 t33507))
(.stop 63 t33765 t33463))
(.stop 47 t33764 t33457)))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33903 t33467)
(.stop 47 t33903 t33468))
(.right true 795078125000000000000000000
(.stop 47 t33903 t33469)
(.stop 47 t33903 t33470)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33904 t33467)
(.stop 47 t33904 t33468))
(.right true 795078125000000000000000000
(.stop 63 t33904 t33469)
(.stop 47 t33904 t33470))))
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 31 t33903 t33471)
(.stop 31 t33903 t33472))
(.right false 125000000000000000000000000
(.stop 31 t33904 t33471)
(.stop 31 t33904 t33472)))))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t33905 t33822)
(.left true 995312500000000000000000000
(.stop 31 t33768 t33822)
(.stop 23 t33769 t33822)))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33766 t33828)
(.stop 23 t33767 t33828))
(.left true 995312500000000000000000000
(.stop 31 t33768 t33828)
(.stop 23 t33769 t33828)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t33760 t33480)
(.stop 95 t33760 t33481))
(.stop 47 t33761 t33473))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33760 t33482)
(.stop 63 t33760 t33483))
(.right true 503828125000000000000000000
(.stop 95 t33760 t33484)
(.stop 63 t33760 t33485)))
(.stop 47 t33761 t33474)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 191 t33765 t33480)
(.stop 127 t33765 t33481))
(.stop 63 t33764 t33473))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33765 t33482)
(.stop 63 t33765 t33483))
(.right true 503828125000000000000000000
(.stop 95 t33765 t33484)
(.stop 63 t33765 t33485)))
(.stop 47 t33764 t33474))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33760 t33529)
(.stop 95 t33760 t33530))
(.stop 63 t33761 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33760 t33531)
(.stop 95 t33760 t33532))
(.stop 95 t33760 t33477))
(.stop 47 t33761 t33829)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33765 t33529)
(.stop 95 t33765 t33530))
(.stop 63 t33764 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33765 t33531)
(.stop 95 t33765 t33532))
(.stop 95 t33765 t33477))
(.stop 63 t33764 t33829)))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t33760 t33488)
(.stop 31 t33761 t33488))
(.stop 47 t33903 t33489))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t33765 t33488)
(.stop 31 t33764 t33488))
(.stop 47 t33904 t33489)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33760 t33490)
(.stop 47 t33761 t33490))
(.stop 47 t33903 t33495))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33765 t33490)
(.stop 47 t33764 t33490))
(.stop 47 t33904 t33495))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t33903 t33906)
(.stop 47 t33904 t33906))
(.left false 625000000000000000000000000
(.stop 47 t33903 t33907)
(.stop 47 t33904 t33907)))))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33766 t33830)
(.stop 23 t33767 t33830))
(.left true 995312500000000000000000000
(.stop 31 t33768 t33830)
(.stop 23 t33769 t33830)))
(.left false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t33905 t33831)
(.stop 23 t33905 t33832))
(.left true 995312500000000000000000000
(.stop 31 t33768 t33908)
(.stop 23 t33769 t33908))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t33909 t33552)
(.stop 23 t33909 t33542))
(.right true 2160312500000000000000000000
(.stop 23 t33910 t33552)
(.stop 23 t33910 t33542)))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t33909 t33543)
(.stop 31 t33909 t33554))
(.stop 23 t33909 t33835))
(.right true 2160312500000000000000000000
(.stop 23 t33910 t33834)
(.stop 23 t33910 t33835))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33909 t33548)
(.stop 15 t33910 t33548))
(.left true 631250000000000000000000000
(.stop 15 t33909 t33549)
(.stop 15 t33910 t33549)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33909 t33550)
(.stop 15 t33910 t33550))
(.left true 631250000000000000000000000
(.stop 15 t33909 t33551)
(.stop 15 t33910 t33551))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t33772 t33840)
(.stop 23 t33772 t33842))
(.left false 625000000000000000000000000
(.stop 15 t33911 t33844)
(.stop 15 t33912 t33844)))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t33913 t33844)
(.stop 15 t33914 t33844))
(.left false 625000000000000000000000000
(.stop 11 t33915 t33844)
(.stop 11 t33916 t33844))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t33917 t33847)
(.left true 2160312500000000000000000000
(.stop 15 t33772 t33848)
(.stop 11 t33773 t33848)))
(.right false 250000000000000000000000000
(.stop 23 t33917 t33849)
(.right true 3907812500000000000000000000
(.stop 11 t33917 t33550)
(.stop 11 t33917 t33551))))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33774 t33851)
(.left false 625000000000000000000000000
(.stop 11 t33915 t33851)
(.stop 11 t33916 t33851)))
(.right false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33774 t33849)
(.stop 11 t33775 t33849))
(.left true 3907812500000000000000000000
(.stop 11 t33774 t33850)
(.stop 11 t33775 t33850)))))))
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t33776 t33503)
(.stop 95 t33776 t33504))
(.right false 62500000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t33777 t33503)
(.right false 31250000000000000000000000
(.stop 95 t33778 t33918)
(.stop 95 t33778 t33919)))
(.left false 843750000000000000000000000
(.stop 95 t33777 t33504)
(.right false 93750000000000000000000000
(.stop 95 t33778 t33522)
(.stop 95 t33778 t33519)))))
(.stop 63 t33779 t33458))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33776 t33501)
(.stop 95 t33780 t33501))
(.stop 63 t33805 t33502))
(.stop 47 t33779 t33459)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33776 t33460)
(.right false 156250000000000000000000000
(.stop 95 t33780 t33520)
(.stop 95 t33780 t33521)))
(.left false 812500000000000000000000000
(.stop 95 t33776 t33461)
(.stop 127 t33780 t33461)))
(.stop 63 t33779 t33456))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t33776 t33506)
(.stop 63 t33780 t33506))
(.left false 812500000000000000000000000
(.stop 63 t33776 t33507)
(.stop 63 t33780 t33507)))
(.stop 63 t33805 t33463))
(.stop 47 t33779 t33457))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left false 906250000000000000000000000
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33785 t33513)
(.stop 95 t33785 t33514))
(.right true 358203125000000000000000000
(.stop 95 t33785 t33515)
(.stop 95 t33785 t33516)))
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33783 t33513)
(.stop 63 t33784 t33513))
(.stop 95 t33786 t33514))
(.right true 358203125000000000000000000
(.stop 127 t33786 t33515)
(.stop 95 t33786 t33516))))
(.left false 906250000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33785 t33517)
(.stop 95 t33785 t33518))
(.stop 95 t33785 t33519))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t33786 t33517)
(.stop 95 t33786 t33518))
(.right true 358203125000000000000000000
(.stop 95 t33786 t33523)
(.stop 95 t33786 t33524)))))
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33787 t33513)
(.stop 63 t33788 t33513))
(.stop 95 t33792 t33514))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33787 t33515)
(.stop 63 t33788 t33515))
(.stop 95 t33792 t33516)))
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t33789 t33513)
(.stop 95 t33790 t33513))
(.stop 63 t33791 t33513))
(.left true 358203125000000000000000000
(.stop 95 t33793 t33514)
(.stop 63 t33791 t33514)))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33793 t33515)
(.stop 63 t33791 t33515))
(.stop 95 t33794 t33516))))
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t33792 t33517)
(.stop 95 t33792 t33518))
(.right true 358203125000000000000000000
(.stop 95 t33792 t33523)
(.stop 95 t33792 t33524)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t33793 t33517)
(.stop 63 t33791 t33517))
(.stop 95 t33794 t33518))
(.right true 358203125000000000000000000
(.stop 95 t33794 t33523)
(.stop 95 t33794 t33524))))))
(.stop 63 t33795 t33458))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t33796 t33525)
(.stop 63 t33796 t33526))
(.stop 63 t33796 t33502))
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t33797 t33525)
(.stop 95 t33797 t33526))
(.stop 63 t33797 t33502)))
(.stop 63 t33795 t33459)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.right false 156250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t33785 t33520)
(.stop 95 t33786 t33520))
(.stop 95 t33796 t33521))
(.stop 127 t33796 t33461))
(.right false 187500000000000000000000000
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t33792 t33520)
(.stop 95 t33792 t33521))
(.right false 156250000000000000000000000
(.stop 95 t33794 t33520)
(.stop 95 t33794 t33521)))
(.left false 968750000000000000000000000
(.stop 95 t33792 t33461)
(.stop 95 t33794 t33461))))
(.stop 63 t33795 t33456))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t33796 t33506)
(.stop 63 t33796 t33508))
(.right true 503828125000000000000000000
(.stop 95 t33797 t33506)
(.stop 63 t33797 t33508)))
(.left false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33796 t33507)
(.stop 63 t33796 t33509))
(.right true 503828125000000000000000000
(.stop 95 t33797 t33507)
(.stop 63 t33797 t33509))))
(.stop 63 t33795 t33457)))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t33920 t33467)
(.stop 47 t33920 t33468))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t33805 t33469)
(.stop 31 t33779 t33469))
(.stop 47 t33920 t33470)))
(.right false 125000000000000000000000000
(.stop 31 t33920 t33471)
(.stop 31 t33920 t33472)))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t33921 t33467)
(.stop 47 t33922 t33467))
(.stop 47 t33923 t33468))
(.right true 795078125000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t33921 t33469)
(.stop 63 t33922 t33469))
(.stop 47 t33923 t33470)))
(.right false 125000000000000000000000000
(.stop 47 t33923 t33471)
(.stop 31 t33923 t33472)))))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33800 t33822)
(.stop 23 t33801 t33822))
(.left true 995312500000000000000000000
(.stop 31 t33800 t33828)
(.stop 23 t33801 t33828)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33802 t33822)
(.stop 23 t33804 t33822))
(.left true 995312500000000000000000000
(.stop 31 t33802 t33828)
(.stop 23 t33804 t33828)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t33776 t33480)
(.stop 95 t33780 t33480))
(.stop 159 t33805 t33481))
(.stop 63 t33779 t33473))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33805 t33482)
(.stop 63 t33805 t33483))
(.right true 503828125000000000000000000
(.stop 95 t33805 t33484)
(.stop 63 t33805 t33485)))
(.stop 63 t33779 t33474)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t33805 t33529)
(.stop 127 t33805 t33530))
(.stop 63 t33779 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33805 t33531)
(.stop 95 t33805 t33532))
(.right false 437500000000000000000000000
(.stop 63 t33805 t33486)
(.stop 95 t33805 t33487)))
(.stop 63 t33779 t33829))))
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33796 t33480)
(.stop 95 t33797 t33480))
(.left false 937500000000000000000000000
(.stop 95 t33796 t33481)
(.stop 95 t33797 t33481)))
(.stop 63 t33795 t33473))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33796 t33482)
(.stop 95 t33797 t33482))
(.stop 63 t33808 t33483))
(.right true 503828125000000000000000000
(.stop 159 t33808 t33484)
(.stop 95 t33808 t33485)))
(.stop 63 t33795 t33474)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 159 t33808 t33529)
(.stop 127 t33808 t33530))
(.stop 95 t33795 t33475))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t33808 t33531)
(.stop 95 t33808 t33532))
(.right false 437500000000000000000000000
(.stop 95 t33808 t33486)
(.stop 95 t33808 t33487)))
(.stop 63 t33795 t33829)))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t33805 t33488)
(.stop 47 t33779 t33488))
(.stop 47 t33920 t33489))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33805 t33490)
(.stop 47 t33779 t33490))
(.stop 47 t33920 t33495)))
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33921 t33488)
(.stop 63 t33922 t33488))
(.stop 47 t33923 t33489))
(.right true 795078125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33921 t33490)
(.stop 63 t33922 t33490))
(.stop 47 t33923 t33495))))
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t33920 t33906)
(.stop 47 t33920 t33907))
(.right false 375000000000000000000000000
(.stop 47 t33923 t33906)
(.stop 47 t33923 t33907)))))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33800 t33830)
(.stop 23 t33801 t33830))
(.left true 995312500000000000000000000
(.stop 31 t33800 t33908)
(.stop 23 t33801 t33908)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33802 t33830)
(.stop 23 t33804 t33830))
(.left true 995312500000000000000000000
(.stop 47 t33802 t33908)
(.stop 23 t33804 t33908))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t33920 t33552)
(.stop 23 t33920 t33542))
(.stop 31 t33924 t33847))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t33923 t33552)
(.stop 23 t33923 t33542))
(.right true 2160312500000000000000000000
(.stop 23 t33925 t33552)
(.stop 15 t33925 t33542))))
(.left false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t33920 t33834)
(.stop 23 t33920 t33835))
(.right true 2160312500000000000000000000
(.stop 23 t33924 t33834)
(.stop 15 t33924 t33835)))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t33923 t33834)
(.stop 23 t33923 t33835))
(.right true 2160312500000000000000000000
(.stop 23 t33925 t33834)
(.stop 15 t33925 t33835)))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33920 t33548)
(.stop 15 t33924 t33548))
(.left true 631250000000000000000000000
(.stop 15 t33920 t33549)
(.stop 11 t33924 t33549)))
(.left true 631250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t33923 t33548)
(.stop 15 t33923 t33549))
(.right true 3907812500000000000000000000
(.stop 15 t33925 t33548)
(.stop 11 t33925 t33549))))
(.left false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33920 t33550)
(.stop 15 t33924 t33550))
(.left true 631250000000000000000000000
(.stop 15 t33920 t33551)
(.stop 11 t33924 t33551)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33923 t33550)
(.stop 15 t33925 t33550))
(.left true 631250000000000000000000000
(.stop 15 t33923 t33551)
(.stop 11 t33925 t33551)))))))
(.left true 2961250000000000000000000000
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t33811 t33844)
(.stop 15 t33812 t33844))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t33813 t33840)
(.stop 23 t33813 t33842))
(.right false 250000000000000000000000000
(.stop 15 t33814 t33840)
(.stop 15 t33814 t33842))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t33811 t33851)
(.stop 11 t33812 t33851))
(.left true 2160312500000000000000000000
(.stop 15 t33813 t33851)
(.stop 15 t33814 t33851)))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t33810 t33849)
(.left true 2160312500000000000000000000
(.stop 11 t33811 t33850)
(.stop 11 t33812 t33850)))
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t33813 t33849)
(.stop 11 t33814 t33849))
(.left true 2160312500000000000000000000
(.stop 11 t33813 t33850)
(.stop 11 t33814 t33850))))))
(.left false 875000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33815 t33844)
(.stop 23 t33816 t33844))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33815 t33851)
(.stop 11 t33816 t33851))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t33815 t33849)
(.stop 11 t33815 t33850))
(.right false 250000000000000000000000000
(.stop 11 t33816 t33849)
(.stop 11 t33816 t33850)))))
(.right true 1505000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 937500000000000000000000000
(.stop 15 t33926 t33844)
(.stop 15 t33927 t33844))
(.left false 937500000000000000000000000
(.stop 15 t33819 t33844)
(.left true 4435703125000000000000000000
(.stop 11 t33928 t33844)
(.stop 11 t33929 t33844))))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t33817 t33847)
(.stop 11 t33817 t33848))
(.right false 250000000000000000000000000
(.stop 11 t33818 t33847)
(.stop 15 t33818 t33848)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t33817 t33849)
(.stop 11 t33817 t33850))
(.right false 250000000000000000000000000
(.stop 11 t33818 t33849)
(.right true 3907812500000000000000000000
(.stop 7 t33818 t33550)
(.stop 7 t33818 t33551))))))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33760 t33557)
(.stop 63 t33761 t33557))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33760 t33558)
(.stop 95 t33760 t33567))
(.stop 63 t33761 t33852)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t33765 t33557)
(.stop 63 t33764 t33557))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33765 t33558)
(.stop 95 t33765 t33567))
(.stop 63 t33764 t33852))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33760 t33561)
(.stop 63 t33761 t33561))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33760 t33562)
(.stop 95 t33760 t33570))
(.stop 63 t33761 t33853)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33765 t33561)
(.stop 63 t33764 t33561))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33765 t33562)
(.stop 95 t33765 t33570))
(.stop 63 t33764 t33853)))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33760 t33607)
(.stop 47 t33761 t33607))
(.stop 63 t33903 t33614))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33765 t33607)
(.stop 47 t33764 t33607))
(.stop 63 t33904 t33614)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33760 t33608)
(.stop 47 t33761 t33608))
(.stop 95 t33903 t33618))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33765 t33608)
(.stop 47 t33764 t33608))
(.stop 63 t33904 t33618))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33903 t33584)
(.stop 31 t33903 t33583))
(.stop 47 t33904 t33860))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33903 t33859)
(.stop 31 t33903 t33598))
(.right true 1231953125000000000000000000
(.stop 47 t33904 t33859)
(.stop 31 t33904 t33598))))))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33766 t33855)
(.stop 23 t33767 t33855))
(.left true 995312500000000000000000000
(.stop 47 t33768 t33855)
(.stop 23 t33769 t33855)))
(.left false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t33905 t33856)
(.stop 23 t33905 t33857))
(.right true 995312500000000000000000000
(.stop 47 t33930 t33856)
(.stop 31 t33930 t33857)))))
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t33909 t33631)
(.stop 47 t33909 t33862))
(.right false 625000000000000000000000000
(.stop 23 t33910 t33631)
(.stop 23 t33910 t33862)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33909 t33625)
(.stop 23 t33909 t33626))
(.stop 23 t33910 t33931)))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33909 t33627)
(.stop 15 t33910 t33627))
(.left true 631250000000000000000000000
(.stop 15 t33909 t33628)
(.stop 15 t33910 t33628)))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33909 t33629)
(.stop 11 t33910 t33629))
(.left true 631250000000000000000000000
(.stop 15 t33909 t33630)
(.stop 11 t33910 t33630))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t33932 t33868)
(.stop 23 t33933 t33868))
(.stop 23 t33773 t33868))
(.left true 3907812500000000000000000000
(.stop 23 t33774 t33868)
(.left false 625000000000000000000000000
(.stop 11 t33915 t33868)
(.stop 11 t33916 t33868))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t33772 t33869)
(.stop 11 t33773 t33869))
(.right true 3907812500000000000000000000
(.stop 15 t33917 t33870)
(.left true 2160312500000000000000000000
(.stop 11 t33772 t33871)
(.stop 11 t33773 t33871))))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33774 t33869)
(.stop 15 t33775 t33869))
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33774 t33870)
(.stop 11 t33774 t33871))
(.left false 625000000000000000000000000
(.stop 11 t33915 t33934)
(.stop 11 t33916 t33934)))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33760 t33634)
(.right true 503828125000000000000000000
(.stop 95 t33760 t33635)
(.stop 95 t33760 t33643)))
(.stop 95 t33761 t33872))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33760 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33760 t33644)
(.stop 95 t33760 t33645)))
(.stop 95 t33761 t33873)))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33765 t33634)
(.stop 63 t33764 t33634))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33765 t33635)
(.stop 95 t33765 t33643))
(.stop 63 t33764 t33701)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t33765 t33638)
(.right true 503828125000000000000000000
(.stop 95 t33765 t33644)
(.stop 95 t33765 t33645)))
(.right true 412812500000000000000000000
(.stop 63 t33764 t33638)
(.stop 63 t33764 t33688)))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33760 t33689)
(.stop 47 t33761 t33689))
(.left true 412812500000000000000000000
(.stop 63 t33760 t33690)
(.stop 47 t33761 t33690)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33765 t33689)
(.stop 47 t33764 t33689))
(.stop 95 t33904 t33690)))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33903 t33885)
(.stop 31 t33903 t33886))
(.right true 1231953125000000000000000000
(.stop 47 t33904 t33885)
(.stop 31 t33904 t33886))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33760 t33691)
(.stop 47 t33761 t33691))
(.left true 412812500000000000000000000
(.stop 63 t33760 t33692)
(.stop 47 t33761 t33692)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33765 t33691)
(.stop 47 t33764 t33691))
(.stop 95 t33904 t33692)))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t33903 t33935)
(.stop 47 t33903 t33887))
(.right true 1231953125000000000000000000
(.stop 47 t33904 t33935)
(.stop 47 t33904 t33887))))))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33766 t33874)
(.stop 23 t33767 t33874))
(.left true 995312500000000000000000000
(.stop 47 t33768 t33874)
(.stop 23 t33769 t33874)))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t33905 t33875)
(.stop 23 t33905 t33876))
(.left true 995312500000000000000000000
(.stop 31 t33768 t33888)
(.stop 23 t33769 t33888)))
(.left false 625000000000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t33905 t33877)
(.stop 23 t33905 t33878))
(.right true 995312500000000000000000000
(.stop 47 t33930 t33877)
(.stop 23 t33930 t33878))))))
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33772 t33874)
(.stop 23 t33772 t33889))
(.left false 625000000000000000000000000
(.stop 23 t33911 t33890)
(.stop 23 t33912 t33890)))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t33913 t33890)
(.stop 15 t33914 t33890))
(.left false 625000000000000000000000000
(.stop 15 t33915 t33890)
(.stop 15 t33916 t33890)))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t33909 t33710)
(.stop 23 t33909 t33711))
(.stop 23 t33910 t33891))
(.left true 631250000000000000000000000
(.stop 23 t33909 t33720)
(.stop 15 t33910 t33720)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t33909 t33714)
(.stop 23 t33909 t33717))
(.stop 31 t33910 t33892))
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t33909 t33718)
(.stop 15 t33909 t33719))
(.stop 23 t33910 t33893))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33909 t33721)
(.stop 15 t33910 t33721))
(.left true 631250000000000000000000000
(.stop 15 t33909 t33722)
(.stop 15 t33910 t33722)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t33909 t33894)
(.stop 23 t33910 t33894))
(.left true 631250000000000000000000000
(.right true 4435703125000000000000000000
(.stop 11 t33909 t33725)
(.stop 11 t33909 t33726))
(.right true 4435703125000000000000000000
(.stop 11 t33910 t33725)
(.stop 11 t33910 t33726))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t33772 t33899)
(.stop 11 t33773 t33899))
(.left true 2160312500000000000000000000
(.stop 15 t33772 t33900)
(.stop 11 t33773 t33900)))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t33774 t33899)
(.stop 11 t33774 t33900))
(.left false 625000000000000000000000000
(.stop 11 t33915 t33901)
(.stop 11 t33916 t33901))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33917 t33721)
(.stop 15 t33917 t33722))
(.right true 3907812500000000000000000000
(.stop 15 t33917 t33894)
(.left true 2160312500000000000000000000
(.stop 11 t33772 t33902)
(.stop 7 t33773 t33902))))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33774 t33936)
(.right true 3907812500000000000000000000
(.stop 7 t33775 t33721)
(.stop 7 t33775 t33722)))
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t33774 t33894)
(.stop 7 t33774 t33902))
(.right true 3907812500000000000000000000
(.stop 7 t33775 t33894)
(.stop 7 t33775 t33902)))))))))
(.left true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t33805 t33557)
(.stop 63 t33779 t33557))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33805 t33558)
(.stop 95 t33805 t33567))
(.stop 63 t33779 t33852)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33805 t33561)
(.stop 63 t33779 t33561))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33805 t33562)
(.stop 95 t33805 t33570))
(.stop 63 t33779 t33853))))
(.right false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t33808 t33557)
(.stop 95 t33795 t33557))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t33808 t33558)
(.stop 95 t33808 t33567))
(.stop 63 t33795 t33852)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33808 t33561)
(.stop 95 t33795 t33561))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t33808 t33562)
(.stop 95 t33808 t33570))
(.stop 63 t33795 t33853)))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33805 t33607)
(.stop 47 t33779 t33607))
(.stop 63 t33920 t33614))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33805 t33608)
(.stop 47 t33779 t33608))
(.stop 63 t33920 t33618)))
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33808 t33607)
(.stop 47 t33795 t33607))
(.stop 63 t33923 t33614))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33808 t33608)
(.stop 47 t33795 t33608))
(.stop 63 t33923 t33618))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33920 t33860)
(.stop 47 t33923 t33860))
(.left false 875000000000000000000000000
(.stop 63 t33920 t33861)
(.stop 63 t33923 t33861)))))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33800 t33855)
(.stop 23 t33801 t33855))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t33800 t33856)
(.stop 23 t33800 t33857))
(.stop 23 t33801 t33937)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33802 t33855)
(.stop 23 t33804 t33855))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t33802 t33856)
(.stop 23 t33802 t33857))
(.stop 23 t33804 t33937)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33920 t33631)
(.stop 23 t33920 t33862))
(.stop 23 t33924 t33863))
(.left true 631250000000000000000000000
(.stop 23 t33920 t33931)
(.stop 15 t33924 t33931)))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33923 t33631)
(.stop 23 t33923 t33862))
(.stop 23 t33923 t33931))
(.right true 2160312500000000000000000000
(.stop 23 t33925 t33863)
(.stop 15 t33925 t33931))))
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33920 t33870)
(.stop 15 t33924 t33870))
(.left true 631250000000000000000000000
(.stop 23 t33923 t33870)
(.stop 15 t33925 t33870)))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t33920 t33629)
(.stop 11 t33924 t33629))
(.left true 631250000000000000000000000
(.stop 11 t33920 t33630)
(.stop 11 t33924 t33630)))
(.left true 631250000000000000000000000
(.stop 23 t33923 t33871)
(.right false 625000000000000000000000000
(.stop 11 t33925 t33629)
(.stop 11 t33925 t33630)))))))
(.right true 1505000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33805 t33634)
(.stop 63 t33779 t33634))
(.left true 412812500000000000000000000
(.stop 127 t33805 t33701)
(.stop 63 t33779 t33701)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33805 t33638)
(.stop 63 t33779 t33638))
(.left true 412812500000000000000000000
(.stop 127 t33805 t33688)
(.stop 63 t33779 t33688))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33808 t33634)
(.stop 95 t33795 t33634))
(.left true 412812500000000000000000000
(.stop 127 t33808 t33701)
(.stop 63 t33795 t33701)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33808 t33638)
(.stop 95 t33795 t33638))
(.left true 412812500000000000000000000
(.stop 127 t33808 t33688)
(.stop 63 t33795 t33688)))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33805 t33689)
(.stop 47 t33779 t33689))
(.stop 63 t33920 t33690))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33808 t33689)
(.stop 47 t33795 t33689))
(.stop 63 t33923 t33690)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33920 t33885)
(.stop 31 t33920 t33886))
(.right true 1231953125000000000000000000
(.stop 47 t33923 t33885)
(.stop 31 t33923 t33886))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 127 t33920 t33691)
(.stop 95 t33920 t33692))
(.right true 795078125000000000000000000
(.stop 95 t33923 t33691)
(.stop 63 t33923 t33692)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33920 t33935)
(.stop 31 t33920 t33887))
(.right true 1231953125000000000000000000
(.stop 47 t33923 t33935)
(.stop 31 t33923 t33887))))))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t33800 t33874)
(.stop 23 t33801 t33874))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33800 t33888)
(.stop 23 t33801 t33888))
(.left true 995312500000000000000000000
(.stop 47 t33800 t33938)
(.stop 23 t33801 t33938))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.stop 63 t33802 t33874)
(.stop 23 t33804 t33874))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t33802 t33888)
(.stop 23 t33804 t33888))
(.left true 995312500000000000000000000
(.stop 47 t33802 t33938)
(.stop 23 t33804 t33938))))))
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t33920 t33891)
(.stop 23 t33924 t33891))
(.left true 631250000000000000000000000
(.stop 23 t33920 t33720)
(.stop 15 t33924 t33720)))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t33923 t33891)
(.stop 23 t33923 t33720))
(.right true 2160312500000000000000000000
(.stop 23 t33925 t33891)
(.stop 15 t33925 t33720))))
(.left false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t33920 t33892)
(.stop 23 t33924 t33892))
(.left true 631250000000000000000000000
(.stop 23 t33920 t33893)
(.stop 15 t33924 t33893)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t33923 t33892)
(.stop 23 t33925 t33892))
(.left true 631250000000000000000000000
(.stop 23 t33923 t33893)
(.stop 15 t33925 t33893)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33920 t33721)
(.stop 11 t33924 t33721))
(.left true 631250000000000000000000000
(.stop 15 t33923 t33721)
(.stop 11 t33925 t33721)))
(.left false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t33920 t33722)
(.stop 11 t33924 t33722))
(.left true 631250000000000000000000000
(.stop 11 t33923 t33722)
(.stop 11 t33925 t33722))))
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33920 t33894)
(.stop 15 t33924 t33894))
(.left true 631250000000000000000000000
(.stop 15 t33923 t33894)
(.stop 15 t33925 t33894)))
(.left false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33920 t33902)
(.stop 15 t33924 t33902))
(.left true 631250000000000000000000000
(.stop 15 t33923 t33902)
(.right true 4435703125000000000000000000
(.stop 11 t33925 t33725)
(.stop 11 t33925 t33726)))))))))
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t33811 t33868)
(.stop 15 t33812 t33868))
(.left true 2160312500000000000000000000
(.stop 23 t33813 t33868)
(.stop 23 t33814 t33868)))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t33811 t33869)
(.stop 11 t33812 t33869))
(.left true 2160312500000000000000000000
(.stop 11 t33813 t33869)
(.stop 11 t33814 t33869)))
(.left false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33810 t33870)
(.stop 11 t33810 t33871))
(.left true 2160312500000000000000000000
(.stop 15 t33813 t33934)
(.stop 15 t33814 t33934)))))
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33815 t33868)
(.stop 15 t33816 t33868))
(.left true 3907812500000000000000000000
(.left false 937500000000000000000000000
(.stop 11 t33926 t33868)
(.stop 11 t33927 t33868))
(.left false 937500000000000000000000000
(.stop 11 t33819 t33868)
(.stop 23 t33820 t33868))))
(.left false 875000000000000000000000000
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33815 t33869)
(.stop 11 t33816 t33869))
(.left true 3907812500000000000000000000
(.stop 11 t33815 t33934)
(.stop 15 t33816 t33934)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33817 t33869)
(.left false 937500000000000000000000000
(.stop 11 t33819 t33869)
(.stop 11 t33820 t33869)))
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t33817 t33870)
(.stop 7 t33817 t33871))
(.right true 3907812500000000000000000000
(.stop 7 t33818 t33870)
(.stop 7 t33818 t33871)))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33811 t33874)
(.stop 15 t33811 t33889))
(.stop 23 t33812 t33890))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33813 t33874)
(.stop 15 t33813 t33889))
(.right true 631250000000000000000000000
(.stop 15 t33814 t33874)
(.stop 15 t33814 t33889))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 31 t33815 t33890)
(.right true 631250000000000000000000000
(.stop 11 t33816 t33874)
(.stop 11 t33816 t33889)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t33817 t33874)
(.stop 15 t33817 t33889))
(.left false 937500000000000000000000000
(.left true 4435703125000000000000000000
(.stop 11 t33939 t33890)
(.stop 11 t33940 t33890))
(.left true 4435703125000000000000000000
(.stop 11 t33928 t33890)
(.stop 11 t33929 t33890))))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t33811 t33899)
(.stop 11 t33812 t33899))
(.left true 2160312500000000000000000000
(.stop 11 t33811 t33900)
(.stop 11 t33812 t33900)))
(.left true 2160312500000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t33813 t33899)
(.stop 11 t33813 t33900))
(.right false 875000000000000000000000000
(.stop 11 t33814 t33899)
(.stop 11 t33814 t33900))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33810 t33721)
(.stop 11 t33810 t33722))
(.right true 3907812500000000000000000000
(.stop 11 t33810 t33894)
(.stop 15 t33810 t33902)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33941 t33721)
(.stop 15 t33941 t33722))
(.right true 3907812500000000000000000000
(.left true 2160312500000000000000000000
(.stop 7 t33813 t33894)
(.stop 7 t33814 t33894))
(.left true 2160312500000000000000000000
(.stop 7 t33813 t33902)
(.stop 7 t33814 t33902))))))
(.left false 875000000000000000000000000
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33815 t33901)
(.right false 875000000000000000000000000
(.stop 11 t33816 t33899)
(.stop 11 t33816 t33900)))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33815 t33936)
(.stop 11 t33816 t33936))
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t33815 t33894)
(.stop 7 t33815 t33902))
(.right true 3907812500000000000000000000
(.stop 7 t33816 t33894)
(.stop 7 t33816 t33902)))))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t33817 t33899)
(.stop 11 t33817 t33900))
(.right false 875000000000000000000000000
(.stop 23 t33818 t33899)
(.right true 2160312500000000000000000000
(.stop 7 t33818 t33892)
(.stop 7 t33818 t33893))))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t33817 t33936)
(.right true 3907812500000000000000000000
(.stop 7 t33817 t33894)
(.stop 7 t33817 t33902)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t33818 t33721)
(.stop 7 t33818 t33722))
(.right true 3907812500000000000000000000
(.stop 7 t33818 t33894)
(.stop 7 t33818 t33902)))))))))))))

theorem tree00_ok : Route.test 92 359 63941603937671 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R064
