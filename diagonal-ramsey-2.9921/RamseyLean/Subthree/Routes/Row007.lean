import Subthree.CheckedTree
import Subthree.Sides.Part047
import Subthree.Sides.Part048
import Subthree.Sides.Part049
import Subthree.Sides.Part050
import Subthree.Sides.Part051
import Subthree.Sides.Part052
import Subthree.Sides.Part053
import Subthree.Sides.Part054

/-! All 2244 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R007
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,15,4,-9,88075887,61977900827154⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨300,92,0,90⟩
def gy : Grid := ⟨80,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,0,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,0,0,55000000000000000000000000,0,332000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t01355 : Card gx false := ⟨Group047.side01355,Group047.side01355_sound⟩
def t01356 : Card gy true := ⟨Group047.side01356,Group047.side01356_sound⟩
def t01357 : Card gx false := ⟨Group047.side01357,Group047.side01357_sound⟩
def t01358 : Card gx false := ⟨Group047.side01358,Group047.side01358_sound⟩
def t01359 : Card gy true := ⟨Group047.side01359,Group047.side01359_sound⟩
def t01360 : Card gx false := ⟨Group047.side01360,Group047.side01360_sound⟩
def t01361 : Card gy true := ⟨Group047.side01361,Group047.side01361_sound⟩
def t01362 : Card gy true := ⟨Group047.side01362,Group047.side01362_sound⟩
def t01363 : Card gy true := ⟨Group047.side01363,Group047.side01363_sound⟩
def t01364 : Card gx false := ⟨Group047.side01364,Group047.side01364_sound⟩
def t01365 : Card gx false := ⟨Group047.side01365,Group047.side01365_sound⟩
def t01366 : Card gy true := ⟨Group047.side01366,Group047.side01366_sound⟩
def t01367 : Card gy true := ⟨Group047.side01367,Group047.side01367_sound⟩
def t01368 : Card gy true := ⟨Group047.side01368,Group047.side01368_sound⟩
def t01369 : Card gx false := ⟨Group047.side01369,Group047.side01369_sound⟩
def t01370 : Card gx false := ⟨Group047.side01370,Group047.side01370_sound⟩
def t01371 : Card gx false := ⟨Group047.side01371,Group047.side01371_sound⟩
def t01372 : Card gx false := ⟨Group047.side01372,Group047.side01372_sound⟩
def t01373 : Card gx false := ⟨Group047.side01373,Group047.side01373_sound⟩
def t01374 : Card gx false := ⟨Group047.side01374,Group047.side01374_sound⟩
def t01375 : Card gx false := ⟨Group047.side01375,Group047.side01375_sound⟩
def t01376 : Card gy true := ⟨Group047.side01376,Group047.side01376_sound⟩
def t01377 : Card gy true := ⟨Group047.side01377,Group047.side01377_sound⟩
def t01378 : Card gy true := ⟨Group047.side01378,Group047.side01378_sound⟩
def t01379 : Card gx false := ⟨Group047.side01379,Group047.side01379_sound⟩
def t01380 : Card gx false := ⟨Group047.side01380,Group047.side01380_sound⟩
def t01381 : Card gy true := ⟨Group047.side01381,Group047.side01381_sound⟩
def t01382 : Card gy true := ⟨Group047.side01382,Group047.side01382_sound⟩
def t01383 : Card gy true := ⟨Group047.side01383,Group047.side01383_sound⟩
def t01384 : Card gy true := ⟨Group047.side01384,Group047.side01384_sound⟩
def t01385 : Card gy true := ⟨Group047.side01385,Group047.side01385_sound⟩
def t01386 : Card gy true := ⟨Group047.side01386,Group047.side01386_sound⟩
def t01387 : Card gx false := ⟨Group047.side01387,Group047.side01387_sound⟩
def t01388 : Card gy true := ⟨Group047.side01388,Group047.side01388_sound⟩
def t01389 : Card gx false := ⟨Group047.side01389,Group047.side01389_sound⟩
def t01390 : Card gy true := ⟨Group047.side01390,Group047.side01390_sound⟩
def t01391 : Card gx false := ⟨Group047.side01391,Group047.side01391_sound⟩
def t01392 : Card gx false := ⟨Group047.side01392,Group047.side01392_sound⟩
def t01393 : Card gy true := ⟨Group047.side01393,Group047.side01393_sound⟩
def t01394 : Card gx false := ⟨Group047.side01394,Group047.side01394_sound⟩
def t01395 : Card gy true := ⟨Group047.side01395,Group047.side01395_sound⟩
def t01396 : Card gy true := ⟨Group047.side01396,Group047.side01396_sound⟩
def t01397 : Card gx false := ⟨Group047.side01397,Group047.side01397_sound⟩
def t01398 : Card gy true := ⟨Group047.side01398,Group047.side01398_sound⟩
def t01399 : Card gx false := ⟨Group047.side01399,Group047.side01399_sound⟩
def t01400 : Card gy true := ⟨Group048.side01400,Group048.side01400_sound⟩
def t01401 : Card gx false := ⟨Group048.side01401,Group048.side01401_sound⟩
def t01402 : Card gx false := ⟨Group048.side01402,Group048.side01402_sound⟩
def t01403 : Card gx false := ⟨Group048.side01403,Group048.side01403_sound⟩
def t01404 : Card gx false := ⟨Group048.side01404,Group048.side01404_sound⟩
def t01405 : Card gx false := ⟨Group048.side01405,Group048.side01405_sound⟩
def t01406 : Card gx false := ⟨Group048.side01406,Group048.side01406_sound⟩
def t01407 : Card gx false := ⟨Group048.side01407,Group048.side01407_sound⟩
def t01408 : Card gx false := ⟨Group048.side01408,Group048.side01408_sound⟩
def t01409 : Card gx false := ⟨Group048.side01409,Group048.side01409_sound⟩
def t01410 : Card gx false := ⟨Group048.side01410,Group048.side01410_sound⟩
def t01411 : Card gx false := ⟨Group048.side01411,Group048.side01411_sound⟩
def t01412 : Card gx false := ⟨Group048.side01412,Group048.side01412_sound⟩
def t01413 : Card gx false := ⟨Group048.side01413,Group048.side01413_sound⟩
def t01414 : Card gx false := ⟨Group048.side01414,Group048.side01414_sound⟩
def t01415 : Card gx false := ⟨Group048.side01415,Group048.side01415_sound⟩
def t01416 : Card gx false := ⟨Group048.side01416,Group048.side01416_sound⟩
def t01417 : Card gx false := ⟨Group048.side01417,Group048.side01417_sound⟩
def t01418 : Card gx false := ⟨Group048.side01418,Group048.side01418_sound⟩
def t01419 : Card gx false := ⟨Group048.side01419,Group048.side01419_sound⟩
def t01420 : Card gx false := ⟨Group048.side01420,Group048.side01420_sound⟩
def t01421 : Card gx false := ⟨Group048.side01421,Group048.side01421_sound⟩
def t01422 : Card gx false := ⟨Group048.side01422,Group048.side01422_sound⟩
def t01423 : Card gx false := ⟨Group048.side01423,Group048.side01423_sound⟩
def t01424 : Card gx false := ⟨Group048.side01424,Group048.side01424_sound⟩
def t01425 : Card gx false := ⟨Group048.side01425,Group048.side01425_sound⟩
def t01426 : Card gx false := ⟨Group048.side01426,Group048.side01426_sound⟩
def t01427 : Card gx false := ⟨Group048.side01427,Group048.side01427_sound⟩
def t01428 : Card gx false := ⟨Group048.side01428,Group048.side01428_sound⟩
def t01429 : Card gx false := ⟨Group048.side01429,Group048.side01429_sound⟩
def t01430 : Card gx false := ⟨Group048.side01430,Group048.side01430_sound⟩
def t01431 : Card gx false := ⟨Group048.side01431,Group048.side01431_sound⟩
def t01432 : Card gx false := ⟨Group048.side01432,Group048.side01432_sound⟩
def t01433 : Card gy true := ⟨Group048.side01433,Group048.side01433_sound⟩
def t01434 : Card gy true := ⟨Group048.side01434,Group048.side01434_sound⟩
def t01435 : Card gx false := ⟨Group048.side01435,Group048.side01435_sound⟩
def t01436 : Card gx false := ⟨Group048.side01436,Group048.side01436_sound⟩
def t01437 : Card gy true := ⟨Group048.side01437,Group048.side01437_sound⟩
def t01438 : Card gy true := ⟨Group048.side01438,Group048.side01438_sound⟩
def t01439 : Card gx false := ⟨Group048.side01439,Group048.side01439_sound⟩
def t01440 : Card gx false := ⟨Group048.side01440,Group048.side01440_sound⟩
def t01441 : Card gx false := ⟨Group048.side01441,Group048.side01441_sound⟩
def t01442 : Card gx false := ⟨Group048.side01442,Group048.side01442_sound⟩
def t01443 : Card gx false := ⟨Group048.side01443,Group048.side01443_sound⟩
def t01444 : Card gx false := ⟨Group048.side01444,Group048.side01444_sound⟩
def t01445 : Card gx false := ⟨Group048.side01445,Group048.side01445_sound⟩
def t01446 : Card gx false := ⟨Group048.side01446,Group048.side01446_sound⟩
def t01447 : Card gx false := ⟨Group048.side01447,Group048.side01447_sound⟩
def t01448 : Card gx false := ⟨Group048.side01448,Group048.side01448_sound⟩
def t01449 : Card gx false := ⟨Group048.side01449,Group048.side01449_sound⟩
def t01450 : Card gx false := ⟨Group048.side01450,Group048.side01450_sound⟩
def t01451 : Card gx false := ⟨Group048.side01451,Group048.side01451_sound⟩
def t01452 : Card gx false := ⟨Group048.side01452,Group048.side01452_sound⟩
def t01453 : Card gx false := ⟨Group048.side01453,Group048.side01453_sound⟩
def t01454 : Card gx false := ⟨Group048.side01454,Group048.side01454_sound⟩
def t01455 : Card gx false := ⟨Group048.side01455,Group048.side01455_sound⟩
def t01456 : Card gx false := ⟨Group048.side01456,Group048.side01456_sound⟩
def t01457 : Card gx false := ⟨Group048.side01457,Group048.side01457_sound⟩
def t01458 : Card gx false := ⟨Group048.side01458,Group048.side01458_sound⟩
def t01459 : Card gx false := ⟨Group048.side01459,Group048.side01459_sound⟩
def t01460 : Card gx false := ⟨Group048.side01460,Group048.side01460_sound⟩
def t01461 : Card gx false := ⟨Group048.side01461,Group048.side01461_sound⟩
def t01462 : Card gx false := ⟨Group048.side01462,Group048.side01462_sound⟩
def t01463 : Card gx false := ⟨Group048.side01463,Group048.side01463_sound⟩
def t01464 : Card gx false := ⟨Group048.side01464,Group048.side01464_sound⟩
def t01465 : Card gx false := ⟨Group048.side01465,Group048.side01465_sound⟩
def t01466 : Card gx false := ⟨Group048.side01466,Group048.side01466_sound⟩
def t01467 : Card gx false := ⟨Group048.side01467,Group048.side01467_sound⟩
def t01468 : Card gx false := ⟨Group048.side01468,Group048.side01468_sound⟩
def t01469 : Card gx false := ⟨Group048.side01469,Group048.side01469_sound⟩
def t01470 : Card gx false := ⟨Group048.side01470,Group048.side01470_sound⟩
def t01471 : Card gx false := ⟨Group048.side01471,Group048.side01471_sound⟩
def t01472 : Card gx false := ⟨Group048.side01472,Group048.side01472_sound⟩
def t01473 : Card gx false := ⟨Group048.side01473,Group048.side01473_sound⟩
def t01474 : Card gx false := ⟨Group048.side01474,Group048.side01474_sound⟩
def t01475 : Card gx false := ⟨Group048.side01475,Group048.side01475_sound⟩
def t01476 : Card gx false := ⟨Group048.side01476,Group048.side01476_sound⟩
def t01477 : Card gx false := ⟨Group048.side01477,Group048.side01477_sound⟩
def t01478 : Card gx false := ⟨Group048.side01478,Group048.side01478_sound⟩
def t01479 : Card gx false := ⟨Group048.side01479,Group048.side01479_sound⟩
def t01480 : Card gx false := ⟨Group048.side01480,Group048.side01480_sound⟩
def t01481 : Card gx false := ⟨Group048.side01481,Group048.side01481_sound⟩
def t01482 : Card gx false := ⟨Group048.side01482,Group048.side01482_sound⟩
def t01483 : Card gx false := ⟨Group048.side01483,Group048.side01483_sound⟩
def t01484 : Card gx false := ⟨Group048.side01484,Group048.side01484_sound⟩
def t01485 : Card gx false := ⟨Group048.side01485,Group048.side01485_sound⟩
def t01486 : Card gx false := ⟨Group048.side01486,Group048.side01486_sound⟩
def t01487 : Card gx false := ⟨Group048.side01487,Group048.side01487_sound⟩
def t01488 : Card gx false := ⟨Group048.side01488,Group048.side01488_sound⟩
def t01489 : Card gx false := ⟨Group048.side01489,Group048.side01489_sound⟩
def t01490 : Card gx false := ⟨Group048.side01490,Group048.side01490_sound⟩
def t01491 : Card gx false := ⟨Group048.side01491,Group048.side01491_sound⟩
def t01492 : Card gx false := ⟨Group048.side01492,Group048.side01492_sound⟩
def t01493 : Card gx false := ⟨Group048.side01493,Group048.side01493_sound⟩
def t01494 : Card gx false := ⟨Group048.side01494,Group048.side01494_sound⟩
def t01495 : Card gx false := ⟨Group048.side01495,Group048.side01495_sound⟩
def t01496 : Card gx false := ⟨Group048.side01496,Group048.side01496_sound⟩
def t01497 : Card gx false := ⟨Group048.side01497,Group048.side01497_sound⟩
def t01498 : Card gx false := ⟨Group048.side01498,Group048.side01498_sound⟩
def t01499 : Card gx false := ⟨Group048.side01499,Group048.side01499_sound⟩
def t01500 : Card gx false := ⟨Group048.side01500,Group048.side01500_sound⟩
def t01501 : Card gx false := ⟨Group048.side01501,Group048.side01501_sound⟩
def t01502 : Card gx false := ⟨Group049.side01502,Group049.side01502_sound⟩
def t01503 : Card gx false := ⟨Group049.side01503,Group049.side01503_sound⟩
def t01504 : Card gx false := ⟨Group049.side01504,Group049.side01504_sound⟩
def t01505 : Card gx false := ⟨Group049.side01505,Group049.side01505_sound⟩
def t01506 : Card gx false := ⟨Group049.side01506,Group049.side01506_sound⟩
def t01507 : Card gx false := ⟨Group049.side01507,Group049.side01507_sound⟩
def t01508 : Card gx false := ⟨Group049.side01508,Group049.side01508_sound⟩
def t01509 : Card gx false := ⟨Group049.side01509,Group049.side01509_sound⟩
def t01510 : Card gy true := ⟨Group049.side01510,Group049.side01510_sound⟩
def t01511 : Card gy true := ⟨Group049.side01511,Group049.side01511_sound⟩
def t01512 : Card gx false := ⟨Group049.side01512,Group049.side01512_sound⟩
def t01513 : Card gx false := ⟨Group049.side01513,Group049.side01513_sound⟩
def t01514 : Card gy true := ⟨Group049.side01514,Group049.side01514_sound⟩
def t01515 : Card gy true := ⟨Group049.side01515,Group049.side01515_sound⟩
def t01516 : Card gx false := ⟨Group049.side01516,Group049.side01516_sound⟩
def t01517 : Card gx false := ⟨Group049.side01517,Group049.side01517_sound⟩
def t01518 : Card gx false := ⟨Group049.side01518,Group049.side01518_sound⟩
def t01519 : Card gx false := ⟨Group049.side01519,Group049.side01519_sound⟩
def t01520 : Card gx false := ⟨Group049.side01520,Group049.side01520_sound⟩
def t01521 : Card gx false := ⟨Group049.side01521,Group049.side01521_sound⟩
def t01522 : Card gx false := ⟨Group049.side01522,Group049.side01522_sound⟩
def t01523 : Card gx false := ⟨Group049.side01523,Group049.side01523_sound⟩
def t01524 : Card gx false := ⟨Group049.side01524,Group049.side01524_sound⟩
def t01525 : Card gx false := ⟨Group049.side01525,Group049.side01525_sound⟩
def t01526 : Card gx false := ⟨Group049.side01526,Group049.side01526_sound⟩
def t01527 : Card gx false := ⟨Group049.side01527,Group049.side01527_sound⟩
def t01528 : Card gx false := ⟨Group049.side01528,Group049.side01528_sound⟩
def t01529 : Card gx false := ⟨Group049.side01529,Group049.side01529_sound⟩
def t01530 : Card gy true := ⟨Group049.side01530,Group049.side01530_sound⟩
def t01531 : Card gx false := ⟨Group049.side01531,Group049.side01531_sound⟩
def t01532 : Card gx false := ⟨Group049.side01532,Group049.side01532_sound⟩
def t01533 : Card gx false := ⟨Group049.side01533,Group049.side01533_sound⟩
def t01534 : Card gx false := ⟨Group049.side01534,Group049.side01534_sound⟩
def t01535 : Card gx false := ⟨Group049.side01535,Group049.side01535_sound⟩
def t01536 : Card gx false := ⟨Group049.side01536,Group049.side01536_sound⟩
def t01537 : Card gx false := ⟨Group049.side01537,Group049.side01537_sound⟩
def t01538 : Card gx false := ⟨Group049.side01538,Group049.side01538_sound⟩
def t01539 : Card gx false := ⟨Group049.side01539,Group049.side01539_sound⟩
def t01540 : Card gx false := ⟨Group049.side01540,Group049.side01540_sound⟩
def t01541 : Card gx false := ⟨Group049.side01541,Group049.side01541_sound⟩
def t01542 : Card gx false := ⟨Group049.side01542,Group049.side01542_sound⟩
def t01543 : Card gx false := ⟨Group049.side01543,Group049.side01543_sound⟩
def t01544 : Card gx false := ⟨Group049.side01544,Group049.side01544_sound⟩
def t01545 : Card gx false := ⟨Group049.side01545,Group049.side01545_sound⟩
def t01546 : Card gx false := ⟨Group049.side01546,Group049.side01546_sound⟩
def t01547 : Card gx false := ⟨Group049.side01547,Group049.side01547_sound⟩
def t01548 : Card gx false := ⟨Group049.side01548,Group049.side01548_sound⟩
def t01549 : Card gx false := ⟨Group049.side01549,Group049.side01549_sound⟩
def t01550 : Card gx false := ⟨Group049.side01550,Group049.side01550_sound⟩
def t01551 : Card gx false := ⟨Group049.side01551,Group049.side01551_sound⟩
def t01552 : Card gx false := ⟨Group049.side01552,Group049.side01552_sound⟩
def t01553 : Card gx false := ⟨Group049.side01553,Group049.side01553_sound⟩
def t01554 : Card gx false := ⟨Group049.side01554,Group049.side01554_sound⟩
def t01555 : Card gx false := ⟨Group049.side01555,Group049.side01555_sound⟩
def t01556 : Card gx false := ⟨Group049.side01556,Group049.side01556_sound⟩
def t01557 : Card gx false := ⟨Group049.side01557,Group049.side01557_sound⟩
def t01558 : Card gx false := ⟨Group049.side01558,Group049.side01558_sound⟩
def t01559 : Card gx false := ⟨Group049.side01559,Group049.side01559_sound⟩
def t01560 : Card gx false := ⟨Group049.side01560,Group049.side01560_sound⟩
def t01561 : Card gx false := ⟨Group049.side01561,Group049.side01561_sound⟩
def t01562 : Card gx false := ⟨Group049.side01562,Group049.side01562_sound⟩
def t01563 : Card gx false := ⟨Group049.side01563,Group049.side01563_sound⟩
def t01564 : Card gx false := ⟨Group049.side01564,Group049.side01564_sound⟩
def t01565 : Card gx false := ⟨Group049.side01565,Group049.side01565_sound⟩
def t01566 : Card gx false := ⟨Group049.side01566,Group049.side01566_sound⟩
def t01567 : Card gx false := ⟨Group049.side01567,Group049.side01567_sound⟩
def t01568 : Card gx false := ⟨Group049.side01568,Group049.side01568_sound⟩
def t01569 : Card gx false := ⟨Group049.side01569,Group049.side01569_sound⟩
def t01570 : Card gx false := ⟨Group049.side01570,Group049.side01570_sound⟩
def t01571 : Card gx false := ⟨Group049.side01571,Group049.side01571_sound⟩
def t01572 : Card gx false := ⟨Group049.side01572,Group049.side01572_sound⟩
def t01573 : Card gx false := ⟨Group049.side01573,Group049.side01573_sound⟩
def t01574 : Card gx false := ⟨Group049.side01574,Group049.side01574_sound⟩
def t01575 : Card gx false := ⟨Group049.side01575,Group049.side01575_sound⟩
def t01576 : Card gx false := ⟨Group049.side01576,Group049.side01576_sound⟩
def t01577 : Card gx false := ⟨Group049.side01577,Group049.side01577_sound⟩
def t01578 : Card gx false := ⟨Group049.side01578,Group049.side01578_sound⟩
def t01579 : Card gx false := ⟨Group049.side01579,Group049.side01579_sound⟩
def t01580 : Card gx false := ⟨Group049.side01580,Group049.side01580_sound⟩
def t01581 : Card gx false := ⟨Group049.side01581,Group049.side01581_sound⟩
def t01582 : Card gx false := ⟨Group049.side01582,Group049.side01582_sound⟩
def t01583 : Card gx false := ⟨Group049.side01583,Group049.side01583_sound⟩
def t01584 : Card gx false := ⟨Group049.side01584,Group049.side01584_sound⟩
def t01585 : Card gx false := ⟨Group049.side01585,Group049.side01585_sound⟩
def t01586 : Card gx false := ⟨Group049.side01586,Group049.side01586_sound⟩
def t01587 : Card gx false := ⟨Group049.side01587,Group049.side01587_sound⟩
def t01588 : Card gx false := ⟨Group049.side01588,Group049.side01588_sound⟩
def t01589 : Card gx false := ⟨Group049.side01589,Group049.side01589_sound⟩
def t01590 : Card gx false := ⟨Group049.side01590,Group049.side01590_sound⟩
def t01591 : Card gx false := ⟨Group049.side01591,Group049.side01591_sound⟩
def t01592 : Card gx false := ⟨Group049.side01592,Group049.side01592_sound⟩
def t01593 : Card gx false := ⟨Group049.side01593,Group049.side01593_sound⟩
def t01594 : Card gx false := ⟨Group049.side01594,Group049.side01594_sound⟩
def t01595 : Card gx false := ⟨Group049.side01595,Group049.side01595_sound⟩
def t01596 : Card gx false := ⟨Group049.side01596,Group049.side01596_sound⟩
def t01597 : Card gx false := ⟨Group050.side01597,Group050.side01597_sound⟩
def t01598 : Card gx false := ⟨Group050.side01598,Group050.side01598_sound⟩
def t01599 : Card gx false := ⟨Group050.side01599,Group050.side01599_sound⟩
def t01600 : Card gx false := ⟨Group050.side01600,Group050.side01600_sound⟩
def t01601 : Card gx false := ⟨Group050.side01601,Group050.side01601_sound⟩
def t01602 : Card gx false := ⟨Group050.side01602,Group050.side01602_sound⟩
def t01603 : Card gx false := ⟨Group050.side01603,Group050.side01603_sound⟩
def t01604 : Card gx false := ⟨Group050.side01604,Group050.side01604_sound⟩
def t01605 : Card gx false := ⟨Group050.side01605,Group050.side01605_sound⟩
def t01606 : Card gx false := ⟨Group050.side01606,Group050.side01606_sound⟩
def t01607 : Card gx false := ⟨Group050.side01607,Group050.side01607_sound⟩
def t01608 : Card gx false := ⟨Group050.side01608,Group050.side01608_sound⟩
def t01609 : Card gx false := ⟨Group050.side01609,Group050.side01609_sound⟩
def t01610 : Card gx false := ⟨Group050.side01610,Group050.side01610_sound⟩
def t01611 : Card gx false := ⟨Group050.side01611,Group050.side01611_sound⟩
def t01612 : Card gx false := ⟨Group050.side01612,Group050.side01612_sound⟩
def t01613 : Card gx false := ⟨Group050.side01613,Group050.side01613_sound⟩
def t01614 : Card gx false := ⟨Group050.side01614,Group050.side01614_sound⟩
def t01615 : Card gx false := ⟨Group050.side01615,Group050.side01615_sound⟩
def t01616 : Card gx false := ⟨Group050.side01616,Group050.side01616_sound⟩
def t01617 : Card gx false := ⟨Group050.side01617,Group050.side01617_sound⟩
def t01618 : Card gx false := ⟨Group050.side01618,Group050.side01618_sound⟩
def t01619 : Card gx false := ⟨Group050.side01619,Group050.side01619_sound⟩
def t01620 : Card gx false := ⟨Group050.side01620,Group050.side01620_sound⟩
def t01621 : Card gx false := ⟨Group050.side01621,Group050.side01621_sound⟩
def t01622 : Card gx false := ⟨Group050.side01622,Group050.side01622_sound⟩
def t01623 : Card gx false := ⟨Group050.side01623,Group050.side01623_sound⟩
def t01624 : Card gx false := ⟨Group050.side01624,Group050.side01624_sound⟩
def t01625 : Card gx false := ⟨Group050.side01625,Group050.side01625_sound⟩
def t01626 : Card gx false := ⟨Group050.side01626,Group050.side01626_sound⟩
def t01627 : Card gx false := ⟨Group050.side01627,Group050.side01627_sound⟩
def t01628 : Card gx false := ⟨Group050.side01628,Group050.side01628_sound⟩
def t01629 : Card gx false := ⟨Group050.side01629,Group050.side01629_sound⟩
def t01630 : Card gx false := ⟨Group050.side01630,Group050.side01630_sound⟩
def t01631 : Card gx false := ⟨Group050.side01631,Group050.side01631_sound⟩
def t01632 : Card gx false := ⟨Group050.side01632,Group050.side01632_sound⟩
def t01633 : Card gx false := ⟨Group050.side01633,Group050.side01633_sound⟩
def t01634 : Card gx false := ⟨Group050.side01634,Group050.side01634_sound⟩
def t01635 : Card gx false := ⟨Group050.side01635,Group050.side01635_sound⟩
def t01636 : Card gx false := ⟨Group050.side01636,Group050.side01636_sound⟩
def t01637 : Card gx false := ⟨Group050.side01637,Group050.side01637_sound⟩
def t01638 : Card gx false := ⟨Group050.side01638,Group050.side01638_sound⟩
def t01639 : Card gx false := ⟨Group050.side01639,Group050.side01639_sound⟩
def t01640 : Card gx false := ⟨Group050.side01640,Group050.side01640_sound⟩
def t01641 : Card gx false := ⟨Group050.side01641,Group050.side01641_sound⟩
def t01642 : Card gx false := ⟨Group050.side01642,Group050.side01642_sound⟩
def t01643 : Card gx false := ⟨Group050.side01643,Group050.side01643_sound⟩
def t01644 : Card gx false := ⟨Group050.side01644,Group050.side01644_sound⟩
def t01645 : Card gx false := ⟨Group050.side01645,Group050.side01645_sound⟩
def t01646 : Card gx false := ⟨Group050.side01646,Group050.side01646_sound⟩
def t01647 : Card gx false := ⟨Group050.side01647,Group050.side01647_sound⟩
def t01648 : Card gx false := ⟨Group050.side01648,Group050.side01648_sound⟩
def t01649 : Card gx false := ⟨Group050.side01649,Group050.side01649_sound⟩
def t01650 : Card gx false := ⟨Group050.side01650,Group050.side01650_sound⟩
def t01651 : Card gx false := ⟨Group050.side01651,Group050.side01651_sound⟩
def t01652 : Card gx false := ⟨Group050.side01652,Group050.side01652_sound⟩
def t01653 : Card gx false := ⟨Group050.side01653,Group050.side01653_sound⟩
def t01654 : Card gx false := ⟨Group050.side01654,Group050.side01654_sound⟩
def t01655 : Card gx false := ⟨Group050.side01655,Group050.side01655_sound⟩
def t01656 : Card gx false := ⟨Group050.side01656,Group050.side01656_sound⟩
def t01657 : Card gx false := ⟨Group050.side01657,Group050.side01657_sound⟩
def t01658 : Card gx false := ⟨Group050.side01658,Group050.side01658_sound⟩
def t01659 : Card gx false := ⟨Group050.side01659,Group050.side01659_sound⟩
def t01660 : Card gx false := ⟨Group050.side01660,Group050.side01660_sound⟩
def t01661 : Card gx false := ⟨Group050.side01661,Group050.side01661_sound⟩
def t01662 : Card gx false := ⟨Group050.side01662,Group050.side01662_sound⟩
def t01663 : Card gx false := ⟨Group050.side01663,Group050.side01663_sound⟩
def t01664 : Card gx false := ⟨Group050.side01664,Group050.side01664_sound⟩
def t01665 : Card gx false := ⟨Group050.side01665,Group050.side01665_sound⟩
def t01666 : Card gx false := ⟨Group050.side01666,Group050.side01666_sound⟩
def t01667 : Card gx false := ⟨Group050.side01667,Group050.side01667_sound⟩
def t01668 : Card gx false := ⟨Group050.side01668,Group050.side01668_sound⟩
def t01669 : Card gx false := ⟨Group050.side01669,Group050.side01669_sound⟩
def t01670 : Card gx false := ⟨Group050.side01670,Group050.side01670_sound⟩
def t01671 : Card gx false := ⟨Group050.side01671,Group050.side01671_sound⟩
def t01672 : Card gx false := ⟨Group050.side01672,Group050.side01672_sound⟩
def t01673 : Card gx false := ⟨Group050.side01673,Group050.side01673_sound⟩
def t01674 : Card gx false := ⟨Group050.side01674,Group050.side01674_sound⟩
def t01675 : Card gx false := ⟨Group050.side01675,Group050.side01675_sound⟩
def t01676 : Card gx false := ⟨Group050.side01676,Group050.side01676_sound⟩
def t01677 : Card gx false := ⟨Group050.side01677,Group050.side01677_sound⟩
def t01678 : Card gx false := ⟨Group050.side01678,Group050.side01678_sound⟩
def t01679 : Card gx false := ⟨Group050.side01679,Group050.side01679_sound⟩
def t01680 : Card gx false := ⟨Group050.side01680,Group050.side01680_sound⟩
def t01681 : Card gx false := ⟨Group050.side01681,Group050.side01681_sound⟩
def t01682 : Card gx false := ⟨Group050.side01682,Group050.side01682_sound⟩
def t01683 : Card gx false := ⟨Group051.side01683,Group051.side01683_sound⟩
def t01684 : Card gx false := ⟨Group051.side01684,Group051.side01684_sound⟩
def t01685 : Card gx false := ⟨Group051.side01685,Group051.side01685_sound⟩
def t01686 : Card gx false := ⟨Group051.side01686,Group051.side01686_sound⟩
def t01687 : Card gx false := ⟨Group051.side01687,Group051.side01687_sound⟩
def t01688 : Card gx false := ⟨Group051.side01688,Group051.side01688_sound⟩
def t01689 : Card gx false := ⟨Group051.side01689,Group051.side01689_sound⟩
def t01690 : Card gx false := ⟨Group051.side01690,Group051.side01690_sound⟩
def t01691 : Card gx false := ⟨Group051.side01691,Group051.side01691_sound⟩
def t01692 : Card gx false := ⟨Group051.side01692,Group051.side01692_sound⟩
def t01693 : Card gx false := ⟨Group051.side01693,Group051.side01693_sound⟩
def t01694 : Card gx false := ⟨Group051.side01694,Group051.side01694_sound⟩
def t01695 : Card gx false := ⟨Group051.side01695,Group051.side01695_sound⟩
def t01696 : Card gx false := ⟨Group051.side01696,Group051.side01696_sound⟩
def t01697 : Card gx false := ⟨Group051.side01697,Group051.side01697_sound⟩
def t01698 : Card gx false := ⟨Group051.side01698,Group051.side01698_sound⟩
def t01699 : Card gx false := ⟨Group051.side01699,Group051.side01699_sound⟩
def t01700 : Card gy true := ⟨Group051.side01700,Group051.side01700_sound⟩
def t01701 : Card gy true := ⟨Group051.side01701,Group051.side01701_sound⟩
def t01702 : Card gx false := ⟨Group051.side01702,Group051.side01702_sound⟩
def t01703 : Card gy true := ⟨Group051.side01703,Group051.side01703_sound⟩
def t01704 : Card gy true := ⟨Group051.side01704,Group051.side01704_sound⟩
def t01705 : Card gx false := ⟨Group051.side01705,Group051.side01705_sound⟩
def t01706 : Card gx false := ⟨Group051.side01706,Group051.side01706_sound⟩
def t01707 : Card gy true := ⟨Group051.side01707,Group051.side01707_sound⟩
def t01708 : Card gy true := ⟨Group051.side01708,Group051.side01708_sound⟩
def t01709 : Card gy true := ⟨Group051.side01709,Group051.side01709_sound⟩
def t01710 : Card gy true := ⟨Group051.side01710,Group051.side01710_sound⟩
def t01711 : Card gx false := ⟨Group051.side01711,Group051.side01711_sound⟩
def t01712 : Card gx false := ⟨Group051.side01712,Group051.side01712_sound⟩
def t01713 : Card gx false := ⟨Group051.side01713,Group051.side01713_sound⟩
def t01714 : Card gy true := ⟨Group051.side01714,Group051.side01714_sound⟩
def t01715 : Card gy true := ⟨Group051.side01715,Group051.side01715_sound⟩
def t01716 : Card gx false := ⟨Group051.side01716,Group051.side01716_sound⟩
def t01717 : Card gx false := ⟨Group051.side01717,Group051.side01717_sound⟩
def t01718 : Card gx false := ⟨Group051.side01718,Group051.side01718_sound⟩
def t01719 : Card gx false := ⟨Group051.side01719,Group051.side01719_sound⟩
def t01720 : Card gx false := ⟨Group051.side01720,Group051.side01720_sound⟩
def t01721 : Card gx false := ⟨Group051.side01721,Group051.side01721_sound⟩
def t01722 : Card gx false := ⟨Group051.side01722,Group051.side01722_sound⟩
def t01723 : Card gx false := ⟨Group051.side01723,Group051.side01723_sound⟩
def t01724 : Card gx false := ⟨Group051.side01724,Group051.side01724_sound⟩
def t01725 : Card gx false := ⟨Group051.side01725,Group051.side01725_sound⟩
def t01726 : Card gx false := ⟨Group051.side01726,Group051.side01726_sound⟩
def t01727 : Card gx false := ⟨Group051.side01727,Group051.side01727_sound⟩
def t01728 : Card gx false := ⟨Group051.side01728,Group051.side01728_sound⟩
def t01729 : Card gx false := ⟨Group051.side01729,Group051.side01729_sound⟩
def t01730 : Card gx false := ⟨Group051.side01730,Group051.side01730_sound⟩
def t01731 : Card gx false := ⟨Group051.side01731,Group051.side01731_sound⟩
def t01732 : Card gx false := ⟨Group051.side01732,Group051.side01732_sound⟩
def t01733 : Card gx false := ⟨Group051.side01733,Group051.side01733_sound⟩
def t01734 : Card gx false := ⟨Group051.side01734,Group051.side01734_sound⟩
def t01735 : Card gx false := ⟨Group051.side01735,Group051.side01735_sound⟩
def t01736 : Card gx false := ⟨Group051.side01736,Group051.side01736_sound⟩
def t01737 : Card gx false := ⟨Group051.side01737,Group051.side01737_sound⟩
def t01738 : Card gx false := ⟨Group051.side01738,Group051.side01738_sound⟩
def t01739 : Card gx false := ⟨Group051.side01739,Group051.side01739_sound⟩
def t01740 : Card gx false := ⟨Group051.side01740,Group051.side01740_sound⟩
def t01741 : Card gx false := ⟨Group051.side01741,Group051.side01741_sound⟩
def t01742 : Card gx false := ⟨Group051.side01742,Group051.side01742_sound⟩
def t01743 : Card gx false := ⟨Group051.side01743,Group051.side01743_sound⟩
def t01744 : Card gx false := ⟨Group051.side01744,Group051.side01744_sound⟩
def t01745 : Card gx false := ⟨Group051.side01745,Group051.side01745_sound⟩
def t01746 : Card gx false := ⟨Group051.side01746,Group051.side01746_sound⟩
def t01747 : Card gx false := ⟨Group051.side01747,Group051.side01747_sound⟩
def t01748 : Card gx false := ⟨Group051.side01748,Group051.side01748_sound⟩
def t01749 : Card gx false := ⟨Group051.side01749,Group051.side01749_sound⟩
def t01750 : Card gx false := ⟨Group051.side01750,Group051.side01750_sound⟩
def t01751 : Card gx false := ⟨Group051.side01751,Group051.side01751_sound⟩
def t01752 : Card gx false := ⟨Group051.side01752,Group051.side01752_sound⟩
def t01753 : Card gx false := ⟨Group051.side01753,Group051.side01753_sound⟩
def t01754 : Card gx false := ⟨Group052.side01754,Group052.side01754_sound⟩
def t01755 : Card gx false := ⟨Group052.side01755,Group052.side01755_sound⟩
def t01756 : Card gx false := ⟨Group052.side01756,Group052.side01756_sound⟩
def t01757 : Card gx false := ⟨Group052.side01757,Group052.side01757_sound⟩
def t01758 : Card gx false := ⟨Group052.side01758,Group052.side01758_sound⟩
def t01759 : Card gx false := ⟨Group052.side01759,Group052.side01759_sound⟩
def t01760 : Card gx false := ⟨Group052.side01760,Group052.side01760_sound⟩
def t01761 : Card gx false := ⟨Group052.side01761,Group052.side01761_sound⟩
def t01762 : Card gx false := ⟨Group052.side01762,Group052.side01762_sound⟩
def t01763 : Card gx false := ⟨Group052.side01763,Group052.side01763_sound⟩
def t01764 : Card gx false := ⟨Group052.side01764,Group052.side01764_sound⟩
def t01765 : Card gx false := ⟨Group052.side01765,Group052.side01765_sound⟩
def t01766 : Card gx false := ⟨Group052.side01766,Group052.side01766_sound⟩
def t01767 : Card gx false := ⟨Group052.side01767,Group052.side01767_sound⟩
def t01768 : Card gx false := ⟨Group052.side01768,Group052.side01768_sound⟩
def t01769 : Card gx false := ⟨Group052.side01769,Group052.side01769_sound⟩
def t01770 : Card gx false := ⟨Group052.side01770,Group052.side01770_sound⟩
def t01771 : Card gx false := ⟨Group052.side01771,Group052.side01771_sound⟩
def t01772 : Card gx false := ⟨Group052.side01772,Group052.side01772_sound⟩
def t01773 : Card gx false := ⟨Group052.side01773,Group052.side01773_sound⟩
def t01774 : Card gx false := ⟨Group052.side01774,Group052.side01774_sound⟩
def t01775 : Card gx false := ⟨Group052.side01775,Group052.side01775_sound⟩
def t01776 : Card gx false := ⟨Group052.side01776,Group052.side01776_sound⟩
def t01777 : Card gx false := ⟨Group052.side01777,Group052.side01777_sound⟩
def t01778 : Card gx false := ⟨Group052.side01778,Group052.side01778_sound⟩
def t01779 : Card gx false := ⟨Group052.side01779,Group052.side01779_sound⟩
def t01780 : Card gx false := ⟨Group052.side01780,Group052.side01780_sound⟩
def t01781 : Card gx false := ⟨Group052.side01781,Group052.side01781_sound⟩
def t01782 : Card gx false := ⟨Group052.side01782,Group052.side01782_sound⟩
def t01783 : Card gx false := ⟨Group052.side01783,Group052.side01783_sound⟩
def t01784 : Card gx false := ⟨Group052.side01784,Group052.side01784_sound⟩
def t01785 : Card gx false := ⟨Group052.side01785,Group052.side01785_sound⟩
def t01786 : Card gx false := ⟨Group052.side01786,Group052.side01786_sound⟩
def t01787 : Card gx false := ⟨Group052.side01787,Group052.side01787_sound⟩
def t01788 : Card gx false := ⟨Group052.side01788,Group052.side01788_sound⟩
def t01789 : Card gx false := ⟨Group052.side01789,Group052.side01789_sound⟩
def t01790 : Card gx false := ⟨Group052.side01790,Group052.side01790_sound⟩
def t01791 : Card gx false := ⟨Group052.side01791,Group052.side01791_sound⟩
def t01792 : Card gx false := ⟨Group052.side01792,Group052.side01792_sound⟩
def t01793 : Card gy true := ⟨Group052.side01793,Group052.side01793_sound⟩
def t01794 : Card gy true := ⟨Group052.side01794,Group052.side01794_sound⟩
def t01795 : Card gx false := ⟨Group052.side01795,Group052.side01795_sound⟩
def t01796 : Card gx false := ⟨Group052.side01796,Group052.side01796_sound⟩
def t01797 : Card gx false := ⟨Group052.side01797,Group052.side01797_sound⟩
def t01798 : Card gx false := ⟨Group052.side01798,Group052.side01798_sound⟩
def t01799 : Card gx false := ⟨Group052.side01799,Group052.side01799_sound⟩
def t01800 : Card gx false := ⟨Group052.side01800,Group052.side01800_sound⟩
def t01801 : Card gx false := ⟨Group052.side01801,Group052.side01801_sound⟩
def t01802 : Card gx false := ⟨Group052.side01802,Group052.side01802_sound⟩
def t01803 : Card gx false := ⟨Group052.side01803,Group052.side01803_sound⟩
def t01804 : Card gx false := ⟨Group052.side01804,Group052.side01804_sound⟩
def t01805 : Card gx false := ⟨Group052.side01805,Group052.side01805_sound⟩
def t01806 : Card gx false := ⟨Group052.side01806,Group052.side01806_sound⟩
def t01807 : Card gx false := ⟨Group052.side01807,Group052.side01807_sound⟩
def t01808 : Card gx false := ⟨Group052.side01808,Group052.side01808_sound⟩
def t01809 : Card gx false := ⟨Group052.side01809,Group052.side01809_sound⟩
def t01810 : Card gx false := ⟨Group053.side01810,Group053.side01810_sound⟩
def t01811 : Card gx false := ⟨Group053.side01811,Group053.side01811_sound⟩
def t01812 : Card gx false := ⟨Group053.side01812,Group053.side01812_sound⟩
def t01813 : Card gx false := ⟨Group053.side01813,Group053.side01813_sound⟩
def t01814 : Card gx false := ⟨Group053.side01814,Group053.side01814_sound⟩
def t01815 : Card gx false := ⟨Group053.side01815,Group053.side01815_sound⟩
def t01816 : Card gx false := ⟨Group053.side01816,Group053.side01816_sound⟩
def t01817 : Card gx false := ⟨Group053.side01817,Group053.side01817_sound⟩
def t01818 : Card gx false := ⟨Group053.side01818,Group053.side01818_sound⟩
def t01819 : Card gx false := ⟨Group053.side01819,Group053.side01819_sound⟩
def t01820 : Card gx false := ⟨Group053.side01820,Group053.side01820_sound⟩
def t01821 : Card gx false := ⟨Group053.side01821,Group053.side01821_sound⟩
def t01822 : Card gx false := ⟨Group053.side01822,Group053.side01822_sound⟩
def t01823 : Card gx false := ⟨Group053.side01823,Group053.side01823_sound⟩
def t01824 : Card gx false := ⟨Group053.side01824,Group053.side01824_sound⟩
def t01825 : Card gx false := ⟨Group053.side01825,Group053.side01825_sound⟩
def t01826 : Card gx false := ⟨Group053.side01826,Group053.side01826_sound⟩
def t01827 : Card gx false := ⟨Group053.side01827,Group053.side01827_sound⟩
def t01828 : Card gx false := ⟨Group053.side01828,Group053.side01828_sound⟩
def t01829 : Card gx false := ⟨Group053.side01829,Group053.side01829_sound⟩
def t01830 : Card gx false := ⟨Group053.side01830,Group053.side01830_sound⟩
def t01831 : Card gx false := ⟨Group053.side01831,Group053.side01831_sound⟩
def t01832 : Card gx false := ⟨Group053.side01832,Group053.side01832_sound⟩
def t01833 : Card gx false := ⟨Group053.side01833,Group053.side01833_sound⟩
def t01834 : Card gx false := ⟨Group053.side01834,Group053.side01834_sound⟩
def t01835 : Card gx false := ⟨Group053.side01835,Group053.side01835_sound⟩
def t01836 : Card gx false := ⟨Group053.side01836,Group053.side01836_sound⟩
def t01837 : Card gx false := ⟨Group053.side01837,Group053.side01837_sound⟩
def t01838 : Card gx false := ⟨Group053.side01838,Group053.side01838_sound⟩
def t01839 : Card gx false := ⟨Group053.side01839,Group053.side01839_sound⟩
def t01840 : Card gx false := ⟨Group053.side01840,Group053.side01840_sound⟩
def t01841 : Card gx false := ⟨Group053.side01841,Group053.side01841_sound⟩
def t01842 : Card gx false := ⟨Group053.side01842,Group053.side01842_sound⟩
def t01843 : Card gx false := ⟨Group053.side01843,Group053.side01843_sound⟩
def t01844 : Card gx false := ⟨Group053.side01844,Group053.side01844_sound⟩
def t01845 : Card gx false := ⟨Group053.side01845,Group053.side01845_sound⟩
def t01846 : Card gx false := ⟨Group053.side01846,Group053.side01846_sound⟩
def t01847 : Card gx false := ⟨Group053.side01847,Group053.side01847_sound⟩
def t01848 : Card gx false := ⟨Group053.side01848,Group053.side01848_sound⟩
def t01849 : Card gx false := ⟨Group053.side01849,Group053.side01849_sound⟩
def t01850 : Card gx false := ⟨Group053.side01850,Group053.side01850_sound⟩
def t01851 : Card gx false := ⟨Group053.side01851,Group053.side01851_sound⟩
def t01852 : Card gx false := ⟨Group053.side01852,Group053.side01852_sound⟩
def t01853 : Card gx false := ⟨Group053.side01853,Group053.side01853_sound⟩
def t01854 : Card gx false := ⟨Group053.side01854,Group053.side01854_sound⟩
def t01855 : Card gx false := ⟨Group053.side01855,Group053.side01855_sound⟩
def t01856 : Card gx false := ⟨Group053.side01856,Group053.side01856_sound⟩
def t01857 : Card gx false := ⟨Group053.side01857,Group053.side01857_sound⟩
def t01858 : Card gx false := ⟨Group053.side01858,Group053.side01858_sound⟩
def t01859 : Card gx false := ⟨Group053.side01859,Group053.side01859_sound⟩
def t01860 : Card gx false := ⟨Group053.side01860,Group053.side01860_sound⟩
def t01861 : Card gx false := ⟨Group053.side01861,Group053.side01861_sound⟩
def t01862 : Card gx false := ⟨Group053.side01862,Group053.side01862_sound⟩
def t01863 : Card gx false := ⟨Group053.side01863,Group053.side01863_sound⟩
def t01864 : Card gx false := ⟨Group053.side01864,Group053.side01864_sound⟩
def t01865 : Card gx false := ⟨Group053.side01865,Group053.side01865_sound⟩
def t01866 : Card gx false := ⟨Group053.side01866,Group053.side01866_sound⟩
def t01867 : Card gx false := ⟨Group053.side01867,Group053.side01867_sound⟩
def t01868 : Card gx false := ⟨Group053.side01868,Group053.side01868_sound⟩
def t01869 : Card gx false := ⟨Group053.side01869,Group053.side01869_sound⟩
def t01870 : Card gx false := ⟨Group053.side01870,Group053.side01870_sound⟩
def t01871 : Card gx false := ⟨Group053.side01871,Group053.side01871_sound⟩
def t01872 : Card gx false := ⟨Group053.side01872,Group053.side01872_sound⟩
def t01873 : Card gx false := ⟨Group053.side01873,Group053.side01873_sound⟩
def t01874 : Card gx false := ⟨Group053.side01874,Group053.side01874_sound⟩
def t01875 : Card gx false := ⟨Group053.side01875,Group053.side01875_sound⟩
def t01876 : Card gx false := ⟨Group053.side01876,Group053.side01876_sound⟩
def t01877 : Card gx false := ⟨Group053.side01877,Group053.side01877_sound⟩
def t01878 : Card gx false := ⟨Group053.side01878,Group053.side01878_sound⟩
def t01879 : Card gx false := ⟨Group053.side01879,Group053.side01879_sound⟩
def t01880 : Card gx false := ⟨Group053.side01880,Group053.side01880_sound⟩
def t01881 : Card gx false := ⟨Group053.side01881,Group053.side01881_sound⟩
def t01882 : Card gx false := ⟨Group053.side01882,Group053.side01882_sound⟩
def t01883 : Card gx false := ⟨Group053.side01883,Group053.side01883_sound⟩
def t01884 : Card gx false := ⟨Group053.side01884,Group053.side01884_sound⟩
def t01885 : Card gx false := ⟨Group053.side01885,Group053.side01885_sound⟩
def t01886 : Card gx false := ⟨Group054.side01886,Group054.side01886_sound⟩
def t01887 : Card gx false := ⟨Group054.side01887,Group054.side01887_sound⟩
def t01888 : Card gx false := ⟨Group054.side01888,Group054.side01888_sound⟩
def t01889 : Card gx false := ⟨Group054.side01889,Group054.side01889_sound⟩
def t01890 : Card gx false := ⟨Group054.side01890,Group054.side01890_sound⟩
def t01891 : Card gx false := ⟨Group054.side01891,Group054.side01891_sound⟩
def t01892 : Card gx false := ⟨Group054.side01892,Group054.side01892_sound⟩
def t01893 : Card gx false := ⟨Group054.side01893,Group054.side01893_sound⟩
def t01894 : Card gx false := ⟨Group054.side01894,Group054.side01894_sound⟩
def t01895 : Card gx false := ⟨Group054.side01895,Group054.side01895_sound⟩
def t01896 : Card gx false := ⟨Group054.side01896,Group054.side01896_sound⟩
def t01897 : Card gx false := ⟨Group054.side01897,Group054.side01897_sound⟩
def t01898 : Card gx false := ⟨Group054.side01898,Group054.side01898_sound⟩
def t01899 : Card gx false := ⟨Group054.side01899,Group054.side01899_sound⟩
def t01900 : Card gx false := ⟨Group054.side01900,Group054.side01900_sound⟩
def t01901 : Card gx false := ⟨Group054.side01901,Group054.side01901_sound⟩
def t01902 : Card gx false := ⟨Group054.side01902,Group054.side01902_sound⟩
def t01903 : Card gx false := ⟨Group054.side01903,Group054.side01903_sound⟩
def t01904 : Card gx false := ⟨Group054.side01904,Group054.side01904_sound⟩
def t01905 : Card gx false := ⟨Group054.side01905,Group054.side01905_sound⟩
def t01906 : Card gx false := ⟨Group054.side01906,Group054.side01906_sound⟩
def t01907 : Card gx false := ⟨Group054.side01907,Group054.side01907_sound⟩
def t01908 : Card gx false := ⟨Group054.side01908,Group054.side01908_sound⟩
def t01909 : Card gx false := ⟨Group054.side01909,Group054.side01909_sound⟩
def t01910 : Card gx false := ⟨Group054.side01910,Group054.side01910_sound⟩
def t01911 : Card gx false := ⟨Group054.side01911,Group054.side01911_sound⟩
def t01912 : Card gx false := ⟨Group054.side01912,Group054.side01912_sound⟩
def t01913 : Card gx false := ⟨Group054.side01913,Group054.side01913_sound⟩
def t01914 : Card gx false := ⟨Group054.side01914,Group054.side01914_sound⟩
def t01915 : Card gx false := ⟨Group054.side01915,Group054.side01915_sound⟩
def t01916 : Card gx false := ⟨Group054.side01916,Group054.side01916_sound⟩
def t01917 : Card gx false := ⟨Group054.side01917,Group054.side01917_sound⟩
def t01918 : Card gx false := ⟨Group054.side01918,Group054.side01918_sound⟩
def t01919 : Card gx false := ⟨Group054.side01919,Group054.side01919_sound⟩
def t01920 : Card gx false := ⟨Group054.side01920,Group054.side01920_sound⟩
def t01921 : Card gx false := ⟨Group054.side01921,Group054.side01921_sound⟩
def t01922 : Card gx false := ⟨Group054.side01922,Group054.side01922_sound⟩
def t01923 : Card gx false := ⟨Group054.side01923,Group054.side01923_sound⟩
def t01924 : Card gx false := ⟨Group054.side01924,Group054.side01924_sound⟩
def t01925 : Card gx false := ⟨Group054.side01925,Group054.side01925_sound⟩
def t01926 : Card gx false := ⟨Group054.side01926,Group054.side01926_sound⟩
def t01927 : Card gx false := ⟨Group054.side01927,Group054.side01927_sound⟩
def t01928 : Card gx false := ⟨Group054.side01928,Group054.side01928_sound⟩
def t01929 : Card gx false := ⟨Group054.side01929,Group054.side01929_sound⟩
def t01930 : Card gx false := ⟨Group054.side01930,Group054.side01930_sound⟩
def t01931 : Card gx false := ⟨Group054.side01931,Group054.side01931_sound⟩
def t01932 : Card gx false := ⟨Group054.side01932,Group054.side01932_sound⟩
def t01933 : Card gx false := ⟨Group054.side01933,Group054.side01933_sound⟩
def t01934 : Card gx false := ⟨Group054.side01934,Group054.side01934_sound⟩
def t01935 : Card gx false := ⟨Group054.side01935,Group054.side01935_sound⟩
def t01936 : Card gx false := ⟨Group054.side01936,Group054.side01936_sound⟩
def t01937 : Card gx false := ⟨Group054.side01937,Group054.side01937_sound⟩
def t01938 : Card gx false := ⟨Group054.side01938,Group054.side01938_sound⟩
def t01939 : Card gx false := ⟨Group054.side01939,Group054.side01939_sound⟩
def t01940 : Card gx false := ⟨Group054.side01940,Group054.side01940_sound⟩
def t01941 : Card gx false := ⟨Group054.side01941,Group054.side01941_sound⟩
def t01942 : Card gx false := ⟨Group054.side01942,Group054.side01942_sound⟩
def t01943 : Card gx false := ⟨Group054.side01943,Group054.side01943_sound⟩
def t01944 : Card gx false := ⟨Group054.side01944,Group054.side01944_sound⟩
def t01945 : Card gx false := ⟨Group054.side01945,Group054.side01945_sound⟩
def t01946 : Card gx false := ⟨Group054.side01946,Group054.side01946_sound⟩
def t01947 : Card gx false := ⟨Group054.side01947,Group054.side01947_sound⟩
def t01948 : Card gx false := ⟨Group054.side01948,Group054.side01948_sound⟩
def t01949 : Card gx false := ⟨Group054.side01949,Group054.side01949_sound⟩
def t01950 : Card gx false := ⟨Group054.side01950,Group054.side01950_sound⟩
def t01951 : Card gx false := ⟨Group054.side01951,Group054.side01951_sound⟩
def t01952 : Card gx false := ⟨Group054.side01952,Group054.side01952_sound⟩
def t01953 : Card gx false := ⟨Group054.side01953,Group054.side01953_sound⟩
def t01954 : Card gx false := ⟨Group054.side01954,Group054.side01954_sound⟩
def t01955 : Card gx false := ⟨Group054.side01955,Group054.side01955_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 625000000000000000000000000
(.left false 250000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.left false 125000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01355 t01356)
(.left false 62500000000000000000000000
(.stop 95 t01357 t01356)
(.stop 95 t01358 t01356)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01355 t01359)
(.stop 95 t01360 t01359))
(.left true 9765625000000000000000000
(.stop 95 t01355 t01361)
(.stop 95 t01360 t01361))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01355 t01362)
(.left false 62500000000000000000000000
(.stop 95 t01357 t01362)
(.stop 95 t01358 t01362)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01355 t01363)
(.left false 62500000000000000000000000
(.stop 95 t01357 t01363)
(.left true 32958984375000000000000000
(.stop 95 t01364 t01363)
(.stop 95 t01365 t01363))))
(.left true 9765625000000000000000000
(.stop 95 t01355 t01366)
(.right false 124500000000000000000000000
(.stop 95 t01360 t01367)
(.left false 62500000000000000000000000
(.stop 95 t01357 t01368)
(.stop 95 t01358 t01368)))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01369 t01356)
(.left false 187500000000000000000000000
(.stop 95 t01370 t01356)
(.stop 95 t01371 t01356)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01369 t01359)
(.stop 95 t01369 t01361))
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01370 t01359)
(.stop 95 t01370 t01361))
(.right true 23203125000000000000000000
(.stop 95 t01371 t01359)
(.stop 95 t01371 t01361)))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01369 t01362)
(.left false 187500000000000000000000000
(.stop 95 t01370 t01362)
(.stop 95 t01371 t01362)))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01369 t01363)
(.stop 95 t01369 t01366))
(.right true 23203125000000000000000000
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t01372 t01363)
(.stop 95 t01373 t01363))
(.left true 32958984375000000000000000
(.stop 95 t01374 t01363)
(.stop 95 t01375 t01363)))
(.left false 187500000000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t01370 t01367)
(.stop 95 t01370 t01368))
(.right false 124500000000000000000000000
(.stop 95 t01371 t01367)
(.stop 95 t01371 t01368))))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01355 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01355 t01377)
(.stop 95 t01355 t01378)))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01357 t01376)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01379 t01377)
(.stop 95 t01379 t01378))
(.stop 95 t01380 t01381)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01364 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01364 t01377)
(.stop 95 t01364 t01378)))
(.right true 6875000000000000000000000
(.stop 95 t01365 t01376)
(.stop 127 t01365 t01381)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01355 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01355 t01383)
(.stop 95 t01355 t01384)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 127 t01379 t01385)
(.stop 127 t01380 t01385))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01364 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01364 t01383)
(.stop 95 t01364 t01384)))
(.stop 127 t01365 t01385)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01369 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01369 t01377)
(.stop 95 t01369 t01378)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01370 t01376)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01372 t01377)
(.stop 95 t01372 t01378))
(.right true 23203125000000000000000000
(.stop 95 t01373 t01377)
(.stop 95 t01373 t01378))))
(.right true 6875000000000000000000000
(.stop 95 t01371 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01371 t01377)
(.left true 32958984375000000000000000
(.stop 95 t01374 t01378)
(.stop 95 t01375 t01378))))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01369 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01369 t01383)
(.stop 95 t01369 t01384)))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01372 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01372 t01383)
(.stop 95 t01372 t01384)))
(.right true 6875000000000000000000000
(.stop 95 t01373 t01382)
(.stop 127 t01373 t01386)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01374 t01382)
(.stop 127 t01374 t01386))
(.right true 6875000000000000000000000
(.stop 95 t01375 t01382)
(.stop 127 t01375 t01386))))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 95 t01387 t01388)
(.left false 62500000000000000000000000
(.stop 95 t01389 t01390)
(.stop 95 t01391 t01390)))
(.left false 62500000000000000000000000
(.stop 95 t01392 t01393)
(.stop 95 t01394 t01393)))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 127 t01387 t01395)
(.stop 127 t01387 t01385))
(.left false 62500000000000000000000000
(.stop 127 t01392 t01396)
(.right false 249000000000000000000000000
(.stop 95 t01394 t01395)
(.stop 95 t01394 t01385)))))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01397 t01356)
(.stop 95 t01397 t01398))
(.right true 6875000000000000000000000
(.stop 95 t01399 t01356)
(.stop 95 t01399 t01398)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01397 t01362)
(.stop 95 t01397 t01400))
(.right true 6875000000000000000000000
(.stop 95 t01399 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01399 t01363)
(.stop 95 t01399 t01366)))))
(.left false 187500000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t01401 t01388)
(.stop 127 t01401 t01390))
(.right false 83000000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t01402 t01388)
(.stop 95 t01403 t01388))
(.right true 6875000000000000000000000
(.stop 95 t01404 t01362)
(.stop 127 t01404 t01400)))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01397 t01376)
(.stop 95 t01397 t01381))
(.right true 6875000000000000000000000
(.stop 95 t01399 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01399 t01377)
(.stop 95 t01399 t01378))))
(.left false 187500000000000000000000000
(.stop 127 t01397 t01385)
(.stop 127 t01399 t01385)))
(.left false 187500000000000000000000000
(.right false 249000000000000000000000000
(.stop 127 t01401 t01395)
(.stop 127 t01401 t01385))
(.right false 249000000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t01402 t01395)
(.stop 95 t01403 t01395))
(.stop 127 t01404 t01385))))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t01405 t01393)
(.stop 95 t01406 t01393))
(.left false 62500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01407 t01396)
(.stop 95 t01408 t01396))
(.left true 335235595703125000000000000
(.stop 95 t01409 t01396)
(.stop 95 t01410 t01396))))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t01411 t01393)
(.stop 63 t01412 t01393))
(.left true 514984130859375000000000000
(.left false 62500000000000000000000000
(.stop 95 t01413 t01396)
(.stop 95 t01414 t01396))
(.left false 62500000000000000000000000
(.stop 63 t01415 t01396)
(.stop 63 t01416 t01396)))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 187500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01417 t01393)
(.stop 95 t01418 t01393))
(.left true 335235595703125000000000000
(.stop 95 t01419 t01393)
(.stop 95 t01420 t01393)))
(.left false 187500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01417 t01396)
(.stop 95 t01418 t01396))
(.left true 335235595703125000000000000
(.stop 127 t01419 t01396)
(.right false 249000000000000000000000000
(.stop 95 t01420 t01395)
(.stop 95 t01420 t01385)))))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t01421 t01393)
(.stop 63 t01422 t01393))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 95 t01421 t01395)
(.stop 95 t01421 t01385))
(.stop 95 t01422 t01396)))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t01423 t01393)
(.stop 95 t01424 t01393))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 95 t01423 t01395)
(.left true 465183258056640625000000000
(.stop 95 t01425 t01385)
(.stop 95 t01426 t01385)))
(.right false 249000000000000000000000000
(.stop 95 t01424 t01395)
(.left true 568218231201171875000000000
(.stop 95 t01427 t01385)
(.stop 95 t01428 t01385))))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01429 t01356)
(.stop 95 t01430 t01356))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01429 t01359)
(.stop 95 t01430 t01359))
(.stop 95 t01431 t01361)))
(.right true 6875000000000000000000000
(.stop 95 t01432 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01432 t01359)
(.stop 95 t01432 t01361))))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01429 t01362)
(.stop 95 t01430 t01362))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01429 t01363)
(.right false 124500000000000000000000000
(.stop 95 t01430 t01433)
(.stop 95 t01430 t01434)))
(.right false 124500000000000000000000000
(.stop 95 t01431 t01367)
(.left true 9765625000000000000000000
(.stop 95 t01429 t01368)
(.stop 95 t01430 t01368)))))
(.right true 6875000000000000000000000
(.stop 95 t01432 t01362)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t01432 t01433)
(.stop 95 t01432 t01434))
(.right false 124500000000000000000000000
(.stop 95 t01432 t01367)
(.stop 95 t01432 t01368))))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01431 t01376)
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t01429 t01377)
(.stop 95 t01430 t01377))
(.left true 9765625000000000000000000
(.stop 95 t01429 t01378)
(.left true 32958984375000000000000000
(.stop 95 t01435 t01378)
(.stop 95 t01436 t01378)))))
(.right true 6875000000000000000000000
(.stop 95 t01432 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01432 t01377)
(.right false 207500000000000000000000000
(.stop 127 t01432 t01437)
(.stop 127 t01432 t01438)))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01429 t01382)
(.stop 127 t01429 t01386))
(.right true 6875000000000000000000000
(.stop 95 t01430 t01382)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01435 t01383)
(.stop 95 t01435 t01384))
(.right true 23203125000000000000000000
(.stop 95 t01436 t01383)
(.stop 95 t01436 t01384)))))
(.right true 6875000000000000000000000
(.stop 95 t01432 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01432 t01383)
(.left true 9765625000000000000000000
(.stop 95 t01439 t01384)
(.stop 127 t01440 t01384)))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01441 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01441 t01359)
(.stop 95 t01441 t01361)))
(.right true 6875000000000000000000000
(.stop 95 t01441 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01441 t01363)
(.left false 312500000000000000000000000
(.stop 95 t01442 t01366)
(.stop 95 t01443 t01366)))))
(.right false 83000000000000000000000000
(.left false 312500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01444 t01356)
(.stop 127 t01444 t01398))
(.right true 6875000000000000000000000
(.stop 95 t01445 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01445 t01359)
(.stop 95 t01445 t01361))))
(.left false 312500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01444 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01444 t01363)
(.stop 95 t01444 t01366)))
(.right true 6875000000000000000000000
(.stop 95 t01445 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01445 t01363)
(.stop 95 t01445 t01366))))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01442 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01442 t01377)
(.stop 95 t01442 t01378)))
(.right true 6875000000000000000000000
(.stop 95 t01443 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01443 t01377)
(.stop 95 t01443 t01378))))
(.left false 312500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01442 t01382)
(.stop 127 t01442 t01386))
(.right true 6875000000000000000000000
(.stop 95 t01443 t01382)
(.stop 127 t01443 t01386))))
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t01446 t01395)
(.stop 95 t01447 t01395))
(.right true 6875000000000000000000000
(.stop 95 t01445 t01376)
(.left true 203094482421875000000000000
(.stop 95 t01448 t01381)
(.stop 95 t01449 t01381))))
(.left false 312500000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t01446 t01385)
(.stop 95 t01447 t01385))
(.left true 203094482421875000000000000
(.stop 95 t01448 t01385)
(.stop 95 t01449 t01385))))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01450 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01450 t01359)
(.stop 95 t01450 t01361)))
(.right true 6875000000000000000000000
(.stop 95 t01451 t01356)
(.right true 23203125000000000000000000
(.stop 127 t01451 t01359)
(.stop 127 t01451 t01361))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01450 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01450 t01363)
(.stop 95 t01450 t01366)))
(.right true 6875000000000000000000000
(.stop 95 t01451 t01362)
(.right true 23203125000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t01452 t01363)
(.stop 95 t01453 t01363))
(.right false 124500000000000000000000000
(.stop 127 t01451 t01367)
(.left true 203094482421875000000000000
(.stop 95 t01452 t01368)
(.stop 95 t01453 t01368)))))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01450 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01450 t01377)
(.stop 127 t01450 t01378)))
(.right true 6875000000000000000000000
(.stop 95 t01451 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01451 t01377)
(.left true 203094482421875000000000000
(.stop 95 t01452 t01378)
(.stop 127 t01453 t01378)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01450 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01450 t01383)
(.stop 127 t01450 t01384)))
(.left true 203094482421875000000000000
(.right true 6875000000000000000000000
(.stop 95 t01452 t01382)
(.stop 127 t01452 t01386))
(.left false 437500000000000000000000000
(.stop 127 t01454 t01385)
(.stop 127 t01455 t01385)))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t01456 t01393)
(.right false 83000000000000000000000000
(.stop 95 t01457 t01388)
(.stop 95 t01457 t01390)))
(.right false 83000000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01458 t01388)
(.stop 127 t01459 t01388))
(.left true 335235595703125000000000000
(.stop 127 t01458 t01390)
(.right true 6875000000000000000000000
(.stop 95 t01459 t01362)
(.stop 127 t01459 t01400)))))
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.right false 249000000000000000000000000
(.stop 95 t01456 t01395)
(.stop 95 t01456 t01385))
(.right false 249000000000000000000000000
(.stop 127 t01457 t01395)
(.stop 127 t01457 t01385)))
(.right false 249000000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t01458 t01395)
(.right true 6875000000000000000000000
(.stop 95 t01459 t01376)
(.stop 127 t01459 t01381)))
(.left true 335235595703125000000000000
(.stop 127 t01458 t01385)
(.stop 159 t01459 t01385)))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.stop 95 t01460 t01388)
(.stop 127 t01460 t01390))
(.left true 568218231201171875000000000
(.stop 95 t01461 t01393)
(.stop 95 t01462 t01393)))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.left true 465183258056640625000000000
(.stop 95 t01463 t01395)
(.stop 95 t01464 t01395))
(.left true 465183258056640625000000000
(.stop 95 t01463 t01385)
(.stop 127 t01464 t01385)))
(.right false 249000000000000000000000000
(.left true 568218231201171875000000000
(.stop 95 t01461 t01395)
(.stop 95 t01462 t01395))
(.left true 568218231201171875000000000
(.left false 281250000000000000000000000
(.stop 95 t01465 t01385)
(.stop 127 t01466 t01385))
(.left false 281250000000000000000000000
(.stop 95 t01467 t01385)
(.stop 127 t01468 t01385))))))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01469 t01356)
(.stop 127 t01469 t01398))
(.right true 6875000000000000000000000
(.stop 95 t01469 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01469 t01363)
(.stop 127 t01469 t01366))))
(.right false 83000000000000000000000000
(.stop 191 t01470 t01388)
(.left true 568218231201171875000000000
(.stop 159 t01471 t01390)
(.stop 127 t01472 t01390))))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01469 t01376)
(.left true 465183258056640625000000000
(.stop 95 t01473 t01381)
(.stop 127 t01474 t01381)))
(.left true 465183258056640625000000000
(.stop 127 t01473 t01385)
(.left false 343750000000000000000000000
(.stop 127 t01475 t01385)
(.stop 127 t01476 t01385))))
(.right false 249000000000000000000000000
(.left true 568218231201171875000000000
(.left false 343750000000000000000000000
(.stop 127 t01477 t01395)
(.stop 159 t01478 t01395))
(.left false 343750000000000000000000000
(.stop 95 t01479 t01395)
(.stop 159 t01480 t01395)))
(.left true 568218231201171875000000000
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01477 t01382)
(.stop 127 t01477 t01386))
(.right true 6875000000000000000000000
(.stop 95 t01478 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01478 t01383)
(.stop 127 t01478 t01384))))
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01479 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01479 t01383)
(.stop 127 t01479 t01384)))
(.right true 6875000000000000000000000
(.stop 95 t01480 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01480 t01383)
(.left true 596158504486083984375000000
(.stop 127 t01481 t01384)
(.stop 127 t01482 t01384)))))))))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t01483 t01356)
(.stop 95 t01483 t01398))
(.right true 6875000000000000000000000
(.stop 95 t01484 t01356)
(.stop 127 t01484 t01398)))
(.right true 6875000000000000000000000
(.stop 127 t01485 t01356)
(.left true 335235595703125000000000000
(.stop 127 t01486 t01398)
(.right true 23203125000000000000000000
(.stop 95 t01487 t01359)
(.stop 95 t01487 t01361)))))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t01483 t01362)
(.stop 127 t01483 t01400))
(.right true 6875000000000000000000000
(.stop 95 t01484 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01484 t01363)
(.stop 95 t01484 t01366))))
(.right true 6875000000000000000000000
(.stop 127 t01485 t01362)
(.left true 335235595703125000000000000
(.right true 23203125000000000000000000
(.stop 95 t01486 t01363)
(.stop 95 t01486 t01366))
(.right true 23203125000000000000000000
(.stop 95 t01487 t01363)
(.stop 127 t01487 t01366))))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t01483 t01376)
(.stop 127 t01483 t01381))
(.right true 6875000000000000000000000
(.stop 95 t01484 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01484 t01377)
(.stop 127 t01484 t01378))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t01486 t01376)
(.stop 127 t01486 t01381))
(.right true 6875000000000000000000000
(.stop 95 t01487 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01487 t01377)
(.stop 127 t01487 t01378)))))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t01483 t01385)
(.right true 6875000000000000000000000
(.stop 95 t01484 t01382)
(.stop 159 t01484 t01386)))
(.left true 335235595703125000000000000
(.stop 127 t01486 t01385)
(.right true 6875000000000000000000000
(.stop 95 t01487 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01487 t01383)
(.stop 127 t01487 t01384)))))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01488 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01488 t01359)
(.stop 95 t01488 t01361)))
(.right true 6875000000000000000000000
(.stop 95 t01488 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01488 t01363)
(.left true 465183258056640625000000000
(.stop 95 t01489 t01366)
(.stop 95 t01490 t01366)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01491 t01356)
(.left true 568218231201171875000000000
(.stop 127 t01492 t01398)
(.stop 127 t01493 t01398)))
(.right true 6875000000000000000000000
(.stop 127 t01491 t01362)
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 95 t01492 t01363)
(.stop 127 t01492 t01366))
(.right true 23203125000000000000000000
(.stop 95 t01493 t01363)
(.stop 127 t01493 t01366))))))
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01494 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01494 t01359)
(.stop 127 t01494 t01361)))
(.right true 6875000000000000000000000
(.stop 95 t01494 t01362)
(.right true 23203125000000000000000000
(.stop 127 t01494 t01363)
(.right false 124500000000000000000000000
(.stop 127 t01494 t01367)
(.stop 159 t01494 t01368)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01495 t01356)
(.right true 23203125000000000000000000
(.stop 159 t01495 t01359)
(.left true 568218231201171875000000000
(.stop 95 t01496 t01361)
(.stop 127 t01497 t01361))))
(.right true 6875000000000000000000000
(.stop 127 t01495 t01362)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 95 t01496 t01363)
(.stop 127 t01497 t01363))
(.left true 568218231201171875000000000
(.right false 124500000000000000000000000
(.stop 127 t01496 t01367)
(.stop 127 t01496 t01368))
(.left false 468750000000000000000000000
(.stop 127 t01498 t01366)
(.stop 159 t01499 t01366))))))))
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01488 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01488 t01377)
(.left true 465183258056640625000000000
(.stop 127 t01489 t01378)
(.stop 127 t01490 t01378))))
(.left true 465183258056640625000000000
(.stop 159 t01489 t01385)
(.right true 6875000000000000000000000
(.stop 95 t01490 t01382)
(.left false 406250000000000000000000000
(.stop 127 t01500 t01386)
(.stop 159 t01501 t01386)))))
(.right false 249000000000000000000000000
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 95 t01492 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01492 t01377)
(.left false 406250000000000000000000000
(.stop 127 t01502 t01378)
(.stop 127 t01503 t01378))))
(.right true 6875000000000000000000000
(.stop 95 t01493 t01376)
(.left false 406250000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01504 t01377)
(.stop 127 t01504 t01378))
(.right true 23203125000000000000000000
(.stop 95 t01505 t01377)
(.right false 207500000000000000000000000
(.stop 127 t01505 t01437)
(.stop 127 t01505 t01438))))))
(.left true 568218231201171875000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01502 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01502 t01383)
(.stop 191 t01502 t01384)))
(.right true 6875000000000000000000000
(.stop 95 t01503 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01503 t01383)
(.left true 541164875030517578125000000
(.stop 127 t01506 t01384)
(.stop 159 t01507 t01384)))))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01504 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01504 t01383)
(.left true 596158504486083984375000000
(.stop 255 t01508 t01384)
(.right true 36845703125000000000000000
(.stop 95 t01509 t01510)
(.stop 255 t01509 t01511)))))
(.right true 6875000000000000000000000
(.stop 95 t01505 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01505 t01383)
(.left true 596158504486083984375000000
(.right true 36845703125000000000000000
(.stop 95 t01512 t01510)
(.stop 159 t01512 t01511))
(.right true 36845703125000000000000000
(.stop 95 t01513 t01510)
(.right false 290500000000000000000000000
(.stop 127 t01513 t01514)
(.stop 191 t01513 t01515))))))))))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01494 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01494 t01377)
(.left true 465183258056640625000000000
(.stop 127 t01516 t01378)
(.stop 159 t01517 t01378))))
(.right true 6875000000000000000000000
(.stop 95 t01494 t01382)
(.left true 465183258056640625000000000
(.stop 159 t01516 t01386)
(.right true 23203125000000000000000000
(.stop 95 t01517 t01383)
(.stop 191 t01517 t01384)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01495 t01376)
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 95 t01496 t01377)
(.left false 468750000000000000000000000
(.stop 159 t01518 t01378)
(.stop 255 t01519 t01378)))
(.right true 23203125000000000000000000
(.stop 127 t01497 t01377)
(.left false 468750000000000000000000000
(.right false 207500000000000000000000000
(.stop 127 t01498 t01437)
(.stop 159 t01498 t01438))
(.right false 207500000000000000000000000
(.stop 159 t01499 t01437)
(.stop 191 t01499 t01438))))))
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 95 t01496 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01496 t01383)
(.left false 468750000000000000000000000
(.right true 36845703125000000000000000
(.stop 95 t01518 t01510)
(.stop 191 t01518 t01511))
(.right true 36845703125000000000000000
(.stop 127 t01519 t01510)
(.stop 191 t01519 t01511)))))
(.right true 6875000000000000000000000
(.stop 95 t01497 t01382)
(.left false 468750000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01498 t01383)
(.left true 596158504486083984375000000
(.right true 36845703125000000000000000
(.stop 95 t01520 t01510)
(.stop 255 t01520 t01511))
(.right true 36845703125000000000000000
(.stop 95 t01521 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01521 t01514)
(.stop 319 t01521 t01515)))))
(.right true 23203125000000000000000000
(.stop 127 t01499 t01383)
(.left true 596158504486083984375000000
(.right true 36845703125000000000000000
(.stop 127 t01522 t01510)
(.stop 255 t01522 t01511))
(.right true 36845703125000000000000000
(.stop 127 t01523 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01523 t01514)
(.left false 484375000000000000000000000
(.stop 191 t01524 t01515)
(.stop 191 t01525 t01515))))))))))))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.stop 63 t01526 t01393)
(.left false 62500000000000000000000000
(.stop 63 t01527 t01396)
(.stop 63 t01528 t01396)))
(.stop 63 t01529 t01530))
(.left true 1046600341796875000000000000
(.stop 63 t01531 t01530)
(.stop 47 t01532 t01530)))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t01533 t01393)
(.stop 95 t01533 t01396))
(.right false 166000000000000000000000000
(.stop 63 t01534 t01393)
(.left true 685443878173828125000000000
(.stop 95 t01535 t01396)
(.stop 63 t01536 t01396))))
(.left false 187500000000000000000000000
(.stop 63 t01537 t01530)
(.right false 166000000000000000000000000
(.stop 63 t01538 t01393)
(.stop 63 t01538 t01396))))
(.left true 1046600341796875000000000000
(.left false 187500000000000000000000000
(.stop 47 t01539 t01530)
(.stop 63 t01540 t01530))
(.stop 47 t01541 t01530))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.stop 47 t01542 t01530)
(.stop 47 t01543 t01530))
(.stop 47 t01544 t01530)))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.stop 95 t01545 t01393)
(.left true 685443878173828125000000000
(.right false 249000000000000000000000000
(.stop 95 t01546 t01395)
(.left false 281250000000000000000000000
(.stop 95 t01547 t01385)
(.stop 95 t01548 t01385)))
(.left false 281250000000000000000000000
(.stop 95 t01549 t01396)
(.stop 95 t01550 t01396))))
(.right false 166000000000000000000000000
(.stop 95 t01551 t01393)
(.left true 817775726318359375000000000
(.stop 63 t01552 t01396)
(.stop 63 t01553 t01396))))
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.right false 83000000000000000000000000
(.stop 95 t01554 t01388)
(.stop 95 t01554 t01390))
(.stop 127 t01555 t01393))
(.left true 685443878173828125000000000
(.right false 249000000000000000000000000
(.left false 343750000000000000000000000
(.stop 95 t01556 t01395)
(.stop 127 t01557 t01395))
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t01556 t01382)
(.stop 127 t01556 t01386))
(.right true 6875000000000000000000000
(.stop 95 t01557 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01557 t01383)
(.left true 654757022857666015625000000
(.stop 127 t01558 t01384)
(.stop 127 t01559 t01384))))))
(.right false 249000000000000000000000000
(.stop 127 t01555 t01395)
(.left false 343750000000000000000000000
(.stop 95 t01560 t01385)
(.right true 6875000000000000000000000
(.stop 95 t01561 t01382)
(.stop 159 t01561 t01386))))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.stop 95 t01562 t01393)
(.stop 95 t01563 t01393))
(.left true 817775726318359375000000000
(.left false 343750000000000000000000000
(.stop 95 t01564 t01396)
(.stop 95 t01565 t01396))
(.stop 95 t01563 t01396)))))
(.left true 1046600341796875000000000000
(.left false 312500000000000000000000000
(.stop 95 t01566 t01530)
(.right false 166000000000000000000000000
(.stop 95 t01567 t01393)
(.stop 95 t01567 t01396)))
(.left false 312500000000000000000000000
(.stop 47 t01568 t01530)
(.stop 47 t01569 t01530))))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t01570 t01388)
(.left false 406250000000000000000000000
(.stop 95 t01571 t01388)
(.stop 127 t01572 t01388)))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 95 t01570 t01362)
(.left false 406250000000000000000000000
(.stop 95 t01573 t01400)
(.stop 127 t01574 t01400)))
(.left false 406250000000000000000000000
(.stop 95 t01571 t01390)
(.stop 127 t01572 t01390))))
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01573 t01376)
(.stop 159 t01573 t01381))
(.right true 6875000000000000000000000
(.stop 95 t01574 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01574 t01377)
(.stop 159 t01574 t01378))))
(.left false 406250000000000000000000000
(.stop 127 t01571 t01395)
(.right true 6875000000000000000000000
(.stop 95 t01572 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01572 t01377)
(.stop 127 t01572 t01378)))))
(.left true 685443878173828125000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01573 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01573 t01383)
(.left true 654757022857666015625000000
(.right true 36845703125000000000000000
(.stop 95 t01575 t01510)
(.stop 191 t01575 t01511))
(.left false 390625000000000000000000000
(.stop 127 t01576 t01384)
(.stop 159 t01577 t01384)))))
(.right true 6875000000000000000000000
(.stop 95 t01574 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01574 t01383)
(.left true 654757022857666015625000000
(.right true 36845703125000000000000000
(.stop 95 t01578 t01510)
(.right false 290500000000000000000000000
(.stop 127 t01578 t01514)
(.left false 421875000000000000000000000
(.stop 127 t01579 t01515)
(.stop 159 t01580 t01515))))
(.right true 36845703125000000000000000
(.stop 95 t01581 t01510)
(.right false 290500000000000000000000000
(.stop 127 t01581 t01514)
(.left false 421875000000000000000000000
(.stop 127 t01582 t01515)
(.stop 159 t01583 t01515))))))))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01571 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01571 t01383)
(.left true 717074871063232421875000000
(.stop 127 t01584 t01384)
(.stop 95 t01585 t01384))))
(.right true 6875000000000000000000000
(.stop 95 t01572 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01572 t01383)
(.left true 717074871063232421875000000
(.left false 421875000000000000000000000
(.stop 159 t01586 t01384)
(.right true 36845703125000000000000000
(.stop 95 t01587 t01510)
(.stop 159 t01587 t01511)))
(.stop 127 t01588 t01384))))))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.left false 406250000000000000000000000
(.stop 95 t01589 t01393)
(.right false 83000000000000000000000000
(.stop 95 t01590 t01388)
(.stop 127 t01590 t01390)))
(.left false 406250000000000000000000000
(.stop 95 t01591 t01393)
(.stop 191 t01592 t01393)))
(.left true 817775726318359375000000000
(.right false 249000000000000000000000000
(.left false 406250000000000000000000000
(.stop 95 t01589 t01395)
(.stop 95 t01590 t01395))
(.left false 406250000000000000000000000
(.stop 95 t01589 t01385)
(.stop 127 t01590 t01385)))
(.left false 406250000000000000000000000
(.stop 95 t01591 t01396)
(.right false 249000000000000000000000000
(.stop 95 t01592 t01395)
(.stop 95 t01592 t01385))))))
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 127 t01593 t01356)
(.right true 23203125000000000000000000
(.stop 127 t01593 t01359)
(.stop 95 t01593 t01361)))
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t01594 t01356)
(.stop 127 t01595 t01356))
(.left false 468750000000000000000000000
(.stop 127 t01594 t01398)
(.stop 255 t01595 t01398))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 127 t01593 t01362)
(.right true 23203125000000000000000000
(.stop 127 t01593 t01363)
(.left false 468750000000000000000000000
(.stop 95 t01596 t01366)
(.stop 127 t01597 t01366))))
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t01594 t01362)
(.stop 127 t01595 t01362))
(.left false 468750000000000000000000000
(.stop 127 t01594 t01400)
(.right true 23203125000000000000000000
(.stop 127 t01595 t01363)
(.stop 127 t01595 t01366))))))
(.left true 817775726318359375000000000
(.right false 83000000000000000000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01598 t01356)
(.stop 95 t01598 t01398))
(.right true 6875000000000000000000000
(.stop 127 t01599 t01356)
(.stop 127 t01599 t01398)))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01598 t01362)
(.stop 127 t01598 t01400))
(.right true 6875000000000000000000000
(.stop 127 t01599 t01362)
(.right true 23203125000000000000000000
(.stop 127 t01599 t01363)
(.stop 95 t01599 t01366)))))
(.right false 83000000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t01600 t01388)
(.right true 6875000000000000000000000
(.stop 127 t01601 t01356)
(.stop 127 t01601 t01398)))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01600 t01362)
(.stop 95 t01600 t01400))
(.right true 6875000000000000000000000
(.stop 127 t01601 t01362)
(.stop 127 t01601 t01400))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 127 t01593 t01376)
(.left false 468750000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01596 t01377)
(.right false 207500000000000000000000000
(.stop 127 t01596 t01437)
(.stop 159 t01596 t01438)))
(.right true 23203125000000000000000000
(.stop 127 t01597 t01377)
(.right false 207500000000000000000000000
(.stop 127 t01597 t01437)
(.stop 255 t01597 t01438)))))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01594 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01594 t01377)
(.stop 191 t01594 t01378)))
(.right true 6875000000000000000000000
(.stop 127 t01595 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01595 t01377)
(.left true 717074871063232421875000000
(.stop 191 t01602 t01378)
(.stop 127 t01603 t01378))))))
(.left true 685443878173828125000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01596 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01596 t01383)
(.left true 654757022857666015625000000
(.right true 36845703125000000000000000
(.stop 127 t01604 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01604 t01514)
(.left false 453125000000000000000000000
(.stop 255 t01605 t01515)
(.stop 359 t01606 t01515))))
(.right true 36845703125000000000000000
(.stop 127 t01607 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01607 t01514)
(.left false 453125000000000000000000000
(.stop 191 t01608 t01515)
(.stop 255 t01609 t01515)))))))
(.right true 6875000000000000000000000
(.stop 127 t01597 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01597 t01383)
(.left true 654757022857666015625000000
(.right true 36845703125000000000000000
(.stop 127 t01610 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01610 t01514)
(.left false 484375000000000000000000000
(.left true 639763176441192626953125000
(.stop 191 t01611 t01515)
(.stop 255 t01612 t01515))
(.left true 639763176441192626953125000
(.stop 191 t01613 t01515)
(.stop 255 t01614 t01515)))))
(.right true 36845703125000000000000000
(.stop 127 t01615 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01615 t01514)
(.left false 484375000000000000000000000
(.stop 319 t01616 t01515)
(.left true 669983327388763427734375000
(.stop 255 t01617 t01515)
(.stop 255 t01618 t01515)))))))))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01594 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01594 t01383)
(.left true 717074871063232421875000000
(.right true 36845703125000000000000000
(.stop 127 t01619 t01510)
(.left false 453125000000000000000000000
(.right false 290500000000000000000000000
(.stop 127 t01620 t01514)
(.stop 159 t01620 t01515))
(.right false 290500000000000000000000000
(.stop 127 t01621 t01514)
(.stop 159 t01621 t01515))))
(.left false 453125000000000000000000000
(.stop 127 t01622 t01384)
(.stop 159 t01623 t01384)))))
(.right true 6875000000000000000000000
(.stop 127 t01595 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01595 t01383)
(.left true 717074871063232421875000000
(.right true 36845703125000000000000000
(.stop 127 t01602 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01602 t01514)
(.left false 484375000000000000000000000
(.stop 255 t01624 t01515)
(.stop 255 t01625 t01515))))
(.right true 36845703125000000000000000
(.stop 127 t01603 t01510)
(.left false 484375000000000000000000000
(.stop 159 t01626 t01511)
(.stop 191 t01627 t01511)))))))))
(.left true 817775726318359375000000000
(.right false 249000000000000000000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01598 t01376)
(.stop 127 t01598 t01381))
(.right true 6875000000000000000000000
(.stop 127 t01599 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01599 t01377)
(.stop 127 t01599 t01378))))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01598 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01598 t01383)
(.stop 127 t01598 t01384)))
(.right true 6875000000000000000000000
(.stop 127 t01599 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01599 t01383)
(.left true 783226490020751953125000000
(.stop 127 t01628 t01384)
(.stop 95 t01629 t01384))))))
(.right false 249000000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t01600 t01395)
(.right true 6875000000000000000000000
(.stop 127 t01601 t01376)
(.stop 159 t01601 t01381)))
(.left false 468750000000000000000000000
(.stop 127 t01600 t01385)
(.right true 6875000000000000000000000
(.stop 127 t01601 t01382)
(.stop 127 t01601 t01386))))))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t01630 t01393)
(.stop 63 t01631 t01393))
(.left true 966129302978515625000000000
(.left false 406250000000000000000000000
(.stop 63 t01632 t01396)
(.stop 95 t01633 t01396))
(.stop 63 t01631 t01396)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.left false 468750000000000000000000000
(.stop 95 t01634 t01393)
(.right false 83000000000000000000000000
(.stop 95 t01635 t01388)
(.stop 127 t01635 t01390)))
(.stop 95 t01636 t01393))
(.left true 966129302978515625000000000
(.left false 468750000000000000000000000
(.stop 127 t01634 t01396)
(.right false 249000000000000000000000000
(.stop 127 t01635 t01395)
(.stop 95 t01635 t01385)))
(.stop 95 t01636 t01396))))
(.left false 437500000000000000000000000
(.stop 63 t01637 t01530)
(.right false 166000000000000000000000000
(.stop 63 t01638 t01393)
(.stop 63 t01638 t01396))))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t01639 t01530)
(.stop 31 t01640 t01530))
(.stop 31 t01641 t01530))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t01642 t01530)
(.stop 31 t01643 t01530))
(.stop 31 t01644 t01530)))))
(.left false 250000000000000000000000000
(.left true 3349609375000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t01645 t01530)
(.stop 23 t01646 t01530))
(.left true 4119873046875000000000000000
(.stop 23 t01647 t01530)
(.stop 15 t01648 t01530)))
(.left true 3349609375000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t01649 t01530)
(.stop 23 t01650 t01530))
(.left true 4119873046875000000000000000
(.stop 23 t01651 t01530)
(.stop 15 t01652 t01530))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01653 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01653 t01359)
(.stop 95 t01653 t01361)))
(.right true 6875000000000000000000000
(.stop 95 t01653 t01362)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t01653 t01433)
(.stop 95 t01653 t01434))
(.right false 124500000000000000000000000
(.stop 95 t01653 t01367)
(.stop 127 t01653 t01368)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01653 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01653 t01377)
(.right false 207500000000000000000000000
(.stop 127 t01653 t01437)
(.stop 127 t01653 t01438))))
(.right true 6875000000000000000000000
(.stop 95 t01653 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01653 t01383)
(.left true 9765625000000000000000000
(.stop 95 t01654 t01384)
(.left false 625000000000000000000000000
(.stop 127 t01655 t01384)
(.stop 95 t01656 t01384)))))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01657 t01356)
(.stop 95 t01658 t01356))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01657 t01359)
(.stop 95 t01657 t01361))
(.right true 23203125000000000000000000
(.stop 95 t01658 t01359)
(.stop 127 t01658 t01361))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01659 t01356)
(.stop 95 t01660 t01356))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01659 t01359)
(.stop 95 t01660 t01359))
(.left true 152587890625000000000000000
(.stop 95 t01659 t01361)
(.stop 127 t01660 t01361)))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01657 t01362)
(.stop 95 t01658 t01362))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01657 t01363)
(.right false 124500000000000000000000000
(.stop 95 t01658 t01433)
(.stop 95 t01658 t01434)))
(.left true 152587890625000000000000000
(.stop 95 t01657 t01366)
(.right false 124500000000000000000000000
(.stop 127 t01658 t01367)
(.stop 127 t01658 t01368)))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01659 t01362)
(.stop 95 t01660 t01362))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01659 t01363)
(.stop 95 t01660 t01363))
(.right false 124500000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01659 t01367)
(.stop 127 t01660 t01367))
(.left true 152587890625000000000000000
(.stop 95 t01659 t01368)
(.stop 127 t01660 t01368)))))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01657 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01657 t01377)
(.stop 127 t01657 t01378)))
(.right true 6875000000000000000000000
(.stop 95 t01658 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01658 t01377)
(.left true 203094482421875000000000000
(.stop 95 t01661 t01378)
(.stop 127 t01662 t01378)))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01659 t01376)
(.stop 95 t01660 t01376))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01659 t01377)
(.stop 95 t01659 t01378))
(.right true 23203125000000000000000000
(.stop 95 t01660 t01377)
(.right false 207500000000000000000000000
(.stop 127 t01660 t01437)
(.stop 127 t01660 t01438))))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01657 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01657 t01383)
(.stop 127 t01657 t01384)))
(.right true 6875000000000000000000000
(.stop 95 t01658 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01658 t01383)
(.left true 203094482421875000000000000
(.stop 95 t01661 t01384)
(.stop 127 t01662 t01384)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01659 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01659 t01383)
(.stop 95 t01659 t01384)))
(.right true 6875000000000000000000000
(.stop 95 t01660 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01660 t01383)
(.stop 127 t01660 t01384)))))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01663 t01356)
(.stop 127 t01664 t01356))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01663 t01359)
(.stop 127 t01664 t01359))
(.left true 335235595703125000000000000
(.stop 127 t01663 t01361)
(.left false 562500000000000000000000000
(.stop 95 t01665 t01361)
(.stop 127 t01666 t01361)))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01663 t01362)
(.stop 127 t01664 t01362))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01663 t01363)
(.left false 562500000000000000000000000
(.stop 95 t01665 t01363)
(.stop 95 t01666 t01363)))
(.left true 335235595703125000000000000
(.right false 124500000000000000000000000
(.stop 127 t01663 t01367)
(.stop 127 t01663 t01368))
(.right false 124500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t01665 t01367)
(.stop 127 t01666 t01367))
(.left false 562500000000000000000000000
(.stop 127 t01665 t01368)
(.stop 127 t01666 t01368)))))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t01667 t01356)
(.stop 127 t01668 t01356))
(.left false 562500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01667 t01359)
(.stop 159 t01667 t01361))
(.right true 23203125000000000000000000
(.stop 127 t01668 t01359)
(.stop 159 t01668 t01361))))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t01669 t01356)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 95 t01670 t01359)
(.stop 127 t01671 t01359))
(.left true 568218231201171875000000000
(.stop 127 t01670 t01361)
(.stop 127 t01671 t01361))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01672 t01356)
(.stop 127 t01673 t01356))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01672 t01359)
(.stop 127 t01673 t01359))
(.left true 568218231201171875000000000
(.stop 127 t01672 t01361)
(.stop 319 t01673 t01361))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t01667 t01362)
(.stop 127 t01668 t01362))
(.right true 23203125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t01667 t01363)
(.stop 127 t01668 t01363))
(.left false 562500000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t01667 t01367)
(.stop 191 t01667 t01368))
(.right false 124500000000000000000000000
(.stop 159 t01668 t01367)
(.stop 191 t01668 t01368)))))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t01669 t01362)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01670 t01363)
(.stop 127 t01671 t01363))
(.left true 568218231201171875000000000
(.right false 124500000000000000000000000
(.stop 127 t01670 t01367)
(.stop 159 t01670 t01368))
(.right false 124500000000000000000000000
(.stop 159 t01671 t01367)
(.left false 531250000000000000000000000
(.stop 127 t01674 t01368)
(.stop 159 t01675 t01368))))))
(.right true 6875000000000000000000000
(.stop 255 t01676 t01362)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01672 t01363)
(.stop 159 t01673 t01363))
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01672 t01367)
(.stop 319 t01673 t01367))
(.left true 568218231201171875000000000
(.stop 159 t01672 t01368)
(.left false 593750000000000000000000000
(.stop 159 t01677 t01368)
(.stop 159 t01678 t01368))))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01663 t01376)
(.stop 127 t01664 t01376))
(.left true 335235595703125000000000000
(.right true 23203125000000000000000000
(.stop 95 t01663 t01377)
(.left false 562500000000000000000000000
(.stop 127 t01679 t01378)
(.stop 127 t01680 t01378)))
(.right true 23203125000000000000000000
(.stop 127 t01664 t01377)
(.left false 562500000000000000000000000
(.stop 127 t01665 t01378)
(.stop 127 t01666 t01378)))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t01663 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01663 t01383)
(.stop 127 t01663 t01384)))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01665 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01665 t01383)
(.stop 127 t01665 t01384)))
(.right true 6875000000000000000000000
(.stop 95 t01666 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01666 t01383)
(.stop 127 t01666 t01384))))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01667 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01667 t01377)
(.left true 465183258056640625000000000
(.stop 127 t01681 t01378)
(.stop 255 t01682 t01378))))
(.right true 6875000000000000000000000
(.stop 127 t01668 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01668 t01377)
(.right false 207500000000000000000000000
(.stop 191 t01668 t01437)
(.stop 255 t01668 t01438)))))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t01669 t01376)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01670 t01377)
(.stop 159 t01671 t01377))
(.left true 568218231201171875000000000
(.right false 207500000000000000000000000
(.stop 191 t01670 t01437)
(.left false 531250000000000000000000000
(.stop 159 t01683 t01438)
(.stop 159 t01684 t01438)))
(.left false 531250000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01674 t01437)
(.stop 255 t01674 t01438))
(.right false 207500000000000000000000000
(.stop 191 t01675 t01437)
(.stop 255 t01675 t01438))))))
(.right true 6875000000000000000000000
(.stop 191 t01676 t01376)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01672 t01377)
(.stop 159 t01673 t01377))
(.left true 568218231201171875000000000
(.right false 207500000000000000000000000
(.stop 191 t01672 t01437)
(.stop 255 t01672 t01438))
(.right false 207500000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t01677 t01437)
(.stop 159 t01678 t01437))
(.left false 593750000000000000000000000
(.stop 255 t01677 t01438)
(.stop 191 t01678 t01438))))))))
(.left true 514984130859375000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01667 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01667 t01383)
(.left true 465183258056640625000000000
(.stop 127 t01681 t01384)
(.stop 191 t01682 t01384))))
(.right true 6875000000000000000000000
(.stop 127 t01668 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01668 t01383)
(.left true 465183258056640625000000000
(.stop 127 t01685 t01384)
(.stop 159 t01686 t01384)))))
(.left false 562500000000000000000000000
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 95 t01670 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01670 t01383)
(.left false 531250000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t01683 t01510)
(.stop 191 t01683 t01511))
(.stop 255 t01684 t01384))))
(.right true 6875000000000000000000000
(.stop 127 t01671 t01382)
(.right true 23203125000000000000000000
(.stop 159 t01671 t01383)
(.left false 531250000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t01674 t01510)
(.left true 596158504486083984375000000
(.stop 191 t01687 t01511)
(.right false 290500000000000000000000000
(.stop 159 t01688 t01514)
(.stop 255 t01688 t01515))))
(.right true 36845703125000000000000000
(.stop 159 t01675 t01510)
(.left true 596158504486083984375000000
(.stop 191 t01689 t01511)
(.right false 290500000000000000000000000
(.stop 159 t01690 t01514)
(.stop 191 t01690 t01515))))))))
(.right true 6875000000000000000000000
(.stop 191 t01676 t01382)
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 127 t01672 t01383)
(.left false 593750000000000000000000000
(.stop 191 t01691 t01384)
(.stop 191 t01692 t01384)))
(.right true 23203125000000000000000000
(.stop 159 t01673 t01383)
(.left false 593750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t01677 t01510)
(.right false 290500000000000000000000000
(.stop 191 t01677 t01514)
(.stop 255 t01677 t01515)))
(.right true 36845703125000000000000000
(.stop 159 t01678 t01510)
(.stop 255 t01678 t01511)))))))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01693 t01356)
(.stop 127 t01694 t01356))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01693 t01359)
(.stop 127 t01694 t01359))
(.left true 335235595703125000000000000
(.stop 95 t01693 t01361)
(.stop 127 t01694 t01361))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01693 t01362)
(.stop 127 t01694 t01362))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01693 t01363)
(.stop 127 t01694 t01363))
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t01693 t01367)
(.stop 127 t01694 t01367))
(.left true 335235595703125000000000000
(.stop 127 t01693 t01368)
(.stop 159 t01694 t01368))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 687500000000000000000000000
(.stop 127 t01695 t01356)
(.stop 127 t01696 t01356))
(.left false 687500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01697 t01356)
(.stop 127 t01698 t01356))
(.stop 191 t01699 t01356)))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t01695 t01359)
(.stop 127 t01696 t01359))
(.left false 687500000000000000000000000
(.stop 159 t01695 t01361)
(.stop 127 t01696 t01361)))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01697 t01359)
(.stop 127 t01698 t01359))
(.right false 41500000000000000000000000
(.stop 159 t01699 t01700)
(.stop 191 t01699 t01701)))
(.left false 687500000000000000000000000
(.right false 41500000000000000000000000
(.stop 255 t01702 t01703)
(.left true 568218231201171875000000000
(.stop 127 t01697 t01704)
(.stop 159 t01698 t01704)))
(.right false 41500000000000000000000000
(.stop 159 t01699 t01703)
(.left true 568218231201171875000000000
(.stop 127 t01705 t01704)
(.stop 127 t01706 t01704)))))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 687500000000000000000000000
(.stop 127 t01695 t01362)
(.stop 127 t01696 t01362))
(.left false 687500000000000000000000000
(.stop 191 t01702 t01362)
(.stop 191 t01699 t01362)))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t01695 t01363)
(.stop 127 t01696 t01363))
(.right false 124500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t01695 t01367)
(.stop 127 t01696 t01367))
(.left false 687500000000000000000000000
(.stop 159 t01695 t01368)
(.stop 159 t01696 t01368))))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01697 t01433)
(.stop 127 t01698 t01433))
(.left true 568218231201171875000000000
(.stop 127 t01697 t01434)
(.stop 159 t01698 t01434)))
(.right false 124500000000000000000000000
(.stop 191 t01699 t01433)
(.stop 191 t01699 t01434)))
(.left false 687500000000000000000000000
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01697 t01367)
(.stop 191 t01698 t01367))
(.left true 568218231201171875000000000
(.stop 159 t01697 t01368)
(.right true 36845703125000000000000000
(.stop 127 t01698 t01707)
(.stop 159 t01698 t01708))))
(.right false 124500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t01699 t01709)
(.stop 159 t01699 t01710))
(.left true 568218231201171875000000000
(.stop 127 t01705 t01368)
(.stop 159 t01706 t01368)))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01693 t01376)
(.stop 127 t01694 t01376))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01693 t01377)
(.stop 127 t01694 t01377))
(.left true 335235595703125000000000000
(.stop 127 t01693 t01378)
(.right false 207500000000000000000000000
(.stop 159 t01694 t01437)
(.stop 159 t01694 t01438)))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t01693 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01693 t01383)
(.stop 127 t01693 t01384)))
(.right true 6875000000000000000000000
(.stop 127 t01694 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01694 t01383)
(.left false 687500000000000000000000000
(.stop 127 t01711 t01384)
(.stop 127 t01712 t01384))))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 191 t01713 t01376)
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t01695 t01377)
(.stop 127 t01696 t01377))
(.left false 687500000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01695 t01437)
(.stop 191 t01695 t01438))
(.right false 207500000000000000000000000
(.stop 159 t01696 t01437)
(.stop 159 t01696 t01438)))))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t01702 t01376)
(.stop 191 t01699 t01376))
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01697 t01377)
(.stop 159 t01698 t01377))
(.left true 568218231201171875000000000
(.right false 207500000000000000000000000
(.stop 159 t01697 t01437)
(.stop 159 t01697 t01438))
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t01698 t01714)
(.stop 159 t01698 t01715))
(.left false 656250000000000000000000000
(.stop 191 t01716 t01438)
(.stop 159 t01717 t01438)))))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01705 t01377)
(.stop 159 t01706 t01377))
(.right false 207500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01705 t01437)
(.stop 191 t01706 t01437))
(.left true 568218231201171875000000000
(.stop 159 t01705 t01438)
(.stop 191 t01706 t01438)))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 191 t01713 t01382)
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01695 t01383)
(.left true 465183258056640625000000000
(.stop 127 t01718 t01384)
(.stop 159 t01719 t01384)))
(.right true 23203125000000000000000000
(.stop 127 t01696 t01383)
(.stop 191 t01696 t01384))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t01702 t01382)
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01697 t01383)
(.stop 159 t01698 t01383))
(.left true 568218231201171875000000000
(.stop 255 t01697 t01384)
(.left false 656250000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t01716 t01510)
(.stop 191 t01716 t01511))
(.stop 255 t01717 t01384)))))
(.right true 6875000000000000000000000
(.stop 191 t01699 t01382)
(.right true 23203125000000000000000000
(.stop 255 t01699 t01383)
(.left true 568218231201171875000000000
(.stop 191 t01705 t01384)
(.right true 36845703125000000000000000
(.stop 159 t01706 t01510)
(.stop 191 t01706 t01511)))))))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01720 t01356)
(.right true 23203125000000000000000000
(.stop 95 t01720 t01359)
(.stop 95 t01720 t01361)))
(.right true 6875000000000000000000000
(.stop 95 t01720 t01362)
(.right true 23203125000000000000000000
(.stop 95 t01720 t01363)
(.stop 95 t01720 t01366))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01720 t01376)
(.right true 23203125000000000000000000
(.stop 95 t01720 t01377)
(.stop 127 t01720 t01378)))
(.right true 6875000000000000000000000
(.stop 95 t01720 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01720 t01383)
(.stop 127 t01720 t01384)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01721 t01356)
(.left false 875000000000000000000000000
(.stop 95 t01722 t01356)
(.stop 95 t01723 t01356)))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01721 t01359)
(.left false 875000000000000000000000000
(.stop 95 t01722 t01359)
(.stop 95 t01723 t01359)))
(.left false 875000000000000000000000000
(.stop 127 t01724 t01361)
(.stop 127 t01725 t01361))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01721 t01362)
(.stop 127 t01726 t01362))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01721 t01363)
(.left false 875000000000000000000000000
(.stop 95 t01722 t01363)
(.stop 95 t01723 t01363)))
(.right false 124500000000000000000000000
(.left false 875000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01727 t01367)
(.stop 95 t01722 t01367))
(.stop 127 t01725 t01367))
(.left true 152587890625000000000000000
(.stop 95 t01721 t01368)
(.left false 875000000000000000000000000
(.stop 127 t01722 t01368)
(.stop 95 t01723 t01368)))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01721 t01376)
(.stop 127 t01726 t01376))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t01721 t01377)
(.stop 127 t01726 t01377))
(.left true 152587890625000000000000000
(.right false 207500000000000000000000000
(.stop 127 t01721 t01437)
(.stop 127 t01721 t01438))
(.left false 875000000000000000000000000
(.stop 127 t01722 t01378)
(.stop 127 t01723 t01378)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01721 t01382)
(.right true 23203125000000000000000000
(.stop 95 t01721 t01383)
(.stop 127 t01721 t01384)))
(.right true 6875000000000000000000000
(.stop 127 t01726 t01382)
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t01722 t01383)
(.stop 127 t01722 t01384))
(.right true 23203125000000000000000000
(.stop 95 t01723 t01383)
(.stop 127 t01723 t01384)))))))
(.right false 166000000000000000000000000
(.left false 875000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01728 t01356)
(.stop 95 t01729 t01356))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01728 t01359)
(.stop 127 t01729 t01359))
(.right false 41500000000000000000000000
(.stop 127 t01730 t01703)
(.stop 159 t01730 t01704))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01728 t01362)
(.stop 95 t01729 t01362))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01728 t01433)
(.stop 127 t01729 t01433))
(.stop 159 t01730 t01434))
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01728 t01367)
(.stop 127 t01729 t01367))
(.left true 335235595703125000000000000
(.stop 95 t01728 t01368)
(.stop 127 t01729 t01368))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t01731 t01356)
(.left false 812500000000000000000000000
(.stop 191 t01732 t01356)
(.stop 159 t01733 t01356)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 41500000000000000000000000
(.stop 159 t01731 t01700)
(.stop 159 t01731 t01701))
(.left false 812500000000000000000000000
(.stop 191 t01732 t01359)
(.stop 159 t01733 t01359)))
(.left true 514984130859375000000000000
(.right false 41500000000000000000000000
(.stop 159 t01731 t01703)
(.stop 191 t01731 t01704))
(.left false 812500000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t01732 t01703)
(.stop 159 t01732 t01704))
(.stop 191 t01733 t01361)))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t01731 t01362)
(.left false 812500000000000000000000000
(.stop 191 t01732 t01362)
(.stop 159 t01733 t01362)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.stop 159 t01731 t01433)
(.stop 159 t01731 t01434))
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t01732 t01433)
(.stop 191 t01732 t01434))
(.right false 124500000000000000000000000
(.stop 159 t01733 t01433)
(.stop 159 t01733 t01434))))
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t01734 t01367)
(.stop 127 t01735 t01367))
(.left false 812500000000000000000000000
(.stop 127 t01734 t01368)
(.stop 127 t01735 t01368)))
(.right false 124500000000000000000000000
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t01732 t01709)
(.stop 127 t01732 t01710))
(.stop 159 t01733 t01367))
(.left false 812500000000000000000000000
(.right true 36845703125000000000000000
(.stop 127 t01732 t01707)
(.stop 127 t01732 t01708))
(.stop 159 t01733 t01368))))))))
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01736 t01356)
(.right true 23203125000000000000000000
(.stop 127 t01736 t01359)
(.stop 159 t01736 t01361)))
(.right true 6875000000000000000000000
(.stop 127 t01736 t01362)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 127 t01736 t01433)
(.stop 127 t01736 t01434))
(.right false 124500000000000000000000000
(.stop 127 t01736 t01367)
(.stop 159 t01736 t01368)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 127 t01737 t01356)
(.left false 937500000000000000000000000
(.stop 159 t01738 t01356)
(.stop 127 t01739 t01356)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 127 t01737 t01359)
(.left false 937500000000000000000000000
(.stop 127 t01738 t01359)
(.stop 127 t01739 t01359)))
(.left true 514984130859375000000000000
(.stop 191 t01737 t01361)
(.left false 937500000000000000000000000
(.stop 159 t01738 t01361)
(.stop 127 t01739 t01361)))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 127 t01737 t01362)
(.left false 937500000000000000000000000
(.stop 159 t01738 t01362)
(.stop 127 t01739 t01362)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.stop 127 t01737 t01433)
(.stop 127 t01737 t01434))
(.right false 124500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t01738 t01433)
(.stop 127 t01739 t01433))
(.left false 937500000000000000000000000
(.stop 127 t01738 t01434)
(.stop 127 t01739 t01434))))
(.right false 124500000000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t01737 t01367)
(.left false 937500000000000000000000000
(.stop 127 t01738 t01367)
(.stop 127 t01739 t01367)))
(.left true 514984130859375000000000000
(.stop 159 t01737 t01368)
(.left false 937500000000000000000000000
(.stop 127 t01738 t01368)
(.stop 127 t01739 t01368)))))))))
(.left false 875000000000000000000000000
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01730 t01376)
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t01728 t01377)
(.stop 127 t01729 t01377))
(.left true 335235595703125000000000000
(.stop 127 t01728 t01378)
(.right false 207500000000000000000000000
(.stop 127 t01729 t01437)
(.stop 127 t01729 t01438)))))
(.right true 6875000000000000000000000
(.stop 127 t01730 t01382)
(.left true 335235595703125000000000000
(.stop 159 t01728 t01386)
(.right true 23203125000000000000000000
(.stop 127 t01729 t01383)
(.stop 159 t01729 t01384)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t01731 t01376)
(.left false 812500000000000000000000000
(.stop 159 t01732 t01376)
(.stop 159 t01733 t01376)))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 191 t01731 t01377)
(.right false 207500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t01734 t01437)
(.stop 127 t01735 t01437))
(.left false 812500000000000000000000000
(.stop 127 t01734 t01438)
(.stop 127 t01735 t01438))))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t01732 t01377)
(.stop 191 t01733 t01377))
(.left false 812500000000000000000000000
(.right false 207500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t01740 t01437)
(.stop 159 t01741 t01437))
(.left true 568218231201171875000000000
(.stop 127 t01740 t01438)
(.stop 159 t01741 t01438)))
(.right false 207500000000000000000000000
(.stop 191 t01733 t01437)
(.stop 191 t01733 t01438))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 159 t01731 t01382)
(.right true 23203125000000000000000000
(.stop 159 t01731 t01383)
(.left false 812500000000000000000000000
(.stop 159 t01734 t01384)
(.stop 127 t01735 t01384))))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t01732 t01382)
(.stop 159 t01733 t01382))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t01732 t01383)
(.left true 568218231201171875000000000
(.stop 159 t01740 t01384)
(.stop 191 t01741 t01384)))
(.right true 23203125000000000000000000
(.stop 159 t01733 t01383)
(.left true 568218231201171875000000000
(.stop 127 t01742 t01384)
(.stop 159 t01743 t01384))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01736 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01736 t01377)
(.right false 207500000000000000000000000
(.stop 159 t01736 t01437)
(.stop 159 t01736 t01438))))
(.right true 6875000000000000000000000
(.stop 127 t01736 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01736 t01383)
(.left true 335235595703125000000000000
(.stop 127 t01744 t01384)
(.stop 127 t01745 t01384)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 127 t01737 t01376)
(.left false 937500000000000000000000000
(.stop 127 t01738 t01376)
(.stop 127 t01739 t01376)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 127 t01737 t01377)
(.left false 937500000000000000000000000
(.stop 159 t01738 t01377)
(.stop 127 t01739 t01377)))
(.left true 514984130859375000000000000
(.right false 207500000000000000000000000
(.stop 159 t01737 t01437)
(.stop 159 t01737 t01438))
(.left false 937500000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01738 t01437)
(.stop 159 t01738 t01438))
(.right false 207500000000000000000000000
(.stop 127 t01739 t01437)
(.stop 127 t01739 t01438))))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 127 t01737 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01737 t01383)
(.stop 191 t01737 t01384)))
(.right true 6875000000000000000000000
(.stop 319 t01746 t01382)
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t01738 t01383)
(.stop 127 t01739 t01383))
(.left false 937500000000000000000000000
(.stop 159 t01738 t01384)
(.stop 159 t01739 t01384))))))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01747 t01356)
(.left false 531250000000000000000000000
(.stop 127 t01748 t01356)
(.stop 159 t01749 t01356)))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 127 t01747 t01359)
(.stop 127 t01747 t01361))
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t01748 t01359)
(.stop 127 t01749 t01359))
(.stop 191 t01750 t01361))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01747 t01362)
(.left false 531250000000000000000000000
(.stop 127 t01748 t01362)
(.stop 159 t01749 t01362)))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t01751 t01363)
(.stop 127 t01752 t01363))
(.left false 531250000000000000000000000
(.stop 255 t01751 t01366)
(.right false 124500000000000000000000000
(.stop 127 t01752 t01367)
(.stop 159 t01752 t01368))))
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t01748 t01363)
(.stop 159 t01749 t01363))
(.left false 531250000000000000000000000
(.stop 127 t01748 t01366)
(.stop 191 t01749 t01366))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01753 t01356)
(.left false 593750000000000000000000000
(.stop 159 t01754 t01356)
(.stop 159 t01755 t01356)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01753 t01359)
(.left false 593750000000000000000000000
(.stop 159 t01754 t01359)
(.stop 159 t01755 t01359)))
(.left true 685443878173828125000000000
(.left false 593750000000000000000000000
(.stop 127 t01756 t01361)
(.stop 127 t01757 t01361))
(.left false 593750000000000000000000000
(.stop 127 t01754 t01361)
(.stop 127 t01755 t01361)))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01753 t01362)
(.left false 593750000000000000000000000
(.stop 159 t01754 t01362)
(.stop 159 t01755 t01362)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 593750000000000000000000000
(.stop 159 t01756 t01363)
(.stop 159 t01757 t01363))
(.left false 593750000000000000000000000
(.stop 191 t01754 t01363)
(.right false 124500000000000000000000000
(.stop 159 t01755 t01433)
(.stop 159 t01755 t01434))))
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t01756 t01367)
(.stop 127 t01757 t01367))
(.left false 593750000000000000000000000
(.stop 159 t01756 t01368)
(.stop 159 t01757 t01368)))
(.right false 124500000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t01754 t01367)
(.stop 127 t01755 t01367))
(.left false 593750000000000000000000000
(.stop 127 t01754 t01368)
(.stop 159 t01755 t01368))))))))
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t01758 t01356)
(.stop 255 t01759 t01356))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01758 t01359)
(.stop 95 t01758 t01361))
(.right true 23203125000000000000000000
(.stop 127 t01759 t01359)
(.stop 95 t01759 t01361))))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01760 t01356)
(.right true 23203125000000000000000000
(.stop 127 t01760 t01359)
(.stop 95 t01760 t01361)))
(.right true 6875000000000000000000000
(.stop 191 t01761 t01356)
(.right true 23203125000000000000000000
(.stop 127 t01761 t01359)
(.stop 95 t01761 t01361)))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t01758 t01362)
(.stop 255 t01759 t01362))
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t01758 t01363)
(.stop 159 t01759 t01363))
(.left false 531250000000000000000000000
(.stop 127 t01758 t01366)
(.stop 127 t01759 t01366))))
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t01760 t01362)
(.stop 191 t01761 t01362))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01760 t01363)
(.stop 95 t01760 t01366))
(.right true 23203125000000000000000000
(.stop 127 t01761 t01363)
(.stop 95 t01761 t01366))))))
(.right false 83000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t01762 t01356)
(.stop 159 t01763 t01356))
(.left true 783226490020751953125000000
(.stop 159 t01764 t01356)
(.stop 191 t01765 t01356)))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t01766 t01359)
(.stop 255 t01767 t01359))
(.left false 593750000000000000000000000
(.stop 127 t01766 t01361)
(.stop 127 t01767 t01361))))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t01768 t01356)
(.left true 853326320648193359375000000
(.stop 159 t01769 t01356)
(.stop 159 t01770 t01356)))
(.left false 593750000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01768 t01359)
(.stop 95 t01768 t01361))
(.right true 23203125000000000000000000
(.stop 159 t01771 t01359)
(.stop 95 t01771 t01361)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 593750000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t01762 t01362)
(.stop 159 t01763 t01362))
(.left true 783226490020751953125000000
(.stop 159 t01764 t01362)
(.stop 191 t01765 t01362)))
(.left false 593750000000000000000000000
(.stop 255 t01768 t01362)
(.left true 853326320648193359375000000
(.stop 159 t01769 t01362)
(.stop 159 t01770 t01362))))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t01762 t01363)
(.stop 127 t01763 t01363))
(.right false 124500000000000000000000000
(.stop 191 t01767 t01433)
(.stop 191 t01767 t01434)))
(.left false 593750000000000000000000000
(.stop 159 t01766 t01366)
(.stop 255 t01767 t01366)))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t01768 t01363)
(.left true 853326320648193359375000000
(.stop 159 t01769 t01363)
(.stop 127 t01770 t01363)))
(.left false 593750000000000000000000000
(.stop 127 t01768 t01366)
(.stop 127 t01771 t01366))))))))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 159 t01747 t01376)
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t01751 t01377)
(.stop 159 t01752 t01377))
(.left false 531250000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01751 t01437)
(.left true 654757022857666015625000000
(.stop 159 t01772 t01438)
(.stop 159 t01773 t01438)))
(.right false 207500000000000000000000000
(.stop 191 t01752 t01437)
(.left true 654757022857666015625000000
(.stop 191 t01774 t01438)
(.stop 191 t01775 t01438))))))
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t01748 t01376)
(.stop 159 t01749 t01376))
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t01748 t01377)
(.stop 159 t01749 t01377))
(.left false 531250000000000000000000000
(.right false 207500000000000000000000000
(.stop 127 t01748 t01437)
(.stop 255 t01748 t01438))
(.right false 207500000000000000000000000
(.stop 159 t01749 t01437)
(.left true 717074871063232421875000000
(.stop 159 t01776 t01438)
(.stop 127 t01777 t01438)))))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 159 t01747 t01382)
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t01751 t01383)
(.left true 654757022857666015625000000
(.right true 36845703125000000000000000
(.stop 127 t01772 t01510)
(.right false 290500000000000000000000000
(.stop 191 t01772 t01514)
(.left false 515625000000000000000000000
(.stop 359 t01778 t01515)
(.stop 255 t01779 t01515))))
(.right true 36845703125000000000000000
(.stop 159 t01773 t01510)
(.right false 290500000000000000000000000
(.stop 191 t01773 t01514)
(.left false 515625000000000000000000000
(.left true 669983327388763427734375000
(.stop 255 t01780 t01515)
(.stop 255 t01781 t01515))
(.stop 359 t01782 t01515))))))
(.right true 23203125000000000000000000
(.stop 159 t01752 t01383)
(.left true 654757022857666015625000000
(.right true 36845703125000000000000000
(.stop 159 t01774 t01510)
(.right false 290500000000000000000000000
(.stop 191 t01774 t01514)
(.left false 546875000000000000000000000
(.stop 255 t01783 t01515)
(.stop 191 t01784 t01515))))
(.right true 36845703125000000000000000
(.stop 159 t01775 t01510)
(.right false 290500000000000000000000000
(.stop 191 t01775 t01514)
(.left false 546875000000000000000000000
(.stop 255 t01785 t01515)
(.stop 255 t01786 t01515))))))))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01748 t01382)
(.right true 23203125000000000000000000
(.stop 159 t01748 t01383)
(.left true 717074871063232421875000000
(.right true 36845703125000000000000000
(.stop 159 t01787 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01787 t01514)
(.left false 515625000000000000000000000
(.stop 319 t01788 t01515)
(.stop 319 t01789 t01515))))
(.right true 36845703125000000000000000
(.stop 127 t01790 t01510)
(.right false 290500000000000000000000000
(.stop 127 t01790 t01514)
(.stop 191 t01790 t01515))))))
(.right true 6875000000000000000000000
(.stop 159 t01749 t01382)
(.right true 23203125000000000000000000
(.stop 191 t01749 t01383)
(.left true 717074871063232421875000000
(.right true 36845703125000000000000000
(.stop 159 t01776 t01510)
(.right false 290500000000000000000000000
(.stop 191 t01776 t01514)
(.left false 546875000000000000000000000
(.stop 255 t01791 t01515)
(.stop 191 t01792 t01515))))
(.right true 36845703125000000000000000
(.stop 159 t01777 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01777 t01514)
(.stop 255 t01777 t01515)))))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01753 t01376)
(.left false 593750000000000000000000000
(.stop 159 t01754 t01376)
(.stop 159 t01755 t01376)))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t01756 t01377)
(.stop 159 t01757 t01377))
(.left false 593750000000000000000000000
(.right false 207500000000000000000000000
(.stop 255 t01756 t01437)
(.right true 36845703125000000000000000
(.stop 159 t01756 t01793)
(.stop 191 t01756 t01794)))
(.right false 207500000000000000000000000
(.stop 255 t01757 t01437)
(.right true 36845703125000000000000000
(.stop 159 t01757 t01793)
(.stop 191 t01757 t01794)))))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t01754 t01377)
(.stop 191 t01755 t01377))
(.left false 593750000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01754 t01437)
(.left true 717074871063232421875000000
(.stop 159 t01795 t01438)
(.stop 159 t01796 t01438)))
(.right false 207500000000000000000000000
(.stop 159 t01755 t01437)
(.stop 255 t01755 t01438))))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.stop 191 t01753 t01382)
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t01756 t01383)
(.stop 159 t01757 t01383))
(.left false 593750000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t01756 t01510)
(.left true 654757022857666015625000000
(.right false 290500000000000000000000000
(.stop 191 t01797 t01514)
(.stop 255 t01797 t01515))
(.right false 290500000000000000000000000
(.stop 191 t01798 t01514)
(.stop 319 t01798 t01515))))
(.right true 36845703125000000000000000
(.stop 191 t01757 t01510)
(.left true 654757022857666015625000000
(.stop 255 t01799 t01511)
(.right false 290500000000000000000000000
(.stop 159 t01800 t01514)
(.stop 191 t01800 t01515)))))))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t01754 t01382)
(.stop 191 t01755 t01382))
(.left false 593750000000000000000000000
(.right true 23203125000000000000000000
(.stop 255 t01754 t01383)
(.left true 717074871063232421875000000
(.right true 36845703125000000000000000
(.stop 159 t01795 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01795 t01514)
(.stop 255 t01795 t01515)))
(.right true 36845703125000000000000000
(.stop 159 t01796 t01510)
(.right false 290500000000000000000000000
(.stop 159 t01796 t01514)
(.stop 255 t01796 t01515)))))
(.right true 23203125000000000000000000
(.stop 255 t01755 t01383)
(.left true 717074871063232421875000000
(.right true 36845703125000000000000000
(.stop 159 t01801 t01510)
(.stop 359 t01801 t01511))
(.right true 36845703125000000000000000
(.stop 159 t01802 t01510)
(.stop 255 t01802 t01511)))))))))
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t01758 t01376)
(.stop 191 t01759 t01376))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01758 t01377)
(.stop 127 t01758 t01378))
(.right true 23203125000000000000000000
(.stop 191 t01759 t01377)
(.stop 159 t01759 t01378))))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01760 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01760 t01377)
(.stop 95 t01760 t01378)))
(.right true 6875000000000000000000000
(.stop 191 t01761 t01376)
(.right true 23203125000000000000000000
(.stop 159 t01761 t01377)
(.stop 127 t01761 t01378)))))
(.left true 817775726318359375000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t01758 t01382)
(.right true 23203125000000000000000000
(.stop 159 t01758 t01383)
(.left true 783226490020751953125000000
(.stop 191 t01803 t01384)
(.stop 127 t01804 t01384))))
(.right true 6875000000000000000000000
(.stop 191 t01759 t01382)
(.right true 23203125000000000000000000
(.stop 191 t01759 t01383)
(.left true 783226490020751953125000000
(.stop 255 t01805 t01384)
(.stop 127 t01806 t01384)))))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01760 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01760 t01383)
(.stop 127 t01760 t01384)))
(.right true 6875000000000000000000000
(.stop 159 t01761 t01382)
(.right true 23203125000000000000000000
(.stop 159 t01761 t01383)
(.stop 127 t01761 t01384))))))
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t01766 t01376)
(.stop 319 t01767 t01376))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t01766 t01377)
(.left true 783226490020751953125000000
(.stop 159 t01764 t01377)
(.stop 159 t01765 t01377)))
(.left false 593750000000000000000000000
(.stop 359 t01766 t01378)
(.right false 207500000000000000000000000
(.stop 127 t01767 t01437)
(.stop 159 t01767 t01438)))))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t01768 t01376)
(.stop 255 t01771 t01376))
(.left false 593750000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t01768 t01377)
(.stop 127 t01768 t01378))
(.right true 23203125000000000000000000
(.stop 255 t01771 t01377)
(.stop 159 t01771 t01378)))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t01766 t01382)
(.stop 319 t01767 t01382))
(.left false 593750000000000000000000000
(.right true 23203125000000000000000000
(.stop 255 t01766 t01383)
(.left true 783226490020751953125000000
(.right true 36845703125000000000000000
(.stop 159 t01762 t01510)
(.stop 159 t01762 t01511))
(.stop 159 t01763 t01384)))
(.right true 23203125000000000000000000
(.stop 319 t01767 t01383)
(.left true 783226490020751953125000000
(.stop 319 t01764 t01384)
(.stop 159 t01765 t01384)))))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t01768 t01382)
(.right true 23203125000000000000000000
(.stop 191 t01768 t01383)
(.stop 159 t01768 t01384)))
(.right true 6875000000000000000000000
(.stop 255 t01771 t01382)
(.right true 23203125000000000000000000
(.stop 255 t01771 t01383)
(.stop 159 t01771 t01384)))))))))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.right false 83000000000000000000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01807 t01356)
(.stop 95 t01807 t01398))
(.right true 6875000000000000000000000
(.stop 127 t01808 t01356)
(.stop 127 t01808 t01398)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01807 t01362)
(.stop 95 t01807 t01400))
(.right true 6875000000000000000000000
(.stop 127 t01808 t01362)
(.stop 127 t01808 t01400))))
(.left false 531250000000000000000000000
(.stop 95 t01809 t01393)
(.stop 95 t01810 t01393)))
(.left true 966129302978515625000000000
(.right false 249000000000000000000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t01807 t01376)
(.stop 95 t01807 t01381))
(.right true 6875000000000000000000000
(.stop 127 t01808 t01376)
(.stop 127 t01808 t01381)))
(.left false 531250000000000000000000000
(.stop 127 t01807 t01385)
(.right true 6875000000000000000000000
(.stop 127 t01808 t01382)
(.stop 127 t01808 t01386))))
(.left false 531250000000000000000000000
(.stop 95 t01809 t01396)
(.stop 127 t01810 t01396))))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t01811 t01356)
(.stop 159 t01812 t01356))
(.left false 593750000000000000000000000
(.stop 127 t01811 t01398)
(.right true 23203125000000000000000000
(.stop 127 t01812 t01359)
(.stop 95 t01812 t01361))))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t01811 t01362)
(.stop 159 t01812 t01362))
(.left false 593750000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01811 t01363)
(.stop 95 t01811 t01366))
(.right true 23203125000000000000000000
(.stop 127 t01812 t01363)
(.stop 95 t01812 t01366)))))
(.right false 83000000000000000000000000
(.left false 593750000000000000000000000
(.stop 95 t01813 t01388)
(.stop 127 t01814 t01388))
(.left false 593750000000000000000000000
(.stop 95 t01813 t01390)
(.stop 127 t01814 t01390))))
(.left true 966129302978515625000000000
(.right false 249000000000000000000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01811 t01376)
(.stop 255 t01811 t01381))
(.right true 6875000000000000000000000
(.stop 159 t01812 t01376)
(.right true 23203125000000000000000000
(.stop 127 t01812 t01377)
(.stop 95 t01812 t01378))))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t01811 t01382)
(.stop 159 t01811 t01386))
(.right true 6875000000000000000000000
(.stop 159 t01812 t01382)
(.stop 255 t01812 t01386))))
(.right false 249000000000000000000000000
(.left false 593750000000000000000000000
(.stop 95 t01813 t01395)
(.stop 127 t01814 t01395))
(.left false 593750000000000000000000000
(.stop 95 t01813 t01385)
(.stop 127 t01814 t01385))))))
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t01815 t01393)
(.stop 95 t01815 t01396))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 95 t01816 t01393)
(.stop 63 t01817 t01393))
(.left true 1131420135498046875000000000
(.stop 95 t01816 t01396)
(.stop 63 t01817 t01396))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01818 t01356)
(.left false 656250000000000000000000000
(.stop 159 t01819 t01356)
(.stop 159 t01820 t01356)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01818 t01359)
(.left false 656250000000000000000000000
(.stop 159 t01819 t01359)
(.stop 159 t01820 t01359)))
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.stop 127 t01818 t01703)
(.stop 159 t01818 t01704))
(.left false 656250000000000000000000000
(.stop 127 t01819 t01361)
(.stop 127 t01820 t01361)))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01821 t01356)
(.left false 718750000000000000000000000
(.stop 159 t01822 t01356)
(.stop 159 t01823 t01356)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01821 t01359)
(.right false 41500000000000000000000000
(.stop 191 t01824 t01700)
(.stop 255 t01824 t01701)))
(.left true 685443878173828125000000000
(.right false 41500000000000000000000000
(.stop 127 t01821 t01703)
(.stop 159 t01821 t01704))
(.right false 41500000000000000000000000
(.stop 127 t01824 t01703)
(.stop 159 t01824 t01704))))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01818 t01362)
(.left false 656250000000000000000000000
(.stop 159 t01819 t01362)
(.stop 159 t01820 t01362)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 191 t01818 t01433)
(.stop 191 t01818 t01434))
(.right false 124500000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t01819 t01433)
(.stop 159 t01820 t01433))
(.left false 656250000000000000000000000
(.stop 159 t01819 t01434)
(.stop 159 t01820 t01434))))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t01818 t01709)
(.stop 127 t01818 t01710))
(.left false 656250000000000000000000000
(.stop 127 t01819 t01367)
(.stop 127 t01820 t01367)))
(.left true 685443878173828125000000000
(.left false 656250000000000000000000000
(.stop 159 t01825 t01368)
(.stop 159 t01826 t01368))
(.left false 656250000000000000000000000
(.stop 159 t01819 t01368)
(.stop 159 t01820 t01368))))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01821 t01362)
(.left false 718750000000000000000000000
(.stop 159 t01822 t01362)
(.stop 159 t01823 t01362)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 159 t01821 t01433)
(.stop 159 t01821 t01434))
(.right false 124500000000000000000000000
(.stop 255 t01824 t01433)
(.stop 255 t01824 t01434)))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t01821 t01367)
(.stop 255 t01824 t01367))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t01821 t01707)
(.stop 159 t01821 t01708))
(.left false 718750000000000000000000000
(.stop 159 t01822 t01368)
(.stop 127 t01823 t01368))))))))
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 656250000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t01827 t01356)
(.stop 191 t01828 t01356))
(.left true 783226490020751953125000000
(.stop 159 t01829 t01356)
(.stop 191 t01830 t01356)))
(.left false 656250000000000000000000000
(.left true 853326320648193359375000000
(.stop 191 t01831 t01356)
(.stop 159 t01832 t01356))
(.stop 255 t01833 t01356)))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t01834 t01700)
(.stop 191 t01834 t01701))
(.right false 41500000000000000000000000
(.stop 159 t01835 t01700)
(.stop 159 t01835 t01701)))
(.left false 656250000000000000000000000
(.stop 127 t01834 t01361)
(.stop 127 t01835 t01361)))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t01836 t01359)
(.stop 159 t01833 t01359))
(.left false 656250000000000000000000000
(.stop 127 t01836 t01361)
(.stop 127 t01833 t01361)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 656250000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t01827 t01362)
(.stop 191 t01828 t01362))
(.left true 783226490020751953125000000
(.stop 159 t01829 t01362)
(.stop 191 t01830 t01362)))
(.left false 656250000000000000000000000
(.stop 319 t01836 t01362)
(.stop 255 t01833 t01362)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 656250000000000000000000000
(.right false 124500000000000000000000000
(.stop 191 t01834 t01433)
(.stop 191 t01834 t01434))
(.right false 124500000000000000000000000
(.stop 191 t01835 t01433)
(.stop 191 t01835 t01434)))
(.left false 656250000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t01836 t01433)
(.stop 159 t01836 t01434))
(.right false 124500000000000000000000000
(.stop 159 t01833 t01433)
(.stop 159 t01833 t01434))))
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t01834 t01367)
(.stop 127 t01835 t01367))
(.left false 656250000000000000000000000
(.stop 127 t01834 t01368)
(.stop 127 t01835 t01368)))
(.left false 656250000000000000000000000
(.stop 159 t01836 t01366)
(.stop 159 t01833 t01366))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 255 t01837 t01356)
(.stop 255 t01838 t01356))
(.left false 718750000000000000000000000
(.stop 255 t01839 t01356)
(.stop 191 t01840 t01356)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 255 t01837 t01359)
(.stop 191 t01838 t01359))
(.left false 718750000000000000000000000
(.stop 159 t01839 t01359)
(.stop 159 t01840 t01359)))
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 127 t01837 t01361)
(.stop 127 t01838 t01361))
(.left false 718750000000000000000000000
(.stop 127 t01839 t01361)
(.stop 127 t01840 t01361)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 255 t01837 t01362)
(.stop 255 t01838 t01362))
(.left false 718750000000000000000000000
(.stop 255 t01839 t01362)
(.stop 191 t01840 t01362)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t01837 t01433)
(.stop 159 t01838 t01433))
(.left false 718750000000000000000000000
(.stop 191 t01837 t01434)
(.stop 159 t01838 t01434)))
(.left false 718750000000000000000000000
(.stop 255 t01839 t01363)
(.stop 191 t01840 t01363)))
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t01837 t01367)
(.stop 127 t01838 t01367))
(.left false 718750000000000000000000000
(.stop 127 t01837 t01368)
(.stop 127 t01838 t01368)))
(.right false 124500000000000000000000000
(.stop 191 t01841 t01367)
(.stop 255 t01841 t01368))))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01818 t01376)
(.left false 656250000000000000000000000
(.stop 159 t01819 t01376)
(.stop 159 t01820 t01376)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 656250000000000000000000000
(.stop 159 t01825 t01377)
(.stop 159 t01826 t01377))
(.left false 656250000000000000000000000
(.stop 191 t01819 t01377)
(.stop 191 t01820 t01377)))
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t01825 t01437)
(.stop 191 t01826 t01437))
(.left false 656250000000000000000000000
(.stop 255 t01825 t01438)
(.stop 191 t01826 t01438)))
(.left false 656250000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01819 t01437)
(.stop 191 t01819 t01438))
(.right false 207500000000000000000000000
(.stop 159 t01820 t01437)
(.stop 159 t01820 t01438))))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01821 t01376)
(.stop 255 t01824 t01376))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01821 t01377)
(.left false 718750000000000000000000000
(.stop 191 t01822 t01377)
(.stop 159 t01823 t01377)))
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t01821 t01714)
(.stop 159 t01821 t01715))
(.left false 718750000000000000000000000
(.stop 191 t01842 t01438)
(.stop 159 t01843 t01438)))
(.right false 207500000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t01822 t01437)
(.stop 159 t01823 t01437))
(.left false 718750000000000000000000000
(.stop 159 t01822 t01438)
(.stop 159 t01823 t01438)))))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01818 t01382)
(.left false 656250000000000000000000000
(.stop 191 t01819 t01382)
(.stop 159 t01820 t01382)))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 255 t01818 t01383)
(.left false 656250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t01825 t01510)
(.left true 654757022857666015625000000
(.stop 191 t01844 t01511)
(.stop 191 t01845 t01511)))
(.right true 36845703125000000000000000
(.stop 159 t01826 t01510)
(.stop 255 t01826 t01511))))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t01819 t01383)
(.stop 191 t01820 t01383))
(.left false 656250000000000000000000000
(.right true 36845703125000000000000000
(.stop 191 t01819 t01510)
(.stop 319 t01819 t01511))
(.right true 36845703125000000000000000
(.stop 191 t01820 t01510)
(.stop 191 t01820 t01511))))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01821 t01382)
(.stop 255 t01824 t01382))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 191 t01821 t01383)
(.left false 718750000000000000000000000
(.right true 36845703125000000000000000
(.stop 159 t01842 t01510)
(.stop 191 t01842 t01511))
(.stop 255 t01843 t01384)))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t01822 t01383)
(.stop 159 t01823 t01383))
(.left false 718750000000000000000000000
(.stop 319 t01822 t01384)
(.stop 191 t01823 t01384)))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 656250000000000000000000000
(.stop 319 t01834 t01376)
(.stop 255 t01835 t01376))
(.left false 656250000000000000000000000
(.stop 255 t01836 t01376)
(.stop 255 t01833 t01376)))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t01827 t01377)
(.stop 159 t01828 t01377))
(.stop 319 t01835 t01377))
(.left false 656250000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01834 t01437)
(.stop 159 t01834 t01438))
(.right false 207500000000000000000000000
(.stop 159 t01835 t01437)
(.stop 159 t01835 t01438))))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t01836 t01377)
(.stop 191 t01833 t01377))
(.left false 656250000000000000000000000
(.stop 159 t01836 t01378)
(.stop 159 t01833 t01378)))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t01834 t01382)
(.stop 255 t01835 t01382))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t01834 t01383)
(.stop 255 t01835 t01383))
(.left false 656250000000000000000000000
(.left true 783226490020751953125000000
(.stop 255 t01827 t01384)
(.stop 159 t01828 t01384))
(.stop 319 t01835 t01384))))
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t01836 t01382)
(.stop 191 t01833 t01382))
(.left false 656250000000000000000000000
(.right true 23203125000000000000000000
(.stop 255 t01836 t01383)
(.stop 191 t01836 t01384))
(.right true 23203125000000000000000000
(.stop 191 t01833 t01383)
(.stop 159 t01833 t01384))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 718750000000000000000000000
(.stop 255 t01837 t01376)
(.stop 191 t01838 t01376))
(.left false 718750000000000000000000000
(.stop 255 t01839 t01376)
(.stop 191 t01840 t01376)))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t01837 t01377)
(.stop 191 t01838 t01377))
(.left false 718750000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t01837 t01437)
(.stop 159 t01837 t01438))
(.stop 319 t01838 t01378)))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t01839 t01377)
(.stop 159 t01840 t01377))
(.left false 718750000000000000000000000
(.stop 159 t01839 t01378)
(.stop 159 t01840 t01378)))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t01837 t01382)
(.stop 191 t01838 t01382))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t01837 t01383)
(.stop 191 t01838 t01383))
(.left false 718750000000000000000000000
(.stop 191 t01837 t01384)
(.stop 191 t01838 t01384))))
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t01839 t01382)
(.stop 191 t01840 t01382))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t01839 t01383)
(.stop 159 t01840 t01383))
(.left false 718750000000000000000000000
(.stop 159 t01839 t01384)
(.stop 159 t01840 t01384)))))))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t01846 t01356)
(.stop 191 t01847 t01356))
(.left false 656250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01846 t01359)
(.stop 95 t01846 t01361))
(.right true 23203125000000000000000000
(.stop 127 t01847 t01359)
(.stop 95 t01847 t01361))))
(.right true 6875000000000000000000000
(.stop 159 t01848 t01356)
(.stop 127 t01848 t01398)))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t01846 t01362)
(.stop 191 t01847 t01362))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t01846 t01363)
(.stop 159 t01847 t01363))
(.stop 127 t01849 t01366)))
(.right true 6875000000000000000000000
(.stop 159 t01848 t01362)
(.left false 656250000000000000000000000
(.stop 95 t01850 t01400)
(.stop 127 t01851 t01400)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 718750000000000000000000000
(.stop 191 t01852 t01356)
(.stop 159 t01853 t01356))
(.stop 191 t01854 t01356))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t01852 t01359)
(.stop 127 t01853 t01359))
(.stop 127 t01855 t01361))
(.left false 718750000000000000000000000
(.stop 127 t01856 t01398)
(.stop 127 t01857 t01398))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 718750000000000000000000000
(.stop 191 t01852 t01362)
(.stop 159 t01853 t01362))
(.stop 191 t01854 t01362))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t01852 t01363)
(.stop 159 t01853 t01363))
(.stop 255 t01855 t01366))
(.right true 23203125000000000000000000
(.stop 127 t01854 t01363)
(.stop 95 t01854 t01366))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t01846 t01376)
(.stop 191 t01847 t01376))
(.left false 656250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t01846 t01377)
(.stop 95 t01846 t01378))
(.right true 23203125000000000000000000
(.stop 159 t01847 t01377)
(.stop 127 t01847 t01378))))
(.left false 656250000000000000000000000
(.stop 127 t01850 t01395)
(.right true 6875000000000000000000000
(.stop 127 t01851 t01376)
(.stop 127 t01851 t01381))))
(.left true 966129302978515625000000000
(.left false 656250000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t01846 t01382)
(.right true 23203125000000000000000000
(.stop 127 t01846 t01383)
(.stop 127 t01846 t01384)))
(.right true 6875000000000000000000000
(.stop 191 t01847 t01382)
(.right true 23203125000000000000000000
(.stop 159 t01847 t01383)
(.stop 127 t01847 t01384))))
(.left false 656250000000000000000000000
(.stop 127 t01850 t01385)
(.stop 127 t01851 t01385))))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t01852 t01376)
(.stop 159 t01853 t01376))
(.right true 23203125000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t01852 t01377)
(.stop 159 t01853 t01377))
(.stop 255 t01855 t01378)))
(.right true 6875000000000000000000000
(.stop 191 t01854 t01376)
(.left false 718750000000000000000000000
(.stop 127 t01856 t01381)
(.stop 127 t01857 t01381))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t01852 t01382)
(.stop 159 t01853 t01382))
(.left false 718750000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t01852 t01383)
(.stop 127 t01852 t01384))
(.right true 23203125000000000000000000
(.stop 159 t01853 t01383)
(.stop 127 t01853 t01384))))
(.left false 718750000000000000000000000
(.stop 159 t01856 t01385)
(.stop 159 t01857 t01385))))))
(.left false 687500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t01858 t01393)
(.stop 63 t01859 t01393))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.stop 95 t01858 t01395)
(.stop 95 t01858 t01385))
(.stop 63 t01859 t01396)))
(.right false 166000000000000000000000000
(.left true 1131420135498046875000000000
(.right false 83000000000000000000000000
(.stop 127 t01860 t01388)
(.stop 127 t01860 t01390))
(.stop 63 t01861 t01393))
(.left true 1131420135498046875000000000
(.right false 249000000000000000000000000
(.stop 127 t01860 t01395)
(.stop 127 t01860 t01385))
(.stop 95 t01861 t01396)))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.stop 47 t01862 t01530)
(.stop 47 t01863 t01530))
(.stop 47 t01864 t01530))
(.stop 31 t01865 t01530))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.stop 63 t01866 t01530)
(.stop 63 t01867 t01530))
(.stop 47 t01868 t01530))
(.stop 47 t01869 t01530))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t01870 t01530)
(.stop 23 t01871 t01530))
(.left true 2681884765625000000000000000
(.stop 23 t01872 t01530)
(.stop 23 t01873 t01530)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t01874 t01530)
(.stop 15 t01875 t01530))
(.left true 4119873046875000000000000000
(.stop 15 t01876 t01530)
(.stop 15 t01877 t01530)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01356)
(.stop 191 t01879 t01356))
(.left true 685443878173828125000000000
(.stop 159 t01880 t01356)
(.stop 191 t01881 t01356)))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01359)
(.right false 41500000000000000000000000
(.stop 159 t01879 t01700)
(.stop 159 t01879 t01701)))
(.right false 41500000000000000000000000
(.stop 255 t01882 t01700)
(.left true 685443878173828125000000000
(.stop 127 t01880 t01701)
(.stop 159 t01881 t01701))))
(.left false 812500000000000000000000000
(.right false 41500000000000000000000000
(.stop 255 t01883 t01703)
(.left true 685443878173828125000000000
(.stop 127 t01878 t01704)
(.stop 127 t01879 t01704)))
(.right false 41500000000000000000000000
(.stop 159 t01882 t01703)
(.stop 191 t01882 t01704)))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.stop 191 t01884 t01356)
(.stop 159 t01885 t01356))
(.left false 781250000000000000000000000
(.stop 191 t01886 t01356)
(.stop 159 t01887 t01356)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.stop 191 t01888 t01700)
(.left false 781250000000000000000000000
(.stop 159 t01884 t01701)
(.stop 159 t01885 t01701)))
(.left false 781250000000000000000000000
(.stop 159 t01886 t01359)
(.stop 159 t01887 t01359)))
(.left true 817775726318359375000000000
(.stop 255 t01888 t01361)
(.stop 159 t01889 t01361))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 843750000000000000000000000
(.stop 159 t01890 t01356)
(.stop 159 t01891 t01356))
(.left false 843750000000000000000000000
(.stop 159 t01892 t01356)
(.stop 159 t01893 t01356)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 41500000000000000000000000
(.stop 159 t01894 t01700)
(.stop 159 t01894 t01701))
(.right false 41500000000000000000000000
(.stop 159 t01895 t01700)
(.stop 159 t01895 t01701)))
(.left true 817775726318359375000000000
(.stop 159 t01894 t01361)
(.stop 127 t01895 t01361))))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01362)
(.stop 255 t01879 t01362))
(.left true 685443878173828125000000000
(.stop 159 t01880 t01362)
(.stop 191 t01881 t01362)))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01433)
(.stop 191 t01879 t01433))
(.left true 685443878173828125000000000
(.stop 159 t01878 t01434)
(.stop 191 t01879 t01434)))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t01880 t01433)
(.stop 159 t01881 t01433))
(.left true 685443878173828125000000000
(.stop 159 t01880 t01434)
(.stop 159 t01881 t01434))))
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01367)
(.stop 159 t01879 t01367))
(.left true 685443878173828125000000000
(.stop 159 t01878 t01368)
(.stop 159 t01879 t01368)))
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t01880 t01367)
(.stop 127 t01881 t01367))
(.left true 685443878173828125000000000
(.stop 127 t01880 t01368)
(.stop 159 t01881 t01368))))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.stop 191 t01884 t01362)
(.stop 159 t01885 t01362))
(.left false 781250000000000000000000000
(.stop 191 t01886 t01362)
(.stop 159 t01887 t01362)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t01884 t01433)
(.stop 159 t01885 t01433))
(.stop 319 t01888 t01434))
(.right false 124500000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t01886 t01433)
(.stop 159 t01887 t01433))
(.stop 255 t01889 t01434)))
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.stop 159 t01888 t01367)
(.stop 191 t01888 t01368))
(.right false 124500000000000000000000000
(.stop 159 t01889 t01367)
(.stop 159 t01889 t01368)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t01894 t01362)
(.left false 843750000000000000000000000
(.stop 159 t01892 t01362)
(.stop 159 t01893 t01362)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.right false 124500000000000000000000000
(.stop 191 t01894 t01433)
(.stop 191 t01894 t01434))
(.right false 124500000000000000000000000
(.stop 191 t01895 t01433)
(.stop 191 t01895 t01434)))
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01894 t01367)
(.stop 127 t01895 t01367))
(.left true 817775726318359375000000000
(.stop 159 t01894 t01368)
(.stop 127 t01895 t01368))))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01376)
(.stop 191 t01879 t01376))
(.left true 685443878173828125000000000
(.stop 159 t01880 t01376)
(.stop 191 t01881 t01376)))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t01878 t01377)
(.stop 255 t01879 t01377))
(.left true 685443878173828125000000000
(.right false 207500000000000000000000000
(.stop 191 t01878 t01437)
(.stop 191 t01878 t01438))
(.right false 207500000000000000000000000
(.stop 191 t01879 t01437)
(.stop 191 t01879 t01438))))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01880 t01377)
(.stop 191 t01881 t01377))
(.right false 207500000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01880 t01437)
(.stop 159 t01881 t01437))
(.left true 685443878173828125000000000
(.stop 159 t01880 t01438)
(.stop 159 t01881 t01438))))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.stop 191 t01884 t01376)
(.stop 159 t01885 t01376))
(.left false 781250000000000000000000000
(.stop 191 t01886 t01376)
(.stop 159 t01887 t01376)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.left false 781250000000000000000000000
(.stop 191 t01884 t01377)
(.stop 159 t01885 t01377))
(.left false 781250000000000000000000000
(.stop 159 t01886 t01377)
(.stop 159 t01887 t01377)))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.stop 191 t01888 t01437)
(.stop 191 t01888 t01438))
(.left false 781250000000000000000000000
(.stop 159 t01886 t01378)
(.stop 159 t01887 t01378)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t01894 t01376)
(.stop 255 t01895 t01376))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t01894 t01377)
(.stop 255 t01895 t01377))
(.left true 817775726318359375000000000
(.right false 207500000000000000000000000
(.stop 159 t01894 t01437)
(.stop 159 t01894 t01438))
(.stop 191 t01895 t01378))))))
(.left true 749664306640625000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01382)
(.stop 191 t01879 t01382))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01878 t01383)
(.stop 255 t01879 t01383))
(.left true 685443878173828125000000000
(.right true 36845703125000000000000000
(.stop 159 t01878 t01510)
(.stop 191 t01878 t01511))
(.left false 781250000000000000000000000
(.stop 191 t01896 t01384)
(.stop 159 t01897 t01384)))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01880 t01382)
(.stop 191 t01881 t01382))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t01880 t01383)
(.stop 191 t01881 t01383))
(.left true 685443878173828125000000000
(.stop 191 t01880 t01384)
(.stop 191 t01881 t01384)))))
(.left false 812500000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 319 t01888 t01382)
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t01884 t01383)
(.stop 159 t01885 t01383))
(.left false 781250000000000000000000000
(.stop 159 t01884 t01384)
(.stop 159 t01885 t01384))))
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t01886 t01382)
(.stop 159 t01887 t01382))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t01886 t01383)
(.stop 159 t01887 t01383))
(.left false 781250000000000000000000000
(.stop 159 t01886 t01384)
(.stop 127 t01887 t01384)))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t01894 t01382)
(.stop 255 t01895 t01382))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 191 t01894 t01383)
(.stop 191 t01894 t01384))
(.right true 23203125000000000000000000
(.stop 255 t01895 t01383)
(.stop 159 t01895 t01384))))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 159 t01898 t01356)
(.stop 159 t01899 t01356))
(.stop 191 t01900 t01356))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t01898 t01359)
(.stop 127 t01899 t01359))
(.stop 127 t01901 t01361))
(.right true 23203125000000000000000000
(.stop 127 t01900 t01359)
(.stop 95 t01900 t01361))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 159 t01898 t01362)
(.stop 159 t01899 t01362))
(.stop 191 t01900 t01362))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.left false 781250000000000000000000000
(.stop 159 t01898 t01363)
(.stop 159 t01899 t01363))
(.stop 159 t01900 t01363))
(.left true 966129302978515625000000000
(.stop 255 t01901 t01366)
(.stop 95 t01900 t01366)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.left false 843750000000000000000000000
(.stop 159 t01902 t01356)
(.stop 159 t01903 t01356))
(.stop 159 t01904 t01356))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01905 t01359)
(.stop 127 t01904 t01359))
(.left true 966129302978515625000000000
(.stop 127 t01905 t01361)
(.stop 95 t01904 t01361))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 255 t01905 t01362)
(.stop 159 t01904 t01362))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.right false 124500000000000000000000000
(.stop 159 t01905 t01433)
(.stop 159 t01905 t01434))
(.stop 159 t01904 t01363))
(.left true 966129302978515625000000000
(.stop 159 t01905 t01366)
(.stop 95 t01904 t01366))))))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t01906 t01356)
(.stop 95 t01906 t01398))
(.stop 95 t01907 t01388))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t01906 t01362)
(.stop 95 t01906 t01400))
(.stop 95 t01907 t01390)))
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t01908 t01356)
(.stop 127 t01908 t01398))
(.stop 95 t01909 t01388))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t01908 t01362)
(.stop 95 t01909 t01362))
(.left true 1131420135498046875000000000
(.stop 127 t01908 t01400)
(.stop 95 t01909 t01400))))))
(.left true 1046600341796875000000000000
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t01898 t01376)
(.stop 159 t01899 t01376))
(.right true 23203125000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t01898 t01377)
(.stop 159 t01899 t01377))
(.stop 159 t01901 t01378)))
(.right true 6875000000000000000000000
(.stop 191 t01900 t01376)
(.right true 23203125000000000000000000
(.stop 159 t01900 t01377)
(.stop 95 t01900 t01378))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t01898 t01382)
(.stop 159 t01899 t01382))
(.left false 781250000000000000000000000
(.stop 255 t01898 t01386)
(.stop 191 t01899 t01386)))
(.right true 6875000000000000000000000
(.stop 191 t01900 t01382)
(.left false 781250000000000000000000000
(.stop 127 t01910 t01386)
(.stop 127 t01911 t01386)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 255 t01905 t01376)
(.stop 159 t01904 t01376))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.stop 191 t01905 t01377)
(.stop 159 t01905 t01378))
(.right true 23203125000000000000000000
(.stop 159 t01904 t01377)
(.stop 127 t01904 t01378))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 255 t01905 t01382)
(.right true 23203125000000000000000000
(.stop 191 t01905 t01383)
(.stop 159 t01905 t01384)))
(.right true 6875000000000000000000000
(.stop 159 t01904 t01382)
(.stop 255 t01904 t01386)))))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 159 t01906 t01395)
(.stop 95 t01907 t01395))
(.left true 1131420135498046875000000000
(.stop 127 t01906 t01385)
(.stop 95 t01907 t01385)))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t01908 t01376)
(.stop 127 t01908 t01381))
(.stop 95 t01909 t01395))
(.left true 1131420135498046875000000000
(.stop 127 t01908 t01385)
(.stop 95 t01909 t01385)))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t01912 t01356)
(.stop 159 t01913 t01356))
(.left true 685443878173828125000000000
(.stop 127 t01914 t01356)
(.stop 159 t01915 t01356)))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t01916 t01700)
(.stop 191 t01916 t01701))
(.right false 41500000000000000000000000
(.stop 159 t01917 t01700)
(.stop 159 t01917 t01701)))
(.left false 937500000000000000000000000
(.stop 255 t01916 t01361)
(.stop 159 t01917 t01361))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t01918 t01356)
(.stop 191 t01919 t01356))
(.left true 817775726318359375000000000
(.stop 159 t01920 t01356)
(.stop 159 t01921 t01356)))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01918 t01359)
(.stop 159 t01919 t01359))
(.left true 817775726318359375000000000
(.stop 127 t01918 t01361)
(.stop 127 t01919 t01361)))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01920 t01359)
(.stop 159 t01921 t01359))
(.stop 159 t01922 t01361)))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t01912 t01362)
(.stop 159 t01913 t01362))
(.stop 191 t01917 t01362))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t01912 t01433)
(.stop 159 t01913 t01433))
(.stop 255 t01916 t01434))
(.right false 124500000000000000000000000
(.stop 159 t01917 t01433)
(.stop 159 t01917 t01434)))
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t01916 t01367)
(.stop 191 t01916 t01368))
(.right false 124500000000000000000000000
(.stop 127 t01917 t01367)
(.stop 159 t01917 t01368)))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t01918 t01362)
(.stop 191 t01919 t01362))
(.left true 817775726318359375000000000
(.stop 159 t01920 t01362)
(.stop 159 t01921 t01362)))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01918 t01433)
(.stop 159 t01919 t01433))
(.left true 817775726318359375000000000
(.stop 159 t01918 t01434)
(.stop 159 t01919 t01434)))
(.right false 124500000000000000000000000
(.stop 159 t01923 t01367)
(.stop 191 t01923 t01368)))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01920 t01433)
(.stop 159 t01921 t01433))
(.stop 255 t01922 t01434))
(.right false 124500000000000000000000000
(.stop 159 t01922 t01367)
(.stop 159 t01922 t01368)))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t01916 t01376)
(.stop 191 t01917 t01376))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t01912 t01377)
(.stop 159 t01913 t01377))
(.stop 191 t01917 t01377))
(.left false 937500000000000000000000000
(.right false 207500000000000000000000000
(.stop 191 t01916 t01437)
(.stop 191 t01916 t01438))
(.right false 207500000000000000000000000
(.stop 159 t01917 t01437)
(.stop 159 t01917 t01438)))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t01918 t01376)
(.stop 191 t01919 t01376))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t01918 t01377)
(.stop 191 t01919 t01377))
(.left true 817775726318359375000000000
(.stop 191 t01918 t01378)
(.stop 159 t01919 t01378))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01920 t01376)
(.stop 159 t01921 t01376))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01920 t01377)
(.stop 159 t01921 t01377))
(.left true 817775726318359375000000000
(.stop 159 t01920 t01378)
(.stop 127 t01921 t01378))))))
(.left true 749664306640625000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 255 t01916 t01382)
(.right true 23203125000000000000000000
(.stop 255 t01916 t01383)
(.left true 685443878173828125000000000
(.stop 159 t01912 t01384)
(.stop 159 t01913 t01384))))
(.right true 6875000000000000000000000
(.stop 191 t01917 t01382)
(.right true 23203125000000000000000000
(.stop 191 t01917 t01383)
(.stop 191 t01917 t01384))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t01918 t01382)
(.stop 191 t01919 t01382))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01918 t01383)
(.stop 159 t01919 t01383))
(.left true 817775726318359375000000000
(.stop 159 t01918 t01384)
(.stop 159 t01919 t01384))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t01920 t01382)
(.stop 159 t01921 t01382))
(.right true 23203125000000000000000000
(.stop 319 t01922 t01383)
(.stop 255 t01922 t01384)))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01924 t01356)
(.stop 159 t01925 t01356))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01924 t01359)
(.stop 127 t01925 t01359))
(.stop 159 t01926 t01361)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01924 t01362)
(.stop 159 t01925 t01362))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01924 t01363)
(.stop 127 t01925 t01363))
(.left true 966129302978515625000000000
(.stop 127 t01924 t01366)
(.stop 95 t01925 t01366)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01927 t01356)
(.stop 159 t01928 t01356))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t01927 t01359)
(.stop 127 t01928 t01359))
(.stop 127 t01929 t01361)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01927 t01362)
(.stop 159 t01928 t01362))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01927 t01363)
(.stop 127 t01928 t01363))
(.right false 124500000000000000000000000
(.stop 127 t01929 t01367)
(.stop 127 t01929 t01368))))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t01930 t01356)
(.left true 1131420135498046875000000000
(.stop 127 t01931 t01398)
(.stop 95 t01932 t01398)))
(.right true 6875000000000000000000000
(.stop 191 t01930 t01362)
(.left true 1131420135498046875000000000
(.stop 127 t01931 t01400)
(.stop 95 t01932 t01400))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t01933 t01356)
(.left true 1131420135498046875000000000
(.stop 127 t01934 t01398)
(.stop 95 t01935 t01398)))
(.right true 6875000000000000000000000
(.stop 159 t01933 t01362)
(.right true 23203125000000000000000000
(.stop 127 t01933 t01363)
(.stop 95 t01933 t01366))))))
(.left true 1046600341796875000000000000
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01924 t01376)
(.stop 159 t01925 t01376))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01924 t01377)
(.stop 127 t01925 t01377))
(.left true 966129302978515625000000000
(.stop 127 t01924 t01378)
(.stop 95 t01925 t01378))))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 159 t01924 t01382)
(.right true 23203125000000000000000000
(.stop 159 t01924 t01383)
(.stop 127 t01924 t01384)))
(.right true 6875000000000000000000000
(.stop 159 t01925 t01382)
(.stop 159 t01925 t01386))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 319 t01929 t01376)
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t01927 t01377)
(.stop 127 t01928 t01377))
(.left true 966129302978515625000000000
(.stop 127 t01927 t01378)
(.stop 95 t01928 t01378))))
(.right true 6875000000000000000000000
(.stop 255 t01929 t01382)
(.left true 966129302978515625000000000
(.stop 191 t01927 t01386)
(.stop 159 t01928 t01386)))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 127 t01931 t01376)
(.stop 127 t01931 t01381))
(.stop 95 t01932 t01395))
(.left true 1131420135498046875000000000
(.stop 127 t01931 t01385)
(.stop 95 t01932 t01385)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t01933 t01376)
(.left true 1131420135498046875000000000
(.stop 127 t01934 t01381)
(.stop 95 t01935 t01381)))
(.left true 1131420135498046875000000000
(.stop 127 t01934 t01385)
(.stop 95 t01935 t01385))))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.stop 95 t01936 t01530)
(.right false 166000000000000000000000000
(.stop 63 t01937 t01393)
(.stop 63 t01937 t01396)))
(.stop 63 t01938 t01530))
(.left true 1856536865234375000000000000
(.stop 47 t01939 t01530)
(.stop 31 t01940 t01530)))
(.left true 1624755859375000000000000000
(.left false 937500000000000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.stop 95 t01941 t01393)
(.stop 95 t01941 t01396))
(.stop 47 t01942 t01530))
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.stop 95 t01943 t01393)
(.stop 95 t01943 t01396))
(.stop 47 t01944 t01530)))
(.left false 937500000000000000000000000
(.stop 47 t01945 t01530)
(.stop 47 t01946 t01530)))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t01947 t01530)
(.stop 23 t01948 t01530))
(.left true 2681884765625000000000000000
(.stop 47 t01949 t01530)
(.stop 23 t01950 t01530)))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t01951 t01530)
(.stop 15 t01952 t01530))
(.left true 4119873046875000000000000000
(.stop 23 t01953 t01530)
(.left false 937500000000000000000000000
(.stop 11 t01954 t01530)
(.stop 11 t01955 t01530)))))))))

theorem tree00_ok : Route.test 92 359 61977900827154 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R007
