import Subthree.CheckedTree
import Subthree.Sides.Part122
import Subthree.Sides.Part123
import Subthree.Sides.Part124
import Subthree.Sides.Part125
import Subthree.Sides.Part126
import Subthree.Sides.Part127
import Subthree.Sides.Part128

/-! All 2231 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R023
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,14,10,-15,86608414,60945260046972⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,150⟩
def gy : Grid := ⟨200,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,55000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨55000000000000000000000000,0,0,55000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,55000000000000000000000000,0,140000000000000000000000000,0,530000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨55000000000000000000000000,0,0,55000000000000000000000000,0,530000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t09379 : Card gx false := ⟨Group122.side09379,Group122.side09379_sound⟩
def t09380 : Card gy true := ⟨Group122.side09380,Group122.side09380_sound⟩
def t09381 : Card gx false := ⟨Group122.side09381,Group122.side09381_sound⟩
def t09382 : Card gy true := ⟨Group122.side09382,Group122.side09382_sound⟩
def t09383 : Card gy true := ⟨Group122.side09383,Group122.side09383_sound⟩
def t09384 : Card gx false := ⟨Group122.side09384,Group122.side09384_sound⟩
def t09385 : Card gy true := ⟨Group122.side09385,Group122.side09385_sound⟩
def t09386 : Card gx false := ⟨Group122.side09386,Group122.side09386_sound⟩
def t09387 : Card gx false := ⟨Group122.side09387,Group122.side09387_sound⟩
def t09388 : Card gy true := ⟨Group122.side09388,Group122.side09388_sound⟩
def t09389 : Card gx false := ⟨Group122.side09389,Group122.side09389_sound⟩
def t09390 : Card gy true := ⟨Group122.side09390,Group122.side09390_sound⟩
def t09391 : Card gx false := ⟨Group122.side09391,Group122.side09391_sound⟩
def t09392 : Card gx false := ⟨Group122.side09392,Group122.side09392_sound⟩
def t09393 : Card gx false := ⟨Group122.side09393,Group122.side09393_sound⟩
def t09394 : Card gy true := ⟨Group122.side09394,Group122.side09394_sound⟩
def t09395 : Card gy true := ⟨Group122.side09395,Group122.side09395_sound⟩
def t09396 : Card gy true := ⟨Group122.side09396,Group122.side09396_sound⟩
def t09397 : Card gy true := ⟨Group122.side09397,Group122.side09397_sound⟩
def t09398 : Card gy true := ⟨Group122.side09398,Group122.side09398_sound⟩
def t09399 : Card gy true := ⟨Group122.side09399,Group122.side09399_sound⟩
def t09400 : Card gy true := ⟨Group123.side09400,Group123.side09400_sound⟩
def t09401 : Card gy true := ⟨Group123.side09401,Group123.side09401_sound⟩
def t09402 : Card gy true := ⟨Group123.side09402,Group123.side09402_sound⟩
def t09403 : Card gy true := ⟨Group123.side09403,Group123.side09403_sound⟩
def t09404 : Card gy true := ⟨Group123.side09404,Group123.side09404_sound⟩
def t09405 : Card gx false := ⟨Group123.side09405,Group123.side09405_sound⟩
def t09406 : Card gx false := ⟨Group123.side09406,Group123.side09406_sound⟩
def t09407 : Card gx false := ⟨Group123.side09407,Group123.side09407_sound⟩
def t09408 : Card gx false := ⟨Group123.side09408,Group123.side09408_sound⟩
def t09409 : Card gx false := ⟨Group123.side09409,Group123.side09409_sound⟩
def t09410 : Card gx false := ⟨Group123.side09410,Group123.side09410_sound⟩
def t09411 : Card gy true := ⟨Group123.side09411,Group123.side09411_sound⟩
def t09412 : Card gy true := ⟨Group123.side09412,Group123.side09412_sound⟩
def t09413 : Card gy true := ⟨Group123.side09413,Group123.side09413_sound⟩
def t09414 : Card gy true := ⟨Group123.side09414,Group123.side09414_sound⟩
def t09415 : Card gx false := ⟨Group123.side09415,Group123.side09415_sound⟩
def t09416 : Card gx false := ⟨Group123.side09416,Group123.side09416_sound⟩
def t09417 : Card gx false := ⟨Group123.side09417,Group123.side09417_sound⟩
def t09418 : Card gx false := ⟨Group123.side09418,Group123.side09418_sound⟩
def t09419 : Card gy true := ⟨Group123.side09419,Group123.side09419_sound⟩
def t09420 : Card gy true := ⟨Group123.side09420,Group123.side09420_sound⟩
def t09421 : Card gx false := ⟨Group123.side09421,Group123.side09421_sound⟩
def t09422 : Card gx false := ⟨Group123.side09422,Group123.side09422_sound⟩
def t09423 : Card gx false := ⟨Group123.side09423,Group123.side09423_sound⟩
def t09424 : Card gx false := ⟨Group123.side09424,Group123.side09424_sound⟩
def t09425 : Card gx false := ⟨Group123.side09425,Group123.side09425_sound⟩
def t09426 : Card gx false := ⟨Group123.side09426,Group123.side09426_sound⟩
def t09427 : Card gx false := ⟨Group123.side09427,Group123.side09427_sound⟩
def t09428 : Card gx false := ⟨Group123.side09428,Group123.side09428_sound⟩
def t09429 : Card gx false := ⟨Group123.side09429,Group123.side09429_sound⟩
def t09430 : Card gx false := ⟨Group123.side09430,Group123.side09430_sound⟩
def t09431 : Card gx false := ⟨Group123.side09431,Group123.side09431_sound⟩
def t09432 : Card gx false := ⟨Group123.side09432,Group123.side09432_sound⟩
def t09433 : Card gx false := ⟨Group123.side09433,Group123.side09433_sound⟩
def t09434 : Card gx false := ⟨Group123.side09434,Group123.side09434_sound⟩
def t09435 : Card gx false := ⟨Group123.side09435,Group123.side09435_sound⟩
def t09436 : Card gx false := ⟨Group123.side09436,Group123.side09436_sound⟩
def t09437 : Card gx false := ⟨Group123.side09437,Group123.side09437_sound⟩
def t09438 : Card gx false := ⟨Group123.side09438,Group123.side09438_sound⟩
def t09439 : Card gx false := ⟨Group123.side09439,Group123.side09439_sound⟩
def t09440 : Card gx false := ⟨Group123.side09440,Group123.side09440_sound⟩
def t09441 : Card gx false := ⟨Group123.side09441,Group123.side09441_sound⟩
def t09442 : Card gx false := ⟨Group123.side09442,Group123.side09442_sound⟩
def t09443 : Card gx false := ⟨Group123.side09443,Group123.side09443_sound⟩
def t09444 : Card gx false := ⟨Group123.side09444,Group123.side09444_sound⟩
def t09445 : Card gx false := ⟨Group123.side09445,Group123.side09445_sound⟩
def t09446 : Card gx false := ⟨Group123.side09446,Group123.side09446_sound⟩
def t09447 : Card gx false := ⟨Group123.side09447,Group123.side09447_sound⟩
def t09448 : Card gx false := ⟨Group123.side09448,Group123.side09448_sound⟩
def t09449 : Card gx false := ⟨Group123.side09449,Group123.side09449_sound⟩
def t09450 : Card gx false := ⟨Group123.side09450,Group123.side09450_sound⟩
def t09451 : Card gx false := ⟨Group123.side09451,Group123.side09451_sound⟩
def t09452 : Card gx false := ⟨Group123.side09452,Group123.side09452_sound⟩
def t09453 : Card gx false := ⟨Group123.side09453,Group123.side09453_sound⟩
def t09454 : Card gx false := ⟨Group123.side09454,Group123.side09454_sound⟩
def t09455 : Card gx false := ⟨Group123.side09455,Group123.side09455_sound⟩
def t09456 : Card gx false := ⟨Group123.side09456,Group123.side09456_sound⟩
def t09457 : Card gx false := ⟨Group123.side09457,Group123.side09457_sound⟩
def t09458 : Card gx false := ⟨Group123.side09458,Group123.side09458_sound⟩
def t09459 : Card gx false := ⟨Group123.side09459,Group123.side09459_sound⟩
def t09460 : Card gx false := ⟨Group123.side09460,Group123.side09460_sound⟩
def t09461 : Card gx false := ⟨Group123.side09461,Group123.side09461_sound⟩
def t09462 : Card gx false := ⟨Group123.side09462,Group123.side09462_sound⟩
def t09463 : Card gx false := ⟨Group123.side09463,Group123.side09463_sound⟩
def t09464 : Card gx false := ⟨Group123.side09464,Group123.side09464_sound⟩
def t09465 : Card gx false := ⟨Group123.side09465,Group123.side09465_sound⟩
def t09466 : Card gx false := ⟨Group123.side09466,Group123.side09466_sound⟩
def t09467 : Card gx false := ⟨Group123.side09467,Group123.side09467_sound⟩
def t09468 : Card gx false := ⟨Group123.side09468,Group123.side09468_sound⟩
def t09469 : Card gx false := ⟨Group123.side09469,Group123.side09469_sound⟩
def t09470 : Card gx false := ⟨Group123.side09470,Group123.side09470_sound⟩
def t09471 : Card gx false := ⟨Group123.side09471,Group123.side09471_sound⟩
def t09472 : Card gx false := ⟨Group123.side09472,Group123.side09472_sound⟩
def t09473 : Card gx false := ⟨Group123.side09473,Group123.side09473_sound⟩
def t09474 : Card gx false := ⟨Group123.side09474,Group123.side09474_sound⟩
def t09475 : Card gx false := ⟨Group123.side09475,Group123.side09475_sound⟩
def t09476 : Card gx false := ⟨Group123.side09476,Group123.side09476_sound⟩
def t09477 : Card gx false := ⟨Group123.side09477,Group123.side09477_sound⟩
def t09478 : Card gx false := ⟨Group123.side09478,Group123.side09478_sound⟩
def t09479 : Card gx false := ⟨Group123.side09479,Group123.side09479_sound⟩
def t09480 : Card gx false := ⟨Group123.side09480,Group123.side09480_sound⟩
def t09481 : Card gx false := ⟨Group123.side09481,Group123.side09481_sound⟩
def t09482 : Card gx false := ⟨Group123.side09482,Group123.side09482_sound⟩
def t09483 : Card gx false := ⟨Group123.side09483,Group123.side09483_sound⟩
def t09484 : Card gx false := ⟨Group123.side09484,Group123.side09484_sound⟩
def t09485 : Card gx false := ⟨Group123.side09485,Group123.side09485_sound⟩
def t09486 : Card gx false := ⟨Group123.side09486,Group123.side09486_sound⟩
def t09487 : Card gx false := ⟨Group123.side09487,Group123.side09487_sound⟩
def t09488 : Card gx false := ⟨Group123.side09488,Group123.side09488_sound⟩
def t09489 : Card gx false := ⟨Group123.side09489,Group123.side09489_sound⟩
def t09490 : Card gx false := ⟨Group123.side09490,Group123.side09490_sound⟩
def t09491 : Card gx false := ⟨Group123.side09491,Group123.side09491_sound⟩
def t09492 : Card gx false := ⟨Group123.side09492,Group123.side09492_sound⟩
def t09493 : Card gx false := ⟨Group123.side09493,Group123.side09493_sound⟩
def t09494 : Card gx false := ⟨Group123.side09494,Group123.side09494_sound⟩
def t09495 : Card gx false := ⟨Group123.side09495,Group123.side09495_sound⟩
def t09496 : Card gx false := ⟨Group123.side09496,Group123.side09496_sound⟩
def t09497 : Card gx false := ⟨Group123.side09497,Group123.side09497_sound⟩
def t09498 : Card gx false := ⟨Group123.side09498,Group123.side09498_sound⟩
def t09499 : Card gx false := ⟨Group123.side09499,Group123.side09499_sound⟩
def t09500 : Card gx false := ⟨Group123.side09500,Group123.side09500_sound⟩
def t09501 : Card gx false := ⟨Group123.side09501,Group123.side09501_sound⟩
def t09502 : Card gx false := ⟨Group123.side09502,Group123.side09502_sound⟩
def t09503 : Card gx false := ⟨Group123.side09503,Group123.side09503_sound⟩
def t09504 : Card gx false := ⟨Group123.side09504,Group123.side09504_sound⟩
def t09505 : Card gx false := ⟨Group123.side09505,Group123.side09505_sound⟩
def t09506 : Card gx false := ⟨Group123.side09506,Group123.side09506_sound⟩
def t09507 : Card gx false := ⟨Group123.side09507,Group123.side09507_sound⟩
def t09508 : Card gx false := ⟨Group123.side09508,Group123.side09508_sound⟩
def t09509 : Card gx false := ⟨Group123.side09509,Group123.side09509_sound⟩
def t09510 : Card gx false := ⟨Group123.side09510,Group123.side09510_sound⟩
def t09511 : Card gx false := ⟨Group123.side09511,Group123.side09511_sound⟩
def t09512 : Card gx false := ⟨Group123.side09512,Group123.side09512_sound⟩
def t09513 : Card gx false := ⟨Group123.side09513,Group123.side09513_sound⟩
def t09514 : Card gx false := ⟨Group123.side09514,Group123.side09514_sound⟩
def t09515 : Card gx false := ⟨Group124.side09515,Group124.side09515_sound⟩
def t09516 : Card gx false := ⟨Group124.side09516,Group124.side09516_sound⟩
def t09517 : Card gx false := ⟨Group124.side09517,Group124.side09517_sound⟩
def t09518 : Card gx false := ⟨Group124.side09518,Group124.side09518_sound⟩
def t09519 : Card gx false := ⟨Group124.side09519,Group124.side09519_sound⟩
def t09520 : Card gx false := ⟨Group124.side09520,Group124.side09520_sound⟩
def t09521 : Card gx false := ⟨Group124.side09521,Group124.side09521_sound⟩
def t09522 : Card gx false := ⟨Group124.side09522,Group124.side09522_sound⟩
def t09523 : Card gx false := ⟨Group124.side09523,Group124.side09523_sound⟩
def t09524 : Card gx false := ⟨Group124.side09524,Group124.side09524_sound⟩
def t09525 : Card gx false := ⟨Group124.side09525,Group124.side09525_sound⟩
def t09526 : Card gx false := ⟨Group124.side09526,Group124.side09526_sound⟩
def t09527 : Card gx false := ⟨Group124.side09527,Group124.side09527_sound⟩
def t09528 : Card gx false := ⟨Group124.side09528,Group124.side09528_sound⟩
def t09529 : Card gx false := ⟨Group124.side09529,Group124.side09529_sound⟩
def t09530 : Card gx false := ⟨Group124.side09530,Group124.side09530_sound⟩
def t09531 : Card gx false := ⟨Group124.side09531,Group124.side09531_sound⟩
def t09532 : Card gx false := ⟨Group124.side09532,Group124.side09532_sound⟩
def t09533 : Card gx false := ⟨Group124.side09533,Group124.side09533_sound⟩
def t09534 : Card gx false := ⟨Group124.side09534,Group124.side09534_sound⟩
def t09535 : Card gx false := ⟨Group124.side09535,Group124.side09535_sound⟩
def t09536 : Card gx false := ⟨Group124.side09536,Group124.side09536_sound⟩
def t09537 : Card gx false := ⟨Group124.side09537,Group124.side09537_sound⟩
def t09538 : Card gx false := ⟨Group124.side09538,Group124.side09538_sound⟩
def t09539 : Card gx false := ⟨Group124.side09539,Group124.side09539_sound⟩
def t09540 : Card gx false := ⟨Group124.side09540,Group124.side09540_sound⟩
def t09541 : Card gx false := ⟨Group124.side09541,Group124.side09541_sound⟩
def t09542 : Card gx false := ⟨Group124.side09542,Group124.side09542_sound⟩
def t09543 : Card gx false := ⟨Group124.side09543,Group124.side09543_sound⟩
def t09544 : Card gx false := ⟨Group124.side09544,Group124.side09544_sound⟩
def t09545 : Card gx false := ⟨Group124.side09545,Group124.side09545_sound⟩
def t09546 : Card gx false := ⟨Group124.side09546,Group124.side09546_sound⟩
def t09547 : Card gx false := ⟨Group124.side09547,Group124.side09547_sound⟩
def t09548 : Card gx false := ⟨Group124.side09548,Group124.side09548_sound⟩
def t09549 : Card gx false := ⟨Group124.side09549,Group124.side09549_sound⟩
def t09550 : Card gx false := ⟨Group124.side09550,Group124.side09550_sound⟩
def t09551 : Card gy true := ⟨Group124.side09551,Group124.side09551_sound⟩
def t09552 : Card gx false := ⟨Group124.side09552,Group124.side09552_sound⟩
def t09553 : Card gy true := ⟨Group124.side09553,Group124.side09553_sound⟩
def t09554 : Card gx false := ⟨Group124.side09554,Group124.side09554_sound⟩
def t09555 : Card gx false := ⟨Group124.side09555,Group124.side09555_sound⟩
def t09556 : Card gx false := ⟨Group124.side09556,Group124.side09556_sound⟩
def t09557 : Card gx false := ⟨Group124.side09557,Group124.side09557_sound⟩
def t09558 : Card gx false := ⟨Group124.side09558,Group124.side09558_sound⟩
def t09559 : Card gx false := ⟨Group124.side09559,Group124.side09559_sound⟩
def t09560 : Card gx false := ⟨Group124.side09560,Group124.side09560_sound⟩
def t09561 : Card gx false := ⟨Group124.side09561,Group124.side09561_sound⟩
def t09562 : Card gx false := ⟨Group124.side09562,Group124.side09562_sound⟩
def t09563 : Card gx false := ⟨Group124.side09563,Group124.side09563_sound⟩
def t09564 : Card gx false := ⟨Group124.side09564,Group124.side09564_sound⟩
def t09565 : Card gx false := ⟨Group124.side09565,Group124.side09565_sound⟩
def t09566 : Card gx false := ⟨Group124.side09566,Group124.side09566_sound⟩
def t09567 : Card gx false := ⟨Group124.side09567,Group124.side09567_sound⟩
def t09568 : Card gx false := ⟨Group124.side09568,Group124.side09568_sound⟩
def t09569 : Card gx false := ⟨Group124.side09569,Group124.side09569_sound⟩
def t09570 : Card gx false := ⟨Group124.side09570,Group124.side09570_sound⟩
def t09571 : Card gx false := ⟨Group124.side09571,Group124.side09571_sound⟩
def t09572 : Card gx false := ⟨Group124.side09572,Group124.side09572_sound⟩
def t09573 : Card gy true := ⟨Group124.side09573,Group124.side09573_sound⟩
def t09574 : Card gy true := ⟨Group124.side09574,Group124.side09574_sound⟩
def t09575 : Card gx false := ⟨Group124.side09575,Group124.side09575_sound⟩
def t09576 : Card gx false := ⟨Group124.side09576,Group124.side09576_sound⟩
def t09577 : Card gx false := ⟨Group124.side09577,Group124.side09577_sound⟩
def t09578 : Card gx false := ⟨Group124.side09578,Group124.side09578_sound⟩
def t09579 : Card gy true := ⟨Group124.side09579,Group124.side09579_sound⟩
def t09580 : Card gy true := ⟨Group124.side09580,Group124.side09580_sound⟩
def t09581 : Card gx false := ⟨Group124.side09581,Group124.side09581_sound⟩
def t09582 : Card gx false := ⟨Group124.side09582,Group124.side09582_sound⟩
def t09583 : Card gx false := ⟨Group124.side09583,Group124.side09583_sound⟩
def t09584 : Card gx false := ⟨Group124.side09584,Group124.side09584_sound⟩
def t09585 : Card gx false := ⟨Group124.side09585,Group124.side09585_sound⟩
def t09586 : Card gx false := ⟨Group124.side09586,Group124.side09586_sound⟩
def t09587 : Card gx false := ⟨Group124.side09587,Group124.side09587_sound⟩
def t09588 : Card gx false := ⟨Group124.side09588,Group124.side09588_sound⟩
def t09589 : Card gx false := ⟨Group124.side09589,Group124.side09589_sound⟩
def t09590 : Card gx false := ⟨Group124.side09590,Group124.side09590_sound⟩
def t09591 : Card gx false := ⟨Group124.side09591,Group124.side09591_sound⟩
def t09592 : Card gx false := ⟨Group124.side09592,Group124.side09592_sound⟩
def t09593 : Card gx false := ⟨Group124.side09593,Group124.side09593_sound⟩
def t09594 : Card gx false := ⟨Group124.side09594,Group124.side09594_sound⟩
def t09595 : Card gx false := ⟨Group124.side09595,Group124.side09595_sound⟩
def t09596 : Card gx false := ⟨Group124.side09596,Group124.side09596_sound⟩
def t09597 : Card gx false := ⟨Group124.side09597,Group124.side09597_sound⟩
def t09598 : Card gx false := ⟨Group124.side09598,Group124.side09598_sound⟩
def t09599 : Card gx false := ⟨Group124.side09599,Group124.side09599_sound⟩
def t09600 : Card gx false := ⟨Group124.side09600,Group124.side09600_sound⟩
def t09601 : Card gx false := ⟨Group124.side09601,Group124.side09601_sound⟩
def t09602 : Card gx false := ⟨Group124.side09602,Group124.side09602_sound⟩
def t09603 : Card gx false := ⟨Group124.side09603,Group124.side09603_sound⟩
def t09604 : Card gx false := ⟨Group124.side09604,Group124.side09604_sound⟩
def t09605 : Card gx false := ⟨Group124.side09605,Group124.side09605_sound⟩
def t09606 : Card gx false := ⟨Group124.side09606,Group124.side09606_sound⟩
def t09607 : Card gx false := ⟨Group124.side09607,Group124.side09607_sound⟩
def t09608 : Card gx false := ⟨Group124.side09608,Group124.side09608_sound⟩
def t09609 : Card gx false := ⟨Group124.side09609,Group124.side09609_sound⟩
def t09610 : Card gx false := ⟨Group124.side09610,Group124.side09610_sound⟩
def t09611 : Card gx false := ⟨Group124.side09611,Group124.side09611_sound⟩
def t09612 : Card gx false := ⟨Group124.side09612,Group124.side09612_sound⟩
def t09613 : Card gx false := ⟨Group124.side09613,Group124.side09613_sound⟩
def t09614 : Card gx false := ⟨Group124.side09614,Group124.side09614_sound⟩
def t09615 : Card gx false := ⟨Group124.side09615,Group124.side09615_sound⟩
def t09616 : Card gx false := ⟨Group124.side09616,Group124.side09616_sound⟩
def t09617 : Card gy true := ⟨Group124.side09617,Group124.side09617_sound⟩
def t09618 : Card gx false := ⟨Group124.side09618,Group124.side09618_sound⟩
def t09619 : Card gx false := ⟨Group124.side09619,Group124.side09619_sound⟩
def t09620 : Card gx false := ⟨Group124.side09620,Group124.side09620_sound⟩
def t09621 : Card gx false := ⟨Group124.side09621,Group124.side09621_sound⟩
def t09622 : Card gx false := ⟨Group124.side09622,Group124.side09622_sound⟩
def t09623 : Card gx false := ⟨Group124.side09623,Group124.side09623_sound⟩
def t09624 : Card gx false := ⟨Group124.side09624,Group124.side09624_sound⟩
def t09625 : Card gx false := ⟨Group124.side09625,Group124.side09625_sound⟩
def t09626 : Card gx false := ⟨Group125.side09626,Group125.side09626_sound⟩
def t09627 : Card gx false := ⟨Group125.side09627,Group125.side09627_sound⟩
def t09628 : Card gx false := ⟨Group125.side09628,Group125.side09628_sound⟩
def t09629 : Card gx false := ⟨Group125.side09629,Group125.side09629_sound⟩
def t09630 : Card gx false := ⟨Group125.side09630,Group125.side09630_sound⟩
def t09631 : Card gx false := ⟨Group125.side09631,Group125.side09631_sound⟩
def t09632 : Card gx false := ⟨Group125.side09632,Group125.side09632_sound⟩
def t09633 : Card gx false := ⟨Group125.side09633,Group125.side09633_sound⟩
def t09634 : Card gx false := ⟨Group125.side09634,Group125.side09634_sound⟩
def t09635 : Card gx false := ⟨Group125.side09635,Group125.side09635_sound⟩
def t09636 : Card gx false := ⟨Group125.side09636,Group125.side09636_sound⟩
def t09637 : Card gx false := ⟨Group125.side09637,Group125.side09637_sound⟩
def t09638 : Card gx false := ⟨Group125.side09638,Group125.side09638_sound⟩
def t09639 : Card gx false := ⟨Group125.side09639,Group125.side09639_sound⟩
def t09640 : Card gx false := ⟨Group125.side09640,Group125.side09640_sound⟩
def t09641 : Card gx false := ⟨Group125.side09641,Group125.side09641_sound⟩
def t09642 : Card gx false := ⟨Group125.side09642,Group125.side09642_sound⟩
def t09643 : Card gx false := ⟨Group125.side09643,Group125.side09643_sound⟩
def t09644 : Card gx false := ⟨Group125.side09644,Group125.side09644_sound⟩
def t09645 : Card gx false := ⟨Group125.side09645,Group125.side09645_sound⟩
def t09646 : Card gx false := ⟨Group125.side09646,Group125.side09646_sound⟩
def t09647 : Card gx false := ⟨Group125.side09647,Group125.side09647_sound⟩
def t09648 : Card gx false := ⟨Group125.side09648,Group125.side09648_sound⟩
def t09649 : Card gx false := ⟨Group125.side09649,Group125.side09649_sound⟩
def t09650 : Card gx false := ⟨Group125.side09650,Group125.side09650_sound⟩
def t09651 : Card gx false := ⟨Group125.side09651,Group125.side09651_sound⟩
def t09652 : Card gy true := ⟨Group125.side09652,Group125.side09652_sound⟩
def t09653 : Card gy true := ⟨Group125.side09653,Group125.side09653_sound⟩
def t09654 : Card gx false := ⟨Group125.side09654,Group125.side09654_sound⟩
def t09655 : Card gx false := ⟨Group125.side09655,Group125.side09655_sound⟩
def t09656 : Card gx false := ⟨Group125.side09656,Group125.side09656_sound⟩
def t09657 : Card gx false := ⟨Group125.side09657,Group125.side09657_sound⟩
def t09658 : Card gx false := ⟨Group125.side09658,Group125.side09658_sound⟩
def t09659 : Card gx false := ⟨Group125.side09659,Group125.side09659_sound⟩
def t09660 : Card gx false := ⟨Group125.side09660,Group125.side09660_sound⟩
def t09661 : Card gx false := ⟨Group125.side09661,Group125.side09661_sound⟩
def t09662 : Card gx false := ⟨Group125.side09662,Group125.side09662_sound⟩
def t09663 : Card gx false := ⟨Group125.side09663,Group125.side09663_sound⟩
def t09664 : Card gx false := ⟨Group125.side09664,Group125.side09664_sound⟩
def t09665 : Card gx false := ⟨Group125.side09665,Group125.side09665_sound⟩
def t09666 : Card gx false := ⟨Group125.side09666,Group125.side09666_sound⟩
def t09667 : Card gx false := ⟨Group125.side09667,Group125.side09667_sound⟩
def t09668 : Card gx false := ⟨Group125.side09668,Group125.side09668_sound⟩
def t09669 : Card gx false := ⟨Group125.side09669,Group125.side09669_sound⟩
def t09670 : Card gx false := ⟨Group125.side09670,Group125.side09670_sound⟩
def t09671 : Card gx false := ⟨Group125.side09671,Group125.side09671_sound⟩
def t09672 : Card gx false := ⟨Group125.side09672,Group125.side09672_sound⟩
def t09673 : Card gx false := ⟨Group125.side09673,Group125.side09673_sound⟩
def t09674 : Card gx false := ⟨Group125.side09674,Group125.side09674_sound⟩
def t09675 : Card gx false := ⟨Group125.side09675,Group125.side09675_sound⟩
def t09676 : Card gx false := ⟨Group125.side09676,Group125.side09676_sound⟩
def t09677 : Card gx false := ⟨Group125.side09677,Group125.side09677_sound⟩
def t09678 : Card gx false := ⟨Group125.side09678,Group125.side09678_sound⟩
def t09679 : Card gx false := ⟨Group125.side09679,Group125.side09679_sound⟩
def t09680 : Card gx false := ⟨Group125.side09680,Group125.side09680_sound⟩
def t09681 : Card gx false := ⟨Group125.side09681,Group125.side09681_sound⟩
def t09682 : Card gx false := ⟨Group125.side09682,Group125.side09682_sound⟩
def t09683 : Card gx false := ⟨Group125.side09683,Group125.side09683_sound⟩
def t09684 : Card gx false := ⟨Group125.side09684,Group125.side09684_sound⟩
def t09685 : Card gx false := ⟨Group125.side09685,Group125.side09685_sound⟩
def t09686 : Card gx false := ⟨Group125.side09686,Group125.side09686_sound⟩
def t09687 : Card gx false := ⟨Group125.side09687,Group125.side09687_sound⟩
def t09688 : Card gx false := ⟨Group125.side09688,Group125.side09688_sound⟩
def t09689 : Card gx false := ⟨Group125.side09689,Group125.side09689_sound⟩
def t09690 : Card gx false := ⟨Group125.side09690,Group125.side09690_sound⟩
def t09691 : Card gx false := ⟨Group125.side09691,Group125.side09691_sound⟩
def t09692 : Card gy true := ⟨Group125.side09692,Group125.side09692_sound⟩
def t09693 : Card gx false := ⟨Group125.side09693,Group125.side09693_sound⟩
def t09694 : Card gx false := ⟨Group125.side09694,Group125.side09694_sound⟩
def t09695 : Card gx false := ⟨Group125.side09695,Group125.side09695_sound⟩
def t09696 : Card gx false := ⟨Group125.side09696,Group125.side09696_sound⟩
def t09697 : Card gx false := ⟨Group125.side09697,Group125.side09697_sound⟩
def t09698 : Card gx false := ⟨Group125.side09698,Group125.side09698_sound⟩
def t09699 : Card gx false := ⟨Group125.side09699,Group125.side09699_sound⟩
def t09700 : Card gx false := ⟨Group125.side09700,Group125.side09700_sound⟩
def t09701 : Card gx false := ⟨Group125.side09701,Group125.side09701_sound⟩
def t09702 : Card gx false := ⟨Group125.side09702,Group125.side09702_sound⟩
def t09703 : Card gx false := ⟨Group125.side09703,Group125.side09703_sound⟩
def t09704 : Card gx false := ⟨Group125.side09704,Group125.side09704_sound⟩
def t09705 : Card gx false := ⟨Group125.side09705,Group125.side09705_sound⟩
def t09706 : Card gx false := ⟨Group125.side09706,Group125.side09706_sound⟩
def t09707 : Card gx false := ⟨Group125.side09707,Group125.side09707_sound⟩
def t09708 : Card gx false := ⟨Group125.side09708,Group125.side09708_sound⟩
def t09709 : Card gx false := ⟨Group125.side09709,Group125.side09709_sound⟩
def t09710 : Card gx false := ⟨Group125.side09710,Group125.side09710_sound⟩
def t09711 : Card gx false := ⟨Group126.side09711,Group126.side09711_sound⟩
def t09712 : Card gx false := ⟨Group126.side09712,Group126.side09712_sound⟩
def t09713 : Card gx false := ⟨Group126.side09713,Group126.side09713_sound⟩
def t09714 : Card gx false := ⟨Group126.side09714,Group126.side09714_sound⟩
def t09715 : Card gx false := ⟨Group126.side09715,Group126.side09715_sound⟩
def t09716 : Card gx false := ⟨Group126.side09716,Group126.side09716_sound⟩
def t09717 : Card gx false := ⟨Group126.side09717,Group126.side09717_sound⟩
def t09718 : Card gx false := ⟨Group126.side09718,Group126.side09718_sound⟩
def t09719 : Card gx false := ⟨Group126.side09719,Group126.side09719_sound⟩
def t09720 : Card gx false := ⟨Group126.side09720,Group126.side09720_sound⟩
def t09721 : Card gx false := ⟨Group126.side09721,Group126.side09721_sound⟩
def t09722 : Card gx false := ⟨Group126.side09722,Group126.side09722_sound⟩
def t09723 : Card gx false := ⟨Group126.side09723,Group126.side09723_sound⟩
def t09724 : Card gx false := ⟨Group126.side09724,Group126.side09724_sound⟩
def t09725 : Card gx false := ⟨Group126.side09725,Group126.side09725_sound⟩
def t09726 : Card gx false := ⟨Group126.side09726,Group126.side09726_sound⟩
def t09727 : Card gx false := ⟨Group126.side09727,Group126.side09727_sound⟩
def t09728 : Card gx false := ⟨Group126.side09728,Group126.side09728_sound⟩
def t09729 : Card gx false := ⟨Group126.side09729,Group126.side09729_sound⟩
def t09730 : Card gx false := ⟨Group126.side09730,Group126.side09730_sound⟩
def t09731 : Card gx false := ⟨Group126.side09731,Group126.side09731_sound⟩
def t09732 : Card gx false := ⟨Group126.side09732,Group126.side09732_sound⟩
def t09733 : Card gx false := ⟨Group126.side09733,Group126.side09733_sound⟩
def t09734 : Card gx false := ⟨Group126.side09734,Group126.side09734_sound⟩
def t09735 : Card gx false := ⟨Group126.side09735,Group126.side09735_sound⟩
def t09736 : Card gx false := ⟨Group126.side09736,Group126.side09736_sound⟩
def t09737 : Card gx false := ⟨Group126.side09737,Group126.side09737_sound⟩
def t09738 : Card gx false := ⟨Group126.side09738,Group126.side09738_sound⟩
def t09739 : Card gx false := ⟨Group126.side09739,Group126.side09739_sound⟩
def t09740 : Card gx false := ⟨Group126.side09740,Group126.side09740_sound⟩
def t09741 : Card gx false := ⟨Group126.side09741,Group126.side09741_sound⟩
def t09742 : Card gx false := ⟨Group126.side09742,Group126.side09742_sound⟩
def t09743 : Card gx false := ⟨Group126.side09743,Group126.side09743_sound⟩
def t09744 : Card gx false := ⟨Group126.side09744,Group126.side09744_sound⟩
def t09745 : Card gx false := ⟨Group126.side09745,Group126.side09745_sound⟩
def t09746 : Card gx false := ⟨Group126.side09746,Group126.side09746_sound⟩
def t09747 : Card gx false := ⟨Group126.side09747,Group126.side09747_sound⟩
def t09748 : Card gx false := ⟨Group126.side09748,Group126.side09748_sound⟩
def t09749 : Card gx false := ⟨Group126.side09749,Group126.side09749_sound⟩
def t09750 : Card gx false := ⟨Group126.side09750,Group126.side09750_sound⟩
def t09751 : Card gx false := ⟨Group126.side09751,Group126.side09751_sound⟩
def t09752 : Card gx false := ⟨Group126.side09752,Group126.side09752_sound⟩
def t09753 : Card gx false := ⟨Group126.side09753,Group126.side09753_sound⟩
def t09754 : Card gx false := ⟨Group126.side09754,Group126.side09754_sound⟩
def t09755 : Card gx false := ⟨Group126.side09755,Group126.side09755_sound⟩
def t09756 : Card gx false := ⟨Group126.side09756,Group126.side09756_sound⟩
def t09757 : Card gx false := ⟨Group126.side09757,Group126.side09757_sound⟩
def t09758 : Card gx false := ⟨Group126.side09758,Group126.side09758_sound⟩
def t09759 : Card gx false := ⟨Group126.side09759,Group126.side09759_sound⟩
def t09760 : Card gx false := ⟨Group126.side09760,Group126.side09760_sound⟩
def t09761 : Card gx false := ⟨Group126.side09761,Group126.side09761_sound⟩
def t09762 : Card gx false := ⟨Group126.side09762,Group126.side09762_sound⟩
def t09763 : Card gx false := ⟨Group126.side09763,Group126.side09763_sound⟩
def t09764 : Card gx false := ⟨Group126.side09764,Group126.side09764_sound⟩
def t09765 : Card gx false := ⟨Group126.side09765,Group126.side09765_sound⟩
def t09766 : Card gx false := ⟨Group126.side09766,Group126.side09766_sound⟩
def t09767 : Card gx false := ⟨Group126.side09767,Group126.side09767_sound⟩
def t09768 : Card gx false := ⟨Group126.side09768,Group126.side09768_sound⟩
def t09769 : Card gx false := ⟨Group126.side09769,Group126.side09769_sound⟩
def t09770 : Card gx false := ⟨Group126.side09770,Group126.side09770_sound⟩
def t09771 : Card gx false := ⟨Group126.side09771,Group126.side09771_sound⟩
def t09772 : Card gx false := ⟨Group126.side09772,Group126.side09772_sound⟩
def t09773 : Card gx false := ⟨Group126.side09773,Group126.side09773_sound⟩
def t09774 : Card gx false := ⟨Group126.side09774,Group126.side09774_sound⟩
def t09775 : Card gx false := ⟨Group126.side09775,Group126.side09775_sound⟩
def t09776 : Card gx false := ⟨Group126.side09776,Group126.side09776_sound⟩
def t09777 : Card gx false := ⟨Group126.side09777,Group126.side09777_sound⟩
def t09778 : Card gx false := ⟨Group126.side09778,Group126.side09778_sound⟩
def t09779 : Card gx false := ⟨Group126.side09779,Group126.side09779_sound⟩
def t09780 : Card gx false := ⟨Group126.side09780,Group126.side09780_sound⟩
def t09781 : Card gx false := ⟨Group126.side09781,Group126.side09781_sound⟩
def t09782 : Card gx false := ⟨Group126.side09782,Group126.side09782_sound⟩
def t09783 : Card gx false := ⟨Group126.side09783,Group126.side09783_sound⟩
def t09784 : Card gx false := ⟨Group126.side09784,Group126.side09784_sound⟩
def t09785 : Card gx false := ⟨Group126.side09785,Group126.side09785_sound⟩
def t09786 : Card gx false := ⟨Group126.side09786,Group126.side09786_sound⟩
def t09787 : Card gx false := ⟨Group126.side09787,Group126.side09787_sound⟩
def t09788 : Card gx false := ⟨Group126.side09788,Group126.side09788_sound⟩
def t09789 : Card gx false := ⟨Group126.side09789,Group126.side09789_sound⟩
def t09790 : Card gx false := ⟨Group126.side09790,Group126.side09790_sound⟩
def t09791 : Card gx false := ⟨Group126.side09791,Group126.side09791_sound⟩
def t09792 : Card gx false := ⟨Group127.side09792,Group127.side09792_sound⟩
def t09793 : Card gx false := ⟨Group127.side09793,Group127.side09793_sound⟩
def t09794 : Card gx false := ⟨Group127.side09794,Group127.side09794_sound⟩
def t09795 : Card gx false := ⟨Group127.side09795,Group127.side09795_sound⟩
def t09796 : Card gx false := ⟨Group127.side09796,Group127.side09796_sound⟩
def t09797 : Card gx false := ⟨Group127.side09797,Group127.side09797_sound⟩
def t09798 : Card gx false := ⟨Group127.side09798,Group127.side09798_sound⟩
def t09799 : Card gx false := ⟨Group127.side09799,Group127.side09799_sound⟩
def t09800 : Card gx false := ⟨Group127.side09800,Group127.side09800_sound⟩
def t09801 : Card gx false := ⟨Group127.side09801,Group127.side09801_sound⟩
def t09802 : Card gx false := ⟨Group127.side09802,Group127.side09802_sound⟩
def t09803 : Card gx false := ⟨Group127.side09803,Group127.side09803_sound⟩
def t09804 : Card gx false := ⟨Group127.side09804,Group127.side09804_sound⟩
def t09805 : Card gx false := ⟨Group127.side09805,Group127.side09805_sound⟩
def t09806 : Card gx false := ⟨Group127.side09806,Group127.side09806_sound⟩
def t09807 : Card gx false := ⟨Group127.side09807,Group127.side09807_sound⟩
def t09808 : Card gx false := ⟨Group127.side09808,Group127.side09808_sound⟩
def t09809 : Card gx false := ⟨Group127.side09809,Group127.side09809_sound⟩
def t09810 : Card gx false := ⟨Group127.side09810,Group127.side09810_sound⟩
def t09811 : Card gx false := ⟨Group127.side09811,Group127.side09811_sound⟩
def t09812 : Card gx false := ⟨Group127.side09812,Group127.side09812_sound⟩
def t09813 : Card gx false := ⟨Group127.side09813,Group127.side09813_sound⟩
def t09814 : Card gx false := ⟨Group127.side09814,Group127.side09814_sound⟩
def t09815 : Card gx false := ⟨Group127.side09815,Group127.side09815_sound⟩
def t09816 : Card gx false := ⟨Group127.side09816,Group127.side09816_sound⟩
def t09817 : Card gx false := ⟨Group127.side09817,Group127.side09817_sound⟩
def t09818 : Card gx false := ⟨Group127.side09818,Group127.side09818_sound⟩
def t09819 : Card gx false := ⟨Group127.side09819,Group127.side09819_sound⟩
def t09820 : Card gx false := ⟨Group127.side09820,Group127.side09820_sound⟩
def t09821 : Card gx false := ⟨Group127.side09821,Group127.side09821_sound⟩
def t09822 : Card gx false := ⟨Group127.side09822,Group127.side09822_sound⟩
def t09823 : Card gx false := ⟨Group127.side09823,Group127.side09823_sound⟩
def t09824 : Card gx false := ⟨Group127.side09824,Group127.side09824_sound⟩
def t09825 : Card gx false := ⟨Group127.side09825,Group127.side09825_sound⟩
def t09826 : Card gx false := ⟨Group127.side09826,Group127.side09826_sound⟩
def t09827 : Card gx false := ⟨Group127.side09827,Group127.side09827_sound⟩
def t09828 : Card gx false := ⟨Group127.side09828,Group127.side09828_sound⟩
def t09829 : Card gx false := ⟨Group127.side09829,Group127.side09829_sound⟩
def t09830 : Card gx false := ⟨Group127.side09830,Group127.side09830_sound⟩
def t09831 : Card gx false := ⟨Group127.side09831,Group127.side09831_sound⟩
def t09832 : Card gx false := ⟨Group127.side09832,Group127.side09832_sound⟩
def t09833 : Card gx false := ⟨Group127.side09833,Group127.side09833_sound⟩
def t09834 : Card gx false := ⟨Group127.side09834,Group127.side09834_sound⟩
def t09835 : Card gx false := ⟨Group127.side09835,Group127.side09835_sound⟩
def t09836 : Card gx false := ⟨Group127.side09836,Group127.side09836_sound⟩
def t09837 : Card gx false := ⟨Group127.side09837,Group127.side09837_sound⟩
def t09838 : Card gx false := ⟨Group127.side09838,Group127.side09838_sound⟩
def t09839 : Card gx false := ⟨Group127.side09839,Group127.side09839_sound⟩
def t09840 : Card gx false := ⟨Group127.side09840,Group127.side09840_sound⟩
def t09841 : Card gx false := ⟨Group127.side09841,Group127.side09841_sound⟩
def t09842 : Card gx false := ⟨Group127.side09842,Group127.side09842_sound⟩
def t09843 : Card gx false := ⟨Group127.side09843,Group127.side09843_sound⟩
def t09844 : Card gx false := ⟨Group127.side09844,Group127.side09844_sound⟩
def t09845 : Card gx false := ⟨Group127.side09845,Group127.side09845_sound⟩
def t09846 : Card gx false := ⟨Group127.side09846,Group127.side09846_sound⟩
def t09847 : Card gx false := ⟨Group127.side09847,Group127.side09847_sound⟩
def t09848 : Card gx false := ⟨Group127.side09848,Group127.side09848_sound⟩
def t09849 : Card gx false := ⟨Group127.side09849,Group127.side09849_sound⟩
def t09850 : Card gx false := ⟨Group127.side09850,Group127.side09850_sound⟩
def t09851 : Card gx false := ⟨Group127.side09851,Group127.side09851_sound⟩
def t09852 : Card gx false := ⟨Group127.side09852,Group127.side09852_sound⟩
def t09853 : Card gx false := ⟨Group127.side09853,Group127.side09853_sound⟩
def t09854 : Card gx false := ⟨Group127.side09854,Group127.side09854_sound⟩
def t09855 : Card gx false := ⟨Group127.side09855,Group127.side09855_sound⟩
def t09856 : Card gx false := ⟨Group127.side09856,Group127.side09856_sound⟩
def t09857 : Card gx false := ⟨Group127.side09857,Group127.side09857_sound⟩
def t09858 : Card gy true := ⟨Group127.side09858,Group127.side09858_sound⟩
def t09859 : Card gx false := ⟨Group127.side09859,Group127.side09859_sound⟩
def t09860 : Card gx false := ⟨Group127.side09860,Group127.side09860_sound⟩
def t09861 : Card gx false := ⟨Group127.side09861,Group127.side09861_sound⟩
def t09862 : Card gx false := ⟨Group127.side09862,Group127.side09862_sound⟩
def t09863 : Card gy true := ⟨Group127.side09863,Group127.side09863_sound⟩
def t09864 : Card gx false := ⟨Group127.side09864,Group127.side09864_sound⟩
def t09865 : Card gx false := ⟨Group127.side09865,Group127.side09865_sound⟩
def t09866 : Card gx false := ⟨Group127.side09866,Group127.side09866_sound⟩
def t09867 : Card gx false := ⟨Group127.side09867,Group127.side09867_sound⟩
def t09868 : Card gx false := ⟨Group127.side09868,Group127.side09868_sound⟩
def t09869 : Card gx false := ⟨Group127.side09869,Group127.side09869_sound⟩
def t09870 : Card gy true := ⟨Group127.side09870,Group127.side09870_sound⟩
def t09871 : Card gx false := ⟨Group127.side09871,Group127.side09871_sound⟩
def t09872 : Card gx false := ⟨Group127.side09872,Group127.side09872_sound⟩
def t09873 : Card gx false := ⟨Group127.side09873,Group127.side09873_sound⟩
def t09874 : Card gx false := ⟨Group127.side09874,Group127.side09874_sound⟩
def t09875 : Card gx false := ⟨Group127.side09875,Group127.side09875_sound⟩
def t09876 : Card gx false := ⟨Group127.side09876,Group127.side09876_sound⟩
def t09877 : Card gx false := ⟨Group127.side09877,Group127.side09877_sound⟩
def t09878 : Card gx false := ⟨Group127.side09878,Group127.side09878_sound⟩
def t09879 : Card gx false := ⟨Group127.side09879,Group127.side09879_sound⟩
def t09880 : Card gy true := ⟨Group127.side09880,Group127.side09880_sound⟩
def t09881 : Card gy true := ⟨Group127.side09881,Group127.side09881_sound⟩
def t09882 : Card gx false := ⟨Group127.side09882,Group127.side09882_sound⟩
def t09883 : Card gx false := ⟨Group127.side09883,Group127.side09883_sound⟩
def t09884 : Card gx false := ⟨Group127.side09884,Group127.side09884_sound⟩
def t09885 : Card gx false := ⟨Group127.side09885,Group127.side09885_sound⟩
def t09886 : Card gx false := ⟨Group127.side09886,Group127.side09886_sound⟩
def t09887 : Card gx false := ⟨Group127.side09887,Group127.side09887_sound⟩
def t09888 : Card gx false := ⟨Group127.side09888,Group127.side09888_sound⟩
def t09889 : Card gy true := ⟨Group127.side09889,Group127.side09889_sound⟩
def t09890 : Card gy true := ⟨Group127.side09890,Group127.side09890_sound⟩
def t09891 : Card gx false := ⟨Group127.side09891,Group127.side09891_sound⟩
def t09892 : Card gx false := ⟨Group127.side09892,Group127.side09892_sound⟩
def t09893 : Card gx false := ⟨Group127.side09893,Group127.side09893_sound⟩
def t09894 : Card gx false := ⟨Group127.side09894,Group127.side09894_sound⟩
def t09895 : Card gy true := ⟨Group127.side09895,Group127.side09895_sound⟩
def t09896 : Card gy true := ⟨Group127.side09896,Group127.side09896_sound⟩
def t09897 : Card gy true := ⟨Group127.side09897,Group127.side09897_sound⟩
def t09898 : Card gy true := ⟨Group127.side09898,Group127.side09898_sound⟩
def t09899 : Card gx false := ⟨Group127.side09899,Group127.side09899_sound⟩
def t09900 : Card gx false := ⟨Group127.side09900,Group127.side09900_sound⟩
def t09901 : Card gx false := ⟨Group127.side09901,Group127.side09901_sound⟩
def t09902 : Card gx false := ⟨Group127.side09902,Group127.side09902_sound⟩
def t09903 : Card gy true := ⟨Group127.side09903,Group127.side09903_sound⟩
def t09904 : Card gy true := ⟨Group127.side09904,Group127.side09904_sound⟩
def t09905 : Card gx false := ⟨Group127.side09905,Group127.side09905_sound⟩
def t09906 : Card gx false := ⟨Group127.side09906,Group127.side09906_sound⟩
def t09907 : Card gx false := ⟨Group127.side09907,Group127.side09907_sound⟩
def t09908 : Card gx false := ⟨Group127.side09908,Group127.side09908_sound⟩
def t09909 : Card gx false := ⟨Group127.side09909,Group127.side09909_sound⟩
def t09910 : Card gx false := ⟨Group127.side09910,Group127.side09910_sound⟩
def t09911 : Card gx false := ⟨Group127.side09911,Group127.side09911_sound⟩
def t09912 : Card gx false := ⟨Group127.side09912,Group127.side09912_sound⟩
def t09913 : Card gx false := ⟨Group127.side09913,Group127.side09913_sound⟩
def t09914 : Card gx false := ⟨Group127.side09914,Group127.side09914_sound⟩
def t09915 : Card gx false := ⟨Group127.side09915,Group127.side09915_sound⟩
def t09916 : Card gy true := ⟨Group127.side09916,Group127.side09916_sound⟩
def t09917 : Card gy true := ⟨Group127.side09917,Group127.side09917_sound⟩
def t09918 : Card gx false := ⟨Group128.side09918,Group128.side09918_sound⟩
def t09919 : Card gx false := ⟨Group128.side09919,Group128.side09919_sound⟩
def t09920 : Card gx false := ⟨Group128.side09920,Group128.side09920_sound⟩
def t09921 : Card gx false := ⟨Group128.side09921,Group128.side09921_sound⟩
def t09922 : Card gx false := ⟨Group128.side09922,Group128.side09922_sound⟩
def t09923 : Card gx false := ⟨Group128.side09923,Group128.side09923_sound⟩
def t09924 : Card gx false := ⟨Group128.side09924,Group128.side09924_sound⟩
def t09925 : Card gy true := ⟨Group128.side09925,Group128.side09925_sound⟩
def t09926 : Card gx false := ⟨Group128.side09926,Group128.side09926_sound⟩
def t09927 : Card gx false := ⟨Group128.side09927,Group128.side09927_sound⟩
def t09928 : Card gx false := ⟨Group128.side09928,Group128.side09928_sound⟩
def t09929 : Card gx false := ⟨Group128.side09929,Group128.side09929_sound⟩
def t09930 : Card gx false := ⟨Group128.side09930,Group128.side09930_sound⟩
def t09931 : Card gx false := ⟨Group128.side09931,Group128.side09931_sound⟩
def t09932 : Card gx false := ⟨Group128.side09932,Group128.side09932_sound⟩
def t09933 : Card gy true := ⟨Group128.side09933,Group128.side09933_sound⟩
def t09934 : Card gy true := ⟨Group128.side09934,Group128.side09934_sound⟩
def t09935 : Card gx false := ⟨Group128.side09935,Group128.side09935_sound⟩
def t09936 : Card gx false := ⟨Group128.side09936,Group128.side09936_sound⟩
def t09937 : Card gx false := ⟨Group128.side09937,Group128.side09937_sound⟩
def t09938 : Card gx false := ⟨Group128.side09938,Group128.side09938_sound⟩
def t09939 : Card gx false := ⟨Group128.side09939,Group128.side09939_sound⟩
def t09940 : Card gx false := ⟨Group128.side09940,Group128.side09940_sound⟩
def t09941 : Card gx false := ⟨Group128.side09941,Group128.side09941_sound⟩
def t09942 : Card gx false := ⟨Group128.side09942,Group128.side09942_sound⟩
def t09943 : Card gx false := ⟨Group128.side09943,Group128.side09943_sound⟩
def t09944 : Card gy true := ⟨Group128.side09944,Group128.side09944_sound⟩
def t09945 : Card gy true := ⟨Group128.side09945,Group128.side09945_sound⟩
def t09946 : Card gx false := ⟨Group128.side09946,Group128.side09946_sound⟩
def t09947 : Card gx false := ⟨Group128.side09947,Group128.side09947_sound⟩
def t09948 : Card gx false := ⟨Group128.side09948,Group128.side09948_sound⟩
def t09949 : Card gx false := ⟨Group128.side09949,Group128.side09949_sound⟩
def t09950 : Card gx false := ⟨Group128.side09950,Group128.side09950_sound⟩
def t09951 : Card gx false := ⟨Group128.side09951,Group128.side09951_sound⟩
def t09952 : Card gx false := ⟨Group128.side09952,Group128.side09952_sound⟩
def t09953 : Card gx false := ⟨Group128.side09953,Group128.side09953_sound⟩
def t09954 : Card gy true := ⟨Group128.side09954,Group128.side09954_sound⟩
def t09955 : Card gy true := ⟨Group128.side09955,Group128.side09955_sound⟩
def t09956 : Card gx false := ⟨Group128.side09956,Group128.side09956_sound⟩
def t09957 : Card gx false := ⟨Group128.side09957,Group128.side09957_sound⟩
def t09958 : Card gx false := ⟨Group128.side09958,Group128.side09958_sound⟩
def t09959 : Card gx false := ⟨Group128.side09959,Group128.side09959_sound⟩
def t09960 : Card gx false := ⟨Group128.side09960,Group128.side09960_sound⟩
def t09961 : Card gx false := ⟨Group128.side09961,Group128.side09961_sound⟩
def t09962 : Card gx false := ⟨Group128.side09962,Group128.side09962_sound⟩
def t09963 : Card gx false := ⟨Group128.side09963,Group128.side09963_sound⟩
def t09964 : Card gx false := ⟨Group128.side09964,Group128.side09964_sound⟩
def t09965 : Card gx false := ⟨Group128.side09965,Group128.side09965_sound⟩
def t09966 : Card gx false := ⟨Group128.side09966,Group128.side09966_sound⟩
def t09967 : Card gx false := ⟨Group128.side09967,Group128.side09967_sound⟩
def t09968 : Card gx false := ⟨Group128.side09968,Group128.side09968_sound⟩
def t09969 : Card gx false := ⟨Group128.side09969,Group128.side09969_sound⟩
def t09970 : Card gx false := ⟨Group128.side09970,Group128.side09970_sound⟩
def t09971 : Card gx false := ⟨Group128.side09971,Group128.side09971_sound⟩
def t09972 : Card gx false := ⟨Group128.side09972,Group128.side09972_sound⟩
def t09973 : Card gx false := ⟨Group128.side09973,Group128.side09973_sound⟩
def t09974 : Card gx false := ⟨Group128.side09974,Group128.side09974_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t09379 t09380)
(.right false 132500000000000000000000000
(.stop 63 t09381 t09382)
(.stop 63 t09381 t09383)))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t09384 t09385)
(.stop 63 t09386 t09385))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t09387 t09388)
(.stop 63 t09389 t09388))
(.left false 375000000000000000000000000
(.stop 63 t09387 t09390)
(.stop 63 t09389 t09390)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09391 t09382)
(.left false 750000000000000000000000000
(.stop 63 t09392 t09383)
(.stop 63 t09393 t09383)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 63 t09392 t09395)
(.stop 95 t09392 t09394))
(.right true 41250000000000000000000000
(.stop 63 t09393 t09395)
(.stop 95 t09393 t09394)))
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 63 t09392 t09397)
(.stop 95 t09392 t09396))
(.right true 41250000000000000000000000
(.stop 63 t09393 t09397)
(.stop 95 t09393 t09396))))))

theorem tree11_ok : Route.test 92 359 60945260046972 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t09379 t09398)
(.right false 198750000000000000000000000
(.stop 63 t09379 t09399)
(.stop 95 t09379 t09400)))
(.right false 132500000000000000000000000
(.stop 95 t09381 t09398)
(.right false 198750000000000000000000000
(.stop 95 t09381 t09399)
(.left false 375000000000000000000000000
(.stop 95 t09387 t09400)
(.stop 95 t09389 t09400)))))
(.left false 250000000000000000000000000
(.right false 397500000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t09384 t09401)
(.right false 331250000000000000000000000
(.stop 95 t09386 t09402)
(.stop 95 t09386 t09403)))
(.left false 125000000000000000000000000
(.stop 95 t09384 t09404)
(.left false 187500000000000000000000000
(.stop 95 t09405 t09404)
(.stop 95 t09406 t09404))))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09387 t09402)
(.stop 95 t09387 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09389 t09402)
(.left true 41250000000000000000000000
(.stop 95 t09408 t09403)
(.stop 95 t09407 t09403))))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.stop 95 t09410 t09404)
(.stop 95 t09409 t09404))
(.left true 41250000000000000000000000
(.stop 127 t09408 t09404)
(.stop 127 t09407 t09404))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.stop 95 t09392 t09398)
(.stop 95 t09393 t09398))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.stop 95 t09392 t09399)
(.stop 95 t09393 t09399))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t09392 t09411)
(.stop 95 t09392 t09412))
(.right true 76250000000000000000000000
(.stop 63 t09393 t09411)
(.stop 95 t09393 t09412)))))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09392 t09413)
(.stop 95 t09392 t09414))
(.left true 41250000000000000000000000
(.stop 95 t09416 t09403)
(.stop 127 t09415 t09403)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09393 t09413)
(.stop 95 t09393 t09414))
(.left true 41250000000000000000000000
(.stop 95 t09418 t09403)
(.stop 127 t09417 t09403))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.stop 127 t09416 t09404)
(.right true 76250000000000000000000000
(.stop 95 t09415 t09419)
(.stop 127 t09415 t09420)))
(.left true 41250000000000000000000000
(.stop 127 t09418 t09404)
(.right true 76250000000000000000000000
(.stop 95 t09417 t09419)
(.stop 127 t09417 t09420)))))))

theorem tree10_ok : Route.test 92 359 60945260046972 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t09421 t09380)
(.left true 228847656250000000000000000
(.stop 63 t09422 t09380)
(.stop 63 t09423 t09380)))
(.left true 132265625000000000000000000
(.stop 95 t09424 t09380)
(.left true 228847656250000000000000000
(.stop 63 t09425 t09380)
(.stop 95 t09426 t09380))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t09421 t09385)
(.left true 228847656250000000000000000
(.stop 95 t09422 t09385)
(.stop 95 t09423 t09385)))
(.left true 132265625000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t09427 t09385)
(.right false 397500000000000000000000000
(.stop 95 t09428 t09388)
(.stop 95 t09428 t09390)))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t09429 t09385)
(.stop 95 t09430 t09385))
(.left false 187500000000000000000000000
(.stop 95 t09431 t09385)
(.stop 95 t09432 t09385))))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 95 t09433 t09380)
(.left false 62500000000000000000000000
(.stop 95 t09434 t09385)
(.stop 95 t09435 t09385)))
(.right false 265000000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09436 t09380)
(.stop 63 t09437 t09380))
(.left false 62500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09438 t09385)
(.stop 63 t09439 t09385))
(.left true 639321289062500000000000000
(.stop 63 t09440 t09385)
(.stop 63 t09441 t09385)))))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t09442 t09380)
(.stop 95 t09443 t09380))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 63 t09444 t09385)
(.stop 63 t09445 t09385))
(.left true 446157226562500000000000000
(.stop 63 t09446 t09385)
(.stop 95 t09447 t09385))))
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t09448 t09380)
(.left true 639321289062500000000000000
(.stop 63 t09449 t09380)
(.stop 63 t09450 t09380)))
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09451 t09385)
(.right false 397500000000000000000000000
(.stop 63 t09452 t09388)
(.stop 63 t09452 t09390)))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09449 t09388)
(.stop 63 t09449 t09390))
(.right false 397500000000000000000000000
(.stop 63 t09450 t09388)
(.stop 95 t09450 t09390)))))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09453 t09380)
(.stop 47 t09454 t09380))
(.left true 871118164062500000000000000
(.left false 62500000000000000000000000
(.stop 63 t09455 t09385)
(.stop 63 t09456 t09385))
(.stop 95 t09454 t09385)))
(.right false 265000000000000000000000000
(.stop 47 t09457 t09380)
(.left true 1141547851562500000000000000
(.stop 47 t09458 t09385)
(.stop 47 t09459 t09385))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t09460 t09380)
(.left true 871118164062500000000000000
(.stop 63 t09461 t09380)
(.stop 47 t09462 t09380)))
(.left false 187500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09463 t09385)
(.stop 63 t09464 t09385))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09461 t09388)
(.stop 63 t09461 t09390))
(.right false 397500000000000000000000000
(.stop 63 t09462 t09388)
(.stop 63 t09462 t09390)))))
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t09465 t09380)
(.stop 47 t09466 t09380))
(.left false 187500000000000000000000000
(.stop 63 t09465 t09385)
(.left true 1141547851562500000000000000
(.stop 47 t09467 t09385)
(.stop 47 t09468 t09385))))))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t09469 t09380)
(.left true 228847656250000000000000000
(.stop 95 t09470 t09380)
(.left false 312500000000000000000000000
(.stop 95 t09471 t09380)
(.stop 95 t09472 t09380))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t09469 t09388)
(.right true 41250000000000000000000000
(.stop 95 t09469 t09397)
(.stop 95 t09469 t09396)))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t09473 t09385)
(.stop 95 t09474 t09385))
(.left false 312500000000000000000000000
(.stop 95 t09471 t09385)
(.right false 397500000000000000000000000
(.stop 95 t09472 t09388)
(.stop 95 t09472 t09390))))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t09475 t09380)
(.left true 228847656250000000000000000
(.stop 95 t09476 t09380)
(.right false 132500000000000000000000000
(.stop 95 t09477 t09382)
(.stop 95 t09477 t09383))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t09475 t09388)
(.stop 95 t09475 t09390))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t09476 t09388)
(.stop 95 t09476 t09390))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t09478 t09388)
(.stop 95 t09479 t09388))
(.left false 437500000000000000000000000
(.stop 95 t09478 t09390)
(.stop 95 t09479 t09390)))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t09480 t09380)
(.left true 446157226562500000000000000
(.stop 63 t09481 t09380)
(.stop 63 t09482 t09380)))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09483 t09385)
(.stop 95 t09484 t09385))
(.left true 446157226562500000000000000
(.stop 95 t09481 t09385)
(.stop 95 t09482 t09385))))
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09485 t09380)
(.stop 63 t09486 t09380))
(.left true 639321289062500000000000000
(.stop 95 t09487 t09380)
(.stop 159 t09488 t09380)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09485 t09388)
(.stop 95 t09485 t09390))
(.right false 397500000000000000000000000
(.stop 95 t09486 t09388)
(.left true 693648681640625000000000000
(.stop 95 t09489 t09390)
(.stop 95 t09490 t09390))))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t09487 t09388)
(.stop 95 t09487 t09390))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09491 t09388)
(.stop 95 t09492 t09388))
(.left true 693648681640625000000000000
(.stop 95 t09491 t09390)
(.left false 343750000000000000000000000
(.stop 95 t09493 t09390)
(.stop 95 t09494 t09390))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09495 t09382)
(.stop 95 t09495 t09383))
(.right false 132500000000000000000000000
(.stop 95 t09496 t09382)
(.stop 95 t09496 t09383)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09497 t09380)
(.right false 132500000000000000000000000
(.stop 95 t09498 t09382)
(.stop 95 t09498 t09383)))
(.left true 639321289062500000000000000
(.stop 127 t09499 t09380)
(.right false 132500000000000000000000000
(.stop 95 t09500 t09382)
(.left true 693648681640625000000000000
(.stop 95 t09501 t09383)
(.stop 95 t09502 t09383))))))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.stop 127 t09495 t09388)
(.left true 446157226562500000000000000
(.stop 95 t09503 t09390)
(.stop 95 t09504 t09390)))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09505 t09388)
(.stop 95 t09506 t09388))
(.left true 446157226562500000000000000
(.stop 95 t09505 t09390)
(.stop 95 t09506 t09390))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t09497 t09388)
(.stop 127 t09497 t09390))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09507 t09388)
(.stop 95 t09508 t09388))
(.left true 693648681640625000000000000
(.stop 127 t09507 t09390)
(.left false 406250000000000000000000000
(.stop 127 t09509 t09390)
(.stop 127 t09510 t09390)))))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t09499 t09388)
(.stop 127 t09499 t09390))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09501 t09388)
(.stop 159 t09502 t09388))
(.left true 693648681640625000000000000
(.stop 127 t09501 t09390)
(.left false 468750000000000000000000000
(.stop 127 t09511 t09390)
(.stop 159 t09512 t09390)))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09513 t09380)
(.stop 63 t09514 t09380))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t09515 t09382)
(.stop 95 t09515 t09383))
(.stop 95 t09516 t09380)))
(.left false 312500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09513 t09388)
(.left true 809547119140625000000000000
(.stop 95 t09517 t09390)
(.stop 95 t09518 t09390)))
(.right false 397500000000000000000000000
(.stop 63 t09514 t09388)
(.left true 935103759765625000000000000
(.stop 63 t09519 t09390)
(.stop 63 t09520 t09390))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09521 t09388)
(.stop 95 t09522 t09388))
(.left true 809547119140625000000000000
(.left false 343750000000000000000000000
(.stop 95 t09523 t09390)
(.stop 159 t09524 t09390))
(.left false 343750000000000000000000000
(.stop 95 t09525 t09390)
(.stop 127 t09526 t09390))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t09527 t09388)
(.stop 63 t09528 t09388))
(.left true 935103759765625000000000000
(.left false 343750000000000000000000000
(.stop 63 t09529 t09390)
(.stop 95 t09530 t09390))
(.stop 95 t09528 t09390))))))
(.left false 312500000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t09531 t09380)
(.left true 1141547851562500000000000000
(.stop 63 t09532 t09385)
(.stop 47 t09533 t09385)))
(.right false 265000000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t09534 t09380)
(.stop 47 t09535 t09380))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09534 t09388)
(.stop 63 t09534 t09390))
(.stop 47 t09535 t09385)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t09536 t09382)
(.left true 809547119140625000000000000
(.stop 95 t09537 t09383)
(.stop 95 t09538 t09383)))
(.left true 935103759765625000000000000
(.stop 159 t09539 t09380)
(.stop 95 t09540 t09380)))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 127 t09541 t09382)
(.left true 809547119140625000000000000
(.stop 127 t09542 t09383)
(.stop 159 t09543 t09383)))
(.right false 132500000000000000000000000
(.stop 95 t09544 t09382)
(.left true 935103759765625000000000000
(.stop 127 t09545 t09383)
(.stop 95 t09546 t09383)))))
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 406250000000000000000000000
(.stop 95 t09547 t09388)
(.stop 95 t09548 t09388))
(.left false 406250000000000000000000000
(.stop 95 t09549 t09388)
(.stop 95 t09550 t09388)))
(.left true 809547119140625000000000000
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09547 t09551)
(.left true 779667053222656250000000000
(.stop 95 t09552 t09553)
(.stop 95 t09554 t09553)))
(.right false 463750000000000000000000000
(.stop 127 t09548 t09551)
(.left true 779667053222656250000000000
(.stop 95 t09555 t09553)
(.stop 127 t09556 t09553))))
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09549 t09551)
(.stop 127 t09549 t09553))
(.right false 463750000000000000000000000
(.stop 95 t09550 t09551)
(.left true 840030822753906250000000000
(.left false 421875000000000000000000000
(.stop 95 t09557 t09553)
(.stop 127 t09558 t09553))
(.left false 421875000000000000000000000
(.stop 95 t09559 t09553)
(.stop 127 t09560 t09553)))))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.left false 406250000000000000000000000
(.stop 63 t09561 t09388)
(.stop 95 t09562 t09388))
(.stop 95 t09540 t09388))
(.left true 935103759765625000000000000
(.left false 406250000000000000000000000
(.left true 902809143066406250000000000
(.stop 127 t09563 t09390)
(.stop 95 t09564 t09390))
(.left true 902809143066406250000000000
(.right false 463750000000000000000000000
(.stop 95 t09565 t09551)
(.stop 127 t09565 t09553))
(.stop 127 t09566 t09390)))
(.left false 406250000000000000000000000
(.stop 95 t09567 t09390)
(.stop 95 t09568 t09390)))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.stop 127 t09569 t09388)
(.stop 127 t09570 t09388))
(.left false 468750000000000000000000000
(.stop 127 t09571 t09388)
(.right false 331250000000000000000000000
(.stop 95 t09572 t09573)
(.stop 127 t09572 t09574))))
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t09569 t09551)
(.left true 779667053222656250000000000
(.stop 127 t09575 t09553)
(.stop 255 t09576 t09553)))
(.right false 463750000000000000000000000
(.stop 159 t09570 t09551)
(.left true 779667053222656250000000000
(.stop 127 t09577 t09553)
(.right true 41250000000000000000000000
(.stop 95 t09578 t09580)
(.stop 127 t09578 t09579)))))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t09571 t09551)
(.left true 840030822753906250000000000
(.left false 453125000000000000000000000
(.stop 159 t09581 t09553)
(.right true 41250000000000000000000000
(.stop 95 t09582 t09580)
(.stop 127 t09582 t09579)))
(.left false 453125000000000000000000000
(.stop 127 t09583 t09553)
(.stop 191 t09584 t09553))))
(.right false 463750000000000000000000000
(.left true 840030822753906250000000000
(.stop 127 t09585 t09551)
(.stop 127 t09586 t09551))
(.left true 840030822753906250000000000
(.right true 41250000000000000000000000
(.stop 95 t09585 t09580)
(.left false 484375000000000000000000000
(.stop 127 t09587 t09579)
(.stop 127 t09588 t09579)))
(.left false 484375000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09589 t09580)
(.stop 127 t09589 t09579))
(.right true 41250000000000000000000000
(.stop 95 t09590 t09580)
(.stop 159 t09590 t09579))))))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.left false 468750000000000000000000000
(.stop 95 t09591 t09388)
(.stop 127 t09592 t09388))
(.left false 468750000000000000000000000
(.stop 95 t09593 t09388)
(.stop 95 t09594 t09388)))
(.left true 935103759765625000000000000
(.left false 468750000000000000000000000
(.left true 902809143066406250000000000
(.right false 463750000000000000000000000
(.stop 95 t09595 t09551)
(.left false 453125000000000000000000000
(.stop 127 t09596 t09553)
(.stop 159 t09597 t09553)))
(.right false 463750000000000000000000000
(.stop 95 t09598 t09551)
(.stop 127 t09598 t09553)))
(.left true 902809143066406250000000000
(.right false 463750000000000000000000000
(.stop 127 t09599 t09551)
(.left false 484375000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09600 t09580)
(.stop 127 t09600 t09579))
(.right true 41250000000000000000000000
(.stop 95 t09601 t09580)
(.stop 127 t09601 t09579))))
(.right false 463750000000000000000000000
(.stop 95 t09602 t09551)
(.left false 484375000000000000000000000
(.stop 127 t09603 t09553)
(.stop 127 t09604 t09553)))))
(.left false 468750000000000000000000000
(.left true 968002014160156250000000000
(.stop 95 t09605 t09390)
(.stop 95 t09606 t09390))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 95 t09607 t09551)
(.stop 127 t09607 t09553))
(.stop 95 t09608 t09390))))))))
(.left false 437500000000000000000000000
(.right false 265000000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t09609 t09380)
(.stop 47 t09610 t09380))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09609 t09388)
(.left true 1070318603515625000000000000
(.stop 63 t09611 t09390)
(.stop 63 t09612 t09390)))
(.stop 47 t09610 t09385)))
(.right false 265000000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.stop 95 t09613 t09380)
(.stop 63 t09614 t09380))
(.stop 47 t09615 t09380))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t09613 t09388)
(.stop 63 t09614 t09388))
(.left true 1070318603515625000000000000
(.stop 127 t09613 t09390)
(.stop 63 t09614 t09390)))
(.stop 63 t09615 t09385)))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t09616 t09617)
(.stop 31 t09618 t09617))
(.left true 1619628906250000000000000000
(.stop 47 t09619 t09617)
(.stop 31 t09620 t09617)))
(.left false 125000000000000000000000000
(.stop 31 t09621 t09617)
(.stop 31 t09622 t09617)))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t09623 t09617)
(.stop 47 t09624 t09617))
(.stop 31 t09625 t09617))
(.left true 1619628906250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t09626 t09617)
(.stop 63 t09627 t09617))
(.stop 31 t09628 t09617)))
(.left false 375000000000000000000000000
(.stop 31 t09629 t09617)
(.stop 31 t09630 t09617))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t09631 t09617)
(.stop 23 t09632 t09617))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t09633 t09617)
(.stop 23 t09634 t09617))
(.stop 23 t09635 t09617)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t09636 t09382)
(.stop 95 t09636 t09383))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.stop 127 t09637 t09382)
(.left true 228847656250000000000000000
(.stop 95 t09638 t09383)
(.stop 95 t09639 t09383)))
(.right false 132500000000000000000000000
(.stop 95 t09640 t09382)
(.left true 228847656250000000000000000
(.stop 95 t09641 t09383)
(.stop 95 t09642 t09383)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t09636 t09388)
(.right true 41250000000000000000000000
(.stop 95 t09636 t09397)
(.stop 95 t09636 t09396)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t09638 t09388)
(.stop 95 t09638 t09390))
(.right false 397500000000000000000000000
(.stop 95 t09639 t09388)
(.right true 41250000000000000000000000
(.stop 95 t09639 t09397)
(.stop 95 t09639 t09396))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09641 t09388)
(.stop 95 t09642 t09388))
(.left true 228847656250000000000000000
(.stop 95 t09641 t09390)
(.stop 95 t09642 t09390))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 127 t09643 t09382)
(.left true 446157226562500000000000000
(.stop 95 t09644 t09383)
(.stop 95 t09645 t09383)))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t09646 t09382)
(.stop 95 t09646 t09383))
(.right false 132500000000000000000000000
(.stop 95 t09647 t09382)
(.left true 693648681640625000000000000
(.stop 95 t09648 t09383)
(.stop 95 t09649 t09383))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09650 t09382)
(.stop 95 t09651 t09382))
(.left true 639321289062500000000000000
(.stop 95 t09650 t09383)
(.right false 198750000000000000000000000
(.stop 127 t09651 t09652)
(.stop 127 t09651 t09653))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09644 t09388)
(.left false 562500000000000000000000000
(.stop 95 t09654 t09388)
(.stop 95 t09655 t09388)))
(.left true 446157226562500000000000000
(.stop 95 t09644 t09390)
(.left false 562500000000000000000000000
(.stop 95 t09654 t09390)
(.stop 95 t09655 t09390))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 127 t09646 t09388)
(.stop 127 t09646 t09390))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09648 t09388)
(.left false 531250000000000000000000000
(.stop 95 t09656 t09388)
(.stop 127 t09657 t09388)))
(.left true 693648681640625000000000000
(.stop 127 t09648 t09390)
(.left false 531250000000000000000000000
(.stop 159 t09656 t09390)
(.stop 127 t09657 t09390)))))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t09650 t09388)
(.stop 127 t09650 t09390))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09658 t09388)
(.stop 255 t09659 t09388))
(.left true 693648681640625000000000000
(.stop 127 t09658 t09390)
(.right true 41250000000000000000000000
(.stop 127 t09659 t09397)
(.stop 159 t09659 t09396))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09660 t09382)
(.right false 198750000000000000000000000
(.stop 127 t09660 t09652)
(.left true 446157226562500000000000000
(.stop 95 t09661 t09653)
(.stop 95 t09662 t09653))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09663 t09382)
(.left false 687500000000000000000000000
(.stop 95 t09664 t09382)
(.stop 95 t09665 t09382)))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t09666 t09383)
(.stop 95 t09667 t09383))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.stop 127 t09664 t09652)
(.stop 127 t09664 t09653))
(.right false 198750000000000000000000000
(.stop 95 t09665 t09652)
(.stop 127 t09665 t09653))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09661 t09388)
(.stop 95 t09662 t09388))
(.left true 446157226562500000000000000
(.stop 95 t09661 t09390)
(.stop 127 t09662 t09390)))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t09666 t09388)
(.stop 95 t09667 t09388))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09664 t09395)
(.stop 191 t09664 t09394))
(.right true 41250000000000000000000000
(.stop 127 t09665 t09395)
(.stop 159 t09665 t09394))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 127 t09666 t09390)
(.stop 95 t09667 t09390))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t09664 t09397)
(.left true 693648681640625000000000000
(.stop 95 t09668 t09396)
(.stop 127 t09669 t09396)))
(.right true 41250000000000000000000000
(.stop 127 t09665 t09397)
(.stop 159 t09665 t09396))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09670 t09382)
(.stop 95 t09671 t09382))
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09672 t09383)
(.stop 95 t09673 t09383))
(.left false 531250000000000000000000000
(.stop 95 t09674 t09383)
(.stop 95 t09675 t09383))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t09676 t09382)
(.stop 95 t09677 t09382))
(.left true 935103759765625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09678 t09383)
(.stop 95 t09679 t09383))
(.left false 531250000000000000000000000
(.stop 95 t09680 t09383)
(.stop 95 t09681 t09383)))))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09682 t09382)
(.stop 95 t09683 t09382))
(.left true 809547119140625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09682 t09652)
(.stop 127 t09682 t09653))
(.left false 593750000000000000000000000
(.stop 127 t09684 t09383)
(.stop 127 t09685 t09383))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t09686 t09382)
(.stop 95 t09687 t09382))
(.left true 935103759765625000000000000
(.left false 593750000000000000000000000
(.stop 95 t09688 t09383)
(.stop 127 t09689 t09383))
(.left false 593750000000000000000000000
(.stop 95 t09690 t09383)
(.stop 95 t09691 t09383))))))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.stop 159 t09672 t09388)
(.stop 191 t09673 t09388))
(.left false 531250000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09674 t09573)
(.stop 127 t09674 t09574))
(.right false 331250000000000000000000000
(.stop 127 t09675 t09573)
(.stop 159 t09675 t09574))))
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09672 t09397)
(.right false 463750000000000000000000000
(.stop 127 t09672 t09692)
(.stop 319 t09672 t09579)))
(.right true 41250000000000000000000000
(.stop 127 t09673 t09397)
(.right false 463750000000000000000000000
(.stop 127 t09673 t09692)
(.stop 159 t09673 t09579))))
(.left false 531250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09674 t09397)
(.right false 463750000000000000000000000
(.stop 191 t09674 t09692)
(.left true 840030822753906250000000000
(.stop 319 t09693 t09579)
(.left false 515625000000000000000000000
(.stop 159 t09694 t09579)
(.stop 159 t09695 t09579)))))
(.right true 41250000000000000000000000
(.stop 127 t09675 t09397)
(.right false 463750000000000000000000000
(.stop 191 t09675 t09692)
(.left true 840030822753906250000000000
(.stop 159 t09696 t09579)
(.left false 546875000000000000000000000
(.stop 159 t09697 t09579)
(.stop 159 t09698 t09579))))))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.left false 531250000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09678 t09573)
(.stop 127 t09678 t09574))
(.right false 331250000000000000000000000
(.stop 95 t09679 t09573)
(.stop 127 t09679 t09574)))
(.left false 531250000000000000000000000
(.stop 127 t09680 t09388)
(.stop 127 t09681 t09388)))
(.left true 935103759765625000000000000
(.left false 531250000000000000000000000
(.left true 902809143066406250000000000
(.right false 463750000000000000000000000
(.stop 127 t09699 t09551)
(.left false 515625000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09700 t09580)
(.stop 159 t09700 t09579))
(.right true 41250000000000000000000000
(.stop 95 t09701 t09580)
(.stop 159 t09701 t09579))))
(.right false 463750000000000000000000000
(.stop 127 t09702 t09551)
(.left false 515625000000000000000000000
(.stop 159 t09703 t09553)
(.stop 159 t09704 t09553))))
(.left true 902809143066406250000000000
(.right true 41250000000000000000000000
(.stop 127 t09705 t09397)
(.right false 463750000000000000000000000
(.stop 127 t09705 t09692)
(.left false 546875000000000000000000000
(.stop 127 t09706 t09579)
(.stop 127 t09707 t09579))))
(.right false 463750000000000000000000000
(.stop 127 t09708 t09551)
(.right true 41250000000000000000000000
(.stop 95 t09708 t09580)
(.stop 191 t09708 t09579)))))
(.left false 531250000000000000000000000
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 95 t09709 t09551)
(.stop 127 t09709 t09553))
(.stop 95 t09710 t09390))
(.left true 968002014160156250000000000
(.right false 463750000000000000000000000
(.stop 127 t09711 t09551)
(.stop 159 t09711 t09553))
(.stop 127 t09712 t09390))))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 593750000000000000000000000
(.stop 159 t09713 t09388)
(.stop 159 t09714 t09388))
(.left false 593750000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t09684 t09573)
(.stop 159 t09684 t09574))
(.right true 41250000000000000000000000
(.stop 127 t09685 t09395)
(.stop 159 t09685 t09394))))
(.left true 809547119140625000000000000
(.left false 593750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09713 t09397)
(.stop 191 t09713 t09396))
(.right true 41250000000000000000000000
(.stop 127 t09714 t09397)
(.stop 159 t09714 t09396)))
(.left false 593750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09684 t09397)
(.right false 463750000000000000000000000
(.stop 159 t09684 t09692)
(.left true 840030822753906250000000000
(.stop 159 t09715 t09579)
(.stop 159 t09716 t09579))))
(.right true 41250000000000000000000000
(.stop 127 t09685 t09397)
(.right false 463750000000000000000000000
(.stop 159 t09685 t09692)
(.stop 191 t09685 t09579))))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.left false 593750000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t09688 t09573)
(.stop 127 t09688 t09574))
(.right false 331250000000000000000000000
(.stop 127 t09689 t09573)
(.stop 127 t09689 t09574)))
(.left false 593750000000000000000000000
(.stop 159 t09690 t09388)
(.stop 191 t09691 t09388)))
(.left true 935103759765625000000000000
(.left false 593750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09688 t09397)
(.left true 902809143066406250000000000
(.right false 463750000000000000000000000
(.stop 127 t09717 t09692)
(.stop 159 t09717 t09579))
(.right false 463750000000000000000000000
(.stop 127 t09718 t09692)
(.stop 159 t09718 t09579))))
(.right true 41250000000000000000000000
(.stop 127 t09689 t09397)
(.left true 902809143066406250000000000
(.stop 255 t09719 t09396)
(.stop 191 t09720 t09396))))
(.left false 593750000000000000000000000
(.left true 968002014160156250000000000
(.right true 41250000000000000000000000
(.stop 95 t09721 t09397)
(.stop 191 t09721 t09396))
(.stop 127 t09722 t09390))
(.right true 41250000000000000000000000
(.stop 127 t09691 t09397)
(.left true 968002014160156250000000000
(.stop 159 t09723 t09396)
(.stop 127 t09724 t09396)))))))))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right false 132500000000000000000000000
(.stop 63 t09725 t09382)
(.stop 95 t09725 t09383))
(.stop 63 t09726 t09380))
(.stop 63 t09727 t09380))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 159 t09728 t09382)
(.left true 1070318603515625000000000000
(.stop 95 t09729 t09383)
(.stop 63 t09730 t09383)))
(.stop 63 t09731 t09380)))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t09725 t09388)
(.stop 63 t09726 t09388))
(.left true 1070318603515625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09732 t09390)
(.stop 95 t09733 t09390))
(.stop 63 t09726 t09390)))
(.stop 63 t09727 t09385))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 593750000000000000000000000
(.stop 95 t09734 t09388)
(.stop 95 t09735 t09388))
(.stop 95 t09730 t09388))
(.left true 1070318603515625000000000000
(.left false 593750000000000000000000000
(.stop 95 t09734 t09390)
(.stop 127 t09735 t09390))
(.stop 95 t09730 t09390)))
(.stop 95 t09731 t09385)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09736 t09382)
(.stop 127 t09737 t09382))
(.left true 809547119140625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09736 t09652)
(.stop 127 t09736 t09653))
(.right false 198750000000000000000000000
(.stop 127 t09737 t09652)
(.stop 159 t09737 t09653))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t09738 t09382)
(.stop 127 t09739 t09382))
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.stop 127 t09740 t09383)
(.stop 127 t09741 t09383))
(.left false 656250000000000000000000000
(.stop 95 t09742 t09383)
(.stop 127 t09743 t09383)))))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09744 t09382)
(.stop 127 t09745 t09382))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09744 t09652)
(.stop 127 t09745 t09652))
(.left true 809547119140625000000000000
(.stop 127 t09744 t09653)
(.stop 127 t09745 t09653))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t09746 t09382)
(.stop 127 t09747 t09382))
(.left true 935103759765625000000000000
(.right false 198750000000000000000000000
(.stop 127 t09746 t09652)
(.stop 159 t09746 t09653))
(.left false 718750000000000000000000000
(.stop 95 t09748 t09383)
(.stop 95 t09749 t09383))))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 127 t09736 t09395)
(.stop 191 t09736 t09394))
(.left false 656250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09750 t09395)
(.stop 159 t09750 t09394))
(.stop 255 t09751 t09388)))
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 159 t09736 t09397)
(.left false 656250000000000000000000000
(.stop 127 t09752 t09396)
(.stop 127 t09753 t09396)))
(.left false 656250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09750 t09397)
(.stop 191 t09750 t09396))
(.right true 41250000000000000000000000
(.stop 127 t09751 t09397)
(.stop 159 t09751 t09396)))))
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 127 t09744 t09395)
(.stop 159 t09744 t09394))
(.right true 41250000000000000000000000
(.stop 159 t09745 t09395)
(.stop 255 t09745 t09394)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09744 t09397)
(.stop 159 t09745 t09397))
(.left true 809547119140625000000000000
(.stop 159 t09744 t09396)
(.stop 255 t09745 t09396)))))
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09740 t09395)
(.stop 159 t09740 t09394))
(.right true 41250000000000000000000000
(.stop 127 t09741 t09395)
(.stop 127 t09741 t09394)))
(.left false 656250000000000000000000000
(.stop 159 t09742 t09388)
(.stop 159 t09743 t09388)))
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09740 t09397)
(.stop 191 t09740 t09396))
(.right true 41250000000000000000000000
(.stop 127 t09741 t09397)
(.stop 159 t09741 t09396)))
(.left false 656250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09742 t09397)
(.stop 159 t09742 t09396))
(.right true 41250000000000000000000000
(.stop 127 t09743 t09397)
(.stop 159 t09743 t09396)))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.stop 159 t09754 t09388)
(.stop 127 t09755 t09388))
(.left false 718750000000000000000000000
(.stop 127 t09748 t09388)
(.stop 127 t09749 t09388)))
(.left true 935103759765625000000000000
(.left false 718750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09754 t09397)
(.stop 159 t09754 t09396))
(.stop 159 t09755 t09390))
(.left false 718750000000000000000000000
(.stop 159 t09748 t09390)
(.stop 127 t09749 t09390)))))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t09756 t09382)
(.stop 95 t09757 t09382))
(.left true 1070318603515625000000000000
(.stop 159 t09756 t09383)
(.stop 95 t09757 t09383)))
(.stop 95 t09758 t09380))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t09759 t09382)
(.stop 95 t09760 t09382))
(.left true 1070318603515625000000000000
(.left false 718750000000000000000000000
(.stop 95 t09761 t09383)
(.stop 95 t09762 t09383))
(.stop 95 t09760 t09383)))
(.stop 95 t09763 t09380)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 656250000000000000000000000
(.stop 95 t09764 t09388)
(.stop 95 t09765 t09388))
(.stop 95 t09757 t09388))
(.left true 1070318603515625000000000000
(.left false 656250000000000000000000000
(.stop 127 t09764 t09390)
(.stop 127 t09765 t09390))
(.stop 95 t09757 t09390)))
(.right false 397500000000000000000000000
(.stop 95 t09758 t09388)
(.stop 95 t09758 t09390)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 718750000000000000000000000
(.stop 95 t09761 t09388)
(.stop 95 t09762 t09388))
(.stop 95 t09760 t09388))
(.left true 1070318603515625000000000000
(.left false 718750000000000000000000000
(.stop 127 t09761 t09390)
(.stop 127 t09762 t09390))
(.stop 127 t09760 t09390)))
(.right false 397500000000000000000000000
(.stop 95 t09763 t09388)
(.stop 95 t09763 t09390)))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 63 t09766 t09382)
(.left false 875000000000000000000000000
(.stop 95 t09767 t09382)
(.stop 95 t09768 t09382)))
(.left true 132265625000000000000000000
(.stop 95 t09766 t09383)
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t09769 t09383)
(.stop 95 t09770 t09383))
(.right false 198750000000000000000000000
(.stop 95 t09768 t09652)
(.stop 95 t09768 t09653)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t09766 t09388)
(.stop 95 t09766 t09390))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09771 t09388)
(.left false 875000000000000000000000000
(.stop 95 t09770 t09388)
(.stop 95 t09772 t09388)))
(.left true 228847656250000000000000000
(.stop 95 t09771 t09390)
(.left false 875000000000000000000000000
(.stop 95 t09770 t09390)
(.stop 95 t09772 t09390))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09773 t09382)
(.right false 198750000000000000000000000
(.stop 95 t09773 t09652)
(.stop 95 t09773 t09653)))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09774 t09382)
(.left false 812500000000000000000000000
(.stop 95 t09775 t09382)
(.stop 95 t09776 t09382)))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t09774 t09652)
(.stop 95 t09774 t09653))
(.left false 812500000000000000000000000
(.stop 127 t09775 t09383)
(.stop 95 t09776 t09383)))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09777 t09382)
(.stop 95 t09777 t09383))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t09778 t09382)
(.stop 95 t09779 t09382))
(.left true 639321289062500000000000000
(.stop 95 t09780 t09383)
(.left false 937500000000000000000000000
(.stop 95 t09781 t09383)
(.stop 95 t09782 t09383))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09773 t09395)
(.stop 127 t09773 t09394))
(.right true 41250000000000000000000000
(.stop 127 t09773 t09397)
(.stop 127 t09773 t09396)))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t09774 t09395)
(.stop 127 t09774 t09394))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09775 t09395)
(.stop 127 t09775 t09394))
(.stop 127 t09776 t09388)))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t09774 t09397)
(.stop 127 t09774 t09396))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09775 t09397)
(.stop 127 t09775 t09396))
(.stop 127 t09776 t09390)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09777 t09395)
(.stop 95 t09777 t09394))
(.right true 41250000000000000000000000
(.stop 95 t09777 t09397)
(.stop 127 t09777 t09396)))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t09780 t09388)
(.left false 937500000000000000000000000
(.stop 127 t09781 t09388)
(.stop 95 t09782 t09388)))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.stop 95 t09780 t09397)
(.stop 127 t09780 t09396))
(.right true 41250000000000000000000000
(.stop 159 t09783 t09397)
(.left false 937500000000000000000000000
(.stop 95 t09781 t09396)
(.stop 95 t09782 t09396))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 127 t09784 t09382)
(.right false 198750000000000000000000000
(.stop 127 t09784 t09652)
(.left true 809547119140625000000000000
(.stop 95 t09785 t09653)
(.stop 127 t09786 t09653))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t09787 t09382)
(.stop 95 t09788 t09382))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t09787 t09652)
(.stop 95 t09788 t09652))
(.left true 935103759765625000000000000
(.stop 127 t09787 t09653)
(.stop 127 t09788 t09653)))))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t09789 t09382)
(.stop 127 t09790 t09382))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 127 t09789 t09652)
(.stop 127 t09789 t09653))
(.right false 198750000000000000000000000
(.stop 127 t09790 t09652)
(.stop 159 t09790 t09653)))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t09784 t09395)
(.left true 809547119140625000000000000
(.stop 127 t09785 t09394)
(.stop 159 t09786 t09394)))
(.right true 41250000000000000000000000
(.stop 127 t09789 t09395)
(.stop 159 t09789 t09394)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t09784 t09397)
(.left true 809547119140625000000000000
(.stop 127 t09785 t09396)
(.stop 159 t09786 t09396)))
(.right true 41250000000000000000000000
(.stop 127 t09789 t09397)
(.stop 159 t09789 t09396))))
(.left false 812500000000000000000000000
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 127 t09787 t09395)
(.stop 159 t09787 t09394))
(.left false 781250000000000000000000000
(.stop 127 t09791 t09388)
(.stop 127 t09792 t09388)))
(.left true 935103759765625000000000000
(.right true 41250000000000000000000000
(.stop 127 t09787 t09397)
(.stop 159 t09787 t09396))
(.right true 41250000000000000000000000
(.stop 127 t09788 t09397)
(.stop 159 t09788 t09396))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t09790 t09395)
(.left true 935103759765625000000000000
(.stop 127 t09793 t09394)
(.stop 127 t09794 t09394)))
(.right true 41250000000000000000000000
(.stop 159 t09790 t09397)
(.stop 255 t09790 t09396))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 255 t09795 t09382)
(.left true 1070318603515625000000000000
(.stop 159 t09796 t09383)
(.stop 95 t09797 t09383)))
(.right false 132500000000000000000000000
(.stop 95 t09798 t09382)
(.stop 95 t09798 t09383)))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 127 t09799 t09382)
(.left true 1070318603515625000000000000
(.stop 127 t09800 t09383)
(.stop 95 t09801 t09383)))
(.right false 132500000000000000000000000
(.stop 95 t09802 t09382)
(.stop 95 t09802 t09383))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 159 t09796 t09388)
(.stop 95 t09797 t09388))
(.left true 1070318603515625000000000000
(.left false 781250000000000000000000000
(.stop 127 t09803 t09390)
(.stop 95 t09804 t09390))
(.stop 127 t09797 t09390)))
(.right false 397500000000000000000000000
(.stop 95 t09798 t09388)
(.stop 95 t09798 t09390)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t09800 t09388)
(.stop 95 t09801 t09388))
(.left true 1070318603515625000000000000
(.stop 127 t09800 t09390)
(.stop 127 t09801 t09390)))
(.right false 397500000000000000000000000
(.stop 95 t09802 t09388)
(.stop 95 t09802 t09390))))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t09805 t09382)
(.stop 127 t09806 t09382))
(.left true 871118164062500000000000000
(.stop 95 t09807 t09382)
(.stop 95 t09808 t09382)))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t09805 t09652)
(.stop 127 t09805 t09653))
(.right false 198750000000000000000000000
(.stop 127 t09806 t09652)
(.stop 127 t09806 t09653)))
(.left true 871118164062500000000000000
(.stop 127 t09807 t09383)
(.right false 198750000000000000000000000
(.stop 95 t09808 t09652)
(.stop 127 t09808 t09653)))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t09805 t09395)
(.stop 127 t09805 t09394))
(.right true 41250000000000000000000000
(.stop 127 t09806 t09395)
(.stop 159 t09806 t09394)))
(.left true 871118164062500000000000000
(.stop 127 t09807 t09388)
(.right true 41250000000000000000000000
(.stop 127 t09808 t09395)
(.stop 127 t09808 t09394))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09805 t09397)
(.stop 127 t09805 t09396))
(.right true 41250000000000000000000000
(.stop 127 t09807 t09397)
(.stop 127 t09807 t09396)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t09806 t09397)
(.stop 159 t09806 t09396))
(.right true 41250000000000000000000000
(.stop 127 t09808 t09397)
(.stop 127 t09808 t09396))))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t09809 t09382)
(.right false 198750000000000000000000000
(.stop 95 t09809 t09652)
(.stop 127 t09809 t09653)))
(.right false 132500000000000000000000000
(.stop 95 t09810 t09382)
(.stop 95 t09810 t09383)))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t09811 t09382)
(.stop 127 t09811 t09383))
(.right false 132500000000000000000000000
(.stop 95 t09812 t09382)
(.stop 95 t09812 t09383))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t09813 t09388)
(.stop 95 t09814 t09388))
(.left true 1070318603515625000000000000
(.stop 127 t09813 t09390)
(.stop 127 t09814 t09390)))
(.right false 397500000000000000000000000
(.stop 95 t09810 t09388)
(.stop 127 t09810 t09390)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 127 t09811 t09388)
(.stop 159 t09811 t09390))
(.right false 397500000000000000000000000
(.stop 95 t09812 t09388)
(.stop 127 t09812 t09390))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 562500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t09815 t09617)
(.stop 47 t09816 t09617))
(.left true 1450610351562500000000000000
(.stop 47 t09817 t09617)
(.stop 47 t09818 t09617)))
(.stop 47 t09819 t09617))
(.left true 1619628906250000000000000000
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09820 t09617)
(.stop 47 t09821 t09617))
(.right false 265000000000000000000000000
(.stop 95 t09822 t09380)
(.left true 1450610351562500000000000000
(.stop 47 t09823 t09385)
(.stop 47 t09824 t09385))))
(.stop 47 t09825 t09617)))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 23 t09826 t09617)
(.stop 23 t09827 t09617))
(.left true 2392285156250000000000000000
(.stop 31 t09828 t09617)
(.stop 23 t09829 t09617))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t09830 t09617)
(.stop 23 t09831 t09617))
(.left false 625000000000000000000000000
(.stop 15 t09832 t09617)
(.stop 15 t09833 t09617))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.left false 812500000000000000000000000
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09834 t09380)
(.stop 47 t09835 t09380))
(.left true 1450610351562500000000000000
(.stop 63 t09834 t09385)
(.stop 47 t09835 t09385)))
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09836 t09380)
(.stop 47 t09837 t09380))
(.left true 1450610351562500000000000000
(.stop 63 t09836 t09385)
(.stop 47 t09837 t09385))))
(.left false 812500000000000000000000000
(.stop 47 t09838 t09617)
(.stop 47 t09839 t09617)))
(.left true 1619628906250000000000000000
(.left false 937500000000000000000000000
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09840 t09380)
(.stop 47 t09841 t09380))
(.left true 1450610351562500000000000000
(.stop 95 t09840 t09385)
(.stop 47 t09841 t09385)))
(.right false 265000000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09842 t09380)
(.stop 47 t09843 t09380))
(.left true 1450610351562500000000000000
(.stop 95 t09842 t09385)
(.stop 47 t09843 t09385))))
(.left false 937500000000000000000000000
(.stop 47 t09844 t09617)
(.stop 47 t09845 t09617))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t09846 t09617)
(.stop 23 t09847 t09617))
(.left true 2392285156250000000000000000
(.stop 47 t09848 t09617)
(.stop 23 t09849 t09617))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t09850 t09617)
(.stop 15 t09851 t09617))
(.left true 4401191406250000000000000000
(.stop 15 t09852 t09617)
(.stop 11 t09853 t09617)))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t09854 t09617)
(.stop 15 t09855 t09617))
(.left true 4401191406250000000000000000
(.stop 15 t09856 t09617)
(.stop 15 t09857 t09617))))))))

theorem tree01_ok : Route.test 92 359 60945260046972 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t09421 t09398)
(.stop 95 t09421 t09858))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t09422 t09398)
(.stop 63 t09423 t09398))
(.left true 228847656250000000000000000
(.stop 95 t09422 t09858)
(.stop 63 t09423 t09858))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09424 t09398)
(.right false 198750000000000000000000000
(.stop 95 t09424 t09399)
(.left false 187500000000000000000000000
(.stop 95 t09427 t09400)
(.stop 95 t09428 t09400))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 63 t09425 t09398)
(.stop 63 t09426 t09398))
(.left true 228847656250000000000000000
(.stop 95 t09425 t09858)
(.stop 95 t09426 t09858)))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t09859 t09401)
(.stop 95 t09860 t09401))
(.left false 62500000000000000000000000
(.stop 95 t09859 t09404)
(.stop 127 t09860 t09404)))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09422 t09401)
(.stop 95 t09423 t09401))
(.left true 228847656250000000000000000
(.stop 95 t09422 t09404)
(.stop 95 t09423 t09404))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09427 t09402)
(.stop 95 t09427 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09428 t09402)
(.stop 95 t09428 t09403)))
(.left false 187500000000000000000000000
(.stop 127 t09427 t09404)
(.left true 74316406250000000000000000
(.stop 95 t09861 t09404)
(.stop 95 t09862 t09404))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t09429 t09401)
(.stop 95 t09430 t09401))
(.stop 127 t09426 t09401))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t09429 t09404)
(.stop 95 t09430 t09404))
(.left false 187500000000000000000000000
(.stop 95 t09431 t09404)
(.stop 95 t09432 t09404)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t09433 t09398)
(.stop 95 t09433 t09858))
(.left true 639321289062500000000000000
(.stop 63 t09436 t09863)
(.stop 63 t09437 t09863)))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 127 t09864 t09398)
(.left false 187500000000000000000000000
(.stop 63 t09442 t09858)
(.stop 95 t09443 t09858)))
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09451 t09863)
(.stop 63 t09452 t09863))
(.right false 132500000000000000000000000
(.stop 95 t09865 t09398)
(.left true 639321289062500000000000000
(.stop 63 t09449 t09858)
(.stop 63 t09450 t09858))))))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t09434 t09401)
(.stop 63 t09435 t09401))
(.left false 62500000000000000000000000
(.stop 95 t09434 t09404)
(.stop 95 t09435 t09404)))
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t09866 t09401)
(.stop 95 t09867 t09401))
(.left false 62500000000000000000000000
(.stop 95 t09866 t09404)
(.left true 639321289062500000000000000
(.stop 63 t09440 t09404)
(.stop 63 t09441 t09404)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t09442 t09401)
(.stop 95 t09443 t09401))
(.left false 187500000000000000000000000
(.stop 95 t09442 t09404)
(.stop 159 t09443 t09404)))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09451 t09401)
(.stop 63 t09452 t09401))
(.left true 639321289062500000000000000
(.stop 63 t09449 t09401)
(.stop 95 t09450 t09401)))
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09451 t09404)
(.stop 63 t09452 t09404))
(.left true 639321289062500000000000000
(.stop 95 t09449 t09404)
(.left true 693648681640625000000000000
(.stop 95 t09868 t09404)
(.stop 95 t09869 t09404))))))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09453 t09863)
(.stop 47 t09454 t09863))
(.stop 63 t09457 t09863))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09453 t09401)
(.stop 63 t09454 t09401))
(.left true 871118164062500000000000000
(.left false 62500000000000000000000000
(.stop 63 t09455 t09404)
(.stop 63 t09456 t09404))
(.stop 63 t09454 t09404)))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 47 t09458 t09401)
(.stop 47 t09458 t09404))
(.stop 47 t09459 t09870))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09463 t09863)
(.stop 47 t09464 t09863))
(.left true 871118164062500000000000000
(.stop 63 t09461 t09863)
(.stop 63 t09462 t09863)))
(.left false 187500000000000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09463 t09401)
(.stop 47 t09464 t09401))
(.left true 871118164062500000000000000
(.stop 63 t09463 t09404)
(.stop 63 t09464 t09404)))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t09461 t09401)
(.stop 63 t09462 t09401))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.stop 95 t09871 t09404)
(.stop 63 t09872 t09404))
(.stop 95 t09462 t09404)))))
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 47 t09465 t09863)
(.stop 63 t09466 t09863))
(.left false 187500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t09873 t09870)
(.stop 47 t09874 t09870))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 47 t09467 t09401)
(.stop 47 t09467 t09404))
(.stop 47 t09468 t09870))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09469 t09398)
(.right false 198750000000000000000000000
(.stop 95 t09469 t09399)
(.right true 76250000000000000000000000
(.stop 95 t09469 t09411)
(.stop 95 t09469 t09412))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09470 t09398)
(.stop 95 t09875 t09398))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t09470 t09399)
(.stop 95 t09470 t09400))
(.left false 312500000000000000000000000
(.stop 95 t09471 t09858)
(.stop 95 t09472 t09858)))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t09475 t09398)
(.left true 228847656250000000000000000
(.stop 95 t09476 t09398)
(.stop 95 t09477 t09398)))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t09475 t09399)
(.stop 95 t09475 t09400))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t09476 t09399)
(.stop 95 t09476 t09400))
(.right false 198750000000000000000000000
(.stop 95 t09477 t09399)
(.stop 95 t09477 t09400))))))
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t09876 t09402)
(.stop 95 t09877 t09402))
(.left false 312500000000000000000000000
(.stop 95 t09876 t09403)
(.stop 95 t09877 t09403)))
(.left false 312500000000000000000000000
(.left true 74316406250000000000000000
(.stop 95 t09878 t09404)
(.stop 95 t09879 t09404))
(.right true 76250000000000000000000000
(.stop 95 t09877 t09419)
(.stop 95 t09877 t09420))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t09473 t09401)
(.stop 95 t09474 t09401))
(.left false 312500000000000000000000000
(.stop 95 t09471 t09401)
(.stop 95 t09472 t09401)))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t09473 t09404)
(.stop 95 t09474 t09404))
(.left false 312500000000000000000000000
(.stop 95 t09471 t09404)
(.stop 95 t09472 t09404)))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09475 t09402)
(.right true 76250000000000000000000000
(.stop 95 t09475 t09880)
(.stop 95 t09475 t09881)))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09476 t09402)
(.stop 127 t09476 t09403))
(.left false 437500000000000000000000000
(.stop 95 t09478 t09401)
(.right false 331250000000000000000000000
(.stop 95 t09479 t09402)
(.stop 95 t09479 t09403)))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09475 t09419)
(.left true 74316406250000000000000000
(.stop 95 t09882 t09420)
(.stop 95 t09883 t09420)))
(.left true 228847656250000000000000000
(.left true 175727539062500000000000000
(.stop 95 t09884 t09404)
(.stop 95 t09885 t09404))
(.left false 437500000000000000000000000
(.stop 95 t09478 t09404)
(.stop 127 t09479 t09404)))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t09480 t09398)
(.stop 95 t09886 t09398))
(.left false 312500000000000000000000000
(.stop 95 t09480 t09858)
(.left true 446157226562500000000000000
(.stop 63 t09481 t09858)
(.stop 63 t09482 t09858))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09485 t09398)
(.stop 63 t09486 t09398))
(.left true 639321289062500000000000000
(.stop 63 t09485 t09858)
(.stop 95 t09486 t09858)))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t09487 t09398)
(.stop 95 t09488 t09398))
(.left true 639321289062500000000000000
(.stop 95 t09487 t09858)
(.right false 198750000000000000000000000
(.stop 95 t09488 t09399)
(.stop 95 t09488 t09400))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 63 t09483 t09401)
(.stop 63 t09484 t09401))
(.left true 446157226562500000000000000
(.stop 95 t09481 t09401)
(.stop 95 t09482 t09401)))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 63 t09483 t09404)
(.stop 95 t09484 t09404))
(.left true 446157226562500000000000000
(.stop 95 t09481 t09404)
(.stop 95 t09482 t09404))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09485 t09401)
(.left true 693648681640625000000000000
(.stop 95 t09489 t09401)
(.stop 95 t09490 t09401)))
(.left true 639321289062500000000000000
(.stop 95 t09487 t09401)
(.right false 331250000000000000000000000
(.stop 159 t09488 t09402)
(.left true 693648681640625000000000000
(.stop 95 t09491 t09403)
(.stop 95 t09492 t09403)))))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09485 t09404)
(.left true 693648681640625000000000000
(.stop 127 t09489 t09404)
(.left false 281250000000000000000000000
(.stop 95 t09887 t09404)
(.right false 463750000000000000000000000
(.stop 63 t09888 t09889)
(.stop 95 t09888 t09890)))))
(.left true 639321289062500000000000000
(.left true 587408447265625000000000000
(.stop 95 t09891 t09404)
(.stop 95 t09892 t09404))
(.left true 693648681640625000000000000
(.left false 343750000000000000000000000
(.stop 95 t09893 t09404)
(.stop 95 t09894 t09404))
(.left false 343750000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09493 t09889)
(.stop 95 t09493 t09890))
(.right false 463750000000000000000000000
(.stop 95 t09494 t09889)
(.stop 127 t09494 t09890)))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t09495 t09398)
(.stop 95 t09496 t09398))
(.left false 437500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t09495 t09399)
(.stop 95 t09495 t09400))
(.right false 198750000000000000000000000
(.stop 95 t09496 t09399)
(.stop 127 t09496 t09400))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09497 t09398)
(.stop 95 t09498 t09398))
(.left true 639321289062500000000000000
(.stop 95 t09499 t09398)
(.right false 66250000000000000000000000
(.stop 95 t09500 t09895)
(.stop 95 t09500 t09896))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09497 t09858)
(.right false 198750000000000000000000000
(.stop 95 t09498 t09399)
(.left true 693648681640625000000000000
(.stop 95 t09507 t09400)
(.stop 95 t09508 t09400))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t09499 t09399)
(.stop 95 t09499 t09400))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09500 t09897)
(.stop 63 t09500 t09898))
(.left true 693648681640625000000000000
(.stop 95 t09501 t09400)
(.stop 95 t09502 t09400)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09503 t09401)
(.stop 95 t09504 t09401))
(.left true 446157226562500000000000000
(.stop 95 t09505 t09401)
(.stop 95 t09506 t09401)))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09503 t09404)
(.stop 95 t09504 t09404))
(.left true 446157226562500000000000000
(.stop 95 t09505 t09404)
(.stop 95 t09506 t09404))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t09497 t09402)
(.stop 95 t09497 t09403))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09507 t09402)
(.stop 95 t09508 t09402))
(.left true 693648681640625000000000000
(.stop 95 t09507 t09403)
(.stop 159 t09508 t09403))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t09499 t09402)
(.stop 95 t09499 t09403))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09501 t09402)
(.stop 127 t09502 t09402))
(.left true 693648681640625000000000000
(.stop 95 t09501 t09403)
(.left false 468750000000000000000000000
(.stop 95 t09511 t09403)
(.stop 127 t09512 t09403))))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.left true 587408447265625000000000000
(.stop 95 t09899 t09404)
(.stop 95 t09900 t09404))
(.left true 693648681640625000000000000
(.left false 406250000000000000000000000
(.stop 127 t09901 t09404)
(.stop 127 t09902 t09404))
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09509 t09889)
(.stop 191 t09509 t09890))
(.right false 463750000000000000000000000
(.stop 127 t09510 t09889)
(.right true 76250000000000000000000000
(.stop 95 t09510 t09903)
(.stop 63 t09510 t09904))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t09499 t09419)
(.stop 95 t09499 t09420))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 127 t09501 t09889)
(.stop 159 t09501 t09890))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t09511 t09889)
(.right true 76250000000000000000000000
(.stop 127 t09511 t09903)
(.stop 63 t09511 t09904)))
(.right false 463750000000000000000000000
(.stop 127 t09512 t09889)
(.right true 76250000000000000000000000
(.stop 127 t09512 t09903)
(.stop 63 t09512 t09904)))))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t09513 t09398)
(.stop 63 t09513 t09858))
(.right false 132500000000000000000000000
(.stop 63 t09514 t09398)
(.stop 63 t09514 t09858)))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t09515 t09398)
(.left true 809547119140625000000000000
(.stop 95 t09521 t09858)
(.stop 95 t09522 t09858)))
(.right false 132500000000000000000000000
(.stop 63 t09516 t09398)
(.left true 935103759765625000000000000
(.stop 63 t09527 t09858)
(.stop 63 t09528 t09858)))))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.stop 95 t09517 t09401)
(.stop 95 t09518 t09401))
(.left true 935103759765625000000000000
(.stop 63 t09519 t09401)
(.stop 63 t09520 t09401)))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 281250000000000000000000000
(.stop 95 t09905 t09404)
(.right false 463750000000000000000000000
(.stop 63 t09906 t09889)
(.stop 95 t09906 t09890)))
(.left false 281250000000000000000000000
(.stop 63 t09907 t09404)
(.right false 463750000000000000000000000
(.stop 63 t09908 t09889)
(.stop 95 t09908 t09890))))
(.left true 935103759765625000000000000
(.left false 281250000000000000000000000
(.stop 63 t09909 t09404)
(.stop 95 t09910 t09404))
(.stop 63 t09520 t09404))))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 343750000000000000000000000
(.stop 95 t09523 t09401)
(.right false 331250000000000000000000000
(.stop 63 t09524 t09402)
(.stop 95 t09524 t09403)))
(.left false 343750000000000000000000000
(.stop 95 t09525 t09401)
(.stop 95 t09526 t09401)))
(.left true 935103759765625000000000000
(.left false 343750000000000000000000000
(.stop 63 t09529 t09401)
(.stop 95 t09530 t09401))
(.stop 63 t09528 t09401)))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 343750000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09523 t09889)
(.stop 127 t09523 t09890))
(.right false 463750000000000000000000000
(.stop 95 t09524 t09889)
(.right true 76250000000000000000000000
(.stop 95 t09524 t09903)
(.stop 63 t09524 t09904))))
(.left false 343750000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09525 t09889)
(.stop 95 t09525 t09890))
(.right false 463750000000000000000000000
(.stop 95 t09526 t09889)
(.right true 76250000000000000000000000
(.stop 95 t09526 t09903)
(.stop 63 t09526 t09904)))))
(.left true 935103759765625000000000000
(.left false 343750000000000000000000000
(.right false 463750000000000000000000000
(.stop 63 t09529 t09889)
(.stop 95 t09529 t09890))
(.right false 463750000000000000000000000
(.stop 95 t09530 t09889)
(.right true 76250000000000000000000000
(.stop 95 t09530 t09903)
(.stop 47 t09530 t09904))))
(.left false 343750000000000000000000000
(.stop 63 t09911 t09404)
(.stop 95 t09912 t09404)))))))
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t09532 t09863)
(.stop 47 t09533 t09863))
(.left true 1141547851562500000000000000
(.stop 63 t09534 t09863)
(.stop 47 t09535 t09863)))
(.left false 312500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 47 t09532 t09401)
(.stop 63 t09532 t09404))
(.stop 47 t09533 t09870))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09534 t09401)
(.left true 1070318603515625000000000000
(.stop 63 t09913 t09404)
(.stop 47 t09914 t09404)))
(.stop 47 t09535 t09870)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09537 t09398)
(.stop 95 t09538 t09398))
(.left true 809547119140625000000000000
(.right false 198750000000000000000000000
(.stop 95 t09537 t09399)
(.stop 95 t09537 t09400))
(.left false 406250000000000000000000000
(.stop 95 t09549 t09858)
(.stop 95 t09550 t09858))))
(.right false 132500000000000000000000000
(.stop 95 t09915 t09398)
(.left true 935103759765625000000000000
(.left false 406250000000000000000000000
(.stop 63 t09561 t09858)
(.stop 95 t09562 t09858))
(.stop 95 t09540 t09858))))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09542 t09398)
(.left false 468750000000000000000000000
(.stop 95 t09571 t09398)
(.stop 95 t09572 t09398)))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09542 t09399)
(.left false 468750000000000000000000000
(.stop 95 t09571 t09399)
(.stop 95 t09572 t09399)))
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.stop 95 t09569 t09400)
(.stop 95 t09570 t09400))
(.left false 468750000000000000000000000
(.stop 95 t09571 t09400)
(.stop 95 t09572 t09400)))))
(.right false 132500000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t09545 t09398)
(.stop 95 t09546 t09398))
(.left true 935103759765625000000000000
(.left false 468750000000000000000000000
(.right false 198750000000000000000000000
(.stop 63 t09591 t09399)
(.stop 95 t09591 t09400))
(.right false 198750000000000000000000000
(.stop 95 t09592 t09399)
(.stop 95 t09592 t09400)))
(.left false 468750000000000000000000000
(.stop 95 t09593 t09858)
(.stop 95 t09594 t09858))))))
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 406250000000000000000000000
(.stop 95 t09547 t09402)
(.stop 95 t09548 t09402))
(.left false 406250000000000000000000000
(.stop 95 t09547 t09403)
(.stop 127 t09548 t09403)))
(.left false 406250000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09549 t09402)
(.stop 95 t09549 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09550 t09402)
(.stop 127 t09550 t09403))))
(.left true 935103759765625000000000000
(.left false 406250000000000000000000000
(.right false 331250000000000000000000000
(.stop 63 t09561 t09402)
(.stop 95 t09561 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09562 t09402)
(.stop 95 t09562 t09403)))
(.left false 406250000000000000000000000
(.stop 63 t09567 t09401)
(.stop 95 t09568 t09401))))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09547 t09916)
(.stop 63 t09547 t09917))
(.right true 76250000000000000000000000
(.stop 127 t09547 t09903)
(.stop 63 t09547 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09548 t09916)
(.stop 63 t09548 t09917))
(.right true 76250000000000000000000000
(.left true 779667053222656250000000000
(.stop 95 t09555 t09903)
(.stop 127 t09556 t09903))
(.stop 63 t09548 t09904))))
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09549 t09916)
(.stop 63 t09549 t09917))
(.right true 76250000000000000000000000
(.stop 127 t09549 t09903)
(.stop 63 t09549 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09550 t09916)
(.stop 63 t09550 t09917))
(.right true 76250000000000000000000000
(.left true 840030822753906250000000000
(.stop 159 t09918 t09903)
(.stop 127 t09919 t09903))
(.stop 63 t09550 t09904)))))
(.left true 935103759765625000000000000
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t09561 t09889)
(.right true 76250000000000000000000000
(.stop 95 t09561 t09903)
(.stop 47 t09561 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09562 t09916)
(.stop 47 t09562 t09917))
(.right true 76250000000000000000000000
(.left true 902809143066406250000000000
(.stop 127 t09565 t09903)
(.stop 95 t09566 t09903))
(.stop 63 t09562 t09904))))
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 63 t09567 t09889)
(.stop 95 t09567 t09890))
(.right false 463750000000000000000000000
(.stop 95 t09568 t09889)
(.right true 76250000000000000000000000
(.stop 95 t09568 t09903)
(.stop 47 t09568 t09904)))))))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t09569 t09402)
(.stop 127 t09570 t09402))
(.left false 468750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09569 t09880)
(.stop 63 t09569 t09881))
(.right true 76250000000000000000000000
(.stop 95 t09570 t09880)
(.stop 63 t09570 t09881))))
(.right false 331250000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t09571 t09402)
(.stop 191 t09572 t09402))
(.left false 468750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09571 t09880)
(.stop 63 t09571 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09572 t09880)
(.stop 63 t09572 t09881)))))
(.left true 935103759765625000000000000
(.left false 468750000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09591 t09402)
(.right true 76250000000000000000000000
(.stop 95 t09591 t09880)
(.stop 63 t09591 t09881)))
(.right false 331250000000000000000000000
(.stop 127 t09592 t09402)
(.right true 76250000000000000000000000
(.stop 95 t09592 t09880)
(.stop 63 t09592 t09881))))
(.left false 468750000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09593 t09402)
(.stop 95 t09593 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09594 t09402)
(.stop 127 t09594 t09403)))))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09569 t09916)
(.stop 63 t09569 t09917))
(.right true 76250000000000000000000000
(.left true 779667053222656250000000000
(.stop 127 t09575 t09903)
(.stop 127 t09576 t09903))
(.stop 63 t09569 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09570 t09916)
(.stop 63 t09570 t09917))
(.right true 76250000000000000000000000
(.left true 779667053222656250000000000
(.stop 127 t09577 t09903)
(.stop 159 t09578 t09903))
(.stop 63 t09570 t09904))))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09571 t09916)
(.stop 63 t09571 t09917))
(.right true 76250000000000000000000000
(.left true 840030822753906250000000000
(.left false 453125000000000000000000000
(.stop 127 t09581 t09903)
(.stop 127 t09582 t09903))
(.left false 453125000000000000000000000
(.stop 127 t09583 t09903)
(.stop 127 t09584 t09903)))
(.stop 63 t09571 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t09572 t09916)
(.stop 63 t09572 t09917))
(.right true 76250000000000000000000000
(.left true 840030822753906250000000000
(.left false 484375000000000000000000000
(.stop 159 t09587 t09903)
(.stop 159 t09588 t09903))
(.left false 484375000000000000000000000
(.stop 159 t09589 t09903)
(.stop 159 t09590 t09903)))
(.stop 63 t09572 t09904)))))
(.left true 935103759765625000000000000
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09591 t09916)
(.stop 63 t09591 t09917))
(.right true 76250000000000000000000000
(.left true 902809143066406250000000000
(.left false 453125000000000000000000000
(.stop 127 t09596 t09903)
(.stop 127 t09597 t09903))
(.stop 127 t09598 t09903))
(.stop 63 t09591 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09592 t09916)
(.stop 63 t09592 t09917))
(.right true 76250000000000000000000000
(.left true 902809143066406250000000000
(.left false 484375000000000000000000000
(.stop 127 t09600 t09903)
(.stop 159 t09601 t09903))
(.stop 255 t09602 t09903))
(.stop 63 t09592 t09904))))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t09593 t09889)
(.right true 76250000000000000000000000
(.stop 95 t09593 t09903)
(.stop 47 t09593 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09594 t09916)
(.stop 47 t09594 t09917))
(.right true 76250000000000000000000000
(.stop 127 t09594 t09903)
(.stop 63 t09594 t09904)))))))))
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t09609 t09398)
(.stop 63 t09609 t09858))
(.stop 47 t09610 t09863))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t09920 t09398)
(.left true 1070318603515625000000000000
(.stop 95 t09613 t09858)
(.stop 63 t09614 t09858)))
(.stop 63 t09615 t09863)))
(.left false 437500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 63 t09611 t09401)
(.stop 47 t09612 t09401))
(.left true 1070318603515625000000000000
(.left false 406250000000000000000000000
(.stop 63 t09921 t09404)
(.stop 63 t09922 t09404))
(.stop 63 t09612 t09404)))
(.stop 63 t09610 t09870))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 468750000000000000000000000
(.stop 63 t09923 t09401)
(.stop 95 t09924 t09401))
(.stop 63 t09614 t09401))
(.left true 1070318603515625000000000000
(.left false 468750000000000000000000000
(.stop 95 t09923 t09404)
(.stop 127 t09924 t09404))
(.stop 63 t09614 t09404)))
(.right false 397500000000000000000000000
(.stop 47 t09615 t09401)
(.stop 63 t09615 t09404))))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t09616 t09863)
(.stop 47 t09616 t09870))
(.stop 31 t09618 t09925))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t09619 t09863)
(.stop 47 t09619 t09870))
(.stop 31 t09620 t09925)))
(.left false 125000000000000000000000000
(.stop 31 t09621 t09925)
(.stop 31 t09622 t09925)))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t09926 t09863)
(.left false 312500000000000000000000000
(.stop 47 t09623 t09870)
(.stop 47 t09624 t09870)))
(.stop 31 t09625 t09925))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t09626 t09863)
(.stop 47 t09627 t09863))
(.left false 437500000000000000000000000
(.stop 47 t09626 t09870)
(.stop 47 t09627 t09870)))
(.stop 31 t09628 t09925)))
(.left false 375000000000000000000000000
(.stop 31 t09629 t09925)
(.stop 47 t09630 t09925))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t09631 t09925)
(.stop 23 t09632 t09925))
(.left true 3841015625000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t09633 t09925)
(.stop 23 t09634 t09925))
(.left false 375000000000000000000000000
(.stop 15 t09927 t09925)
(.stop 15 t09928 t09925))))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t09636 t09398)
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09638 t09398)
(.stop 95 t09639 t09398))
(.right false 66250000000000000000000000
(.stop 95 t09640 t09895)
(.left true 228847656250000000000000000
(.stop 95 t09641 t09896)
(.stop 95 t09642 t09896)))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09636 t09897)
(.stop 95 t09636 t09898))
(.right true 76250000000000000000000000
(.stop 95 t09636 t09411)
(.stop 95 t09636 t09412)))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09638 t09399)
(.stop 95 t09639 t09399))
(.left true 228847656250000000000000000
(.stop 95 t09638 t09400)
(.stop 95 t09639 t09400)))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09641 t09399)
(.stop 95 t09642 t09399))
(.left true 228847656250000000000000000
(.stop 95 t09641 t09400)
(.stop 95 t09642 t09400))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09636 t09413)
(.stop 127 t09636 t09414))
(.right true 76250000000000000000000000
(.stop 95 t09636 t09880)
(.left false 625000000000000000000000000
(.stop 95 t09929 t09881)
(.stop 95 t09930 t09881))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09638 t09402)
(.stop 95 t09638 t09403))
(.right false 331250000000000000000000000
(.stop 127 t09639 t09402)
(.stop 127 t09639 t09403)))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09641 t09402)
(.stop 95 t09641 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09642 t09402)
(.stop 127 t09642 t09403)))))
(.left true 132265625000000000000000000
(.left false 625000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09929 t09419)
(.stop 127 t09929 t09420))
(.right true 76250000000000000000000000
(.stop 95 t09930 t09419)
(.stop 127 t09930 t09420)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09638 t09419)
(.stop 95 t09638 t09420))
(.left true 291625976562500000000000000
(.stop 95 t09931 t09404)
(.stop 95 t09932 t09404)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09641 t09419)
(.stop 95 t09641 t09420))
(.right true 76250000000000000000000000
(.stop 95 t09642 t09419)
(.stop 127 t09642 t09420)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 159 t09643 t09895)
(.left true 446157226562500000000000000
(.stop 95 t09644 t09896)
(.stop 95 t09645 t09896)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09644 t09399)
(.stop 95 t09645 t09399))
(.left true 446157226562500000000000000
(.stop 95 t09644 t09400)
(.stop 95 t09645 t09400))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09646 t09398)
(.right false 66250000000000000000000000
(.stop 95 t09647 t09895)
(.stop 159 t09647 t09896)))
(.left true 639321289062500000000000000
(.stop 95 t09650 t09398)
(.right false 66250000000000000000000000
(.stop 127 t09651 t09895)
(.right true 76250000000000000000000000
(.stop 95 t09651 t09933)
(.stop 63 t09651 t09934)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t09646 t09399)
(.stop 95 t09646 t09400))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09647 t09897)
(.stop 63 t09647 t09898))
(.right true 76250000000000000000000000
(.stop 127 t09647 t09411)
(.stop 95 t09647 t09412))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t09650 t09399)
(.stop 95 t09650 t09400))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09651 t09897)
(.stop 95 t09651 t09898))
(.right true 76250000000000000000000000
(.stop 127 t09651 t09411)
(.stop 95 t09651 t09412)))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t09660 t09895)
(.stop 159 t09660 t09896))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09660 t09897)
(.stop 95 t09660 t09898))
(.left true 446157226562500000000000000
(.stop 95 t09661 t09400)
(.stop 95 t09662 t09400))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t09663 t09895)
(.left false 687500000000000000000000000
(.stop 95 t09666 t09896)
(.stop 95 t09667 t09896)))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t09664 t09895)
(.stop 191 t09664 t09896))
(.right false 66250000000000000000000000
(.stop 95 t09665 t09895)
(.stop 127 t09665 t09896))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t09666 t09399)
(.stop 95 t09667 t09399))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09664 t09897)
(.stop 95 t09664 t09898))
(.right true 76250000000000000000000000
(.stop 95 t09665 t09897)
(.stop 95 t09665 t09898))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t09666 t09400)
(.stop 95 t09667 t09400))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09664 t09411)
(.stop 95 t09664 t09412))
(.right true 76250000000000000000000000
(.stop 127 t09665 t09411)
(.stop 95 t09665 t09412))))))))
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09644 t09401)
(.left false 562500000000000000000000000
(.stop 95 t09654 t09401)
(.stop 95 t09655 t09401)))
(.left true 446157226562500000000000000
(.stop 95 t09644 t09404)
(.left false 562500000000000000000000000
(.stop 95 t09654 t09404)
(.stop 95 t09655 t09404))))
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t09646 t09402)
(.stop 127 t09646 t09403))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t09647 t09413)
(.stop 95 t09647 t09414))
(.left true 693648681640625000000000000
(.stop 127 t09648 t09403)
(.right true 76250000000000000000000000
(.stop 127 t09649 t09880)
(.stop 95 t09649 t09881)))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t09650 t09402)
(.stop 127 t09650 t09403))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09651 t09413)
(.stop 95 t09651 t09414))
(.right true 76250000000000000000000000
(.stop 255 t09651 t09880)
(.stop 95 t09651 t09881)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t09646 t09419)
(.stop 95 t09646 t09420))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 127 t09648 t09419)
(.stop 95 t09648 t09420))
(.right true 76250000000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t09656 t09419)
(.stop 127 t09657 t09419))
(.stop 95 t09649 t09420))))
(.left true 639321289062500000000000000
(.stop 191 t09650 t09404)
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t09658 t09419)
(.stop 191 t09659 t09419))
(.stop 127 t09651 t09420))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09661 t09402)
(.stop 95 t09662 t09402))
(.left true 446157226562500000000000000
(.stop 95 t09661 t09403)
(.stop 95 t09662 t09403)))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t09666 t09402)
(.stop 95 t09667 t09402))
(.left false 687500000000000000000000000
(.stop 95 t09666 t09403)
(.stop 95 t09667 t09403)))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09664 t09413)
(.stop 95 t09664 t09414))
(.right true 76250000000000000000000000
(.stop 159 t09664 t09880)
(.stop 95 t09664 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09665 t09413)
(.stop 95 t09665 t09414))
(.right true 76250000000000000000000000
(.stop 127 t09665 t09880)
(.stop 95 t09665 t09881))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09661 t09404)
(.stop 127 t09662 t09404))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 159 t09666 t09404)
(.stop 127 t09667 t09404))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t09668 t09419)
(.stop 159 t09669 t09419))
(.stop 127 t09664 t09420))
(.right true 76250000000000000000000000
(.stop 159 t09665 t09419)
(.stop 95 t09665 t09420))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 562500000000000000000000000
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09670 t09895)
(.stop 95 t09671 t09895))
(.left true 809547119140625000000000000
(.stop 95 t09670 t09896)
(.stop 191 t09671 t09896)))
(.left true 935103759765625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09678 t09398)
(.stop 95 t09679 t09398))
(.left false 531250000000000000000000000
(.stop 95 t09680 t09398)
(.stop 95 t09681 t09398))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 95 t09670 t09897)
(.stop 63 t09670 t09898))
(.left false 531250000000000000000000000
(.stop 95 t09674 t09399)
(.stop 127 t09675 t09399)))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 127 t09670 t09411)
(.stop 63 t09670 t09412))
(.left false 531250000000000000000000000
(.stop 127 t09674 t09400)
(.stop 159 t09675 t09400))))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09678 t09399)
(.stop 95 t09679 t09399))
(.left false 531250000000000000000000000
(.stop 95 t09680 t09399)
(.stop 95 t09681 t09399)))
(.left true 935103759765625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09678 t09400)
(.stop 127 t09679 t09400))
(.left false 531250000000000000000000000
(.stop 95 t09680 t09400)
(.stop 95 t09681 t09400))))))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09682 t09895)
(.stop 127 t09683 t09895))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09682 t09933)
(.stop 95 t09683 t09933))
(.stop 63 t09935 t09934)))
(.left true 935103759765625000000000000
(.right false 66250000000000000000000000
(.stop 127 t09686 t09895)
(.left false 593750000000000000000000000
(.stop 95 t09688 t09896)
(.stop 95 t09689 t09896)))
(.left false 593750000000000000000000000
(.stop 95 t09690 t09398)
(.stop 127 t09691 t09398))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09682 t09897)
(.stop 127 t09683 t09897))
(.stop 63 t09935 t09898))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09682 t09411)
(.stop 159 t09683 t09411))
(.stop 95 t09935 t09412)))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.left false 593750000000000000000000000
(.stop 127 t09688 t09399)
(.stop 127 t09689 t09399))
(.left false 593750000000000000000000000
(.stop 95 t09690 t09399)
(.stop 95 t09691 t09399)))
(.left true 935103759765625000000000000
(.left false 593750000000000000000000000
(.stop 159 t09688 t09400)
(.stop 255 t09689 t09400))
(.left false 593750000000000000000000000
(.stop 127 t09690 t09400)
(.stop 127 t09691 t09400)))))))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t09725 t09398)
(.stop 63 t09726 t09398))
(.left true 1070318603515625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09732 t09858)
(.stop 95 t09733 t09858))
(.stop 63 t09726 t09858)))
(.stop 63 t09727 t09863))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 593750000000000000000000000
(.stop 95 t09734 t09398)
(.stop 95 t09735 t09398))
(.stop 63 t09730 t09398))
(.left true 1070318603515625000000000000
(.right false 198750000000000000000000000
(.stop 127 t09729 t09399)
(.stop 127 t09729 t09400))
(.stop 95 t09730 t09858)))
(.right false 132500000000000000000000000
(.stop 63 t09731 t09398)
(.stop 63 t09731 t09858)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 159 t09670 t09413)
(.stop 63 t09670 t09414))
(.left false 531250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09674 t09413)
(.stop 63 t09674 t09414))
(.right true 76250000000000000000000000
(.stop 127 t09675 t09413)
(.stop 63 t09675 t09414))))
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09672 t09880)
(.stop 63 t09672 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09673 t09880)
(.stop 63 t09673 t09881)))
(.left false 531250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09674 t09880)
(.stop 63 t09674 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09675 t09880)
(.stop 63 t09675 t09881)))))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 531250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09678 t09413)
(.stop 63 t09678 t09414))
(.right true 76250000000000000000000000
(.stop 95 t09679 t09413)
(.stop 63 t09679 t09414)))
(.left false 531250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09678 t09880)
(.stop 63 t09678 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09679 t09880)
(.stop 63 t09679 t09881))))
(.left false 531250000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09680 t09402)
(.right true 76250000000000000000000000
(.stop 95 t09680 t09880)
(.stop 47 t09680 t09881)))
(.right false 331250000000000000000000000
(.stop 127 t09681 t09402)
(.right true 76250000000000000000000000
(.stop 95 t09681 t09880)
(.stop 63 t09681 t09881))))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 159 t09682 t09413)
(.stop 63 t09682 t09414))
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t09684 t09413)
(.stop 127 t09685 t09413))
(.stop 63 t09683 t09414)))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 191 t09682 t09880)
(.stop 95 t09682 t09881))
(.left false 593750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09684 t09880)
(.stop 63 t09684 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09685 t09880)
(.stop 63 t09685 t09881)))))
(.left true 935103759765625000000000000
(.right false 331250000000000000000000000
(.left false 593750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09688 t09413)
(.stop 63 t09688 t09414))
(.right true 76250000000000000000000000
(.stop 127 t09689 t09413)
(.stop 63 t09689 t09414)))
(.left false 593750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09688 t09880)
(.stop 63 t09688 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09689 t09880)
(.stop 63 t09689 t09881))))
(.right false 331250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t09690 t09402)
(.right true 76250000000000000000000000
(.stop 95 t09691 t09413)
(.stop 63 t09691 t09414)))
(.left false 593750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09690 t09880)
(.stop 63 t09690 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09691 t09880)
(.stop 63 t09691 t09881)))))))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09672 t09916)
(.stop 63 t09672 t09917))
(.right true 76250000000000000000000000
(.left true 779667053222656250000000000
(.stop 127 t09936 t09903)
(.stop 159 t09937 t09903))
(.stop 63 t09672 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09673 t09916)
(.stop 63 t09673 t09917))
(.right true 76250000000000000000000000
(.stop 191 t09673 t09903)
(.stop 63 t09673 t09904))))
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.left true 840030822753906250000000000
(.stop 127 t09693 t09916)
(.stop 127 t09938 t09916))
(.stop 63 t09674 t09917))
(.right true 76250000000000000000000000
(.left true 840030822753906250000000000
(.left false 515625000000000000000000000
(.stop 159 t09939 t09903)
(.stop 159 t09940 t09903))
(.left false 515625000000000000000000000
(.stop 159 t09694 t09903)
(.stop 159 t09695 t09903)))
(.stop 63 t09674 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 319 t09675 t09916)
(.stop 63 t09675 t09917))
(.right true 76250000000000000000000000
(.left true 840030822753906250000000000
(.stop 191 t09696 t09903)
(.left false 546875000000000000000000000
(.stop 159 t09697 t09903)
(.stop 159 t09698 t09903)))
(.stop 63 t09675 t09904)))))
(.left true 935103759765625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t09678 t09916)
(.stop 63 t09678 t09917))
(.right true 76250000000000000000000000
(.left true 902809143066406250000000000
(.left false 515625000000000000000000000
(.stop 159 t09700 t09903)
(.stop 159 t09701 t09903))
(.left false 515625000000000000000000000
(.stop 127 t09703 t09903)
(.stop 127 t09704 t09903)))
(.stop 63 t09678 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t09679 t09916)
(.stop 63 t09679 t09917))
(.right true 76250000000000000000000000
(.left true 902809143066406250000000000
(.left false 546875000000000000000000000
(.stop 159 t09706 t09903)
(.stop 159 t09707 t09903))
(.left false 546875000000000000000000000
(.stop 127 t09941 t09903)
(.stop 127 t09942 t09903)))
(.stop 63 t09679 t09904))))
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09680 t09916)
(.stop 63 t09680 t09917))
(.right true 76250000000000000000000000
(.left true 968002014160156250000000000
(.stop 127 t09709 t09903)
(.stop 95 t09710 t09903))
(.stop 63 t09680 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09681 t09916)
(.stop 63 t09681 t09917))
(.right true 76250000000000000000000000
(.left true 968002014160156250000000000
(.stop 127 t09711 t09903)
(.stop 95 t09712 t09903))
(.stop 63 t09681 t09904))))))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.stop 319 t09713 t09419)
(.stop 159 t09714 t09419))
(.stop 95 t09682 t09420))
(.left false 593750000000000000000000000
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t09684 t09916)
(.left true 840030822753906250000000000
(.stop 159 t09715 t09903)
(.stop 191 t09716 t09903)))
(.stop 95 t09684 t09420))
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t09685 t09916)
(.stop 255 t09685 t09903))
(.stop 95 t09685 t09420))))
(.left true 935103759765625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09688 t09916)
(.stop 63 t09688 t09917))
(.right true 76250000000000000000000000
(.left true 902809143066406250000000000
(.stop 191 t09717 t09903)
(.stop 191 t09718 t09903))
(.stop 63 t09688 t09904)))
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t09689 t09916)
(.stop 191 t09689 t09903))
(.stop 63 t09689 t09420)))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09690 t09916)
(.stop 63 t09690 t09917))
(.right true 76250000000000000000000000
(.stop 319 t09690 t09903)
(.stop 63 t09690 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09691 t09916)
(.stop 63 t09691 t09917))
(.right true 76250000000000000000000000
(.stop 159 t09691 t09903)
(.stop 63 t09691 t09904))))))))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 531250000000000000000000000
(.stop 95 t09732 t09401)
(.stop 255 t09733 t09401))
(.stop 95 t09726 t09401))
(.left true 1070318603515625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09732 t09889)
(.stop 95 t09732 t09890))
(.right false 463750000000000000000000000
(.stop 95 t09733 t09889)
(.stop 127 t09733 t09890)))
(.stop 95 t09726 t09404)))
(.right false 397500000000000000000000000
(.stop 63 t09727 t09401)
(.stop 63 t09727 t09404)))
(.right false 397500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.left false 593750000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09734 t09402)
(.stop 95 t09734 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09735 t09402)
(.stop 95 t09735 t09403)))
(.stop 127 t09730 t09401))
(.stop 63 t09731 t09401))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t09734 t09889)
(.stop 127 t09734 t09890))
(.right false 463750000000000000000000000
(.stop 127 t09735 t09889)
(.stop 127 t09735 t09890)))
(.stop 127 t09730 t09404))
(.stop 95 t09731 t09404))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09943 t09944)
(.stop 63 t09943 t09945))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09736 t09933)
(.stop 95 t09737 t09933))
(.stop 63 t09943 t09934)))
(.right false 66250000000000000000000000
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.stop 95 t09740 t09895)
(.stop 95 t09741 t09895))
(.stop 127 t09739 t09895))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t09738 t09933)
(.stop 63 t09738 t09934))
(.left false 656250000000000000000000000
(.stop 95 t09742 t09896)
(.stop 95 t09743 t09896)))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09946 t09944)
(.stop 63 t09946 t09945))
(.right true 76250000000000000000000000
(.stop 159 t09946 t09933)
(.stop 95 t09946 t09934)))
(.right false 66250000000000000000000000
(.left true 935103759765625000000000000
(.stop 191 t09746 t09895)
(.stop 127 t09747 t09895))
(.right true 76250000000000000000000000
(.stop 255 t09947 t09933)
(.stop 63 t09947 t09934)))))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09736 t09897)
(.stop 127 t09737 t09897))
(.stop 95 t09943 t09898))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09736 t09411)
(.stop 159 t09737 t09411))
(.stop 95 t09943 t09412)))
(.right false 198750000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t09738 t09897)
(.stop 63 t09738 t09898))
(.left false 656250000000000000000000000
(.stop 127 t09742 t09399)
(.stop 127 t09743 t09399)))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 159 t09738 t09411)
(.stop 63 t09738 t09412))
(.left false 656250000000000000000000000
(.stop 127 t09742 t09400)
(.stop 127 t09743 t09400)))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t09744 t09897)
(.stop 127 t09745 t09897))
(.stop 95 t09946 t09898))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09744 t09411)
(.stop 127 t09745 t09411))
(.stop 95 t09946 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t09746 t09897)
(.stop 127 t09747 t09897))
(.stop 63 t09947 t09898))
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t09746 t09411)
(.stop 127 t09747 t09411))
(.stop 63 t09947 t09412))))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.left false 656250000000000000000000000
(.stop 95 t09764 t09398)
(.stop 95 t09765 t09398))
(.stop 95 t09757 t09398))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 656250000000000000000000000
(.stop 95 t09764 t09399)
(.stop 95 t09765 t09399))
(.stop 95 t09757 t09399))
(.left true 1070318603515625000000000000
(.left false 656250000000000000000000000
(.stop 95 t09764 t09400)
(.stop 95 t09765 t09400))
(.stop 95 t09757 t09400))))
(.right false 132500000000000000000000000
(.stop 63 t09758 t09398)
(.stop 95 t09758 t09858)))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.left true 1070318603515625000000000000
(.right false 66250000000000000000000000
(.stop 127 t09759 t09895)
(.stop 159 t09759 t09896))
(.stop 95 t09760 t09398))
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.left false 718750000000000000000000000
(.stop 95 t09761 t09399)
(.stop 95 t09762 t09399))
(.stop 95 t09760 t09399))
(.left true 1070318603515625000000000000
(.left false 718750000000000000000000000
(.stop 95 t09761 t09400)
(.stop 95 t09762 t09400))
(.stop 95 t09760 t09400))))
(.right false 132500000000000000000000000
(.stop 95 t09763 t09398)
(.stop 127 t09763 t09858)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09736 t09413)
(.stop 191 t09737 t09413))
(.stop 95 t09943 t09414))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 159 t09736 t09880)
(.stop 95 t09736 t09881))
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t09750 t09880)
(.stop 127 t09751 t09880))
(.stop 95 t09737 t09881))))
(.right false 331250000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t09740 t09413)
(.stop 127 t09741 t09413))
(.stop 63 t09738 t09414))
(.left false 656250000000000000000000000
(.stop 191 t09742 t09402)
(.stop 159 t09743 t09402)))
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09740 t09880)
(.stop 63 t09740 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09741 t09880)
(.stop 63 t09741 t09881)))
(.left false 656250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09742 t09880)
(.stop 63 t09742 t09881))
(.stop 191 t09743 t09403)))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09744 t09413)
(.stop 159 t09745 t09413))
(.stop 95 t09946 t09414))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09744 t09880)
(.stop 159 t09745 t09880))
(.stop 95 t09946 t09881)))
(.right false 331250000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 159 t09746 t09413)
(.stop 63 t09746 t09414))
(.right true 76250000000000000000000000
(.stop 159 t09747 t09413)
(.stop 63 t09747 t09414)))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 191 t09746 t09880)
(.stop 95 t09746 t09881))
(.left false 718750000000000000000000000
(.stop 159 t09748 t09403)
(.stop 127 t09749 t09403))))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t09752 t09419)
(.stop 127 t09753 t09419))
(.stop 95 t09736 t09420))
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t09750 t09419)
(.stop 159 t09751 t09419))
(.stop 95 t09737 t09420)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t09744 t09419)
(.left false 718750000000000000000000000
(.stop 159 t09948 t09419)
(.stop 127 t09949 t09419)))
(.stop 127 t09946 t09420)))
(.left false 687500000000000000000000000
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t09740 t09916)
(.stop 159 t09740 t09903))
(.stop 63 t09740 t09420))
(.right true 76250000000000000000000000
(.stop 191 t09741 t09419)
(.stop 63 t09741 t09420)))
(.left false 656250000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t09742 t09419)
(.stop 63 t09742 t09420))
(.right true 76250000000000000000000000
(.stop 159 t09743 t09419)
(.stop 63 t09743 t09420))))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t09754 t09419)
(.stop 127 t09755 t09419))
(.stop 95 t09746 t09420))
(.left false 718750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09748 t09419)
(.stop 63 t09748 t09420))
(.right true 76250000000000000000000000
(.stop 127 t09749 t09419)
(.stop 63 t09749 t09420)))))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right false 331250000000000000000000000
(.left false 656250000000000000000000000
(.stop 95 t09764 t09402)
(.stop 127 t09765 t09402))
(.left false 656250000000000000000000000
(.stop 127 t09764 t09403)
(.stop 127 t09765 t09403)))
(.left false 656250000000000000000000000
(.stop 95 t09950 t09401)
(.stop 95 t09951 t09401)))
(.stop 95 t09758 t09401))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.right false 331250000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t09761 t09402)
(.stop 127 t09762 t09402))
(.left false 718750000000000000000000000
(.stop 127 t09761 t09403)
(.stop 127 t09762 t09403)))
(.left false 718750000000000000000000000
(.stop 95 t09952 t09401)
(.stop 95 t09953 t09401)))
(.stop 127 t09763 t09401)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t09764 t09889)
(.stop 127 t09764 t09890))
(.right true 76250000000000000000000000
(.stop 127 t09765 t09419)
(.stop 63 t09765 t09420)))
(.left false 656250000000000000000000000
(.stop 95 t09950 t09404)
(.stop 95 t09951 t09404)))
(.stop 95 t09758 t09404))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.left false 718750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09761 t09419)
(.stop 63 t09761 t09420))
(.stop 159 t09762 t09404))
(.left false 718750000000000000000000000
(.stop 95 t09952 t09404)
(.stop 95 t09953 t09404)))
(.stop 127 t09763 t09404)))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t09766 t09398)
(.left false 875000000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t09767 t09895)
(.stop 127 t09767 t09896))
(.right false 66250000000000000000000000
(.stop 95 t09768 t09895)
(.stop 95 t09768 t09896))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t09766 t09399)
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09767 t09897)
(.stop 95 t09767 t09898))
(.right true 76250000000000000000000000
(.stop 95 t09768 t09897)
(.stop 95 t09768 t09898))))
(.left true 132265625000000000000000000
(.stop 95 t09766 t09400)
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t09769 t09400)
(.stop 95 t09770 t09400))
(.right true 76250000000000000000000000
(.stop 95 t09768 t09411)
(.stop 95 t09768 t09412))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09766 t09413)
(.stop 95 t09766 t09414))
(.right true 76250000000000000000000000
(.stop 95 t09766 t09880)
(.stop 95 t09766 t09881)))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09771 t09413)
(.stop 127 t09771 t09414))
(.right true 76250000000000000000000000
(.stop 95 t09771 t09880)
(.stop 127 t09771 t09881)))
(.left false 875000000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t09770 t09402)
(.stop 95 t09770 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09772 t09402)
(.stop 95 t09772 t09403)))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09766 t09419)
(.right true 102812500000000000000000000
(.stop 95 t09766 t09954)
(.stop 95 t09766 t09955)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09771 t09419)
(.left false 875000000000000000000000000
(.stop 95 t09769 t09420)
(.stop 95 t09956 t09420)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09770 t09419)
(.stop 95 t09770 t09420))
(.stop 127 t09772 t09404))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t09773 t09895)
(.stop 95 t09773 t09896))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09774 t09895)
(.left false 812500000000000000000000000
(.stop 95 t09775 t09895)
(.stop 95 t09776 t09895)))
(.left true 639321289062500000000000000
(.stop 95 t09774 t09896)
(.left false 812500000000000000000000000
(.stop 95 t09775 t09896)
(.stop 95 t09776 t09896)))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.stop 127 t09773 t09399)
(.right true 76250000000000000000000000
(.stop 95 t09773 t09411)
(.stop 95 t09773 t09412)))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t09774 t09399)
(.left false 812500000000000000000000000
(.stop 127 t09775 t09399)
(.stop 95 t09776 t09399)))
(.left true 639321289062500000000000000
(.stop 127 t09774 t09400)
(.left false 812500000000000000000000000
(.stop 127 t09775 t09400)
(.stop 127 t09776 t09400))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.stop 95 t09777 t09398)
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t09778 t09895)
(.stop 95 t09779 t09895))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09957 t09896)
(.stop 95 t09781 t09896))
(.stop 127 t09779 t09896))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t09777 t09399)
(.stop 95 t09777 t09400))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09780 t09897)
(.stop 127 t09783 t09897))
(.left false 937500000000000000000000000
(.stop 95 t09778 t09898)
(.stop 95 t09779 t09898)))
(.left true 639321289062500000000000000
(.stop 95 t09780 t09400)
(.left false 937500000000000000000000000
(.stop 95 t09781 t09400)
(.stop 95 t09782 t09400)))))))
(.left false 875000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09773 t09413)
(.stop 95 t09773 t09414))
(.left true 446157226562500000000000000
(.stop 95 t09958 t09403)
(.stop 95 t09959 t09403)))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t09774 t09402)
(.stop 159 t09774 t09403))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t09775 t09402)
(.stop 159 t09775 t09403))
(.right false 331250000000000000000000000
(.stop 127 t09776 t09402)
(.stop 127 t09776 t09403)))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09958 t09404)
(.stop 95 t09959 t09404))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t09960 t09404)
(.stop 95 t09961 t09404))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09775 t09419)
(.stop 95 t09775 t09420))
(.stop 191 t09776 t09404)))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.stop 127 t09777 t09402)
(.stop 127 t09777 t09403))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t09780 t09402)
(.left false 937500000000000000000000000
(.stop 95 t09781 t09402)
(.stop 95 t09782 t09402)))
(.left true 639321289062500000000000000
(.stop 95 t09780 t09403)
(.left false 937500000000000000000000000
(.stop 95 t09781 t09403)
(.stop 95 t09782 t09403)))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.stop 95 t09962 t09404)
(.stop 95 t09963 t09404))
(.left true 639321289062500000000000000
(.stop 127 t09780 t09404)
(.left false 937500000000000000000000000
(.stop 127 t09781 t09404)
(.stop 95 t09782 t09404)))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09784 t09944)
(.stop 95 t09784 t09945))
(.right true 76250000000000000000000000
(.stop 127 t09784 t09933)
(.stop 95 t09784 t09934)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09964 t09944)
(.stop 63 t09964 t09945))
(.right true 76250000000000000000000000
(.stop 127 t09964 t09933)
(.stop 63 t09964 t09934))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t09789 t09895)
(.right true 76250000000000000000000000
(.stop 95 t09789 t09933)
(.stop 95 t09789 t09934)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09790 t09944)
(.stop 63 t09790 t09945))
(.right true 76250000000000000000000000
(.stop 127 t09790 t09933)
(.stop 63 t09790 t09934)))))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09784 t09897)
(.stop 95 t09784 t09898))
(.right true 76250000000000000000000000
(.stop 159 t09784 t09411)
(.stop 95 t09784 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t09964 t09897)
(.stop 63 t09964 t09898))
(.right true 76250000000000000000000000
(.stop 255 t09964 t09411)
(.stop 95 t09964 t09412))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09789 t09897)
(.stop 95 t09789 t09898))
(.right true 76250000000000000000000000
(.stop 127 t09789 t09411)
(.stop 95 t09789 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09790 t09897)
(.stop 63 t09790 t09898))
(.right true 76250000000000000000000000
(.stop 159 t09790 t09411)
(.stop 95 t09790 t09412))))))
(.left false 812500000000000000000000000
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t09796 t09895)
(.stop 95 t09797 t09895))
(.left true 1070318603515625000000000000
(.stop 127 t09796 t09896)
(.stop 95 t09797 t09896)))
(.stop 95 t09798 t09398))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 95 t09796 t09897)
(.stop 63 t09796 t09898))
(.stop 95 t09797 t09399))
(.left true 1070318603515625000000000000
(.right true 76250000000000000000000000
(.stop 127 t09796 t09411)
(.stop 63 t09796 t09412))
(.stop 127 t09797 t09400)))
(.right false 198750000000000000000000000
(.stop 95 t09798 t09399)
(.stop 95 t09798 t09400))))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 95 t09800 t09895)
(.stop 95 t09801 t09895))
(.right true 76250000000000000000000000
(.stop 127 t09799 t09933)
(.stop 63 t09799 t09934)))
(.stop 127 t09802 t09398))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09799 t09897)
(.stop 63 t09799 t09898))
(.right true 76250000000000000000000000
(.stop 127 t09799 t09411)
(.stop 63 t09799 t09412)))
(.right false 198750000000000000000000000
(.stop 95 t09802 t09399)
(.stop 95 t09802 t09400))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09784 t09413)
(.stop 95 t09784 t09414))
(.right true 76250000000000000000000000
(.stop 191 t09784 t09880)
(.stop 95 t09784 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09789 t09413)
(.stop 95 t09789 t09414))
(.right true 76250000000000000000000000
(.stop 159 t09789 t09880)
(.stop 95 t09789 t09881))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t09787 t09413)
(.stop 127 t09788 t09413))
(.stop 95 t09964 t09414))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t09787 t09880)
(.stop 95 t09787 t09881))
(.right true 76250000000000000000000000
(.stop 127 t09788 t09880)
(.stop 63 t09788 t09881))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09790 t09413)
(.stop 95 t09790 t09414))
(.right true 76250000000000000000000000
(.stop 159 t09790 t09880)
(.stop 95 t09790 t09881)))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t09785 t09419)
(.stop 159 t09786 t09419))
(.stop 95 t09784 t09420))
(.right true 76250000000000000000000000
(.stop 191 t09789 t09419)
(.stop 95 t09789 t09420)))
(.left false 812500000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 159 t09787 t09419)
(.stop 95 t09787 t09420))
(.right true 76250000000000000000000000
(.stop 159 t09788 t09419)
(.stop 95 t09788 t09420)))
(.right true 76250000000000000000000000
(.stop 319 t09790 t09419)
(.stop 95 t09790 t09420)))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 191 t09796 t09402)
(.stop 127 t09797 t09402))
(.left true 1070318603515625000000000000
(.stop 191 t09796 t09403)
(.stop 127 t09797 t09403)))
(.left true 1215191650390625000000000000
(.stop 95 t09965 t09401)
(.stop 63 t09966 t09401)))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.left true 1070318603515625000000000000
(.stop 127 t09800 t09402)
(.stop 127 t09801 t09402))
(.left true 1070318603515625000000000000
(.stop 127 t09800 t09403)
(.stop 127 t09801 t09403)))
(.left true 1215191650390625000000000000
(.stop 95 t09967 t09401)
(.stop 63 t09968 t09401))))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.left false 781250000000000000000000000
(.stop 159 t09803 t09404)
(.stop 127 t09804 t09404))
(.stop 159 t09797 t09404))
(.stop 127 t09798 t09404))
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.left false 843750000000000000000000000
(.stop 127 t09969 t09404)
(.stop 127 t09970 t09404))
(.stop 127 t09801 t09404))
(.stop 127 t09802 t09404))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t09805 t09895)
(.stop 127 t09805 t09896))
(.right false 66250000000000000000000000
(.stop 127 t09806 t09895)
(.right true 76250000000000000000000000
(.stop 95 t09806 t09933)
(.stop 63 t09806 t09934))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t09807 t09895)
(.stop 95 t09807 t09896))
(.right false 66250000000000000000000000
(.stop 127 t09808 t09895)
(.stop 127 t09808 t09896))))
(.left false 937500000000000000000000000
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t09805 t09897)
(.stop 95 t09805 t09898))
(.right true 76250000000000000000000000
(.stop 127 t09806 t09897)
(.stop 63 t09806 t09898)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t09805 t09411)
(.stop 95 t09805 t09412))
(.right true 76250000000000000000000000
(.stop 127 t09806 t09411)
(.stop 95 t09806 t09412))))
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t09807 t09399)
(.right true 76250000000000000000000000
(.stop 95 t09808 t09897)
(.stop 63 t09808 t09898)))
(.left true 871118164062500000000000000
(.stop 127 t09807 t09400)
(.stop 191 t09808 t09400)))))
(.left false 937500000000000000000000000
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.stop 127 t09809 t09895)
(.stop 159 t09809 t09896))
(.stop 127 t09810 t09398))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09809 t09897)
(.stop 63 t09809 t09898))
(.right true 76250000000000000000000000
(.stop 127 t09809 t09411)
(.stop 63 t09809 t09412)))
(.right false 198750000000000000000000000
(.stop 95 t09810 t09399)
(.stop 95 t09810 t09400))))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t09811 t09895)
(.stop 95 t09811 t09896))
(.stop 127 t09812 t09398))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.stop 127 t09811 t09399)
(.stop 127 t09811 t09400))
(.right false 198750000000000000000000000
(.stop 95 t09812 t09399)
(.stop 95 t09812 t09400))))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 159 t09805 t09402)
(.stop 159 t09805 t09403))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09806 t09413)
(.stop 95 t09806 t09414))
(.right true 76250000000000000000000000
(.stop 127 t09806 t09880)
(.stop 95 t09806 t09881))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t09807 t09402)
(.stop 127 t09807 t09403))
(.right false 331250000000000000000000000
(.stop 159 t09808 t09402)
(.stop 159 t09808 t09403))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09805 t09419)
(.stop 95 t09805 t09420))
(.right true 76250000000000000000000000
(.stop 127 t09807 t09419)
(.stop 95 t09807 t09420)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t09806 t09419)
(.stop 95 t09806 t09420))
(.right true 76250000000000000000000000
(.stop 127 t09808 t09419)
(.stop 95 t09808 t09420)))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 159 t09809 t09402)
(.stop 159 t09809 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09810 t09402)
(.stop 95 t09810 t09403)))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t09811 t09402)
(.stop 127 t09811 t09403))
(.right false 331250000000000000000000000
(.stop 95 t09812 t09402)
(.stop 95 t09812 t09403))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.left true 1070318603515625000000000000
(.stop 159 t09813 t09404)
(.stop 127 t09814 t09404))
(.stop 127 t09810 t09404))
(.left true 1141547851562500000000000000
(.stop 191 t09811 t09404)
(.stop 127 t09812 t09404))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t09971 t09863)
(.stop 63 t09972 t09863))
(.left false 562500000000000000000000000
(.stop 95 t09971 t09870)
(.left true 1450610351562500000000000000
(.stop 47 t09817 t09870)
(.stop 47 t09818 t09870))))
(.stop 47 t09819 t09925))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 47 t09820 t09863)
(.stop 47 t09821 t09863))
(.left true 1450610351562500000000000000
(.stop 63 t09823 t09863)
(.stop 47 t09824 t09863)))
(.left false 687500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09820 t09870)
(.stop 47 t09821 t09870))
(.left true 1450610351562500000000000000
(.stop 63 t09823 t09870)
(.stop 47 t09824 t09870))))
(.right false 265000000000000000000000000
(.stop 47 t09825 t09863)
(.stop 47 t09825 t09870))))
(.left false 625000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 23 t09826 t09925)
(.stop 23 t09827 t09925))
(.left true 2392285156250000000000000000
(.stop 31 t09828 t09925)
(.stop 23 t09829 t09925))))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t09830 t09925)
(.stop 23 t09831 t09925))
(.left false 625000000000000000000000000
(.stop 15 t09832 t09925)
(.stop 15 t09833 t09925))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09834 t09863)
(.stop 47 t09835 t09863))
(.left true 1450610351562500000000000000
(.stop 63 t09836 t09863)
(.stop 47 t09837 t09863)))
(.left false 812500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 127 t09834 t09870)
(.stop 47 t09835 t09870))
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09836 t09401)
(.stop 63 t09836 t09404))
(.stop 47 t09837 t09870))))
(.left false 812500000000000000000000000
(.stop 47 t09838 t09925)
(.right false 265000000000000000000000000
(.stop 47 t09839 t09863)
(.stop 47 t09839 t09870))))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 127 t09840 t09863)
(.stop 47 t09841 t09863))
(.left true 1450610351562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t09842 t09398)
(.stop 63 t09842 t09858))
(.stop 47 t09843 t09863)))
(.left false 937500000000000000000000000
(.left true 1450610351562500000000000000
(.right false 397500000000000000000000000
(.stop 63 t09840 t09401)
(.stop 63 t09840 t09404))
(.stop 47 t09841 t09870))
(.right false 397500000000000000000000000
(.left true 1450610351562500000000000000
(.stop 63 t09842 t09401)
(.stop 47 t09843 t09401))
(.left true 1450610351562500000000000000
(.stop 63 t09842 t09404)
(.stop 47 t09843 t09404)))))
(.left false 937500000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t09844 t09863)
(.stop 47 t09844 t09870))
(.right false 265000000000000000000000000
(.stop 47 t09845 t09863)
(.stop 47 t09845 t09870)))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 31 t09846 t09925)
(.stop 23 t09847 t09925))
(.left true 2392285156250000000000000000
(.left false 937500000000000000000000000
(.stop 31 t09973 t09925)
(.stop 31 t09974 t09925))
(.stop 31 t09849 t09925))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t09850 t09925)
(.stop 15 t09851 t09925))
(.left true 4401191406250000000000000000
(.stop 15 t09852 t09925)
(.stop 11 t09853 t09925)))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 23 t09854 t09925)
(.stop 15 t09855 t09925))
(.left true 4401191406250000000000000000
(.stop 15 t09856 t09925)
(.stop 15 t09857 t09925))))))))

theorem tree00_ok : Route.test 92 359 60945260046972 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R023
