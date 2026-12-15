import Subthree.CheckedTree
import Subthree.Sides.Part339
import Subthree.Sides.Part340
import Subthree.Sides.Part341
import Subthree.Sides.Part342
import Subthree.Sides.Part343
import Subthree.Sides.Part344
import Subthree.Sides.Part345
import Subthree.Sides.Part346
import Subthree.Sides.Part347
import Subthree.Sides.Part348
import Subthree.Sides.Part349

/-! All 5049 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R054
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,14,14,0,90049343,63366600622210⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,0⟩
def gy : Grid := ⟨280,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,285000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,285000000000000000000000000,0,340000000000000000000000000,0,825000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,825000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t27416 : Card gx false := ⟨Group339.side27416,Group339.side27416_sound⟩
def t27417 : Card gy true := ⟨Group339.side27417,Group339.side27417_sound⟩
def t27418 : Card gx false := ⟨Group339.side27418,Group339.side27418_sound⟩
def t27419 : Card gy true := ⟨Group339.side27419,Group339.side27419_sound⟩
def t27420 : Card gx false := ⟨Group339.side27420,Group339.side27420_sound⟩
def t27421 : Card gx false := ⟨Group339.side27421,Group339.side27421_sound⟩
def t27422 : Card gy true := ⟨Group339.side27422,Group339.side27422_sound⟩
def t27423 : Card gy true := ⟨Group339.side27423,Group339.side27423_sound⟩
def t27424 : Card gx false := ⟨Group339.side27424,Group339.side27424_sound⟩
def t27425 : Card gx false := ⟨Group339.side27425,Group339.side27425_sound⟩
def t27426 : Card gy true := ⟨Group339.side27426,Group339.side27426_sound⟩
def t27427 : Card gx false := ⟨Group339.side27427,Group339.side27427_sound⟩
def t27428 : Card gy true := ⟨Group339.side27428,Group339.side27428_sound⟩
def t27429 : Card gx false := ⟨Group339.side27429,Group339.side27429_sound⟩
def t27430 : Card gy true := ⟨Group339.side27430,Group339.side27430_sound⟩
def t27431 : Card gx false := ⟨Group339.side27431,Group339.side27431_sound⟩
def t27432 : Card gx false := ⟨Group339.side27432,Group339.side27432_sound⟩
def t27433 : Card gx false := ⟨Group339.side27433,Group339.side27433_sound⟩
def t27434 : Card gx false := ⟨Group339.side27434,Group339.side27434_sound⟩
def t27435 : Card gx false := ⟨Group339.side27435,Group339.side27435_sound⟩
def t27436 : Card gy true := ⟨Group339.side27436,Group339.side27436_sound⟩
def t27437 : Card gy true := ⟨Group339.side27437,Group339.side27437_sound⟩
def t27438 : Card gx false := ⟨Group339.side27438,Group339.side27438_sound⟩
def t27439 : Card gy true := ⟨Group339.side27439,Group339.side27439_sound⟩
def t27440 : Card gx false := ⟨Group339.side27440,Group339.side27440_sound⟩
def t27441 : Card gy true := ⟨Group339.side27441,Group339.side27441_sound⟩
def t27442 : Card gy true := ⟨Group339.side27442,Group339.side27442_sound⟩
def t27443 : Card gy true := ⟨Group339.side27443,Group339.side27443_sound⟩
def t27444 : Card gx false := ⟨Group339.side27444,Group339.side27444_sound⟩
def t27445 : Card gx false := ⟨Group339.side27445,Group339.side27445_sound⟩
def t27446 : Card gx false := ⟨Group339.side27446,Group339.side27446_sound⟩
def t27447 : Card gx false := ⟨Group339.side27447,Group339.side27447_sound⟩
def t27448 : Card gy true := ⟨Group339.side27448,Group339.side27448_sound⟩
def t27449 : Card gy true := ⟨Group339.side27449,Group339.side27449_sound⟩
def t27450 : Card gx false := ⟨Group339.side27450,Group339.side27450_sound⟩
def t27451 : Card gx false := ⟨Group339.side27451,Group339.side27451_sound⟩
def t27452 : Card gy true := ⟨Group339.side27452,Group339.side27452_sound⟩
def t27453 : Card gy true := ⟨Group339.side27453,Group339.side27453_sound⟩
def t27454 : Card gx false := ⟨Group339.side27454,Group339.side27454_sound⟩
def t27455 : Card gx false := ⟨Group339.side27455,Group339.side27455_sound⟩
def t27456 : Card gx false := ⟨Group339.side27456,Group339.side27456_sound⟩
def t27457 : Card gx false := ⟨Group339.side27457,Group339.side27457_sound⟩
def t27458 : Card gy true := ⟨Group339.side27458,Group339.side27458_sound⟩
def t27459 : Card gy true := ⟨Group339.side27459,Group339.side27459_sound⟩
def t27460 : Card gy true := ⟨Group339.side27460,Group339.side27460_sound⟩
def t27461 : Card gy true := ⟨Group339.side27461,Group339.side27461_sound⟩
def t27462 : Card gy true := ⟨Group339.side27462,Group339.side27462_sound⟩
def t27463 : Card gy true := ⟨Group339.side27463,Group339.side27463_sound⟩
def t27464 : Card gy true := ⟨Group339.side27464,Group339.side27464_sound⟩
def t27465 : Card gy true := ⟨Group339.side27465,Group339.side27465_sound⟩
def t27466 : Card gx false := ⟨Group339.side27466,Group339.side27466_sound⟩
def t27467 : Card gy true := ⟨Group339.side27467,Group339.side27467_sound⟩
def t27468 : Card gx false := ⟨Group339.side27468,Group339.side27468_sound⟩
def t27469 : Card gy true := ⟨Group339.side27469,Group339.side27469_sound⟩
def t27470 : Card gy true := ⟨Group339.side27470,Group339.side27470_sound⟩
def t27471 : Card gy true := ⟨Group339.side27471,Group339.side27471_sound⟩
def t27472 : Card gy true := ⟨Group339.side27472,Group339.side27472_sound⟩
def t27473 : Card gy true := ⟨Group339.side27473,Group339.side27473_sound⟩
def t27474 : Card gx false := ⟨Group339.side27474,Group339.side27474_sound⟩
def t27475 : Card gx false := ⟨Group339.side27475,Group339.side27475_sound⟩
def t27476 : Card gx false := ⟨Group339.side27476,Group339.side27476_sound⟩
def t27477 : Card gx false := ⟨Group339.side27477,Group339.side27477_sound⟩
def t27478 : Card gx false := ⟨Group339.side27478,Group339.side27478_sound⟩
def t27479 : Card gx false := ⟨Group339.side27479,Group339.side27479_sound⟩
def t27480 : Card gy true := ⟨Group339.side27480,Group339.side27480_sound⟩
def t27481 : Card gy true := ⟨Group339.side27481,Group339.side27481_sound⟩
def t27482 : Card gy true := ⟨Group339.side27482,Group339.side27482_sound⟩
def t27483 : Card gy true := ⟨Group340.side27483,Group340.side27483_sound⟩
def t27484 : Card gy true := ⟨Group340.side27484,Group340.side27484_sound⟩
def t27485 : Card gy true := ⟨Group340.side27485,Group340.side27485_sound⟩
def t27486 : Card gx false := ⟨Group340.side27486,Group340.side27486_sound⟩
def t27487 : Card gx false := ⟨Group340.side27487,Group340.side27487_sound⟩
def t27488 : Card gy true := ⟨Group340.side27488,Group340.side27488_sound⟩
def t27489 : Card gy true := ⟨Group340.side27489,Group340.side27489_sound⟩
def t27490 : Card gx false := ⟨Group340.side27490,Group340.side27490_sound⟩
def t27491 : Card gx false := ⟨Group340.side27491,Group340.side27491_sound⟩
def t27492 : Card gy true := ⟨Group340.side27492,Group340.side27492_sound⟩
def t27493 : Card gy true := ⟨Group340.side27493,Group340.side27493_sound⟩
def t27494 : Card gy true := ⟨Group340.side27494,Group340.side27494_sound⟩
def t27495 : Card gy true := ⟨Group340.side27495,Group340.side27495_sound⟩
def t27496 : Card gx false := ⟨Group340.side27496,Group340.side27496_sound⟩
def t27497 : Card gx false := ⟨Group340.side27497,Group340.side27497_sound⟩
def t27498 : Card gx false := ⟨Group340.side27498,Group340.side27498_sound⟩
def t27499 : Card gx false := ⟨Group340.side27499,Group340.side27499_sound⟩
def t27500 : Card gx false := ⟨Group340.side27500,Group340.side27500_sound⟩
def t27501 : Card gx false := ⟨Group340.side27501,Group340.side27501_sound⟩
def t27502 : Card gx false := ⟨Group340.side27502,Group340.side27502_sound⟩
def t27503 : Card gx false := ⟨Group340.side27503,Group340.side27503_sound⟩
def t27504 : Card gx false := ⟨Group340.side27504,Group340.side27504_sound⟩
def t27505 : Card gx false := ⟨Group340.side27505,Group340.side27505_sound⟩
def t27506 : Card gx false := ⟨Group340.side27506,Group340.side27506_sound⟩
def t27507 : Card gx false := ⟨Group340.side27507,Group340.side27507_sound⟩
def t27508 : Card gx false := ⟨Group340.side27508,Group340.side27508_sound⟩
def t27509 : Card gx false := ⟨Group340.side27509,Group340.side27509_sound⟩
def t27510 : Card gx false := ⟨Group340.side27510,Group340.side27510_sound⟩
def t27511 : Card gy true := ⟨Group340.side27511,Group340.side27511_sound⟩
def t27512 : Card gy true := ⟨Group340.side27512,Group340.side27512_sound⟩
def t27513 : Card gy true := ⟨Group340.side27513,Group340.side27513_sound⟩
def t27514 : Card gx false := ⟨Group340.side27514,Group340.side27514_sound⟩
def t27515 : Card gy true := ⟨Group340.side27515,Group340.side27515_sound⟩
def t27516 : Card gx false := ⟨Group340.side27516,Group340.side27516_sound⟩
def t27517 : Card gx false := ⟨Group340.side27517,Group340.side27517_sound⟩
def t27518 : Card gy true := ⟨Group340.side27518,Group340.side27518_sound⟩
def t27519 : Card gx false := ⟨Group340.side27519,Group340.side27519_sound⟩
def t27520 : Card gy true := ⟨Group340.side27520,Group340.side27520_sound⟩
def t27521 : Card gy true := ⟨Group340.side27521,Group340.side27521_sound⟩
def t27522 : Card gy true := ⟨Group340.side27522,Group340.side27522_sound⟩
def t27523 : Card gy true := ⟨Group340.side27523,Group340.side27523_sound⟩
def t27524 : Card gy true := ⟨Group340.side27524,Group340.side27524_sound⟩
def t27525 : Card gy true := ⟨Group340.side27525,Group340.side27525_sound⟩
def t27526 : Card gy true := ⟨Group340.side27526,Group340.side27526_sound⟩
def t27527 : Card gy true := ⟨Group340.side27527,Group340.side27527_sound⟩
def t27528 : Card gy true := ⟨Group340.side27528,Group340.side27528_sound⟩
def t27529 : Card gy true := ⟨Group340.side27529,Group340.side27529_sound⟩
def t27530 : Card gy true := ⟨Group340.side27530,Group340.side27530_sound⟩
def t27531 : Card gy true := ⟨Group340.side27531,Group340.side27531_sound⟩
def t27532 : Card gx false := ⟨Group340.side27532,Group340.side27532_sound⟩
def t27533 : Card gx false := ⟨Group340.side27533,Group340.side27533_sound⟩
def t27534 : Card gy true := ⟨Group340.side27534,Group340.side27534_sound⟩
def t27535 : Card gy true := ⟨Group340.side27535,Group340.side27535_sound⟩
def t27536 : Card gx false := ⟨Group340.side27536,Group340.side27536_sound⟩
def t27537 : Card gx false := ⟨Group340.side27537,Group340.side27537_sound⟩
def t27538 : Card gx false := ⟨Group340.side27538,Group340.side27538_sound⟩
def t27539 : Card gx false := ⟨Group340.side27539,Group340.side27539_sound⟩
def t27540 : Card gx false := ⟨Group340.side27540,Group340.side27540_sound⟩
def t27541 : Card gx false := ⟨Group340.side27541,Group340.side27541_sound⟩
def t27542 : Card gx false := ⟨Group340.side27542,Group340.side27542_sound⟩
def t27543 : Card gx false := ⟨Group340.side27543,Group340.side27543_sound⟩
def t27544 : Card gy true := ⟨Group340.side27544,Group340.side27544_sound⟩
def t27545 : Card gy true := ⟨Group340.side27545,Group340.side27545_sound⟩
def t27546 : Card gx false := ⟨Group340.side27546,Group340.side27546_sound⟩
def t27547 : Card gy true := ⟨Group340.side27547,Group340.side27547_sound⟩
def t27548 : Card gx false := ⟨Group340.side27548,Group340.side27548_sound⟩
def t27549 : Card gy true := ⟨Group341.side27549,Group341.side27549_sound⟩
def t27550 : Card gy true := ⟨Group341.side27550,Group341.side27550_sound⟩
def t27551 : Card gy true := ⟨Group341.side27551,Group341.side27551_sound⟩
def t27552 : Card gy true := ⟨Group341.side27552,Group341.side27552_sound⟩
def t27553 : Card gy true := ⟨Group341.side27553,Group341.side27553_sound⟩
def t27554 : Card gy true := ⟨Group341.side27554,Group341.side27554_sound⟩
def t27555 : Card gy true := ⟨Group341.side27555,Group341.side27555_sound⟩
def t27556 : Card gy true := ⟨Group341.side27556,Group341.side27556_sound⟩
def t27557 : Card gx false := ⟨Group341.side27557,Group341.side27557_sound⟩
def t27558 : Card gx false := ⟨Group341.side27558,Group341.side27558_sound⟩
def t27559 : Card gx false := ⟨Group341.side27559,Group341.side27559_sound⟩
def t27560 : Card gx false := ⟨Group341.side27560,Group341.side27560_sound⟩
def t27561 : Card gx false := ⟨Group341.side27561,Group341.side27561_sound⟩
def t27562 : Card gx false := ⟨Group341.side27562,Group341.side27562_sound⟩
def t27563 : Card gx false := ⟨Group341.side27563,Group341.side27563_sound⟩
def t27564 : Card gy true := ⟨Group341.side27564,Group341.side27564_sound⟩
def t27565 : Card gy true := ⟨Group341.side27565,Group341.side27565_sound⟩
def t27566 : Card gy true := ⟨Group341.side27566,Group341.side27566_sound⟩
def t27567 : Card gy true := ⟨Group341.side27567,Group341.side27567_sound⟩
def t27568 : Card gx false := ⟨Group341.side27568,Group341.side27568_sound⟩
def t27569 : Card gx false := ⟨Group341.side27569,Group341.side27569_sound⟩
def t27570 : Card gx false := ⟨Group341.side27570,Group341.side27570_sound⟩
def t27571 : Card gx false := ⟨Group341.side27571,Group341.side27571_sound⟩
def t27572 : Card gx false := ⟨Group341.side27572,Group341.side27572_sound⟩
def t27573 : Card gy true := ⟨Group341.side27573,Group341.side27573_sound⟩
def t27574 : Card gy true := ⟨Group341.side27574,Group341.side27574_sound⟩
def t27575 : Card gy true := ⟨Group341.side27575,Group341.side27575_sound⟩
def t27576 : Card gy true := ⟨Group341.side27576,Group341.side27576_sound⟩
def t27577 : Card gy true := ⟨Group341.side27577,Group341.side27577_sound⟩
def t27578 : Card gx false := ⟨Group341.side27578,Group341.side27578_sound⟩
def t27579 : Card gy true := ⟨Group341.side27579,Group341.side27579_sound⟩
def t27580 : Card gx false := ⟨Group341.side27580,Group341.side27580_sound⟩
def t27581 : Card gx false := ⟨Group341.side27581,Group341.side27581_sound⟩
def t27582 : Card gy true := ⟨Group341.side27582,Group341.side27582_sound⟩
def t27583 : Card gy true := ⟨Group341.side27583,Group341.side27583_sound⟩
def t27584 : Card gx false := ⟨Group341.side27584,Group341.side27584_sound⟩
def t27585 : Card gy true := ⟨Group341.side27585,Group341.side27585_sound⟩
def t27586 : Card gy true := ⟨Group341.side27586,Group341.side27586_sound⟩
def t27587 : Card gx false := ⟨Group341.side27587,Group341.side27587_sound⟩
def t27588 : Card gy true := ⟨Group341.side27588,Group341.side27588_sound⟩
def t27589 : Card gy true := ⟨Group341.side27589,Group341.side27589_sound⟩
def t27590 : Card gx false := ⟨Group341.side27590,Group341.side27590_sound⟩
def t27591 : Card gx false := ⟨Group341.side27591,Group341.side27591_sound⟩
def t27592 : Card gx false := ⟨Group341.side27592,Group341.side27592_sound⟩
def t27593 : Card gx false := ⟨Group341.side27593,Group341.side27593_sound⟩
def t27594 : Card gx false := ⟨Group341.side27594,Group341.side27594_sound⟩
def t27595 : Card gx false := ⟨Group341.side27595,Group341.side27595_sound⟩
def t27596 : Card gy true := ⟨Group341.side27596,Group341.side27596_sound⟩
def t27597 : Card gy true := ⟨Group341.side27597,Group341.side27597_sound⟩
def t27598 : Card gx false := ⟨Group341.side27598,Group341.side27598_sound⟩
def t27599 : Card gx false := ⟨Group341.side27599,Group341.side27599_sound⟩
def t27600 : Card gy true := ⟨Group341.side27600,Group341.side27600_sound⟩
def t27601 : Card gy true := ⟨Group341.side27601,Group341.side27601_sound⟩
def t27602 : Card gx false := ⟨Group341.side27602,Group341.side27602_sound⟩
def t27603 : Card gx false := ⟨Group341.side27603,Group341.side27603_sound⟩
def t27604 : Card gx false := ⟨Group341.side27604,Group341.side27604_sound⟩
def t27605 : Card gy true := ⟨Group341.side27605,Group341.side27605_sound⟩
def t27606 : Card gy true := ⟨Group341.side27606,Group341.side27606_sound⟩
def t27607 : Card gx false := ⟨Group341.side27607,Group341.side27607_sound⟩
def t27608 : Card gx false := ⟨Group341.side27608,Group341.side27608_sound⟩
def t27609 : Card gx false := ⟨Group341.side27609,Group341.side27609_sound⟩
def t27610 : Card gy true := ⟨Group341.side27610,Group341.side27610_sound⟩
def t27611 : Card gy true := ⟨Group341.side27611,Group341.side27611_sound⟩
def t27612 : Card gx false := ⟨Group341.side27612,Group341.side27612_sound⟩
def t27613 : Card gy true := ⟨Group341.side27613,Group341.side27613_sound⟩
def t27614 : Card gx false := ⟨Group341.side27614,Group341.side27614_sound⟩
def t27615 : Card gy true := ⟨Group341.side27615,Group341.side27615_sound⟩
def t27616 : Card gy true := ⟨Group342.side27616,Group342.side27616_sound⟩
def t27617 : Card gy true := ⟨Group342.side27617,Group342.side27617_sound⟩
def t27618 : Card gy true := ⟨Group342.side27618,Group342.side27618_sound⟩
def t27619 : Card gy true := ⟨Group342.side27619,Group342.side27619_sound⟩
def t27620 : Card gy true := ⟨Group342.side27620,Group342.side27620_sound⟩
def t27621 : Card gx false := ⟨Group342.side27621,Group342.side27621_sound⟩
def t27622 : Card gx false := ⟨Group342.side27622,Group342.side27622_sound⟩
def t27623 : Card gx false := ⟨Group342.side27623,Group342.side27623_sound⟩
def t27624 : Card gy true := ⟨Group342.side27624,Group342.side27624_sound⟩
def t27625 : Card gy true := ⟨Group342.side27625,Group342.side27625_sound⟩
def t27626 : Card gy true := ⟨Group342.side27626,Group342.side27626_sound⟩
def t27627 : Card gy true := ⟨Group342.side27627,Group342.side27627_sound⟩
def t27628 : Card gy true := ⟨Group342.side27628,Group342.side27628_sound⟩
def t27629 : Card gy true := ⟨Group342.side27629,Group342.side27629_sound⟩
def t27630 : Card gy true := ⟨Group342.side27630,Group342.side27630_sound⟩
def t27631 : Card gy true := ⟨Group342.side27631,Group342.side27631_sound⟩
def t27632 : Card gy true := ⟨Group342.side27632,Group342.side27632_sound⟩
def t27633 : Card gy true := ⟨Group342.side27633,Group342.side27633_sound⟩
def t27634 : Card gy true := ⟨Group342.side27634,Group342.side27634_sound⟩
def t27635 : Card gy true := ⟨Group342.side27635,Group342.side27635_sound⟩
def t27636 : Card gy true := ⟨Group342.side27636,Group342.side27636_sound⟩
def t27637 : Card gy true := ⟨Group342.side27637,Group342.side27637_sound⟩
def t27638 : Card gy true := ⟨Group342.side27638,Group342.side27638_sound⟩
def t27639 : Card gy true := ⟨Group342.side27639,Group342.side27639_sound⟩
def t27640 : Card gy true := ⟨Group342.side27640,Group342.side27640_sound⟩
def t27641 : Card gy true := ⟨Group342.side27641,Group342.side27641_sound⟩
def t27642 : Card gx false := ⟨Group342.side27642,Group342.side27642_sound⟩
def t27643 : Card gx false := ⟨Group342.side27643,Group342.side27643_sound⟩
def t27644 : Card gx false := ⟨Group342.side27644,Group342.side27644_sound⟩
def t27645 : Card gx false := ⟨Group342.side27645,Group342.side27645_sound⟩
def t27646 : Card gx false := ⟨Group342.side27646,Group342.side27646_sound⟩
def t27647 : Card gx false := ⟨Group342.side27647,Group342.side27647_sound⟩
def t27648 : Card gx false := ⟨Group342.side27648,Group342.side27648_sound⟩
def t27649 : Card gx false := ⟨Group342.side27649,Group342.side27649_sound⟩
def t27650 : Card gx false := ⟨Group342.side27650,Group342.side27650_sound⟩
def t27651 : Card gx false := ⟨Group342.side27651,Group342.side27651_sound⟩
def t27652 : Card gy true := ⟨Group342.side27652,Group342.side27652_sound⟩
def t27653 : Card gy true := ⟨Group342.side27653,Group342.side27653_sound⟩
def t27654 : Card gy true := ⟨Group342.side27654,Group342.side27654_sound⟩
def t27655 : Card gy true := ⟨Group342.side27655,Group342.side27655_sound⟩
def t27656 : Card gx false := ⟨Group342.side27656,Group342.side27656_sound⟩
def t27657 : Card gx false := ⟨Group342.side27657,Group342.side27657_sound⟩
def t27658 : Card gx false := ⟨Group342.side27658,Group342.side27658_sound⟩
def t27659 : Card gx false := ⟨Group342.side27659,Group342.side27659_sound⟩
def t27660 : Card gx false := ⟨Group342.side27660,Group342.side27660_sound⟩
def t27661 : Card gx false := ⟨Group342.side27661,Group342.side27661_sound⟩
def t27662 : Card gx false := ⟨Group342.side27662,Group342.side27662_sound⟩
def t27663 : Card gx false := ⟨Group342.side27663,Group342.side27663_sound⟩
def t27664 : Card gx false := ⟨Group342.side27664,Group342.side27664_sound⟩
def t27665 : Card gx false := ⟨Group342.side27665,Group342.side27665_sound⟩
def t27666 : Card gx false := ⟨Group342.side27666,Group342.side27666_sound⟩
def t27667 : Card gx false := ⟨Group342.side27667,Group342.side27667_sound⟩
def t27668 : Card gx false := ⟨Group342.side27668,Group342.side27668_sound⟩
def t27669 : Card gx false := ⟨Group342.side27669,Group342.side27669_sound⟩
def t27670 : Card gy true := ⟨Group342.side27670,Group342.side27670_sound⟩
def t27671 : Card gy true := ⟨Group342.side27671,Group342.side27671_sound⟩
def t27672 : Card gy true := ⟨Group342.side27672,Group342.side27672_sound⟩
def t27673 : Card gy true := ⟨Group342.side27673,Group342.side27673_sound⟩
def t27674 : Card gy true := ⟨Group342.side27674,Group342.side27674_sound⟩
def t27675 : Card gy true := ⟨Group342.side27675,Group342.side27675_sound⟩
def t27676 : Card gy true := ⟨Group342.side27676,Group342.side27676_sound⟩
def t27677 : Card gy true := ⟨Group342.side27677,Group342.side27677_sound⟩
def t27678 : Card gy true := ⟨Group342.side27678,Group342.side27678_sound⟩
def t27679 : Card gy true := ⟨Group342.side27679,Group342.side27679_sound⟩
def t27680 : Card gy true := ⟨Group342.side27680,Group342.side27680_sound⟩
def t27681 : Card gx false := ⟨Group342.side27681,Group342.side27681_sound⟩
def t27682 : Card gx false := ⟨Group342.side27682,Group342.side27682_sound⟩
def t27683 : Card gx false := ⟨Group342.side27683,Group342.side27683_sound⟩
def t27684 : Card gx false := ⟨Group342.side27684,Group342.side27684_sound⟩
def t27685 : Card gy true := ⟨Group342.side27685,Group342.side27685_sound⟩
def t27686 : Card gx false := ⟨Group342.side27686,Group342.side27686_sound⟩
def t27687 : Card gx false := ⟨Group343.side27687,Group343.side27687_sound⟩
def t27688 : Card gx false := ⟨Group343.side27688,Group343.side27688_sound⟩
def t27689 : Card gy true := ⟨Group343.side27689,Group343.side27689_sound⟩
def t27690 : Card gy true := ⟨Group343.side27690,Group343.side27690_sound⟩
def t27691 : Card gx false := ⟨Group343.side27691,Group343.side27691_sound⟩
def t27692 : Card gx false := ⟨Group343.side27692,Group343.side27692_sound⟩
def t27693 : Card gx false := ⟨Group343.side27693,Group343.side27693_sound⟩
def t27694 : Card gx false := ⟨Group343.side27694,Group343.side27694_sound⟩
def t27695 : Card gy true := ⟨Group343.side27695,Group343.side27695_sound⟩
def t27696 : Card gx false := ⟨Group343.side27696,Group343.side27696_sound⟩
def t27697 : Card gy true := ⟨Group343.side27697,Group343.side27697_sound⟩
def t27698 : Card gx false := ⟨Group343.side27698,Group343.side27698_sound⟩
def t27699 : Card gy true := ⟨Group343.side27699,Group343.side27699_sound⟩
def t27700 : Card gx false := ⟨Group343.side27700,Group343.side27700_sound⟩
def t27701 : Card gx false := ⟨Group343.side27701,Group343.side27701_sound⟩
def t27702 : Card gy true := ⟨Group343.side27702,Group343.side27702_sound⟩
def t27703 : Card gy true := ⟨Group343.side27703,Group343.side27703_sound⟩
def t27704 : Card gy true := ⟨Group343.side27704,Group343.side27704_sound⟩
def t27705 : Card gy true := ⟨Group343.side27705,Group343.side27705_sound⟩
def t27706 : Card gx false := ⟨Group343.side27706,Group343.side27706_sound⟩
def t27707 : Card gx false := ⟨Group343.side27707,Group343.side27707_sound⟩
def t27708 : Card gy true := ⟨Group343.side27708,Group343.side27708_sound⟩
def t27709 : Card gy true := ⟨Group343.side27709,Group343.side27709_sound⟩
def t27710 : Card gy true := ⟨Group343.side27710,Group343.side27710_sound⟩
def t27711 : Card gy true := ⟨Group343.side27711,Group343.side27711_sound⟩
def t27712 : Card gx false := ⟨Group343.side27712,Group343.side27712_sound⟩
def t27713 : Card gx false := ⟨Group343.side27713,Group343.side27713_sound⟩
def t27714 : Card gx false := ⟨Group343.side27714,Group343.side27714_sound⟩
def t27715 : Card gx false := ⟨Group343.side27715,Group343.side27715_sound⟩
def t27716 : Card gx false := ⟨Group343.side27716,Group343.side27716_sound⟩
def t27717 : Card gx false := ⟨Group343.side27717,Group343.side27717_sound⟩
def t27718 : Card gy true := ⟨Group343.side27718,Group343.side27718_sound⟩
def t27719 : Card gy true := ⟨Group343.side27719,Group343.side27719_sound⟩
def t27720 : Card gy true := ⟨Group343.side27720,Group343.side27720_sound⟩
def t27721 : Card gy true := ⟨Group343.side27721,Group343.side27721_sound⟩
def t27722 : Card gy true := ⟨Group343.side27722,Group343.side27722_sound⟩
def t27723 : Card gy true := ⟨Group343.side27723,Group343.side27723_sound⟩
def t27724 : Card gy true := ⟨Group343.side27724,Group343.side27724_sound⟩
def t27725 : Card gy true := ⟨Group343.side27725,Group343.side27725_sound⟩
def t27726 : Card gy true := ⟨Group343.side27726,Group343.side27726_sound⟩
def t27727 : Card gy true := ⟨Group343.side27727,Group343.side27727_sound⟩
def t27728 : Card gy true := ⟨Group343.side27728,Group343.side27728_sound⟩
def t27729 : Card gy true := ⟨Group343.side27729,Group343.side27729_sound⟩
def t27730 : Card gy true := ⟨Group343.side27730,Group343.side27730_sound⟩
def t27731 : Card gy true := ⟨Group343.side27731,Group343.side27731_sound⟩
def t27732 : Card gy true := ⟨Group343.side27732,Group343.side27732_sound⟩
def t27733 : Card gy true := ⟨Group343.side27733,Group343.side27733_sound⟩
def t27734 : Card gy true := ⟨Group343.side27734,Group343.side27734_sound⟩
def t27735 : Card gy true := ⟨Group343.side27735,Group343.side27735_sound⟩
def t27736 : Card gy true := ⟨Group343.side27736,Group343.side27736_sound⟩
def t27737 : Card gy true := ⟨Group343.side27737,Group343.side27737_sound⟩
def t27738 : Card gy true := ⟨Group343.side27738,Group343.side27738_sound⟩
def t27739 : Card gy true := ⟨Group343.side27739,Group343.side27739_sound⟩
def t27740 : Card gy true := ⟨Group343.side27740,Group343.side27740_sound⟩
def t27741 : Card gy true := ⟨Group343.side27741,Group343.side27741_sound⟩
def t27742 : Card gy true := ⟨Group343.side27742,Group343.side27742_sound⟩
def t27743 : Card gy true := ⟨Group343.side27743,Group343.side27743_sound⟩
def t27744 : Card gy true := ⟨Group343.side27744,Group343.side27744_sound⟩
def t27745 : Card gy true := ⟨Group343.side27745,Group343.side27745_sound⟩
def t27746 : Card gy true := ⟨Group343.side27746,Group343.side27746_sound⟩
def t27747 : Card gy true := ⟨Group343.side27747,Group343.side27747_sound⟩
def t27748 : Card gy true := ⟨Group343.side27748,Group343.side27748_sound⟩
def t27749 : Card gy true := ⟨Group343.side27749,Group343.side27749_sound⟩
def t27750 : Card gy true := ⟨Group343.side27750,Group343.side27750_sound⟩
def t27751 : Card gy true := ⟨Group343.side27751,Group343.side27751_sound⟩
def t27752 : Card gy true := ⟨Group343.side27752,Group343.side27752_sound⟩
def t27753 : Card gx false := ⟨Group343.side27753,Group343.side27753_sound⟩
def t27754 : Card gx false := ⟨Group344.side27754,Group344.side27754_sound⟩
def t27755 : Card gx false := ⟨Group344.side27755,Group344.side27755_sound⟩
def t27756 : Card gx false := ⟨Group344.side27756,Group344.side27756_sound⟩
def t27757 : Card gx false := ⟨Group344.side27757,Group344.side27757_sound⟩
def t27758 : Card gx false := ⟨Group344.side27758,Group344.side27758_sound⟩
def t27759 : Card gy true := ⟨Group344.side27759,Group344.side27759_sound⟩
def t27760 : Card gy true := ⟨Group344.side27760,Group344.side27760_sound⟩
def t27761 : Card gy true := ⟨Group344.side27761,Group344.side27761_sound⟩
def t27762 : Card gy true := ⟨Group344.side27762,Group344.side27762_sound⟩
def t27763 : Card gy true := ⟨Group344.side27763,Group344.side27763_sound⟩
def t27764 : Card gy true := ⟨Group344.side27764,Group344.side27764_sound⟩
def t27765 : Card gy true := ⟨Group344.side27765,Group344.side27765_sound⟩
def t27766 : Card gy true := ⟨Group344.side27766,Group344.side27766_sound⟩
def t27767 : Card gy true := ⟨Group344.side27767,Group344.side27767_sound⟩
def t27768 : Card gy true := ⟨Group344.side27768,Group344.side27768_sound⟩
def t27769 : Card gy true := ⟨Group344.side27769,Group344.side27769_sound⟩
def t27770 : Card gy true := ⟨Group344.side27770,Group344.side27770_sound⟩
def t27771 : Card gy true := ⟨Group344.side27771,Group344.side27771_sound⟩
def t27772 : Card gy true := ⟨Group344.side27772,Group344.side27772_sound⟩
def t27773 : Card gy true := ⟨Group344.side27773,Group344.side27773_sound⟩
def t27774 : Card gy true := ⟨Group344.side27774,Group344.side27774_sound⟩
def t27775 : Card gy true := ⟨Group344.side27775,Group344.side27775_sound⟩
def t27776 : Card gy true := ⟨Group344.side27776,Group344.side27776_sound⟩
def t27777 : Card gy true := ⟨Group344.side27777,Group344.side27777_sound⟩
def t27778 : Card gy true := ⟨Group344.side27778,Group344.side27778_sound⟩
def t27779 : Card gy true := ⟨Group344.side27779,Group344.side27779_sound⟩
def t27780 : Card gy true := ⟨Group344.side27780,Group344.side27780_sound⟩
def t27781 : Card gy true := ⟨Group344.side27781,Group344.side27781_sound⟩
def t27782 : Card gy true := ⟨Group344.side27782,Group344.side27782_sound⟩
def t27783 : Card gy true := ⟨Group344.side27783,Group344.side27783_sound⟩
def t27784 : Card gy true := ⟨Group344.side27784,Group344.side27784_sound⟩
def t27785 : Card gy true := ⟨Group344.side27785,Group344.side27785_sound⟩
def t27786 : Card gy true := ⟨Group344.side27786,Group344.side27786_sound⟩
def t27787 : Card gy true := ⟨Group344.side27787,Group344.side27787_sound⟩
def t27788 : Card gy true := ⟨Group344.side27788,Group344.side27788_sound⟩
def t27789 : Card gy true := ⟨Group344.side27789,Group344.side27789_sound⟩
def t27790 : Card gy true := ⟨Group344.side27790,Group344.side27790_sound⟩
def t27791 : Card gy true := ⟨Group344.side27791,Group344.side27791_sound⟩
def t27792 : Card gy true := ⟨Group344.side27792,Group344.side27792_sound⟩
def t27793 : Card gy true := ⟨Group344.side27793,Group344.side27793_sound⟩
def t27794 : Card gy true := ⟨Group344.side27794,Group344.side27794_sound⟩
def t27795 : Card gy true := ⟨Group344.side27795,Group344.side27795_sound⟩
def t27796 : Card gy true := ⟨Group344.side27796,Group344.side27796_sound⟩
def t27797 : Card gy true := ⟨Group344.side27797,Group344.side27797_sound⟩
def t27798 : Card gy true := ⟨Group344.side27798,Group344.side27798_sound⟩
def t27799 : Card gy true := ⟨Group344.side27799,Group344.side27799_sound⟩
def t27800 : Card gy true := ⟨Group344.side27800,Group344.side27800_sound⟩
def t27801 : Card gy true := ⟨Group344.side27801,Group344.side27801_sound⟩
def t27802 : Card gy true := ⟨Group344.side27802,Group344.side27802_sound⟩
def t27803 : Card gy true := ⟨Group344.side27803,Group344.side27803_sound⟩
def t27804 : Card gy true := ⟨Group344.side27804,Group344.side27804_sound⟩
def t27805 : Card gy true := ⟨Group344.side27805,Group344.side27805_sound⟩
def t27806 : Card gy true := ⟨Group344.side27806,Group344.side27806_sound⟩
def t27807 : Card gy true := ⟨Group344.side27807,Group344.side27807_sound⟩
def t27808 : Card gy true := ⟨Group344.side27808,Group344.side27808_sound⟩
def t27809 : Card gy true := ⟨Group344.side27809,Group344.side27809_sound⟩
def t27810 : Card gy true := ⟨Group344.side27810,Group344.side27810_sound⟩
def t27811 : Card gy true := ⟨Group344.side27811,Group344.side27811_sound⟩
def t27812 : Card gy true := ⟨Group344.side27812,Group344.side27812_sound⟩
def t27813 : Card gy true := ⟨Group344.side27813,Group344.side27813_sound⟩
def t27814 : Card gy true := ⟨Group344.side27814,Group344.side27814_sound⟩
def t27815 : Card gy true := ⟨Group344.side27815,Group344.side27815_sound⟩
def t27816 : Card gy true := ⟨Group344.side27816,Group344.side27816_sound⟩
def t27817 : Card gy true := ⟨Group345.side27817,Group345.side27817_sound⟩
def t27818 : Card gy true := ⟨Group345.side27818,Group345.side27818_sound⟩
def t27819 : Card gy true := ⟨Group345.side27819,Group345.side27819_sound⟩
def t27820 : Card gy true := ⟨Group345.side27820,Group345.side27820_sound⟩
def t27821 : Card gy true := ⟨Group345.side27821,Group345.side27821_sound⟩
def t27822 : Card gy true := ⟨Group345.side27822,Group345.side27822_sound⟩
def t27823 : Card gy true := ⟨Group345.side27823,Group345.side27823_sound⟩
def t27824 : Card gy true := ⟨Group345.side27824,Group345.side27824_sound⟩
def t27825 : Card gy true := ⟨Group345.side27825,Group345.side27825_sound⟩
def t27826 : Card gy true := ⟨Group345.side27826,Group345.side27826_sound⟩
def t27827 : Card gy true := ⟨Group345.side27827,Group345.side27827_sound⟩
def t27828 : Card gy true := ⟨Group345.side27828,Group345.side27828_sound⟩
def t27829 : Card gy true := ⟨Group345.side27829,Group345.side27829_sound⟩
def t27830 : Card gy true := ⟨Group345.side27830,Group345.side27830_sound⟩
def t27831 : Card gy true := ⟨Group345.side27831,Group345.side27831_sound⟩
def t27832 : Card gy true := ⟨Group345.side27832,Group345.side27832_sound⟩
def t27833 : Card gy true := ⟨Group345.side27833,Group345.side27833_sound⟩
def t27834 : Card gy true := ⟨Group345.side27834,Group345.side27834_sound⟩
def t27835 : Card gy true := ⟨Group345.side27835,Group345.side27835_sound⟩
def t27836 : Card gy true := ⟨Group345.side27836,Group345.side27836_sound⟩
def t27837 : Card gy true := ⟨Group345.side27837,Group345.side27837_sound⟩
def t27838 : Card gy true := ⟨Group345.side27838,Group345.side27838_sound⟩
def t27839 : Card gy true := ⟨Group345.side27839,Group345.side27839_sound⟩
def t27840 : Card gx false := ⟨Group345.side27840,Group345.side27840_sound⟩
def t27841 : Card gx false := ⟨Group345.side27841,Group345.side27841_sound⟩
def t27842 : Card gy true := ⟨Group345.side27842,Group345.side27842_sound⟩
def t27843 : Card gx false := ⟨Group345.side27843,Group345.side27843_sound⟩
def t27844 : Card gx false := ⟨Group345.side27844,Group345.side27844_sound⟩
def t27845 : Card gx false := ⟨Group345.side27845,Group345.side27845_sound⟩
def t27846 : Card gx false := ⟨Group345.side27846,Group345.side27846_sound⟩
def t27847 : Card gx false := ⟨Group345.side27847,Group345.side27847_sound⟩
def t27848 : Card gx false := ⟨Group345.side27848,Group345.side27848_sound⟩
def t27849 : Card gx false := ⟨Group345.side27849,Group345.side27849_sound⟩
def t27850 : Card gx false := ⟨Group345.side27850,Group345.side27850_sound⟩
def t27851 : Card gx false := ⟨Group345.side27851,Group345.side27851_sound⟩
def t27852 : Card gy true := ⟨Group345.side27852,Group345.side27852_sound⟩
def t27853 : Card gx false := ⟨Group345.side27853,Group345.side27853_sound⟩
def t27854 : Card gy true := ⟨Group345.side27854,Group345.side27854_sound⟩
def t27855 : Card gx false := ⟨Group345.side27855,Group345.side27855_sound⟩
def t27856 : Card gx false := ⟨Group345.side27856,Group345.side27856_sound⟩
def t27857 : Card gx false := ⟨Group345.side27857,Group345.side27857_sound⟩
def t27858 : Card gx false := ⟨Group345.side27858,Group345.side27858_sound⟩
def t27859 : Card gx false := ⟨Group345.side27859,Group345.side27859_sound⟩
def t27860 : Card gx false := ⟨Group345.side27860,Group345.side27860_sound⟩
def t27861 : Card gx false := ⟨Group345.side27861,Group345.side27861_sound⟩
def t27862 : Card gx false := ⟨Group345.side27862,Group345.side27862_sound⟩
def t27863 : Card gx false := ⟨Group345.side27863,Group345.side27863_sound⟩
def t27864 : Card gx false := ⟨Group345.side27864,Group345.side27864_sound⟩
def t27865 : Card gx false := ⟨Group345.side27865,Group345.side27865_sound⟩
def t27866 : Card gx false := ⟨Group345.side27866,Group345.side27866_sound⟩
def t27867 : Card gx false := ⟨Group345.side27867,Group345.side27867_sound⟩
def t27868 : Card gx false := ⟨Group345.side27868,Group345.side27868_sound⟩
def t27869 : Card gx false := ⟨Group345.side27869,Group345.side27869_sound⟩
def t27870 : Card gx false := ⟨Group345.side27870,Group345.side27870_sound⟩
def t27871 : Card gx false := ⟨Group345.side27871,Group345.side27871_sound⟩
def t27872 : Card gx false := ⟨Group345.side27872,Group345.side27872_sound⟩
def t27873 : Card gx false := ⟨Group345.side27873,Group345.side27873_sound⟩
def t27874 : Card gx false := ⟨Group345.side27874,Group345.side27874_sound⟩
def t27875 : Card gx false := ⟨Group345.side27875,Group345.side27875_sound⟩
def t27876 : Card gx false := ⟨Group345.side27876,Group345.side27876_sound⟩
def t27877 : Card gx false := ⟨Group345.side27877,Group345.side27877_sound⟩
def t27878 : Card gx false := ⟨Group345.side27878,Group345.side27878_sound⟩
def t27879 : Card gx false := ⟨Group345.side27879,Group345.side27879_sound⟩
def t27880 : Card gx false := ⟨Group345.side27880,Group345.side27880_sound⟩
def t27881 : Card gx false := ⟨Group345.side27881,Group345.side27881_sound⟩
def t27882 : Card gx false := ⟨Group345.side27882,Group345.side27882_sound⟩
def t27883 : Card gx false := ⟨Group345.side27883,Group345.side27883_sound⟩
def t27884 : Card gx false := ⟨Group345.side27884,Group345.side27884_sound⟩
def t27885 : Card gx false := ⟨Group345.side27885,Group345.side27885_sound⟩
def t27886 : Card gx false := ⟨Group345.side27886,Group345.side27886_sound⟩
def t27887 : Card gx false := ⟨Group345.side27887,Group345.side27887_sound⟩
def t27888 : Card gx false := ⟨Group345.side27888,Group345.side27888_sound⟩
def t27889 : Card gx false := ⟨Group345.side27889,Group345.side27889_sound⟩
def t27890 : Card gx false := ⟨Group346.side27890,Group346.side27890_sound⟩
def t27891 : Card gx false := ⟨Group346.side27891,Group346.side27891_sound⟩
def t27892 : Card gx false := ⟨Group346.side27892,Group346.side27892_sound⟩
def t27893 : Card gx false := ⟨Group346.side27893,Group346.side27893_sound⟩
def t27894 : Card gx false := ⟨Group346.side27894,Group346.side27894_sound⟩
def t27895 : Card gy true := ⟨Group346.side27895,Group346.side27895_sound⟩
def t27896 : Card gx false := ⟨Group346.side27896,Group346.side27896_sound⟩
def t27897 : Card gy true := ⟨Group346.side27897,Group346.side27897_sound⟩
def t27898 : Card gx false := ⟨Group346.side27898,Group346.side27898_sound⟩
def t27899 : Card gx false := ⟨Group346.side27899,Group346.side27899_sound⟩
def t27900 : Card gx false := ⟨Group346.side27900,Group346.side27900_sound⟩
def t27901 : Card gx false := ⟨Group346.side27901,Group346.side27901_sound⟩
def t27902 : Card gx false := ⟨Group346.side27902,Group346.side27902_sound⟩
def t27903 : Card gx false := ⟨Group346.side27903,Group346.side27903_sound⟩
def t27904 : Card gx false := ⟨Group346.side27904,Group346.side27904_sound⟩
def t27905 : Card gx false := ⟨Group346.side27905,Group346.side27905_sound⟩
def t27906 : Card gx false := ⟨Group346.side27906,Group346.side27906_sound⟩
def t27907 : Card gx false := ⟨Group346.side27907,Group346.side27907_sound⟩
def t27908 : Card gx false := ⟨Group346.side27908,Group346.side27908_sound⟩
def t27909 : Card gx false := ⟨Group346.side27909,Group346.side27909_sound⟩
def t27910 : Card gx false := ⟨Group346.side27910,Group346.side27910_sound⟩
def t27911 : Card gx false := ⟨Group346.side27911,Group346.side27911_sound⟩
def t27912 : Card gx false := ⟨Group346.side27912,Group346.side27912_sound⟩
def t27913 : Card gx false := ⟨Group346.side27913,Group346.side27913_sound⟩
def t27914 : Card gx false := ⟨Group346.side27914,Group346.side27914_sound⟩
def t27915 : Card gx false := ⟨Group346.side27915,Group346.side27915_sound⟩
def t27916 : Card gx false := ⟨Group346.side27916,Group346.side27916_sound⟩
def t27917 : Card gx false := ⟨Group346.side27917,Group346.side27917_sound⟩
def t27918 : Card gy true := ⟨Group346.side27918,Group346.side27918_sound⟩
def t27919 : Card gx false := ⟨Group346.side27919,Group346.side27919_sound⟩
def t27920 : Card gx false := ⟨Group346.side27920,Group346.side27920_sound⟩
def t27921 : Card gy true := ⟨Group346.side27921,Group346.side27921_sound⟩
def t27922 : Card gx false := ⟨Group346.side27922,Group346.side27922_sound⟩
def t27923 : Card gx false := ⟨Group346.side27923,Group346.side27923_sound⟩
def t27924 : Card gx false := ⟨Group346.side27924,Group346.side27924_sound⟩
def t27925 : Card gx false := ⟨Group346.side27925,Group346.side27925_sound⟩
def t27926 : Card gx false := ⟨Group346.side27926,Group346.side27926_sound⟩
def t27927 : Card gx false := ⟨Group346.side27927,Group346.side27927_sound⟩
def t27928 : Card gx false := ⟨Group346.side27928,Group346.side27928_sound⟩
def t27929 : Card gx false := ⟨Group346.side27929,Group346.side27929_sound⟩
def t27930 : Card gx false := ⟨Group346.side27930,Group346.side27930_sound⟩
def t27931 : Card gx false := ⟨Group346.side27931,Group346.side27931_sound⟩
def t27932 : Card gx false := ⟨Group346.side27932,Group346.side27932_sound⟩
def t27933 : Card gx false := ⟨Group346.side27933,Group346.side27933_sound⟩
def t27934 : Card gx false := ⟨Group346.side27934,Group346.side27934_sound⟩
def t27935 : Card gx false := ⟨Group346.side27935,Group346.side27935_sound⟩
def t27936 : Card gx false := ⟨Group346.side27936,Group346.side27936_sound⟩
def t27937 : Card gx false := ⟨Group346.side27937,Group346.side27937_sound⟩
def t27938 : Card gx false := ⟨Group346.side27938,Group346.side27938_sound⟩
def t27939 : Card gx false := ⟨Group346.side27939,Group346.side27939_sound⟩
def t27940 : Card gx false := ⟨Group346.side27940,Group346.side27940_sound⟩
def t27941 : Card gx false := ⟨Group346.side27941,Group346.side27941_sound⟩
def t27942 : Card gy true := ⟨Group346.side27942,Group346.side27942_sound⟩
def t27943 : Card gx false := ⟨Group346.side27943,Group346.side27943_sound⟩
def t27944 : Card gx false := ⟨Group346.side27944,Group346.side27944_sound⟩
def t27945 : Card gx false := ⟨Group346.side27945,Group346.side27945_sound⟩
def t27946 : Card gy true := ⟨Group346.side27946,Group346.side27946_sound⟩
def t27947 : Card gx false := ⟨Group346.side27947,Group346.side27947_sound⟩
def t27948 : Card gx false := ⟨Group346.side27948,Group346.side27948_sound⟩
def t27949 : Card gx false := ⟨Group346.side27949,Group346.side27949_sound⟩
def t27950 : Card gx false := ⟨Group346.side27950,Group346.side27950_sound⟩
def t27951 : Card gx false := ⟨Group346.side27951,Group346.side27951_sound⟩
def t27952 : Card gx false := ⟨Group346.side27952,Group346.side27952_sound⟩
def t27953 : Card gx false := ⟨Group346.side27953,Group346.side27953_sound⟩
def t27954 : Card gx false := ⟨Group346.side27954,Group346.side27954_sound⟩
def t27955 : Card gx false := ⟨Group346.side27955,Group346.side27955_sound⟩
def t27956 : Card gx false := ⟨Group346.side27956,Group346.side27956_sound⟩
def t27957 : Card gx false := ⟨Group346.side27957,Group346.side27957_sound⟩
def t27958 : Card gx false := ⟨Group346.side27958,Group346.side27958_sound⟩
def t27959 : Card gx false := ⟨Group346.side27959,Group346.side27959_sound⟩
def t27960 : Card gx false := ⟨Group346.side27960,Group346.side27960_sound⟩
def t27961 : Card gx false := ⟨Group346.side27961,Group346.side27961_sound⟩
def t27962 : Card gx false := ⟨Group346.side27962,Group346.side27962_sound⟩
def t27963 : Card gx false := ⟨Group346.side27963,Group346.side27963_sound⟩
def t27964 : Card gx false := ⟨Group346.side27964,Group346.side27964_sound⟩
def t27965 : Card gx false := ⟨Group346.side27965,Group346.side27965_sound⟩
def t27966 : Card gx false := ⟨Group346.side27966,Group346.side27966_sound⟩
def t27967 : Card gx false := ⟨Group346.side27967,Group346.side27967_sound⟩
def t27968 : Card gx false := ⟨Group346.side27968,Group346.side27968_sound⟩
def t27969 : Card gx false := ⟨Group346.side27969,Group346.side27969_sound⟩
def t27970 : Card gx false := ⟨Group346.side27970,Group346.side27970_sound⟩
def t27971 : Card gx false := ⟨Group346.side27971,Group346.side27971_sound⟩
def t27972 : Card gx false := ⟨Group346.side27972,Group346.side27972_sound⟩
def t27973 : Card gx false := ⟨Group346.side27973,Group346.side27973_sound⟩
def t27974 : Card gx false := ⟨Group346.side27974,Group346.side27974_sound⟩
def t27975 : Card gx false := ⟨Group346.side27975,Group346.side27975_sound⟩
def t27976 : Card gx false := ⟨Group347.side27976,Group347.side27976_sound⟩
def t27977 : Card gx false := ⟨Group347.side27977,Group347.side27977_sound⟩
def t27978 : Card gx false := ⟨Group347.side27978,Group347.side27978_sound⟩
def t27979 : Card gx false := ⟨Group347.side27979,Group347.side27979_sound⟩
def t27980 : Card gx false := ⟨Group347.side27980,Group347.side27980_sound⟩
def t27981 : Card gy true := ⟨Group347.side27981,Group347.side27981_sound⟩
def t27982 : Card gy true := ⟨Group347.side27982,Group347.side27982_sound⟩
def t27983 : Card gx false := ⟨Group347.side27983,Group347.side27983_sound⟩
def t27984 : Card gx false := ⟨Group347.side27984,Group347.side27984_sound⟩
def t27985 : Card gy true := ⟨Group347.side27985,Group347.side27985_sound⟩
def t27986 : Card gx false := ⟨Group347.side27986,Group347.side27986_sound⟩
def t27987 : Card gx false := ⟨Group347.side27987,Group347.side27987_sound⟩
def t27988 : Card gx false := ⟨Group347.side27988,Group347.side27988_sound⟩
def t27989 : Card gy true := ⟨Group347.side27989,Group347.side27989_sound⟩
def t27990 : Card gx false := ⟨Group347.side27990,Group347.side27990_sound⟩
def t27991 : Card gx false := ⟨Group347.side27991,Group347.side27991_sound⟩
def t27992 : Card gx false := ⟨Group347.side27992,Group347.side27992_sound⟩
def t27993 : Card gx false := ⟨Group347.side27993,Group347.side27993_sound⟩
def t27994 : Card gx false := ⟨Group347.side27994,Group347.side27994_sound⟩
def t27995 : Card gx false := ⟨Group347.side27995,Group347.side27995_sound⟩
def t27996 : Card gx false := ⟨Group347.side27996,Group347.side27996_sound⟩
def t27997 : Card gx false := ⟨Group347.side27997,Group347.side27997_sound⟩
def t27998 : Card gx false := ⟨Group347.side27998,Group347.side27998_sound⟩
def t27999 : Card gx false := ⟨Group347.side27999,Group347.side27999_sound⟩
def t28000 : Card gx false := ⟨Group347.side28000,Group347.side28000_sound⟩
def t28001 : Card gx false := ⟨Group347.side28001,Group347.side28001_sound⟩
def t28002 : Card gx false := ⟨Group347.side28002,Group347.side28002_sound⟩
def t28003 : Card gx false := ⟨Group347.side28003,Group347.side28003_sound⟩
def t28004 : Card gx false := ⟨Group347.side28004,Group347.side28004_sound⟩
def t28005 : Card gx false := ⟨Group347.side28005,Group347.side28005_sound⟩
def t28006 : Card gx false := ⟨Group347.side28006,Group347.side28006_sound⟩
def t28007 : Card gx false := ⟨Group347.side28007,Group347.side28007_sound⟩
def t28008 : Card gx false := ⟨Group347.side28008,Group347.side28008_sound⟩
def t28009 : Card gx false := ⟨Group347.side28009,Group347.side28009_sound⟩
def t28010 : Card gx false := ⟨Group347.side28010,Group347.side28010_sound⟩
def t28011 : Card gx false := ⟨Group347.side28011,Group347.side28011_sound⟩
def t28012 : Card gx false := ⟨Group347.side28012,Group347.side28012_sound⟩
def t28013 : Card gx false := ⟨Group347.side28013,Group347.side28013_sound⟩
def t28014 : Card gx false := ⟨Group347.side28014,Group347.side28014_sound⟩
def t28015 : Card gx false := ⟨Group347.side28015,Group347.side28015_sound⟩
def t28016 : Card gx false := ⟨Group347.side28016,Group347.side28016_sound⟩
def t28017 : Card gx false := ⟨Group347.side28017,Group347.side28017_sound⟩
def t28018 : Card gx false := ⟨Group347.side28018,Group347.side28018_sound⟩
def t28019 : Card gx false := ⟨Group347.side28019,Group347.side28019_sound⟩
def t28020 : Card gx false := ⟨Group347.side28020,Group347.side28020_sound⟩
def t28021 : Card gx false := ⟨Group347.side28021,Group347.side28021_sound⟩
def t28022 : Card gx false := ⟨Group347.side28022,Group347.side28022_sound⟩
def t28023 : Card gx false := ⟨Group347.side28023,Group347.side28023_sound⟩
def t28024 : Card gx false := ⟨Group347.side28024,Group347.side28024_sound⟩
def t28025 : Card gx false := ⟨Group347.side28025,Group347.side28025_sound⟩
def t28026 : Card gx false := ⟨Group347.side28026,Group347.side28026_sound⟩
def t28027 : Card gx false := ⟨Group347.side28027,Group347.side28027_sound⟩
def t28028 : Card gx false := ⟨Group347.side28028,Group347.side28028_sound⟩
def t28029 : Card gx false := ⟨Group347.side28029,Group347.side28029_sound⟩
def t28030 : Card gx false := ⟨Group347.side28030,Group347.side28030_sound⟩
def t28031 : Card gx false := ⟨Group347.side28031,Group347.side28031_sound⟩
def t28032 : Card gx false := ⟨Group347.side28032,Group347.side28032_sound⟩
def t28033 : Card gx false := ⟨Group347.side28033,Group347.side28033_sound⟩
def t28034 : Card gx false := ⟨Group347.side28034,Group347.side28034_sound⟩
def t28035 : Card gx false := ⟨Group347.side28035,Group347.side28035_sound⟩
def t28036 : Card gx false := ⟨Group347.side28036,Group347.side28036_sound⟩
def t28037 : Card gx false := ⟨Group347.side28037,Group347.side28037_sound⟩
def t28038 : Card gx false := ⟨Group347.side28038,Group347.side28038_sound⟩
def t28039 : Card gx false := ⟨Group347.side28039,Group347.side28039_sound⟩
def t28040 : Card gx false := ⟨Group347.side28040,Group347.side28040_sound⟩
def t28041 : Card gx false := ⟨Group347.side28041,Group347.side28041_sound⟩
def t28042 : Card gx false := ⟨Group347.side28042,Group347.side28042_sound⟩
def t28043 : Card gx false := ⟨Group347.side28043,Group347.side28043_sound⟩
def t28044 : Card gx false := ⟨Group347.side28044,Group347.side28044_sound⟩
def t28045 : Card gx false := ⟨Group347.side28045,Group347.side28045_sound⟩
def t28046 : Card gx false := ⟨Group347.side28046,Group347.side28046_sound⟩
def t28047 : Card gx false := ⟨Group347.side28047,Group347.side28047_sound⟩
def t28048 : Card gy true := ⟨Group347.side28048,Group347.side28048_sound⟩
def t28049 : Card gx false := ⟨Group347.side28049,Group347.side28049_sound⟩
def t28050 : Card gx false := ⟨Group347.side28050,Group347.side28050_sound⟩
def t28051 : Card gx false := ⟨Group347.side28051,Group347.side28051_sound⟩
def t28052 : Card gx false := ⟨Group347.side28052,Group347.side28052_sound⟩
def t28053 : Card gx false := ⟨Group347.side28053,Group347.side28053_sound⟩
def t28054 : Card gx false := ⟨Group347.side28054,Group347.side28054_sound⟩
def t28055 : Card gx false := ⟨Group347.side28055,Group347.side28055_sound⟩
def t28056 : Card gx false := ⟨Group347.side28056,Group347.side28056_sound⟩
def t28057 : Card gx false := ⟨Group347.side28057,Group347.side28057_sound⟩
def t28058 : Card gx false := ⟨Group348.side28058,Group348.side28058_sound⟩
def t28059 : Card gx false := ⟨Group348.side28059,Group348.side28059_sound⟩
def t28060 : Card gx false := ⟨Group348.side28060,Group348.side28060_sound⟩
def t28061 : Card gx false := ⟨Group348.side28061,Group348.side28061_sound⟩
def t28062 : Card gx false := ⟨Group348.side28062,Group348.side28062_sound⟩
def t28063 : Card gx false := ⟨Group348.side28063,Group348.side28063_sound⟩
def t28064 : Card gx false := ⟨Group348.side28064,Group348.side28064_sound⟩
def t28065 : Card gx false := ⟨Group348.side28065,Group348.side28065_sound⟩
def t28066 : Card gx false := ⟨Group348.side28066,Group348.side28066_sound⟩
def t28067 : Card gx false := ⟨Group348.side28067,Group348.side28067_sound⟩
def t28068 : Card gx false := ⟨Group348.side28068,Group348.side28068_sound⟩
def t28069 : Card gx false := ⟨Group348.side28069,Group348.side28069_sound⟩
def t28070 : Card gx false := ⟨Group348.side28070,Group348.side28070_sound⟩
def t28071 : Card gx false := ⟨Group348.side28071,Group348.side28071_sound⟩
def t28072 : Card gx false := ⟨Group348.side28072,Group348.side28072_sound⟩
def t28073 : Card gx false := ⟨Group348.side28073,Group348.side28073_sound⟩
def t28074 : Card gx false := ⟨Group348.side28074,Group348.side28074_sound⟩
def t28075 : Card gx false := ⟨Group348.side28075,Group348.side28075_sound⟩
def t28076 : Card gx false := ⟨Group348.side28076,Group348.side28076_sound⟩
def t28077 : Card gx false := ⟨Group348.side28077,Group348.side28077_sound⟩
def t28078 : Card gx false := ⟨Group348.side28078,Group348.side28078_sound⟩
def t28079 : Card gx false := ⟨Group348.side28079,Group348.side28079_sound⟩
def t28080 : Card gx false := ⟨Group348.side28080,Group348.side28080_sound⟩
def t28081 : Card gx false := ⟨Group348.side28081,Group348.side28081_sound⟩
def t28082 : Card gx false := ⟨Group348.side28082,Group348.side28082_sound⟩
def t28083 : Card gx false := ⟨Group348.side28083,Group348.side28083_sound⟩
def t28084 : Card gx false := ⟨Group348.side28084,Group348.side28084_sound⟩
def t28085 : Card gx false := ⟨Group348.side28085,Group348.side28085_sound⟩
def t28086 : Card gx false := ⟨Group348.side28086,Group348.side28086_sound⟩
def t28087 : Card gx false := ⟨Group348.side28087,Group348.side28087_sound⟩
def t28088 : Card gx false := ⟨Group348.side28088,Group348.side28088_sound⟩
def t28089 : Card gx false := ⟨Group348.side28089,Group348.side28089_sound⟩
def t28090 : Card gx false := ⟨Group348.side28090,Group348.side28090_sound⟩
def t28091 : Card gx false := ⟨Group348.side28091,Group348.side28091_sound⟩
def t28092 : Card gx false := ⟨Group348.side28092,Group348.side28092_sound⟩
def t28093 : Card gx false := ⟨Group348.side28093,Group348.side28093_sound⟩
def t28094 : Card gx false := ⟨Group348.side28094,Group348.side28094_sound⟩
def t28095 : Card gx false := ⟨Group348.side28095,Group348.side28095_sound⟩
def t28096 : Card gx false := ⟨Group348.side28096,Group348.side28096_sound⟩
def t28097 : Card gx false := ⟨Group348.side28097,Group348.side28097_sound⟩
def t28098 : Card gx false := ⟨Group348.side28098,Group348.side28098_sound⟩
def t28099 : Card gx false := ⟨Group348.side28099,Group348.side28099_sound⟩
def t28100 : Card gx false := ⟨Group348.side28100,Group348.side28100_sound⟩
def t28101 : Card gx false := ⟨Group348.side28101,Group348.side28101_sound⟩
def t28102 : Card gx false := ⟨Group348.side28102,Group348.side28102_sound⟩
def t28103 : Card gx false := ⟨Group348.side28103,Group348.side28103_sound⟩
def t28104 : Card gx false := ⟨Group348.side28104,Group348.side28104_sound⟩
def t28105 : Card gx false := ⟨Group348.side28105,Group348.side28105_sound⟩
def t28106 : Card gx false := ⟨Group348.side28106,Group348.side28106_sound⟩
def t28107 : Card gx false := ⟨Group348.side28107,Group348.side28107_sound⟩
def t28108 : Card gx false := ⟨Group348.side28108,Group348.side28108_sound⟩
def t28109 : Card gx false := ⟨Group348.side28109,Group348.side28109_sound⟩
def t28110 : Card gx false := ⟨Group348.side28110,Group348.side28110_sound⟩
def t28111 : Card gx false := ⟨Group348.side28111,Group348.side28111_sound⟩
def t28112 : Card gx false := ⟨Group348.side28112,Group348.side28112_sound⟩
def t28113 : Card gx false := ⟨Group348.side28113,Group348.side28113_sound⟩
def t28114 : Card gx false := ⟨Group348.side28114,Group348.side28114_sound⟩
def t28115 : Card gx false := ⟨Group348.side28115,Group348.side28115_sound⟩
def t28116 : Card gx false := ⟨Group348.side28116,Group348.side28116_sound⟩
def t28117 : Card gx false := ⟨Group348.side28117,Group348.side28117_sound⟩
def t28118 : Card gx false := ⟨Group348.side28118,Group348.side28118_sound⟩
def t28119 : Card gx false := ⟨Group348.side28119,Group348.side28119_sound⟩
def t28120 : Card gx false := ⟨Group348.side28120,Group348.side28120_sound⟩
def t28121 : Card gx false := ⟨Group348.side28121,Group348.side28121_sound⟩
def t28122 : Card gx false := ⟨Group348.side28122,Group348.side28122_sound⟩
def t28123 : Card gx false := ⟨Group348.side28123,Group348.side28123_sound⟩
def t28124 : Card gx false := ⟨Group348.side28124,Group348.side28124_sound⟩
def t28125 : Card gx false := ⟨Group348.side28125,Group348.side28125_sound⟩
def t28126 : Card gy true := ⟨Group348.side28126,Group348.side28126_sound⟩
def t28127 : Card gy true := ⟨Group348.side28127,Group348.side28127_sound⟩
def t28128 : Card gy true := ⟨Group348.side28128,Group348.side28128_sound⟩
def t28129 : Card gx false := ⟨Group348.side28129,Group348.side28129_sound⟩
def t28130 : Card gx false := ⟨Group348.side28130,Group348.side28130_sound⟩
def t28131 : Card gx false := ⟨Group348.side28131,Group348.side28131_sound⟩
def t28132 : Card gx false := ⟨Group348.side28132,Group348.side28132_sound⟩
def t28133 : Card gx false := ⟨Group348.side28133,Group348.side28133_sound⟩
def t28134 : Card gx false := ⟨Group348.side28134,Group348.side28134_sound⟩
def t28135 : Card gx false := ⟨Group348.side28135,Group348.side28135_sound⟩
def t28136 : Card gx false := ⟨Group348.side28136,Group348.side28136_sound⟩
def t28137 : Card gx false := ⟨Group348.side28137,Group348.side28137_sound⟩
def t28138 : Card gx false := ⟨Group348.side28138,Group348.side28138_sound⟩
def t28139 : Card gx false := ⟨Group348.side28139,Group348.side28139_sound⟩
def t28140 : Card gx false := ⟨Group348.side28140,Group348.side28140_sound⟩
def t28141 : Card gx false := ⟨Group348.side28141,Group348.side28141_sound⟩
def t28142 : Card gy true := ⟨Group349.side28142,Group349.side28142_sound⟩
def t28143 : Card gy true := ⟨Group349.side28143,Group349.side28143_sound⟩
def t28144 : Card gx false := ⟨Group349.side28144,Group349.side28144_sound⟩
def t28145 : Card gx false := ⟨Group349.side28145,Group349.side28145_sound⟩
def t28146 : Card gy true := ⟨Group349.side28146,Group349.side28146_sound⟩
def t28147 : Card gy true := ⟨Group349.side28147,Group349.side28147_sound⟩
def t28148 : Card gx false := ⟨Group349.side28148,Group349.side28148_sound⟩
def t28149 : Card gx false := ⟨Group349.side28149,Group349.side28149_sound⟩
def t28150 : Card gx false := ⟨Group349.side28150,Group349.side28150_sound⟩
def t28151 : Card gx false := ⟨Group349.side28151,Group349.side28151_sound⟩
def t28152 : Card gy true := ⟨Group349.side28152,Group349.side28152_sound⟩
def t28153 : Card gy true := ⟨Group349.side28153,Group349.side28153_sound⟩
def t28154 : Card gx false := ⟨Group349.side28154,Group349.side28154_sound⟩
def t28155 : Card gx false := ⟨Group349.side28155,Group349.side28155_sound⟩
def t28156 : Card gx false := ⟨Group349.side28156,Group349.side28156_sound⟩
def t28157 : Card gx false := ⟨Group349.side28157,Group349.side28157_sound⟩
def t28158 : Card gx false := ⟨Group349.side28158,Group349.side28158_sound⟩
def t28159 : Card gx false := ⟨Group349.side28159,Group349.side28159_sound⟩
def t28160 : Card gx false := ⟨Group349.side28160,Group349.side28160_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t27416 t27417)
(.stop 95 t27418 t27417))
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t27416 t27419)
(.left false 187500000000000000000000000
(.stop 63 t27420 t27419)
(.stop 95 t27421 t27419)))
(.left false 125000000000000000000000000
(.stop 95 t27416 t27422)
(.right true 213750000000000000000000000
(.stop 95 t27418 t27426)
(.left false 187500000000000000000000000
(.stop 95 t27420 t27423)
(.left true 213750000000000000000000000
(.stop 95 t27425 t27423)
(.stop 95 t27424 t27423)))))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t27427 t27428)
(.left true 213750000000000000000000000
(.stop 63 t27431 t27430)
(.stop 95 t27429 t27430)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t27433 t27428)
(.stop 95 t27432 t27428))
(.left true 213750000000000000000000000
(.stop 95 t27433 t27430)
(.left false 437500000000000000000000000
(.stop 95 t27434 t27430)
(.right false 154687500000000000000000000
(.stop 95 t27435 t27436)
(.stop 127 t27435 t27437))))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27431 t27441)
(.stop 95 t27431 t27439))
(.right true 213750000000000000000000000
(.stop 95 t27429 t27441)
(.left false 312500000000000000000000000
(.stop 95 t27438 t27439)
(.stop 127 t27440 t27439))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27431 t27426)
(.left true 124687500000000000000000000
(.stop 63 t27447 t27423)
(.stop 95 t27446 t27423)))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27438 t27426)
(.stop 95 t27440 t27426))
(.left false 312500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t27438 t27442)
(.stop 95 t27438 t27443))
(.right false 360937500000000000000000000
(.stop 127 t27440 t27442)
(.left false 343750000000000000000000000
(.stop 127 t27444 t27443)
(.stop 127 t27445 t27443)))))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27433 t27441)
(.left true 124687500000000000000000000
(.stop 63 t27455 t27439)
(.stop 95 t27454 t27439)))
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27434 t27441)
(.right true 124687500000000000000000000
(.stop 95 t27435 t27453)
(.stop 95 t27435 t27452)))
(.left false 437500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t27434 t27448)
(.stop 127 t27434 t27449))
(.right false 257812500000000000000000000
(.stop 127 t27435 t27448)
(.left true 267187500000000000000000000
(.stop 95 t27451 t27449)
(.stop 191 t27450 t27449))))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27433 t27426)
(.left true 124687500000000000000000000
(.stop 95 t27455 t27423)
(.stop 127 t27454 t27423)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27432 t27463)
(.left false 437500000000000000000000000
(.stop 95 t27434 t27462)
(.stop 95 t27435 t27462)))
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27457 t27442)
(.stop 159 t27456 t27442))
(.left true 267187500000000000000000000
(.stop 127 t27457 t27443)
(.right true 267187500000000000000000000
(.stop 127 t27456 t27459)
(.stop 159 t27456 t27458))))
(.right false 360937500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27451 t27442)
(.right true 267187500000000000000000000
(.stop 127 t27450 t27461)
(.stop 191 t27450 t27460)))
(.left true 267187500000000000000000000
(.stop 127 t27451 t27443)
(.right true 267187500000000000000000000
(.stop 127 t27450 t27459)
(.stop 255 t27450 t27458)))))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27416 t27465)
(.stop 95 t27416 t27464))
(.right true 213750000000000000000000000
(.stop 63 t27416 t27471)
(.left false 62500000000000000000000000
(.stop 95 t27466 t27467)
(.right false 567187500000000000000000000
(.stop 95 t27468 t27469)
(.stop 95 t27468 t27470)))))
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t27420 t27465)
(.stop 95 t27421 t27465))
(.left false 187500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t27420 t27472)
(.stop 95 t27420 t27473))
(.left true 213750000000000000000000000
(.stop 95 t27425 t27464)
(.right false 464062500000000000000000000
(.stop 95 t27424 t27472)
(.stop 127 t27424 t27473)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t27418 t27489)
(.stop 95 t27418 t27488))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27477 t27469)
(.stop 95 t27477 t27470))
(.right false 567187500000000000000000000
(.stop 95 t27474 t27469)
(.left false 156250000000000000000000000
(.stop 95 t27475 t27470)
(.stop 127 t27476 t27470))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27487 t27467)
(.stop 127 t27486 t27467))
(.right false 567187500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t27478 t27469)
(.right true 267187500000000000000000000
(.stop 95 t27479 t27481)
(.stop 127 t27479 t27480)))
(.left false 218750000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27478 t27483)
(.stop 127 t27478 t27482))
(.right true 267187500000000000000000000
(.stop 95 t27479 t27483)
(.right false 592968750000000000000000000
(.stop 127 t27479 t27484)
(.stop 159 t27479 t27485))))))))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27431 t27465)
(.left false 312500000000000000000000000
(.stop 95 t27438 t27465)
(.stop 159 t27440 t27465)))
(.left true 213750000000000000000000000
(.stop 127 t27431 t27471)
(.right true 124687500000000000000000000
(.stop 63 t27429 t27489)
(.left false 312500000000000000000000000
(.stop 95 t27438 t27488)
(.stop 95 t27440 t27488)))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27447 t27464)
(.left false 312500000000000000000000000
(.stop 95 t27499 t27464)
(.stop 127 t27500 t27464)))
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t27438 t27472)
(.left false 281250000000000000000000000
(.stop 127 t27490 t27473)
(.right true 267187500000000000000000000
(.stop 95 t27491 t27493)
(.stop 159 t27491 t27492))))
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27440 t27495)
(.left false 343750000000000000000000000
(.stop 127 t27444 t27494)
(.stop 159 t27445 t27494)))
(.right true 267187500000000000000000000
(.stop 127 t27440 t27493)
(.left true 267187500000000000000000000
(.stop 127 t27498 t27492)
(.left false 343750000000000000000000000
(.stop 159 t27496 t27492)
(.stop 159 t27497 t27492)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27447 t27467)
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27499 t27469)
(.stop 95 t27499 t27470))
(.right false 567187500000000000000000000
(.stop 95 t27500 t27469)
(.stop 127 t27500 t27470))))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.left false 281250000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27490 t27481)
(.stop 191 t27490 t27480))
(.right true 267187500000000000000000000
(.stop 95 t27491 t27481)
(.left true 267187500000000000000000000
(.stop 127 t27502 t27480)
(.stop 159 t27501 t27480))))
(.right true 267187500000000000000000000
(.stop 127 t27438 t27483)
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27504 t27482)
(.right false 592968750000000000000000000
(.stop 127 t27503 t27484)
(.stop 159 t27503 t27485)))
(.left true 267187500000000000000000000
(.stop 127 t27502 t27482)
(.right false 592968750000000000000000000
(.stop 159 t27501 t27484)
(.stop 159 t27501 t27485))))))
(.right false 567187500000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27440 t27481)
(.left true 267187500000000000000000000
(.stop 159 t27498 t27480)
(.left false 343750000000000000000000000
(.stop 191 t27496 t27480)
(.stop 191 t27497 t27480))))
(.right true 267187500000000000000000000
(.stop 191 t27440 t27483)
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t27505 t27482)
(.stop 127 t27506 t27482))
(.left false 343750000000000000000000000
(.right false 592968750000000000000000000
(.stop 159 t27496 t27484)
(.stop 191 t27496 t27485))
(.stop 191 t27497 t27482)))))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27455 t27465)
(.stop 95 t27454 t27465))
(.right true 124687500000000000000000000
(.stop 63 t27433 t27489)
(.stop 95 t27433 t27488)))
(.right false 515625000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27432 t27512)
(.left false 437500000000000000000000000
(.stop 95 t27434 t27511)
(.stop 127 t27435 t27511)))
(.right true 124687500000000000000000000
(.stop 95 t27432 t27489)
(.left false 437500000000000000000000000
(.stop 95 t27434 t27488)
(.stop 127 t27435 t27488)))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27455 t27464)
(.left false 437500000000000000000000000
(.stop 127 t27509 t27464)
(.stop 127 t27510 t27464)))
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27434 t27495)
(.left true 267187500000000000000000000
(.stop 127 t27457 t27494)
(.stop 191 t27456 t27494)))
(.right true 267187500000000000000000000
(.stop 159 t27434 t27493)
(.left true 267187500000000000000000000
(.stop 159 t27457 t27492)
(.left false 406250000000000000000000000
(.stop 159 t27507 t27492)
(.stop 159 t27508 t27492)))))
(.right false 464062500000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t27451 t27472)
(.right true 267187500000000000000000000
(.stop 127 t27450 t27495)
(.stop 255 t27450 t27494)))
(.right true 267187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27451 t27493)
(.stop 159 t27450 t27493))
(.left true 267187500000000000000000000
(.stop 159 t27451 t27492)
(.stop 255 t27450 t27492))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 127 t27455 t27467)
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27509 t27469)
(.stop 127 t27509 t27470))
(.stop 127 t27510 t27467)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27457 t27481)
(.stop 127 t27456 t27481))
(.left true 267187500000000000000000000
(.stop 127 t27457 t27483)
(.stop 159 t27456 t27483)))
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27457 t27480)
(.left false 406250000000000000000000000
(.stop 159 t27507 t27480)
(.stop 159 t27508 t27480)))
(.left true 267187500000000000000000000
(.stop 159 t27457 t27482)
(.left false 406250000000000000000000000
(.stop 191 t27507 t27482)
(.stop 159 t27508 t27482)))))
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27451 t27481)
(.stop 159 t27450 t27481))
(.left true 267187500000000000000000000
(.stop 127 t27451 t27483)
(.stop 159 t27450 t27483)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t27451 t27480)
(.stop 159 t27451 t27482))
(.right false 567187500000000000000000000
(.stop 255 t27450 t27480)
(.stop 191 t27450 t27482))))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t27416 t27524)
(.stop 95 t27416 t27525))
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t27466 t27513)
(.right false 670312500000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27516 t27515)
(.stop 95 t27514 t27515))
(.left true 213750000000000000000000000
(.stop 95 t27516 t27518)
(.left false 93750000000000000000000000
(.stop 95 t27517 t27518)
(.stop 95 t27519 t27518)))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t27466 t27520)
(.stop 95 t27466 t27521))
(.right false 773437500000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27516 t27520)
(.left false 93750000000000000000000000
(.stop 95 t27517 t27520)
(.stop 127 t27519 t27520)))
(.left true 213750000000000000000000000
(.stop 127 t27516 t27521)
(.left false 93750000000000000000000000
(.stop 95 t27517 t27521)
(.right true 267187500000000000000000000
(.stop 95 t27519 t27523)
(.stop 95 t27519 t27522))))))))
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t27418 t27554)
(.stop 127 t27418 t27553))
(.right true 124687500000000000000000000
(.stop 63 t27418 t27556)
(.left false 187500000000000000000000000
(.stop 63 t27420 t27555)
(.stop 95 t27421 t27555))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27477 t27515)
(.left true 124687500000000000000000000
(.stop 95 t27533 t27518)
(.stop 95 t27532 t27518)))
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 127 t27475 t27515)
(.right true 267187500000000000000000000
(.stop 95 t27476 t27527)
(.stop 127 t27476 t27526)))
(.left false 156250000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27475 t27529)
(.stop 127 t27475 t27528))
(.right true 267187500000000000000000000
(.stop 95 t27476 t27529)
(.right false 696093750000000000000000000
(.stop 127 t27476 t27530)
(.stop 127 t27476 t27531))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27487 t27513)
(.right false 670312500000000000000000000
(.stop 95 t27486 t27515)
(.stop 127 t27486 t27518)))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27478 t27527)
(.right false 644531250000000000000000000
(.stop 127 t27478 t27534)
(.stop 191 t27478 t27535)))
(.right true 267187500000000000000000000
(.stop 95 t27479 t27527)
(.right false 644531250000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27537 t27534)
(.stop 159 t27536 t27534))
(.left true 267187500000000000000000000
(.stop 127 t27537 t27535)
(.stop 191 t27536 t27535)))))
(.left false 218750000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27478 t27529)
(.right false 696093750000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27539 t27530)
(.stop 159 t27538 t27530))
(.left true 267187500000000000000000000
(.stop 127 t27539 t27531)
(.left false 203125000000000000000000000
(.stop 127 t27540 t27531)
(.stop 159 t27541 t27531)))))
(.right true 267187500000000000000000000
(.stop 95 t27479 t27529)
(.left true 267187500000000000000000000
(.stop 159 t27537 t27528)
(.right false 696093750000000000000000000
(.left false 234375000000000000000000000
(.stop 159 t27542 t27530)
(.stop 159 t27543 t27530))
(.left false 234375000000000000000000000
(.stop 159 t27542 t27531)
(.stop 191 t27543 t27531)))))))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27533 t27520)
(.stop 127 t27532 t27520))
(.left true 124687500000000000000000000
(.stop 95 t27533 t27521)
(.stop 127 t27532 t27521)))
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27475 t27545)
(.stop 127 t27475 t27544))
(.right true 267187500000000000000000000
(.stop 95 t27476 t27545)
(.right false 747656250000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t27546 t27547)
(.stop 127 t27548 t27547))
(.left false 171875000000000000000000000
(.stop 127 t27546 t27549)
(.stop 159 t27548 t27549)))))
(.left false 156250000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27475 t27523)
(.stop 159 t27475 t27522))
(.right true 267187500000000000000000000
(.stop 95 t27476 t27523)
(.right false 799218750000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t27546 t27550)
(.stop 159 t27548 t27550))
(.left false 171875000000000000000000000
(.stop 127 t27546 t27551)
(.stop 159 t27548 t27551)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 127 t27487 t27552)
(.right false 773437500000000000000000000
(.stop 127 t27486 t27520)
(.right true 267187500000000000000000000
(.stop 95 t27486 t27523)
(.stop 127 t27486 t27522))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27478 t27545)
(.right false 747656250000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27539 t27547)
(.left false 203125000000000000000000000
(.stop 127 t27540 t27547)
(.stop 159 t27541 t27547)))
(.left true 267187500000000000000000000
(.stop 127 t27539 t27549)
(.left false 203125000000000000000000000
(.stop 159 t27540 t27549)
(.stop 159 t27541 t27549)))))
(.right true 267187500000000000000000000
(.stop 95 t27479 t27545)
(.left true 267187500000000000000000000
(.stop 159 t27537 t27544)
(.right false 747656250000000000000000000
(.left false 234375000000000000000000000
(.stop 191 t27542 t27547)
(.stop 191 t27543 t27547))
(.left false 234375000000000000000000000
(.stop 191 t27542 t27549)
(.stop 191 t27543 t27549))))))
(.left false 218750000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27478 t27523)
(.right false 799218750000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27539 t27550)
(.left false 203125000000000000000000000
(.stop 159 t27540 t27550)
(.stop 159 t27541 t27550)))
(.left true 267187500000000000000000000
(.stop 127 t27539 t27551)
(.left false 203125000000000000000000000
(.stop 127 t27540 t27551)
(.stop 159 t27541 t27551)))))
(.right true 267187500000000000000000000
(.stop 95 t27479 t27523)
(.left true 267187500000000000000000000
(.stop 159 t27537 t27522)
(.right false 799218750000000000000000000
(.left false 234375000000000000000000000
(.stop 159 t27542 t27550)
(.stop 191 t27543 t27550))
(.left false 234375000000000000000000000
(.stop 159 t27542 t27551)
(.stop 159 t27543 t27551))))))))))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t27431 t27564)
(.stop 95 t27429 t27564))
(.right false 721875000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27431 t27553)
(.left false 312500000000000000000000000
(.stop 95 t27438 t27553)
(.stop 95 t27440 t27553)))
(.left true 213750000000000000000000000
(.stop 95 t27431 t27555)
(.left false 312500000000000000000000000
(.stop 95 t27438 t27555)
(.stop 95 t27440 t27555)))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27562 t27513)
(.stop 95 t27563 t27513))
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27499 t27515)
(.stop 127 t27499 t27518))
(.right false 670312500000000000000000000
(.stop 127 t27500 t27515)
(.stop 127 t27500 t27518))))
(.left true 124687500000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t27562 t27552)
(.stop 127 t27563 t27552))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t27499 t27520)
(.right true 267187500000000000000000000
(.stop 95 t27499 t27523)
(.stop 127 t27499 t27522)))
(.right false 773437500000000000000000000
(.stop 127 t27500 t27520)
(.stop 127 t27500 t27521)))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27438 t27527)
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27504 t27526)
(.right false 644531250000000000000000000
(.stop 159 t27503 t27534)
(.left false 265625000000000000000000000
(.stop 159 t27557 t27535)
(.stop 159 t27558 t27535))))
(.left true 267187500000000000000000000
(.stop 159 t27502 t27526)
(.right false 644531250000000000000000000
(.stop 255 t27501 t27534)
(.stop 319 t27501 t27535)))))
(.right true 267187500000000000000000000
(.stop 159 t27438 t27529)
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27504 t27528)
(.right false 696093750000000000000000000
(.left false 265625000000000000000000000
(.stop 191 t27557 t27530)
(.stop 191 t27558 t27530))
(.left false 265625000000000000000000000
(.stop 191 t27557 t27531)
(.stop 191 t27558 t27531))))
(.left true 267187500000000000000000000
(.stop 159 t27502 t27528)
(.right false 696093750000000000000000000
(.left false 296875000000000000000000000
(.stop 191 t27559 t27530)
(.stop 159 t27560 t27530))
(.left false 296875000000000000000000000
(.stop 191 t27559 t27531)
(.stop 159 t27560 t27531)))))))
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27498 t27527)
(.stop 159 t27561 t27527))
(.left true 267187500000000000000000000
(.stop 127 t27498 t27529)
(.stop 159 t27561 t27529)))
(.right false 670312500000000000000000000
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t27505 t27526)
(.stop 159 t27506 t27526))
(.left false 343750000000000000000000000
(.right false 644531250000000000000000000
(.stop 191 t27496 t27534)
(.stop 191 t27496 t27535))
(.stop 255 t27497 t27526)))
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t27505 t27528)
(.stop 159 t27506 t27528))
(.left false 343750000000000000000000000
(.right false 696093750000000000000000000
(.stop 191 t27496 t27530)
(.stop 191 t27496 t27531))
(.stop 191 t27497 t27528))))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27438 t27545)
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27504 t27544)
(.right false 747656250000000000000000000
(.left false 265625000000000000000000000
(.stop 191 t27557 t27547)
(.stop 191 t27558 t27547))
(.left false 265625000000000000000000000
(.stop 191 t27557 t27549)
(.stop 191 t27558 t27549))))
(.left true 267187500000000000000000000
(.stop 159 t27502 t27544)
(.right false 747656250000000000000000000
(.stop 255 t27501 t27547)
(.stop 255 t27501 t27549)))))
(.right true 267187500000000000000000000
(.stop 159 t27438 t27523)
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27504 t27522)
(.right false 799218750000000000000000000
(.left false 265625000000000000000000000
(.stop 159 t27557 t27550)
(.stop 159 t27558 t27550))
(.stop 191 t27503 t27551)))
(.left true 267187500000000000000000000
(.stop 159 t27502 t27522)
(.right false 799218750000000000000000000
(.stop 191 t27501 t27550)
(.stop 159 t27501 t27551))))))
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27498 t27545)
(.stop 159 t27561 t27545))
(.left true 267187500000000000000000000
(.stop 127 t27498 t27523)
(.stop 159 t27561 t27523)))
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t27505 t27544)
(.stop 127 t27506 t27544))
(.stop 255 t27498 t27522))
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.stop 255 t27496 t27544)
(.stop 159 t27497 t27544))
(.left false 343750000000000000000000000
(.stop 191 t27496 t27522)
(.stop 159 t27497 t27522)))))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27433 t27564)
(.right false 721875000000000000000000000
(.stop 95 t27433 t27553)
(.stop 95 t27433 t27555)))
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27432 t27554)
(.stop 95 t27432 t27556))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27434 t27553)
(.stop 127 t27435 t27553))
(.left false 437500000000000000000000000
(.stop 95 t27434 t27555)
(.stop 127 t27435 t27555)))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27569 t27513)
(.stop 127 t27568 t27513))
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27509 t27515)
(.stop 127 t27509 t27518))
(.right false 670312500000000000000000000
(.stop 127 t27510 t27515)
(.stop 127 t27510 t27518))))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27569 t27552)
(.stop 127 t27568 t27552))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t27509 t27520)
(.stop 127 t27509 t27521))
(.stop 159 t27510 t27552))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27457 t27527)
(.stop 159 t27456 t27527))
(.left true 267187500000000000000000000
(.stop 127 t27457 t27529)
(.stop 159 t27456 t27529)))
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t27457 t27526)
(.stop 159 t27457 t27528))
(.right false 670312500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27507 t27526)
(.stop 159 t27508 t27526))
(.left false 406250000000000000000000000
(.stop 159 t27507 t27528)
(.stop 159 t27508 t27528)))))
(.right true 267187500000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27451 t27565)
(.right false 670312500000000000000000000
(.stop 159 t27450 t27527)
(.stop 127 t27450 t27529)))
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t27451 t27526)
(.stop 127 t27451 t27528))
(.right false 670312500000000000000000000
(.stop 159 t27450 t27526)
(.stop 159 t27450 t27528)))))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27457 t27545)
(.stop 159 t27456 t27545))
(.stop 191 t27434 t27523))
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t27457 t27544)
(.stop 159 t27457 t27522))
(.right false 773437500000000000000000000
(.stop 191 t27456 t27544)
(.stop 191 t27456 t27522))))
(.right true 267187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27451 t27567)
(.stop 159 t27450 t27567))
(.left true 267187500000000000000000000
(.stop 159 t27451 t27566)
(.stop 191 t27450 t27566)))))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t27572 t27428)
(.left false 562500000000000000000000000
(.stop 95 t27570 t27428)
(.stop 95 t27571 t27428)))
(.left true 213750000000000000000000000
(.stop 95 t27572 t27430)
(.right false 154687500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27570 t27436)
(.right true 213750000000000000000000000
(.stop 95 t27571 t27574)
(.stop 95 t27571 t27573)))
(.left false 562500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27570 t27576)
(.stop 127 t27570 t27575))
(.right true 213750000000000000000000000
(.stop 95 t27571 t27576)
(.right false 180468750000000000000000000
(.stop 127 t27571 t27577)
(.left true 267187500000000000000000000
(.stop 95 t27580 t27579)
(.stop 127 t27578 t27579))))))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t27587 t27428)
(.left false 687500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t27581 t27582)
(.stop 95 t27581 t27583))
(.right false 51562500000000000000000000
(.stop 95 t27584 t27582)
(.right true 213750000000000000000000000
(.stop 95 t27584 t27586)
(.stop 127 t27584 t27585)))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27603 t27430)
(.stop 95 t27602 t27430))
(.right false 154687500000000000000000000
(.left false 687500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27581 t27574)
(.right false 128906250000000000000000000
(.stop 95 t27581 t27588)
(.stop 127 t27581 t27589)))
(.right true 213750000000000000000000000
(.stop 127 t27584 t27574)
(.left true 267187500000000000000000000
(.stop 95 t27591 t27573)
(.right false 128906250000000000000000000
(.stop 95 t27590 t27588)
(.stop 127 t27590 t27589)))))
(.left false 687500000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27581 t27597)
(.stop 95 t27581 t27596))
(.left true 267187500000000000000000000
(.stop 95 t27595 t27575)
(.right false 180468750000000000000000000
(.stop 127 t27592 t27577)
(.left false 656250000000000000000000000
(.stop 127 t27593 t27579)
(.stop 159 t27594 t27579)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27584 t27597)
(.stop 127 t27584 t27596))
(.left true 267187500000000000000000000
(.stop 95 t27591 t27575)
(.right false 180468750000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t27598 t27577)
(.stop 127 t27599 t27577))
(.left false 718750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27598 t27601)
(.stop 159 t27598 t27600))
(.right true 267187500000000000000000000
(.stop 127 t27599 t27601)
(.stop 255 t27599 t27600)))))))))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27623 t27419)
(.right true 213750000000000000000000000
(.stop 95 t27622 t27441)
(.stop 95 t27622 t27439)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 127 t27621 t27453)
(.left false 562500000000000000000000000
(.stop 127 t27570 t27452)
(.right false 257812500000000000000000000
(.stop 95 t27571 t27619)
(.stop 95 t27571 t27620))))
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27607 t27448)
(.right false 232031250000000000000000000
(.stop 127 t27604 t27605)
(.stop 127 t27604 t27606)))
(.left true 267187500000000000000000000
(.stop 95 t27580 t27448)
(.right false 232031250000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t27608 t27605)
(.stop 127 t27609 t27605))
(.left false 593750000000000000000000000
(.stop 127 t27608 t27606)
(.right true 267187500000000000000000000
(.stop 127 t27609 t27611)
(.stop 127 t27609 t27610))))))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27607 t27449)
(.right false 283593750000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t27612 t27613)
(.stop 127 t27614 t27613))
(.left false 531250000000000000000000000
(.stop 127 t27612 t27615)
(.stop 159 t27614 t27615))))
(.left true 267187500000000000000000000
(.stop 127 t27580 t27449)
(.right true 267187500000000000000000000
(.stop 255 t27578 t27618)
(.right false 283593750000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t27608 t27616)
(.stop 159 t27609 t27616))
(.left false 593750000000000000000000000
(.stop 159 t27608 t27617)
(.stop 159 t27609 t27617)))))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27603 t27419)
(.right true 213750000000000000000000000
(.stop 95 t27602 t27441)
(.stop 95 t27602 t27439)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t27581 t27453)
(.stop 95 t27584 t27453))
(.left false 687500000000000000000000000
(.right false 257812500000000000000000000
(.stop 127 t27581 t27619)
(.stop 127 t27581 t27620))
(.right false 257812500000000000000000000
(.stop 127 t27584 t27619)
(.stop 127 t27584 t27620))))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27595 t27448)
(.right false 232031250000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t27593 t27605)
(.right true 267187500000000000000000000
(.stop 127 t27594 t27625)
(.stop 159 t27594 t27624)))
(.left false 656250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27593 t27611)
(.stop 159 t27593 t27610))
(.right true 267187500000000000000000000
(.stop 127 t27594 t27611)
(.right false 244921875000000000000000000
(.stop 159 t27594 t27626)
(.stop 191 t27594 t27627))))))
(.left true 267187500000000000000000000
(.stop 127 t27591 t27448)
(.right false 232031250000000000000000000
(.left false 718750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27598 t27625)
(.right false 219140625000000000000000000
(.stop 159 t27598 t27628)
(.stop 191 t27598 t27629)))
(.right true 267187500000000000000000000
(.stop 127 t27599 t27625)
(.right false 219140625000000000000000000
(.stop 159 t27599 t27628)
(.stop 191 t27599 t27629))))
(.left false 718750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27598 t27611)
(.right false 244921875000000000000000000
(.stop 191 t27598 t27626)
(.stop 255 t27598 t27627)))
(.right true 267187500000000000000000000
(.stop 127 t27599 t27611)
(.right false 244921875000000000000000000
(.stop 191 t27599 t27626)
(.stop 255 t27599 t27627)))))))
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27595 t27449)
(.right true 267187500000000000000000000
(.right false 283593750000000000000000000
(.stop 159 t27592 t27632)
(.stop 159 t27592 t27633))
(.right false 283593750000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t27593 t27616)
(.right false 270703125000000000000000000
(.stop 191 t27594 t27630)
(.stop 191 t27594 t27631)))
(.left false 656250000000000000000000000
(.stop 255 t27593 t27617)
(.stop 255 t27594 t27617)))))
(.left true 267187500000000000000000000
(.stop 127 t27591 t27449)
(.right true 267187500000000000000000000
(.right false 283593750000000000000000000
(.stop 159 t27590 t27632)
(.stop 159 t27590 t27633))
(.right false 283593750000000000000000000
(.left false 718750000000000000000000000
(.right false 270703125000000000000000000
(.stop 191 t27598 t27630)
(.stop 191 t27598 t27631))
(.right false 270703125000000000000000000
(.stop 255 t27599 t27630)
(.stop 191 t27599 t27631)))
(.left false 718750000000000000000000000
(.stop 255 t27598 t27617)
(.stop 255 t27599 t27617))))))))))
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t27572 t27426)
(.left true 124687500000000000000000000
(.stop 95 t27623 t27423)
(.right false 360937500000000000000000000
(.stop 95 t27622 t27442)
(.stop 95 t27622 t27443))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27570 t27463)
(.stop 95 t27571 t27463))
(.left false 562500000000000000000000000
(.stop 127 t27570 t27462)
(.right false 360937500000000000000000000
(.stop 127 t27571 t27636)
(.stop 127 t27571 t27637))))
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27607 t27442)
(.right true 267187500000000000000000000
(.stop 159 t27604 t27461)
(.left false 531250000000000000000000000
(.stop 159 t27612 t27460)
(.stop 255 t27614 t27460))))
(.left true 267187500000000000000000000
(.stop 159 t27580 t27442)
(.right true 267187500000000000000000000
(.stop 359 t27578 t27461)
(.right false 335156250000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t27608 t27634)
(.stop 191 t27609 t27634))
(.stop 255 t27578 t27635)))))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27607 t27443)
(.right true 267187500000000000000000000
(.stop 159 t27604 t27459)
(.left false 531250000000000000000000000
(.stop 191 t27612 t27458)
(.stop 191 t27614 t27458))))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27580 t27459)
(.stop 159 t27580 t27458))
(.right true 267187500000000000000000000
(.stop 159 t27578 t27459)
(.left false 593750000000000000000000000
(.stop 255 t27608 t27458)
(.stop 255 t27609 t27458))))))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27603 t27426)
(.stop 95 t27602 t27426))
(.left true 124687500000000000000000000
(.stop 95 t27603 t27423)
(.right false 360937500000000000000000000
(.stop 95 t27602 t27442)
(.stop 95 t27602 t27443))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t27581 t27463)
(.stop 95 t27584 t27463))
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t27581 t27636)
(.stop 127 t27581 t27637))
(.right false 360937500000000000000000000
(.stop 127 t27584 t27636)
(.stop 127 t27584 t27637))))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t27595 t27442)
(.right true 267187500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t27593 t27461)
(.stop 159 t27594 t27461))
(.right false 335156250000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t27593 t27634)
(.stop 191 t27594 t27634))
(.left false 656250000000000000000000000
(.stop 159 t27593 t27635)
(.stop 159 t27594 t27635)))))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27591 t27461)
(.stop 127 t27591 t27460))
(.right true 267187500000000000000000000
(.right true 244921875000000000000000000
(.stop 127 t27590 t27639)
(.stop 159 t27590 t27638))
(.right false 335156250000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t27598 t27634)
(.stop 159 t27599 t27634))
(.stop 255 t27590 t27635)))))
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27595 t27459)
(.stop 159 t27595 t27458))
(.right true 267187500000000000000000000
(.stop 159 t27592 t27459)
(.right false 386718750000000000000000000
(.stop 191 t27592 t27640)
(.stop 159 t27592 t27641))))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27591 t27459)
(.stop 159 t27591 t27458))
(.right true 267187500000000000000000000
(.stop 159 t27590 t27459)
(.right false 386718750000000000000000000
(.stop 159 t27590 t27640)
(.stop 159 t27590 t27641)))))))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 213750000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t27656 t27428)
(.left true 124687500000000000000000000
(.stop 63 t27658 t27430)
(.stop 95 t27657 t27430)))
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t27642 t27582)
(.left true 267187500000000000000000000
(.stop 95 t27644 t27583)
(.right true 213750000000000000000000000
(.stop 95 t27643 t27586)
(.stop 95 t27643 t27585))))
(.right false 51562500000000000000000000
(.stop 95 t27645 t27582)
(.left true 267187500000000000000000000
(.stop 95 t27647 t27583)
(.right true 213750000000000000000000000
(.stop 95 t27646 t27586)
(.stop 95 t27646 t27585)))))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27642 t27655)
(.stop 127 t27642 t27654))
(.right true 124687500000000000000000000
(.stop 95 t27642 t27597)
(.stop 127 t27642 t27596)))
(.right false 154687500000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27645 t27655)
(.stop 127 t27645 t27654))
(.right true 124687500000000000000000000
(.stop 95 t27645 t27597)
(.stop 127 t27645 t27596))))
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27644 t27573)
(.right false 128906250000000000000000000
(.stop 127 t27643 t27588)
(.left false 781250000000000000000000000
(.stop 127 t27648 t27589)
(.stop 127 t27649 t27589))))
(.left true 267187500000000000000000000
(.stop 95 t27647 t27573)
(.right false 128906250000000000000000000
(.stop 127 t27646 t27588)
(.left false 843750000000000000000000000
(.stop 127 t27650 t27589)
(.stop 127 t27651 t27589)))))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27644 t27575)
(.right false 180468750000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t27648 t27577)
(.stop 159 t27649 t27577))
(.left false 781250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27648 t27601)
(.right false 193359375000000000000000000
(.stop 127 t27648 t27652)
(.stop 159 t27648 t27653)))
(.right true 267187500000000000000000000
(.stop 127 t27649 t27601)
(.right false 193359375000000000000000000
(.stop 127 t27649 t27652)
(.stop 159 t27649 t27653))))))
(.left true 267187500000000000000000000
(.stop 95 t27647 t27575)
(.right false 180468750000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t27650 t27577)
(.stop 127 t27651 t27577))
(.left false 843750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27650 t27601)
(.stop 159 t27650 t27600))
(.stop 191 t27651 t27579)))))))))
(.left true 213750000000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t27667 t27428)
(.left true 124687500000000000000000000
(.stop 63 t27669 t27430)
(.stop 95 t27668 t27430)))
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t27659 t27582)
(.left true 267187500000000000000000000
(.stop 95 t27661 t27583)
(.right true 213750000000000000000000000
(.stop 95 t27660 t27586)
(.stop 127 t27660 t27585))))
(.right false 51562500000000000000000000
(.stop 95 t27662 t27582)
(.left true 267187500000000000000000000
(.stop 95 t27664 t27583)
(.right true 213750000000000000000000000
(.stop 95 t27663 t27586)
(.stop 95 t27663 t27585)))))
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27659 t27655)
(.stop 127 t27659 t27654))
(.right true 124687500000000000000000000
(.stop 95 t27659 t27597)
(.stop 127 t27659 t27596)))
(.right false 154687500000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27662 t27655)
(.stop 95 t27662 t27654))
(.right true 124687500000000000000000000
(.stop 95 t27662 t27597)
(.stop 127 t27662 t27596))))
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27661 t27573)
(.right false 128906250000000000000000000
(.stop 127 t27660 t27588)
(.stop 159 t27660 t27589)))
(.left true 267187500000000000000000000
(.stop 95 t27664 t27573)
(.right false 128906250000000000000000000
(.stop 95 t27663 t27588)
(.stop 127 t27663 t27589))))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27661 t27575)
(.right false 180468750000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t27665 t27577)
(.stop 127 t27666 t27577))
(.left false 906250000000000000000000000
(.stop 127 t27665 t27579)
(.stop 127 t27666 t27579))))
(.left true 267187500000000000000000000
(.stop 95 t27664 t27575)
(.right false 180468750000000000000000000
(.stop 127 t27663 t27577)
(.stop 159 t27663 t27579)))))))))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27658 t27419)
(.right true 213750000000000000000000000
(.stop 95 t27657 t27441)
(.stop 95 t27657 t27439)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t27642 t27453)
(.right false 257812500000000000000000000
(.stop 95 t27645 t27670)
(.stop 95 t27645 t27671)))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 127 t27642 t27619)
(.stop 159 t27642 t27620))
(.right false 257812500000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27647 t27619)
(.stop 127 t27646 t27619))
(.stop 159 t27645 t27620))))
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27644 t27448)
(.right false 232031250000000000000000000
(.left false 781250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27648 t27625)
(.right false 219140625000000000000000000
(.stop 159 t27648 t27628)
(.stop 191 t27648 t27629)))
(.right true 267187500000000000000000000
(.stop 127 t27649 t27625)
(.right false 219140625000000000000000000
(.stop 159 t27649 t27628)
(.stop 159 t27649 t27629))))
(.left false 781250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27648 t27611)
(.right false 244921875000000000000000000
(.stop 255 t27648 t27626)
(.stop 191 t27648 t27627)))
(.right true 267187500000000000000000000
(.stop 127 t27649 t27611)
(.right false 244921875000000000000000000
(.stop 191 t27649 t27626)
(.stop 159 t27649 t27627))))))
(.left true 267187500000000000000000000
(.stop 127 t27647 t27448)
(.right false 232031250000000000000000000
(.left false 843750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27650 t27625)
(.stop 191 t27650 t27624))
(.right true 267187500000000000000000000
(.stop 127 t27651 t27625)
(.stop 159 t27651 t27624)))
(.left false 843750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27650 t27611)
(.stop 191 t27650 t27610))
(.right true 267187500000000000000000000
(.stop 127 t27651 t27611)
(.stop 159 t27651 t27610))))))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27644 t27449)
(.right true 267187500000000000000000000
(.right false 283593750000000000000000000
(.stop 191 t27643 t27632)
(.stop 159 t27643 t27633))
(.right false 283593750000000000000000000
(.left false 781250000000000000000000000
(.right false 270703125000000000000000000
(.stop 191 t27648 t27630)
(.stop 159 t27648 t27631))
(.stop 191 t27649 t27616))
(.left false 781250000000000000000000000
(.stop 191 t27648 t27617)
(.stop 159 t27649 t27617)))))
(.left true 267187500000000000000000000
(.stop 127 t27647 t27449)
(.right true 267187500000000000000000000
(.right false 283593750000000000000000000
(.stop 159 t27646 t27632)
(.stop 127 t27646 t27633))
(.right false 283593750000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t27650 t27616)
(.stop 159 t27651 t27616))
(.stop 191 t27646 t27617))))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27669 t27419)
(.right true 213750000000000000000000000
(.stop 95 t27668 t27441)
(.stop 95 t27668 t27439)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t27659 t27674)
(.stop 95 t27659 t27673))
(.stop 159 t27662 t27453))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 159 t27659 t27619)
(.stop 127 t27659 t27620))
(.right false 257812500000000000000000000
(.stop 127 t27662 t27619)
(.stop 127 t27662 t27620))))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27661 t27448)
(.right false 232031250000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t27665 t27605)
(.stop 127 t27666 t27605))
(.left false 906250000000000000000000000
(.stop 191 t27665 t27606)
(.stop 159 t27666 t27606))))
(.left true 267187500000000000000000000
(.stop 95 t27664 t27448)
(.right false 232031250000000000000000000
(.stop 159 t27663 t27605)
(.stop 159 t27663 t27606))))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27661 t27449)
(.right true 267187500000000000000000000
(.stop 159 t27660 t27618)
(.right false 283593750000000000000000000
(.stop 159 t27660 t27616)
(.stop 159 t27660 t27617))))
(.left true 267187500000000000000000000
(.stop 127 t27664 t27449)
(.right true 267187500000000000000000000
(.stop 127 t27663 t27618)
(.stop 191 t27663 t27672))))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27658 t27426)
(.stop 95 t27657 t27426))
(.left true 124687500000000000000000000
(.stop 95 t27658 t27423)
(.stop 159 t27657 t27423)))
(.left true 124687500000000000000000000
(.stop 127 t27669 t27422)
(.right true 213750000000000000000000000
(.stop 95 t27668 t27426)
(.stop 127 t27668 t27423))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t27642 t27463)
(.stop 127 t27645 t27463))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t27642 t27636)
(.stop 127 t27642 t27637))
(.right false 360937500000000000000000000
(.stop 127 t27645 t27636)
(.stop 127 t27645 t27637))))
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t27644 t27442)
(.right true 267187500000000000000000000
(.stop 255 t27643 t27461)
(.right false 335156250000000000000000000
(.stop 255 t27643 t27634)
(.stop 159 t27643 t27635))))
(.left true 267187500000000000000000000
(.stop 159 t27647 t27442)
(.right true 267187500000000000000000000
(.stop 159 t27646 t27461)
(.right false 335156250000000000000000000
(.stop 159 t27646 t27634)
(.stop 159 t27646 t27635)))))
(.left true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t27644 t27443)
(.stop 159 t27647 t27443))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27643 t27459)
(.stop 191 t27643 t27458))
(.right true 267187500000000000000000000
(.stop 127 t27646 t27459)
(.stop 159 t27646 t27458))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t27659 t27463)
(.right true 66796875000000000000000000
(.stop 95 t27662 t27676)
(.stop 95 t27662 t27675)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t27659 t27636)
(.stop 127 t27659 t27637))
(.right false 360937500000000000000000000
(.stop 127 t27662 t27636)
(.stop 127 t27662 t27637))))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27661 t27442)
(.right true 267187500000000000000000000
(.stop 127 t27660 t27461)
(.stop 191 t27660 t27460)))
(.left true 267187500000000000000000000
(.stop 127 t27664 t27442)
(.right true 267187500000000000000000000
(.stop 127 t27663 t27461)
(.stop 159 t27663 t27460))))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t27661 t27443)
(.stop 127 t27664 t27443))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27660 t27459)
(.stop 159 t27660 t27458))
(.stop 159 t27663 t27443))))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27623 t27465)
(.stop 95 t27622 t27465))
(.left true 124687500000000000000000000
(.stop 63 t27623 t27471)
(.stop 95 t27622 t27471)))
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27603 t27465)
(.stop 95 t27602 t27465))
(.left true 124687500000000000000000000
(.stop 63 t27603 t27471)
(.stop 95 t27602 t27471))))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27623 t27464)
(.left false 562500000000000000000000000
(.stop 127 t27681 t27464)
(.stop 127 t27682 t27464)))
(.left true 124687500000000000000000000
(.stop 95 t27623 t27467)
(.left false 562500000000000000000000000
(.stop 127 t27681 t27467)
(.stop 127 t27682 t27467))))
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27603 t27464)
(.right false 464062500000000000000000000
(.stop 127 t27602 t27472)
(.stop 127 t27602 t27473)))
(.left true 124687500000000000000000000
(.stop 95 t27603 t27467)
(.left true 173671875000000000000000000
(.stop 95 t27684 t27467)
(.stop 127 t27683 t27467))))))
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 159 t27621 t27512)
(.stop 127 t27621 t27489))
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t27570 t27511)
(.stop 191 t27571 t27511))
(.left false 562500000000000000000000000
(.stop 127 t27570 t27488)
(.stop 127 t27571 t27488))))
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t27581 t27512)
(.stop 95 t27584 t27512))
(.left false 687500000000000000000000000
(.stop 95 t27581 t27489)
(.stop 127 t27584 t27489)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t27581 t27679)
(.stop 127 t27581 t27680))
(.right false 464062500000000000000000000
(.stop 127 t27584 t27679)
(.stop 127 t27584 t27680)))
(.left false 687500000000000000000000000
(.stop 127 t27581 t27488)
(.stop 127 t27584 t27488)))))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27607 t27495)
(.stop 159 t27607 t27494))
(.right true 267187500000000000000000000
(.stop 159 t27604 t27495)
(.stop 255 t27604 t27494)))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27607 t27493)
(.stop 159 t27607 t27492))
(.right true 267187500000000000000000000
(.stop 159 t27604 t27493)
(.stop 191 t27604 t27492))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27580 t27495)
(.stop 159 t27580 t27494))
(.right true 267187500000000000000000000
(.stop 127 t27580 t27493)
(.stop 159 t27580 t27492)))
(.right true 267187500000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t27578 t27495)
(.stop 159 t27578 t27493))
(.right false 464062500000000000000000000
(.stop 255 t27578 t27494)
(.stop 159 t27578 t27492)))))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27607 t27677)
(.right false 567187500000000000000000000
(.stop 159 t27607 t27480)
(.stop 127 t27607 t27482)))
(.right true 267187500000000000000000000
(.stop 159 t27580 t27677)
(.stop 191 t27580 t27678)))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t27604 t27481)
(.stop 127 t27604 t27483))
(.stop 191 t27578 t27677))
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t27604 t27480)
(.stop 159 t27604 t27482))
(.right false 567187500000000000000000000
(.stop 159 t27578 t27480)
(.stop 159 t27578 t27482))))))
(.right false 515625000000000000000000000
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27595 t27495)
(.stop 159 t27595 t27494))
(.stop 159 t27595 t27473))
(.right false 464062500000000000000000000
(.stop 191 t27591 t27472)
(.stop 159 t27591 t27473)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t27592 t27495)
(.stop 127 t27592 t27493))
(.right false 464062500000000000000000000
(.stop 127 t27590 t27495)
(.stop 127 t27590 t27493)))
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t27592 t27494)
(.stop 159 t27590 t27494))
(.left false 687500000000000000000000000
(.stop 159 t27592 t27492)
(.stop 159 t27590 t27492)))))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t27595 t27677)
(.stop 127 t27591 t27677))
(.left false 687500000000000000000000000
(.stop 159 t27595 t27678)
(.stop 159 t27591 t27678)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t27592 t27677)
(.stop 159 t27590 t27677))
(.left false 687500000000000000000000000
(.stop 191 t27592 t27678)
(.stop 191 t27590 t27678))))))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27572 t27564)
(.right false 721875000000000000000000000
(.stop 127 t27572 t27553)
(.stop 127 t27572 t27555)))
(.right true 124687500000000000000000000
(.stop 95 t27587 t27564)
(.left true 124687500000000000000000000
(.stop 95 t27603 t27695)
(.right false 721875000000000000000000000
(.stop 95 t27602 t27553)
(.stop 95 t27602 t27555)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27692 t27513)
(.stop 95 t27691 t27513))
(.left false 562500000000000000000000000
(.stop 127 t27681 t27513)
(.stop 127 t27682 t27513)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27692 t27552)
(.stop 95 t27691 t27552))
(.left false 562500000000000000000000000
(.stop 127 t27681 t27552)
(.stop 127 t27682 t27552))))
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27694 t27513)
(.stop 95 t27693 t27513))
(.left true 66796875000000000000000000
(.stop 95 t27694 t27552)
(.stop 95 t27693 t27552)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t27684 t27513)
(.stop 127 t27683 t27513))
(.left true 173671875000000000000000000
(.stop 127 t27684 t27552)
(.stop 127 t27683 t27552))))))
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27621 t27554)
(.stop 127 t27621 t27556))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t27570 t27553)
(.stop 127 t27571 t27553))
(.left false 562500000000000000000000000
(.stop 127 t27570 t27555)
(.stop 127 t27571 t27555))))
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t27581 t27554)
(.stop 127 t27584 t27554))
(.right true 66796875000000000000000000
(.stop 95 t27688 t27690)
(.stop 95 t27688 t27689)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t27581 t27553)
(.stop 127 t27584 t27553))
(.left false 687500000000000000000000000
(.stop 127 t27581 t27555)
(.stop 127 t27584 t27555)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27607 t27565)
(.stop 159 t27604 t27565))
(.left true 267187500000000000000000000
(.stop 127 t27580 t27565)
(.stop 159 t27578 t27565)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t27607 t27685)
(.stop 159 t27580 t27685))
(.left false 562500000000000000000000000
(.stop 191 t27604 t27685)
(.stop 159 t27578 t27685))))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t27570 t27567)
(.stop 255 t27571 t27567))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t27607 t27566)
(.stop 127 t27580 t27566))
(.left false 562500000000000000000000000
(.stop 159 t27604 t27566)
(.stop 159 t27578 t27566)))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27686 t27565)
(.left false 687500000000000000000000000
(.stop 159 t27595 t27685)
(.stop 127 t27591 t27685)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t27592 t27565)
(.stop 127 t27590 t27565))
(.left false 687500000000000000000000000
(.stop 159 t27592 t27685)
(.stop 159 t27590 t27685))))
(.right true 267187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27686 t27567)
(.stop 191 t27687 t27567))
(.left true 267187500000000000000000000
(.stop 159 t27686 t27566)
(.stop 191 t27687 t27566))))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27658 t27465)
(.stop 95 t27657 t27465))
(.left true 124687500000000000000000000
(.stop 63 t27658 t27471)
(.stop 95 t27657 t27471)))
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27669 t27465)
(.stop 95 t27668 t27465))
(.left true 124687500000000000000000000
(.stop 63 t27669 t27471)
(.stop 95 t27668 t27471))))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27658 t27464)
(.right false 464062500000000000000000000
(.stop 127 t27657 t27472)
(.stop 127 t27657 t27473)))
(.left true 124687500000000000000000000
(.stop 95 t27658 t27467)
(.stop 159 t27657 t27467)))
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27669 t27464)
(.stop 159 t27668 t27464))
(.left true 124687500000000000000000000
(.stop 95 t27669 t27467)
(.stop 127 t27668 t27467)))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t27642 t27512)
(.right true 66796875000000000000000000
(.stop 95 t27645 t27703)
(.stop 95 t27645 t27702)))
(.left false 812500000000000000000000000
(.stop 159 t27642 t27489)
(.right true 66796875000000000000000000
(.stop 95 t27645 t27705)
(.stop 95 t27645 t27704))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t27642 t27511)
(.stop 191 t27645 t27511))
(.left false 812500000000000000000000000
(.stop 127 t27642 t27488)
(.stop 127 t27645 t27488))))
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t27659 t27703)
(.stop 95 t27659 t27702))
(.right true 66796875000000000000000000
(.stop 95 t27662 t27703)
(.stop 95 t27662 t27702)))
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t27659 t27705)
(.stop 95 t27659 t27704))
(.right true 66796875000000000000000000
(.stop 95 t27662 t27705)
(.stop 95 t27662 t27704))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t27659 t27511)
(.stop 127 t27662 t27511))
(.left false 937500000000000000000000000
(.stop 127 t27659 t27488)
(.stop 127 t27662 t27488)))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t27644 t27472)
(.stop 127 t27647 t27472))
(.left false 812500000000000000000000000
(.stop 127 t27644 t27473)
(.stop 127 t27647 t27473)))
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 319 t27643 t27697)
(.stop 159 t27646 t27697))
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t27643 t27494)
(.stop 127 t27646 t27494))
(.stop 191 t27696 t27492))))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t27661 t27472)
(.stop 127 t27661 t27473))
(.right true 267187500000000000000000000
(.stop 127 t27664 t27697)
(.stop 159 t27664 t27699)))
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t27660 t27697)
(.stop 127 t27663 t27697))
(.right false 464062500000000000000000000
(.stop 191 t27698 t27494)
(.stop 159 t27698 t27492)))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27700 t27677)
(.stop 359 t27700 t27678))
(.right true 267187500000000000000000000
(.stop 359 t27696 t27677)
(.left false 812500000000000000000000000
(.stop 159 t27643 t27678)
(.stop 159 t27646 t27678))))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27701 t27677)
(.stop 191 t27701 t27678))
(.right true 267187500000000000000000000
(.stop 159 t27698 t27677)
(.stop 191 t27698 t27678)))))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27656 t27564)
(.left true 124687500000000000000000000
(.stop 95 t27658 t27695)
(.stop 127 t27657 t27695)))
(.right true 124687500000000000000000000
(.stop 95 t27667 t27564)
(.left true 124687500000000000000000000
(.stop 95 t27669 t27695)
(.stop 95 t27668 t27695))))
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27715 t27513)
(.stop 95 t27714 t27513))
(.left true 66796875000000000000000000
(.stop 95 t27717 t27513)
(.stop 95 t27716 t27513)))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 127 t27715 t27552)
(.stop 95 t27714 t27552))
(.left true 66796875000000000000000000
(.stop 127 t27717 t27552)
(.stop 95 t27716 t27552))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t27713 t27513)
(.stop 127 t27712 t27513))
(.left true 173671875000000000000000000
(.stop 95 t27713 t27552)
(.stop 127 t27712 t27552)))
(.right false 721875000000000000000000000
(.stop 159 t27668 t27513)
(.stop 159 t27668 t27552)))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t27642 t27711)
(.stop 95 t27642 t27710))
(.right true 66796875000000000000000000
(.stop 95 t27645 t27711)
(.stop 95 t27645 t27710)))
(.right true 66796875000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t27642 t27690)
(.stop 95 t27645 t27690))
(.stop 95 t27707 t27689)))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t27642 t27553)
(.stop 127 t27645 t27553))
(.right true 173671875000000000000000000
(.stop 127 t27707 t27709)
(.stop 127 t27707 t27708))))
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t27659 t27711)
(.stop 95 t27659 t27710))
(.right true 66796875000000000000000000
(.stop 95 t27662 t27711)
(.stop 95 t27662 t27710)))
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t27659 t27690)
(.stop 95 t27659 t27689))
(.right true 66796875000000000000000000
(.stop 95 t27662 t27690)
(.stop 95 t27662 t27689))))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t27659 t27553)
(.stop 127 t27662 t27553))
(.stop 159 t27706 t27555))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27700 t27565)
(.stop 159 t27700 t27685))
(.right true 267187500000000000000000000
(.stop 159 t27696 t27565)
(.stop 159 t27696 t27685)))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27700 t27567)
(.stop 159 t27700 t27566))
(.right true 267187500000000000000000000
(.stop 159 t27696 t27567)
(.stop 159 t27696 t27566))))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27701 t27565)
(.stop 127 t27698 t27565))
(.stop 191 t27706 t27567))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27701 t27685)
(.stop 159 t27698 t27685))
(.left true 267187500000000000000000000
(.stop 127 t27701 t27566)
(.stop 127 t27698 t27566)))))))))))

theorem tree11_ok : Route.test 92 359 63366600622210 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t27416 t27718)
(.stop 95 t27418 t27718))
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t27416 t27719)
(.stop 95 t27418 t27719))
(.left false 125000000000000000000000000
(.stop 63 t27416 t27720)
(.left false 187500000000000000000000000
(.stop 95 t27420 t27720)
(.right false 360937500000000000000000000
(.stop 95 t27421 t27721)
(.stop 95 t27421 t27722))))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t27427 t27723)
(.left true 213750000000000000000000000
(.stop 63 t27431 t27724)
(.stop 95 t27429 t27724)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t27433 t27723)
(.stop 95 t27432 t27723))
(.left true 213750000000000000000000000
(.stop 63 t27433 t27724)
(.left false 437500000000000000000000000
(.stop 95 t27434 t27724)
(.right false 154687500000000000000000000
(.stop 95 t27435 t27725)
(.stop 95 t27435 t27726))))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27431 t27719)
(.left false 312500000000000000000000000
(.stop 95 t27438 t27719)
(.right false 257812500000000000000000000
(.stop 95 t27440 t27727)
(.stop 95 t27440 t27728))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27447 t27720)
(.stop 127 t27446 t27720))
(.left false 312500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t27438 t27721)
(.stop 95 t27438 t27722))
(.right false 360937500000000000000000000
(.stop 127 t27440 t27721)
(.left false 343750000000000000000000000
(.stop 127 t27444 t27722)
(.stop 159 t27445 t27722))))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27455 t27719)
(.stop 95 t27454 t27719))
(.right false 257812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27434 t27727)
(.stop 127 t27435 t27727))
(.left false 437500000000000000000000000
(.stop 127 t27434 t27728)
(.right false 283593750000000000000000000
(.stop 159 t27435 t27729)
(.left true 267187500000000000000000000
(.stop 95 t27451 t27730)
(.stop 159 t27450 t27730))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27455 t27720)
(.right false 360937500000000000000000000
(.stop 95 t27454 t27721)
(.stop 95 t27454 t27722)))
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27457 t27721)
(.stop 191 t27456 t27721))
(.left true 267187500000000000000000000
(.stop 127 t27457 t27722)
(.left false 406250000000000000000000000
(.stop 159 t27507 t27722)
(.stop 191 t27508 t27722))))
(.right false 360937500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27451 t27721)
(.right true 298750000000000000000000000
(.stop 191 t27450 t27731)
(.stop 159 t27450 t27732)))
(.left true 267187500000000000000000000
(.stop 159 t27451 t27722)
(.right true 298750000000000000000000000
(.stop 255 t27450 t27733)
(.stop 159 t27450 t27734))))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t27416 t27735)
(.left false 62500000000000000000000000
(.stop 95 t27466 t27736)
(.right false 567187500000000000000000000
(.stop 95 t27468 t27737)
(.stop 95 t27468 t27738))))
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t27420 t27739)
(.stop 95 t27420 t27740))
(.left true 213750000000000000000000000
(.stop 95 t27425 t27735)
(.right false 464062500000000000000000000
(.stop 95 t27424 t27739)
(.stop 127 t27424 t27740))))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27477 t27737)
(.stop 95 t27474 t27737))
(.left true 213750000000000000000000000
(.stop 95 t27477 t27738)
(.left false 156250000000000000000000000
(.stop 95 t27475 t27738)
(.stop 127 t27476 t27738))))
(.left true 213750000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27425 t27737)
(.stop 159 t27425 t27738))
(.right false 567187500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t27478 t27737)
(.right true 298750000000000000000000000
(.stop 127 t27479 t27741)
(.stop 127 t27479 t27742)))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27478 t27743)
(.stop 127 t27478 t27744))
(.right true 298750000000000000000000000
(.right false 592968750000000000000000000
(.stop 127 t27479 t27745)
(.stop 159 t27479 t27746))
(.stop 159 t27479 t27744))))))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27447 t27735)
(.left false 312500000000000000000000000
(.stop 95 t27499 t27735)
(.stop 127 t27500 t27735)))
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.left false 281250000000000000000000000
(.stop 95 t27490 t27739)
(.stop 127 t27491 t27739))
(.left false 281250000000000000000000000
(.stop 127 t27490 t27740)
(.right true 298750000000000000000000000
(.stop 159 t27491 t27747)
(.stop 127 t27491 t27748))))
(.right false 464062500000000000000000000
(.left false 343750000000000000000000000
(.stop 191 t27444 t27739)
(.left true 267187500000000000000000000
(.stop 127 t27506 t27739)
(.stop 159 t27497 t27739)))
(.left true 267187500000000000000000000
(.stop 159 t27498 t27740)
(.left false 343750000000000000000000000
(.stop 255 t27496 t27740)
(.right true 298750000000000000000000000
(.stop 159 t27497 t27747)
(.stop 127 t27497 t27748)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 127 t27447 t27736)
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27499 t27737)
(.stop 95 t27499 t27738))
(.right false 567187500000000000000000000
(.stop 95 t27500 t27737)
(.stop 127 t27500 t27738))))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27490 t27741)
(.stop 127 t27490 t27742))
(.left true 267187500000000000000000000
(.stop 127 t27502 t27737)
(.right true 298750000000000000000000000
(.stop 159 t27501 t27741)
(.stop 127 t27501 t27742))))
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27504 t27743)
(.right false 592968750000000000000000000
(.stop 127 t27503 t27745)
(.stop 159 t27503 t27746)))
(.right false 592968750000000000000000000
(.stop 127 t27490 t27749)
(.stop 159 t27490 t27750)))
(.left true 267187500000000000000000000
(.stop 191 t27502 t27738)
(.right true 298750000000000000000000000
(.right false 592968750000000000000000000
(.stop 159 t27501 t27745)
(.stop 159 t27501 t27746))
(.stop 159 t27501 t27744)))))
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t27505 t27737)
(.stop 159 t27506 t27737))
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27496 t27741)
(.stop 159 t27496 t27742))
(.right true 298750000000000000000000000
(.stop 191 t27497 t27741)
(.stop 159 t27497 t27742))))
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 191 t27505 t27738)
(.stop 159 t27506 t27738))
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 319 t27496 t27743)
(.stop 191 t27496 t27744))
(.right true 298750000000000000000000000
(.stop 191 t27497 t27743)
(.stop 159 t27497 t27744))))))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27455 t27735)
(.left false 437500000000000000000000000
(.stop 127 t27509 t27735)
(.stop 127 t27510 t27735)))
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27457 t27739)
(.left false 406250000000000000000000000
(.stop 191 t27507 t27739)
(.stop 191 t27508 t27739)))
(.left true 267187500000000000000000000
(.stop 191 t27457 t27740)
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27507 t27747)
(.stop 159 t27507 t27748))
(.stop 255 t27508 t27740))))
(.right false 464062500000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27451 t27739)
(.right true 298750000000000000000000000
(.stop 255 t27450 t27751)
(.stop 191 t27450 t27752)))
(.left true 267187500000000000000000000
(.stop 191 t27451 t27740)
(.right true 298750000000000000000000000
(.stop 255 t27450 t27747)
(.stop 191 t27450 t27748))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 127 t27455 t27736)
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27509 t27737)
(.stop 127 t27509 t27738))
(.stop 159 t27510 t27736)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27753 t27737)
(.stop 159 t27754 t27737))
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27507 t27741)
(.stop 159 t27507 t27742))
(.stop 255 t27508 t27737)))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t27756 t27738)
(.stop 191 t27755 t27738))
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27507 t27743)
(.stop 159 t27507 t27744))
(.stop 191 t27508 t27738))))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t27451 t27737)
(.stop 159 t27451 t27738))
(.right false 567187500000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t27757 t27737)
(.stop 191 t27758 t27737))
(.stop 255 t27450 t27738))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t27466 t27759)
(.right false 670312500000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27516 t27760)
(.stop 95 t27514 t27760))
(.left true 213750000000000000000000000
(.stop 95 t27516 t27761)
(.left false 93750000000000000000000000
(.stop 95 t27517 t27761)
(.stop 95 t27519 t27761)))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t27466 t27762)
(.stop 95 t27466 t27763))
(.right false 773437500000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27516 t27762)
(.left false 93750000000000000000000000
(.stop 95 t27517 t27762)
(.stop 127 t27519 t27762)))
(.left true 213750000000000000000000000
(.stop 95 t27516 t27763)
(.left false 93750000000000000000000000
(.stop 95 t27517 t27763)
(.stop 127 t27519 t27763))))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27477 t27760)
(.left true 124687500000000000000000000
(.stop 95 t27533 t27761)
(.stop 95 t27532 t27761)))
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 127 t27475 t27760)
(.right true 298750000000000000000000000
(.stop 127 t27476 t27764)
(.stop 127 t27476 t27765)))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27475 t27766)
(.stop 127 t27475 t27767))
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.stop 127 t27476 t27768)
(.stop 127 t27476 t27769))
(.right false 696093750000000000000000000
(.stop 127 t27476 t27770)
(.stop 127 t27476 t27771))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27487 t27759)
(.right false 670312500000000000000000000
(.stop 95 t27486 t27760)
(.stop 127 t27486 t27761)))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 127 t27478 t27772)
(.stop 159 t27478 t27773))
(.right false 644531250000000000000000000
(.stop 127 t27478 t27774)
(.stop 127 t27478 t27775)))
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27537 t27772)
(.stop 159 t27536 t27772))
(.left true 267187500000000000000000000
(.stop 127 t27537 t27773)
(.stop 191 t27536 t27773)))
(.right false 644531250000000000000000000
(.stop 159 t27479 t27774)
(.stop 255 t27479 t27775))))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27539 t27768)
(.stop 159 t27538 t27768))
(.left true 267187500000000000000000000
(.stop 127 t27539 t27769)
(.left false 203125000000000000000000000
(.stop 127 t27540 t27769)
(.stop 159 t27541 t27769))))
(.right false 696093750000000000000000000
(.stop 159 t27478 t27770)
(.right true 315937500000000000000000000
(.stop 127 t27478 t27776)
(.stop 127 t27478 t27777))))
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27537 t27768)
(.left false 234375000000000000000000000
(.stop 159 t27542 t27768)
(.stop 159 t27543 t27768)))
(.left true 267187500000000000000000000
(.stop 127 t27537 t27769)
(.left false 234375000000000000000000000
(.stop 159 t27542 t27769)
(.stop 191 t27543 t27769))))
(.right false 696093750000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27537 t27770)
(.stop 159 t27536 t27770))
(.left true 267187500000000000000000000
(.stop 127 t27537 t27771)
(.stop 159 t27536 t27771))))))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27533 t27762)
(.stop 127 t27532 t27762))
(.left true 124687500000000000000000000
(.stop 95 t27533 t27763)
(.stop 127 t27532 t27763)))
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27475 t27778)
(.stop 127 t27475 t27779))
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t27546 t27780)
(.stop 127 t27548 t27780))
(.left false 171875000000000000000000000
(.stop 127 t27546 t27781)
(.stop 127 t27548 t27781)))
(.right false 747656250000000000000000000
(.stop 127 t27476 t27782)
(.stop 159 t27476 t27783))))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27475 t27784)
(.right false 799218750000000000000000000
(.stop 127 t27475 t27785)
(.stop 127 t27475 t27786)))
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t27546 t27787)
(.stop 159 t27548 t27787))
(.left false 171875000000000000000000000
(.stop 127 t27546 t27788)
(.stop 127 t27548 t27788)))
(.right false 799218750000000000000000000
(.stop 159 t27476 t27785)
(.stop 159 t27476 t27786))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t27487 t27762)
(.stop 95 t27487 t27763))
(.right false 773437500000000000000000000
(.stop 127 t27486 t27762)
(.stop 127 t27486 t27763)))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27539 t27780)
(.left false 203125000000000000000000000
(.stop 127 t27540 t27780)
(.stop 159 t27541 t27780)))
(.left true 267187500000000000000000000
(.stop 127 t27539 t27781)
(.left false 203125000000000000000000000
(.stop 127 t27540 t27781)
(.stop 159 t27541 t27781))))
(.right false 747656250000000000000000000
(.right true 315937500000000000000000000
(.stop 159 t27478 t27789)
(.stop 127 t27478 t27790))
(.right true 315937500000000000000000000
(.stop 159 t27478 t27791)
(.stop 127 t27478 t27792))))
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27537 t27778)
(.right false 747656250000000000000000000
(.left false 234375000000000000000000000
(.stop 159 t27542 t27780)
(.stop 191 t27543 t27780))
(.left false 234375000000000000000000000
(.stop 159 t27542 t27781)
(.stop 191 t27543 t27781))))
(.right false 747656250000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27537 t27782)
(.stop 191 t27536 t27782))
(.left true 267187500000000000000000000
(.stop 127 t27537 t27783)
(.stop 191 t27536 t27783)))))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27539 t27787)
(.left false 203125000000000000000000000
(.stop 159 t27540 t27787)
(.stop 159 t27541 t27787)))
(.left true 267187500000000000000000000
(.stop 127 t27539 t27788)
(.stop 191 t27538 t27788)))
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 159 t27478 t27793)
(.stop 127 t27478 t27794))
(.right true 315937500000000000000000000
(.stop 159 t27478 t27795)
(.stop 127 t27478 t27796))))
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27537 t27784)
(.right false 799218750000000000000000000
(.left false 234375000000000000000000000
(.stop 159 t27542 t27787)
(.stop 159 t27543 t27787))
(.left false 234375000000000000000000000
(.stop 159 t27542 t27788)
(.stop 159 t27543 t27788))))
(.right false 799218750000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27537 t27785)
(.stop 191 t27536 t27785))
(.left true 267187500000000000000000000
(.stop 127 t27537 t27786)
(.stop 159 t27536 t27786))))))))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t27447 t27760)
(.stop 127 t27447 t27761))
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27499 t27760)
(.stop 127 t27499 t27761))
(.right false 670312500000000000000000000
(.stop 127 t27500 t27760)
(.stop 127 t27500 t27761))))
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27562 t27762)
(.stop 95 t27563 t27762))
(.left false 312500000000000000000000000
(.stop 95 t27562 t27763)
(.stop 95 t27563 t27763)))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t27499 t27762)
(.stop 127 t27499 t27763))
(.right false 773437500000000000000000000
(.stop 127 t27500 t27762)
(.stop 127 t27500 t27763)))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27504 t27764)
(.right false 644531250000000000000000000
(.stop 159 t27503 t27772)
(.stop 255 t27503 t27773)))
(.left true 267187500000000000000000000
(.stop 127 t27504 t27765)
(.right false 644531250000000000000000000
(.stop 127 t27503 t27774)
(.stop 159 t27503 t27775))))
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27502 t27764)
(.stop 127 t27502 t27765))
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 191 t27501 t27772)
(.stop 255 t27501 t27773))
(.right false 644531250000000000000000000
(.stop 159 t27501 t27774)
(.stop 159 t27501 t27775)))))
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27504 t27766)
(.stop 159 t27504 t27767))
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.left false 265625000000000000000000000
(.stop 191 t27557 t27768)
(.stop 191 t27558 t27768))
(.left false 265625000000000000000000000
(.stop 191 t27557 t27769)
(.stop 191 t27558 t27769)))
(.right false 696093750000000000000000000
(.stop 159 t27503 t27770)
(.stop 191 t27503 t27771))))
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27502 t27766)
(.stop 159 t27502 t27767))
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.stop 255 t27501 t27768)
(.stop 255 t27501 t27769))
(.right false 696093750000000000000000000
(.stop 159 t27501 t27770)
(.stop 159 t27501 t27771))))))
(.right false 670312500000000000000000000
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 191 t27505 t27760)
(.stop 159 t27506 t27760))
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 191 t27496 t27772)
(.stop 191 t27496 t27773))
(.stop 191 t27496 t27765))
(.right true 298750000000000000000000000
(.stop 191 t27497 t27764)
(.stop 159 t27497 t27765))))
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 255 t27505 t27761)
(.stop 159 t27506 t27761))
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.stop 191 t27496 t27768)
(.stop 191 t27496 t27769))
(.stop 191 t27496 t27767))
(.right true 298750000000000000000000000
(.stop 191 t27497 t27766)
(.stop 159 t27497 t27767))))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27504 t27778)
(.stop 159 t27504 t27779))
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.left false 265625000000000000000000000
(.stop 191 t27557 t27780)
(.stop 191 t27558 t27780))
(.left false 265625000000000000000000000
(.stop 191 t27557 t27781)
(.stop 159 t27558 t27781)))
(.right false 747656250000000000000000000
(.stop 191 t27503 t27782)
(.stop 191 t27503 t27783))))
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27502 t27778)
(.stop 159 t27502 t27779))
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.stop 255 t27501 t27780)
(.stop 191 t27501 t27781))
(.right false 747656250000000000000000000
(.stop 159 t27501 t27782)
(.stop 159 t27501 t27783)))))
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27504 t27784)
(.stop 159 t27504 t27797))
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.stop 255 t27503 t27787)
(.stop 191 t27503 t27788))
(.right false 799218750000000000000000000
(.stop 191 t27503 t27785)
(.stop 159 t27503 t27786))))
(.left true 267187500000000000000000000
(.stop 255 t27502 t27763)
(.right true 298750000000000000000000000
(.stop 319 t27501 t27784)
(.stop 191 t27501 t27797)))))
(.right false 773437500000000000000000000
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 191 t27505 t27762)
(.stop 159 t27506 t27762))
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 255 t27496 t27778)
(.stop 191 t27496 t27779))
(.stop 255 t27497 t27762)))
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t27505 t27763)
(.stop 127 t27506 t27763))
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27496 t27784)
(.stop 159 t27496 t27797))
(.stop 159 t27497 t27763)))))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t27455 t27760)
(.stop 95 t27455 t27761))
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27509 t27760)
(.stop 127 t27509 t27761))
(.stop 159 t27510 t27759)))
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t27455 t27762)
(.stop 127 t27455 t27763))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t27509 t27762)
(.stop 127 t27509 t27763))
(.stop 127 t27510 t27798))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t27756 t27760)
(.stop 159 t27755 t27760))
(.stop 255 t27457 t27761))
(.right false 670312500000000000000000000
(.left false 406250000000000000000000000
(.stop 255 t27507 t27760)
(.stop 191 t27508 t27760))
(.left false 406250000000000000000000000
(.stop 191 t27507 t27761)
(.stop 159 t27508 t27761))))
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t27451 t27760)
(.stop 159 t27451 t27761))
(.right false 670312500000000000000000000
(.stop 191 t27450 t27760)
(.stop 159 t27450 t27761))))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t27457 t27762)
(.stop 159 t27457 t27763))
(.right false 773437500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27507 t27762)
(.stop 159 t27508 t27762))
(.stop 191 t27456 t27763)))
(.left true 267187500000000000000000000
(.stop 191 t27451 t27798)
(.right false 773437500000000000000000000
(.stop 159 t27450 t27762)
(.stop 159 t27450 t27763))))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t27572 t27723)
(.left false 562500000000000000000000000
(.stop 95 t27570 t27723)
(.right false 51562500000000000000000000
(.stop 95 t27571 t27799)
(.stop 95 t27571 t27800))))
(.left true 213750000000000000000000000
(.stop 95 t27572 t27724)
(.right false 154687500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27570 t27725)
(.stop 159 t27571 t27725))
(.left false 562500000000000000000000000
(.right false 180468750000000000000000000
(.stop 95 t27570 t27801)
(.stop 127 t27570 t27802))
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27571 t27803)
(.stop 95 t27571 t27804))
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27580 t27805)
(.stop 127 t27578 t27805))
(.stop 127 t27571 t27806)))))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t27587 t27723)
(.left false 687500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t27581 t27799)
(.stop 95 t27581 t27800))
(.right false 51562500000000000000000000
(.stop 95 t27584 t27799)
(.right false 77343750000000000000000000
(.stop 95 t27584 t27807)
(.stop 127 t27584 t27808)))))
(.left true 213750000000000000000000000
(.stop 95 t27587 t27724)
(.right false 154687500000000000000000000
(.left false 687500000000000000000000000
(.right false 128906250000000000000000000
(.stop 127 t27581 t27809)
(.right true 298750000000000000000000000
(.stop 127 t27581 t27810)
(.stop 95 t27581 t27811)))
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27584 t27812)
(.stop 95 t27584 t27813))
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27591 t27810)
(.stop 127 t27590 t27810))
(.stop 127 t27584 t27811))))
(.left false 687500000000000000000000000
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27595 t27803)
(.stop 127 t27592 t27803))
(.stop 127 t27581 t27804))
(.left true 267187500000000000000000000
(.stop 95 t27595 t27802)
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t27593 t27805)
(.stop 127 t27594 t27805))
(.stop 127 t27592 t27806))))
(.right false 180468750000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27591 t27801)
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t27598 t27803)
(.stop 127 t27599 t27803))
(.stop 127 t27590 t27804)))
(.left true 267187500000000000000000000
(.stop 95 t27591 t27802)
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t27598 t27805)
(.right false 193359375000000000000000000
(.stop 127 t27599 t27814)
(.stop 159 t27599 t27815)))
(.left false 718750000000000000000000000
(.stop 127 t27598 t27806)
(.stop 127 t27599 t27806))))))))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27623 t27719)
(.stop 95 t27622 t27719))
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27570 t27816)
(.stop 95 t27570 t27817))
(.right true 298750000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27607 t27818)
(.stop 127 t27604 t27818))
(.stop 127 t27570 t27819)))
(.right false 232031250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27580 t27820)
(.right true 298750000000000000000000000
(.stop 159 t27578 t27816)
(.stop 127 t27578 t27817)))
(.left true 267187500000000000000000000
(.stop 95 t27580 t27821)
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t27608 t27818)
(.stop 159 t27609 t27818))
(.stop 127 t27578 t27819)))))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27607 t27728)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27604 t27822)
(.stop 127 t27604 t27823))
(.right true 298750000000000000000000000
(.stop 159 t27604 t27824)
(.stop 127 t27604 t27825))))
(.left true 267187500000000000000000000
(.stop 127 t27580 t27728)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t27608 t27822)
(.stop 159 t27609 t27822))
(.stop 159 t27578 t27823))
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t27608 t27824)
(.stop 191 t27609 t27824))
(.stop 191 t27578 t27825)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27603 t27719)
(.stop 127 t27602 t27719))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27595 t27727)
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t27593 t27816)
(.stop 191 t27594 t27816))
(.stop 255 t27592 t27817))
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t27593 t27818)
(.right false 244921875000000000000000000
(.stop 159 t27594 t27826)
(.stop 191 t27594 t27827)))
(.left false 656250000000000000000000000
(.stop 127 t27593 t27819)
(.stop 159 t27594 t27819)))))
(.left true 267187500000000000000000000
(.stop 127 t27591 t27727)
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.right false 219140625000000000000000000
(.stop 159 t27598 t27828)
(.stop 191 t27598 t27829))
(.right false 219140625000000000000000000
(.stop 191 t27599 t27828)
(.stop 255 t27599 t27829)))
(.left false 718750000000000000000000000
(.stop 127 t27598 t27817)
(.stop 159 t27599 t27817)))
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.right false 244921875000000000000000000
(.stop 255 t27598 t27826)
(.stop 255 t27598 t27827))
(.right false 244921875000000000000000000
(.stop 255 t27599 t27826)
(.stop 255 t27599 t27827)))
(.left false 718750000000000000000000000
(.stop 159 t27598 t27819)
(.stop 159 t27599 t27819))))))
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27595 t27728)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t27593 t27822)
(.right false 270703125000000000000000000
(.stop 191 t27594 t27830)
(.stop 191 t27594 t27831)))
(.left false 656250000000000000000000000
(.stop 159 t27593 t27823)
(.stop 159 t27594 t27823)))
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t27593 t27824)
(.stop 255 t27594 t27824))
(.left false 656250000000000000000000000
(.stop 159 t27593 t27825)
(.stop 159 t27594 t27825)))))
(.left true 267187500000000000000000000
(.stop 159 t27591 t27728)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.right false 270703125000000000000000000
(.stop 255 t27598 t27830)
(.stop 191 t27598 t27831))
(.right false 270703125000000000000000000
(.stop 255 t27599 t27830)
(.stop 191 t27599 t27831)))
(.left false 718750000000000000000000000
(.stop 191 t27598 t27823)
(.stop 191 t27599 t27823)))
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t27598 t27824)
(.stop 255 t27599 t27824))
(.left false 718750000000000000000000000
(.stop 191 t27598 t27825)
(.stop 191 t27599 t27825)))))))))
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27623 t27720)
(.right false 360937500000000000000000000
(.stop 95 t27622 t27721)
(.stop 95 t27622 t27722)))
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27607 t27721)
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.stop 191 t27604 t27832)
(.stop 191 t27604 t27833))
(.right false 335156250000000000000000000
(.stop 159 t27604 t27834)
(.stop 159 t27604 t27835))))
(.left true 267187500000000000000000000
(.stop 159 t27580 t27721)
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t27608 t27832)
(.stop 191 t27609 t27832))
(.stop 255 t27578 t27833))
(.right false 335156250000000000000000000
(.stop 255 t27578 t27834)
(.stop 191 t27578 t27835)))))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27607 t27722)
(.right true 298750000000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t27612 t27733)
(.stop 191 t27614 t27733))
(.right false 386718750000000000000000000
(.stop 159 t27604 t27836)
(.stop 159 t27604 t27837))))
(.left true 267187500000000000000000000
(.stop 191 t27580 t27722)
(.right true 298750000000000000000000000
(.right false 386718750000000000000000000
(.stop 191 t27578 t27838)
(.stop 191 t27578 t27839))
(.right false 386718750000000000000000000
(.stop 191 t27578 t27836)
(.stop 159 t27578 t27837)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27603 t27720)
(.right false 360937500000000000000000000
(.stop 95 t27602 t27721)
(.stop 95 t27602 t27722)))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t27595 t27721)
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t27593 t27832)
(.stop 191 t27594 t27832))
(.stop 319 t27592 t27833))
(.right false 335156250000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t27593 t27834)
(.stop 159 t27594 t27834))
(.stop 255 t27592 t27835))))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 95 t27841 t27721)
(.stop 159 t27840 t27721))
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t27598 t27832)
(.stop 159 t27599 t27832))
(.stop 255 t27590 t27833))
(.right false 335156250000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t27598 t27834)
(.stop 159 t27599 t27834))
(.stop 255 t27590 t27835)))))
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 319 t27595 t27722)
(.right true 298750000000000000000000000
(.right false 386718750000000000000000000
(.stop 191 t27592 t27838)
(.stop 159 t27592 t27839))
(.right false 386718750000000000000000000
(.stop 191 t27592 t27836)
(.stop 159 t27592 t27837))))
(.left true 267187500000000000000000000
(.stop 191 t27591 t27722)
(.right true 298750000000000000000000000
(.stop 255 t27590 t27733)
(.right false 386718750000000000000000000
(.stop 191 t27590 t27836)
(.stop 159 t27590 t27837))))))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27656 t27723)
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t27642 t27799)
(.right false 77343750000000000000000000
(.stop 95 t27642 t27807)
(.left true 267187500000000000000000000
(.stop 95 t27644 t27808)
(.stop 127 t27643 t27808))))
(.right false 51562500000000000000000000
(.stop 95 t27645 t27799)
(.right false 77343750000000000000000000
(.stop 127 t27645 t27807)
(.left true 267187500000000000000000000
(.stop 95 t27647 t27808)
(.stop 127 t27646 t27808))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27658 t27724)
(.stop 95 t27657 t27724))
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.right false 128906250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27644 t27809)
(.right true 298750000000000000000000000
(.stop 127 t27643 t27812)
(.stop 95 t27643 t27813)))
(.left true 267187500000000000000000000
(.stop 95 t27644 t27842)
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t27648 t27810)
(.stop 127 t27649 t27810))
(.stop 127 t27643 t27811))))
(.right false 128906250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27647 t27809)
(.right true 298750000000000000000000000
(.stop 127 t27646 t27812)
(.stop 95 t27646 t27813)))
(.left true 267187500000000000000000000
(.stop 95 t27647 t27842)
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t27650 t27810)
(.stop 127 t27651 t27810))
(.stop 127 t27646 t27811)))))
(.left false 812500000000000000000000000
(.right false 180468750000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27644 t27801)
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t27648 t27803)
(.stop 127 t27649 t27803))
(.stop 159 t27643 t27804)))
(.left true 267187500000000000000000000
(.stop 95 t27644 t27802)
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 193359375000000000000000000
(.stop 127 t27648 t27814)
(.stop 159 t27648 t27815))
(.right false 193359375000000000000000000
(.stop 127 t27649 t27814)
(.stop 159 t27649 t27815)))
(.left false 781250000000000000000000000
(.stop 127 t27648 t27806)
(.stop 127 t27649 t27806)))))
(.right false 180468750000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27647 t27801)
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t27650 t27803)
(.stop 127 t27651 t27803))
(.left false 843750000000000000000000000
(.stop 127 t27650 t27804)
(.stop 127 t27651 t27804))))
(.left true 267187500000000000000000000
(.stop 95 t27647 t27802)
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t27650 t27805)
(.stop 127 t27651 t27805))
(.left false 843750000000000000000000000
(.stop 127 t27650 t27806)
(.stop 127 t27651 t27806)))))))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t27667 t27723)
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 127 t27659 t27799)
(.left true 267187500000000000000000000
(.stop 95 t27661 t27800)
(.right false 77343750000000000000000000
(.stop 95 t27660 t27807)
(.stop 127 t27660 t27808))))
(.right false 51562500000000000000000000
(.stop 127 t27662 t27799)
(.left true 267187500000000000000000000
(.stop 95 t27664 t27800)
(.right false 77343750000000000000000000
(.stop 95 t27663 t27807)
(.stop 127 t27663 t27808))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27669 t27724)
(.stop 95 t27668 t27724))
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.right false 128906250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27661 t27809)
(.right true 298750000000000000000000000
(.stop 127 t27660 t27812)
(.stop 95 t27660 t27813)))
(.left true 267187500000000000000000000
(.stop 95 t27661 t27842)
(.right true 298750000000000000000000000
(.stop 127 t27660 t27810)
(.stop 127 t27660 t27811))))
(.right false 128906250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27664 t27809)
(.stop 127 t27663 t27809))
(.left true 267187500000000000000000000
(.stop 95 t27664 t27842)
(.right true 298750000000000000000000000
(.stop 127 t27663 t27810)
(.stop 127 t27663 t27811)))))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t27661 t27726)
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t27665 t27803)
(.stop 127 t27666 t27803))
(.stop 159 t27660 t27804))
(.right true 298750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t27665 t27805)
(.stop 127 t27666 t27805))
(.left false 906250000000000000000000000
(.stop 127 t27665 t27806)
(.stop 127 t27666 t27806)))))
(.left true 267187500000000000000000000
(.stop 95 t27664 t27726)
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27663 t27803)
(.stop 127 t27663 t27804))
(.right true 298750000000000000000000000
(.stop 127 t27663 t27805)
(.stop 127 t27663 t27806)))))))))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27658 t27719)
(.stop 159 t27657 t27719))
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27644 t27727)
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 219140625000000000000000000
(.stop 191 t27648 t27828)
(.stop 255 t27648 t27829))
(.right false 219140625000000000000000000
(.stop 159 t27649 t27828)
(.stop 191 t27649 t27829)))
(.left false 781250000000000000000000000
(.stop 159 t27648 t27817)
(.stop 159 t27649 t27817)))
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 244921875000000000000000000
(.stop 255 t27648 t27826)
(.stop 255 t27648 t27827))
(.right false 244921875000000000000000000
(.stop 191 t27649 t27826)
(.stop 191 t27649 t27827)))
(.left false 781250000000000000000000000
(.stop 191 t27648 t27819)
(.stop 191 t27649 t27819)))))
(.left true 267187500000000000000000000
(.stop 127 t27647 t27727)
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t27650 t27816)
(.stop 159 t27651 t27816))
(.left false 843750000000000000000000000
(.stop 159 t27650 t27817)
(.stop 127 t27651 t27817)))
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t27650 t27818)
(.stop 159 t27651 t27818))
(.left false 843750000000000000000000000
(.stop 159 t27650 t27819)
(.stop 159 t27651 t27819))))))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t27644 t27728)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 270703125000000000000000000
(.stop 191 t27648 t27830)
(.stop 191 t27648 t27831))
(.stop 191 t27649 t27822))
(.left false 781250000000000000000000000
(.stop 255 t27648 t27823)
(.stop 191 t27649 t27823)))
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t27648 t27824)
(.stop 159 t27649 t27824))
(.left false 781250000000000000000000000
(.stop 191 t27648 t27825)
(.stop 159 t27649 t27825)))))
(.left true 267187500000000000000000000
(.stop 159 t27647 t27728)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t27650 t27822)
(.stop 159 t27651 t27822))
(.left false 843750000000000000000000000
(.stop 159 t27650 t27823)
(.stop 159 t27651 t27823)))
(.right true 298750000000000000000000000
(.stop 191 t27646 t27824)
(.left false 843750000000000000000000000
(.stop 159 t27650 t27825)
(.stop 159 t27651 t27825))))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t27669 t27719)
(.stop 191 t27668 t27719))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27661 t27727)
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t27665 t27816)
(.stop 127 t27666 t27816))
(.left false 906250000000000000000000000
(.stop 127 t27665 t27817)
(.stop 127 t27666 t27817)))
(.right true 298750000000000000000000000
(.stop 255 t27660 t27818)
(.left false 906250000000000000000000000
(.stop 127 t27665 t27819)
(.stop 127 t27666 t27819)))))
(.left true 267187500000000000000000000
(.stop 127 t27664 t27727)
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27663 t27816)
(.stop 159 t27663 t27817))
(.right true 298750000000000000000000000
(.stop 127 t27663 t27818)
(.stop 159 t27663 t27819)))))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27661 t27728)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27660 t27822)
(.stop 191 t27660 t27823))
(.right true 298750000000000000000000000
(.stop 159 t27660 t27824)
(.stop 159 t27660 t27825))))
(.left true 267187500000000000000000000
(.stop 127 t27664 t27728)
(.right false 283593750000000000000000000
(.stop 191 t27663 t27729)
(.stop 159 t27663 t27730)))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27658 t27720)
(.right false 360937500000000000000000000
(.stop 95 t27657 t27721)
(.stop 95 t27657 t27722)))
(.left true 124687500000000000000000000
(.stop 95 t27669 t27720)
(.right false 360937500000000000000000000
(.stop 95 t27668 t27721)
(.stop 95 t27668 t27722))))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t27644 t27721)
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.stop 255 t27643 t27832)
(.stop 159 t27643 t27833))
(.right false 335156250000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t27648 t27834)
(.stop 159 t27649 t27834))
(.stop 191 t27643 t27835))))
(.left true 267187500000000000000000000
(.stop 159 t27647 t27721)
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.stop 159 t27646 t27832)
(.stop 159 t27646 t27833))
(.right false 335156250000000000000000000
(.stop 191 t27646 t27834)
(.stop 159 t27646 t27835)))))
(.left true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t27644 t27722)
(.stop 159 t27647 t27722))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27643 t27733)
(.stop 255 t27643 t27734))
(.stop 255 t27646 t27722))))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t27661 t27721)
(.right true 298750000000000000000000000
(.stop 191 t27660 t27731)
(.right false 335156250000000000000000000
(.stop 159 t27660 t27834)
(.stop 127 t27660 t27835))))
(.left true 267187500000000000000000000
(.stop 127 t27664 t27721)
(.stop 255 t27663 t27721)))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t27661 t27722)
(.stop 127 t27664 t27722))
(.left false 937500000000000000000000000
(.stop 191 t27660 t27722)
(.stop 159 t27663 t27722)))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27623 t27735)
(.right false 464062500000000000000000000
(.stop 127 t27622 t27739)
(.stop 127 t27622 t27740)))
(.left true 124687500000000000000000000
(.stop 95 t27603 t27735)
(.right false 464062500000000000000000000
(.stop 127 t27602 t27739)
(.stop 127 t27602 t27740))))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 127 t27623 t27736)
(.right false 567187500000000000000000000
(.stop 159 t27622 t27737)
(.stop 159 t27622 t27738)))
(.left true 124687500000000000000000000
(.stop 95 t27603 t27736)
(.right false 567187500000000000000000000
(.stop 127 t27602 t27737)
(.stop 127 t27602 t27738)))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t27607 t27739)
(.right true 298750000000000000000000000
(.stop 255 t27604 t27751)
(.stop 255 t27604 t27752)))
(.left true 267187500000000000000000000
(.stop 191 t27580 t27739)
(.right true 298750000000000000000000000
(.stop 255 t27578 t27751)
(.stop 255 t27578 t27752))))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t27607 t27740)
(.right true 298750000000000000000000000
(.stop 191 t27604 t27747)
(.stop 191 t27604 t27748)))
(.left true 267187500000000000000000000
(.stop 159 t27580 t27740)
(.stop 191 t27578 t27740))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t27595 t27739)
(.stop 159 t27591 t27739))
(.left false 687500000000000000000000000
(.stop 159 t27595 t27740)
(.stop 127 t27591 t27740)))
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27592 t27751)
(.stop 191 t27592 t27752))
(.stop 191 t27590 t27739))
(.left false 687500000000000000000000000
(.stop 159 t27592 t27740)
(.stop 159 t27590 t27740)))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t27607 t27737)
(.stop 159 t27607 t27738))
(.right false 567187500000000000000000000
(.stop 159 t27580 t27737)
(.stop 127 t27580 t27738)))
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t27604 t27737)
(.stop 159 t27604 t27738))
(.right false 567187500000000000000000000
(.stop 159 t27578 t27737)
(.stop 159 t27578 t27738))))
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t27595 t27736)
(.stop 191 t27591 t27736))
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t27592 t27737)
(.stop 159 t27590 t27737))
(.stop 255 t27687 t27738))))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27692 t27759)
(.stop 95 t27691 t27759))
(.left false 562500000000000000000000000
(.stop 127 t27681 t27759)
(.stop 127 t27682 t27759)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27692 t27798)
(.stop 95 t27691 t27798))
(.left false 562500000000000000000000000
(.stop 127 t27681 t27798)
(.stop 127 t27682 t27798))))
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27694 t27759)
(.stop 95 t27693 t27759))
(.stop 191 t27602 t27759))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27694 t27798)
(.stop 95 t27693 t27798))
(.left true 173671875000000000000000000
(.stop 127 t27684 t27798)
(.stop 127 t27683 t27798)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t27607 t27759)
(.stop 159 t27580 t27759))
(.left false 562500000000000000000000000
(.stop 255 t27604 t27759)
(.stop 191 t27578 t27759)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t27607 t27798)
(.stop 159 t27580 t27798))
(.left false 562500000000000000000000000
(.stop 159 t27604 t27798)
(.stop 159 t27578 t27798))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t27595 t27759)
(.stop 159 t27591 t27759))
(.left false 687500000000000000000000000
(.stop 159 t27592 t27759)
(.stop 159 t27590 t27759)))
(.left true 267187500000000000000000000
(.stop 255 t27686 t27798)
(.stop 191 t27687 t27798))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27658 t27735)
(.right false 464062500000000000000000000
(.stop 127 t27657 t27739)
(.stop 127 t27657 t27740)))
(.left true 124687500000000000000000000
(.stop 95 t27669 t27735)
(.stop 191 t27668 t27735)))
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t27658 t27736)
(.stop 159 t27657 t27736))
(.left true 124687500000000000000000000
(.stop 127 t27669 t27736)
(.stop 127 t27668 t27736))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t27644 t27739)
(.stop 127 t27647 t27739))
(.stop 255 t27700 t27740))
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t27643 t27739)
(.stop 159 t27646 t27739))
(.left false 812500000000000000000000000
(.stop 159 t27643 t27740)
(.stop 159 t27646 t27740))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t27661 t27739)
(.stop 127 t27664 t27739))
(.stop 191 t27701 t27740))
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t27660 t27739)
(.stop 159 t27663 t27739))
(.stop 319 t27698 t27740))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t27700 t27737)
(.stop 159 t27700 t27738))
(.right false 567187500000000000000000000
(.stop 191 t27696 t27737)
(.stop 159 t27696 t27738)))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t27661 t27736)
(.stop 159 t27664 t27736))
(.right false 567187500000000000000000000
(.stop 191 t27698 t27737)
(.stop 159 t27698 t27738))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t27715 t27759)
(.stop 95 t27714 t27759))
(.left true 66796875000000000000000000
(.stop 95 t27717 t27759)
(.stop 95 t27716 t27759)))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 127 t27715 t27798)
(.stop 95 t27714 t27798))
(.left true 66796875000000000000000000
(.stop 127 t27717 t27798)
(.stop 95 t27716 t27798))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 159 t27657 t27759)
(.stop 159 t27657 t27798))
(.right false 721875000000000000000000000
(.stop 127 t27668 t27759)
(.stop 127 t27668 t27798))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t27700 t27759)
(.stop 255 t27696 t27759))
(.left true 267187500000000000000000000
(.stop 159 t27700 t27798)
(.stop 159 t27696 t27798)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t27701 t27759)
(.stop 191 t27698 t27759))
(.left true 267187500000000000000000000
(.stop 159 t27701 t27798)
(.stop 159 t27698 t27798)))))))))

theorem tree10_ok : Route.test 92 359 63366600622210 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t27843 t27417)
(.stop 47 t27844 t27417))
(.left true 358671875000000000000000000
(.stop 63 t27845 t27417)
(.stop 63 t27846 t27417)))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t27843 t27419)
(.stop 95 t27843 t27422))
(.right false 309375000000000000000000000
(.stop 63 t27844 t27419)
(.stop 63 t27844 t27422)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t27847 t27419)
(.stop 95 t27848 t27419))
(.left false 187500000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27847 t27426)
(.stop 95 t27847 t27423))
(.right true 213750000000000000000000000
(.stop 63 t27848 t27426)
(.stop 95 t27848 t27423))))
(.right false 309375000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t27849 t27419)
(.stop 47 t27850 t27419))
(.left true 450761718750000000000000000
(.stop 95 t27849 t27422)
(.stop 47 t27850 t27422))))))
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t27851 t27852)
(.right false 206250000000000000000000000
(.stop 47 t27853 t27417)
(.stop 47 t27853 t27854)))
(.stop 47 t27855 t27852)))
(.left true 579687500000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t27856 t27428)
(.left false 312500000000000000000000000
(.stop 63 t27857 t27430)
(.stop 95 t27858 t27430)))
(.left true 450761718750000000000000000
(.stop 95 t27859 t27417)
(.stop 63 t27860 t27417)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.left false 312500000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27857 t27441)
(.stop 95 t27857 t27439))
(.right true 213750000000000000000000000
(.stop 95 t27858 t27441)
(.right false 257812500000000000000000000
(.stop 95 t27858 t27448)
(.stop 95 t27858 t27449))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27857 t27426)
(.stop 95 t27858 t27426))
(.left false 312500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t27857 t27442)
(.stop 127 t27857 t27443))
(.right false 360937500000000000000000000
(.stop 127 t27858 t27442)
(.left true 303417968750000000000000000
(.stop 159 t27861 t27443)
(.stop 127 t27862 t27443))))))
(.right false 309375000000000000000000000
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t27863 t27419)
(.stop 95 t27864 t27419))
(.stop 63 t27860 t27419))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27863 t27422)
(.right true 213750000000000000000000000
(.stop 63 t27864 t27426)
(.stop 95 t27864 t27423)))
(.stop 63 t27860 t27422)))))
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t27865 t27428)
(.left false 437500000000000000000000000
(.stop 127 t27866 t27430)
(.right false 154687500000000000000000000
(.stop 95 t27867 t27436)
(.right true 213750000000000000000000000
(.stop 95 t27867 t27576)
(.stop 95 t27867 t27575)))))
(.left true 450761718750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t27868 t27428)
(.left false 437500000000000000000000000
(.stop 63 t27869 t27430)
(.stop 95 t27870 t27430)))
(.stop 95 t27871 t27417)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27866 t27441)
(.right true 124687500000000000000000000
(.stop 95 t27867 t27453)
(.stop 95 t27867 t27452)))
(.left false 437500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t27866 t27448)
(.stop 159 t27866 t27449))
(.right false 257812500000000000000000000
(.stop 255 t27867 t27448)
(.left true 303417968750000000000000000
(.left false 468750000000000000000000000
(.stop 127 t27872 t27449)
(.stop 127 t27873 t27449))
(.stop 127 t27874 t27449)))))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t27869 t27419)
(.right true 213750000000000000000000000
(.stop 95 t27870 t27441)
(.stop 95 t27870 t27439)))
(.stop 95 t27871 t27419)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t27866 t27463)
(.stop 95 t27866 t27462))
(.right true 124687500000000000000000000
(.stop 95 t27867 t27463)
(.stop 127 t27867 t27462)))
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27875 t27442)
(.stop 127 t27876 t27442))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27875 t27459)
(.stop 159 t27875 t27458))
(.left false 406250000000000000000000000
(.stop 127 t27877 t27443)
(.stop 127 t27878 t27443))))
(.right false 360937500000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27879 t27461)
(.stop 191 t27879 t27460))
(.left false 468750000000000000000000000
(.stop 127 t27880 t27442)
(.stop 159 t27881 t27442)))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27879 t27459)
(.stop 319 t27879 t27458))
(.right true 267187500000000000000000000
(.stop 127 t27874 t27459)
(.stop 191 t27874 t27458))))))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27869 t27426)
(.stop 95 t27870 t27426))
(.left false 437500000000000000000000000
(.stop 127 t27869 t27423)
(.stop 255 t27870 t27423)))
(.left false 437500000000000000000000000
(.stop 63 t27882 t27422)
(.stop 95 t27883 t27422)))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t27884 t27417)
(.left true 745449218750000000000000000
(.stop 47 t27885 t27854)
(.stop 47 t27886 t27854)))
(.right false 206250000000000000000000000
(.stop 63 t27887 t27417)
(.left true 745449218750000000000000000
(.stop 63 t27888 t27854)
(.stop 47 t27889 t27854))))
(.left false 375000000000000000000000000
(.stop 31 t27890 t27852)
(.stop 31 t27891 t27852)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27843 t27465)
(.left false 62500000000000000000000000
(.stop 95 t27892 t27464)
(.stop 95 t27893 t27464)))
(.right true 213750000000000000000000000
(.stop 63 t27843 t27471)
(.left false 62500000000000000000000000
(.stop 95 t27892 t27467)
(.right false 567187500000000000000000000
(.stop 95 t27893 t27469)
(.stop 95 t27893 t27470)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t27894 t27895)
(.stop 47 t27896 t27895))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27894 t27471)
(.stop 95 t27894 t27467))
(.stop 63 t27896 t27897))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27845 t27465)
(.left false 187500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t27847 t27472)
(.stop 95 t27847 t27473))
(.right false 464062500000000000000000000
(.stop 127 t27848 t27472)
(.left false 218750000000000000000000000
(.stop 95 t27898 t27473)
(.stop 127 t27899 t27473)))))
(.right true 213750000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t27847 t27471)
(.stop 95 t27848 t27471))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t27900 t27469)
(.stop 95 t27901 t27469))
(.left false 156250000000000000000000000
(.stop 127 t27900 t27470)
(.left true 303417968750000000000000000
(.stop 127 t27902 t27470)
(.stop 95 t27903 t27470))))
(.right false 567187500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27904 t27469)
(.stop 95 t27905 t27469))
(.left true 303417968750000000000000000
(.stop 159 t27906 t27469)
(.stop 95 t27907 t27469)))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27904 t27483)
(.stop 127 t27904 t27482))
(.stop 127 t27905 t27470))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27906 t27483)
(.stop 191 t27906 t27482))
(.stop 159 t27907 t27470)))))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t27908 t27895)
(.right true 213750000000000000000000000
(.stop 63 t27909 t27465)
(.stop 95 t27909 t27464)))
(.stop 63 t27850 t27895))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27849 t27471)
(.left false 187500000000000000000000000
(.stop 95 t27908 t27467)
(.stop 95 t27909 t27467)))
(.stop 63 t27850 t27897)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27843 t27524)
(.stop 95 t27843 t27525))
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t27892 t27515)
(.stop 95 t27892 t27518))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t27910 t27515)
(.stop 95 t27911 t27515))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t27912 t27518)
(.stop 95 t27913 t27518))
(.stop 95 t27911 t27518))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t27914 t27520)
(.stop 95 t27915 t27520))
(.left true 303417968750000000000000000
(.stop 95 t27914 t27521)
(.stop 95 t27915 t27521)))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t27912 t27520)
(.stop 127 t27913 t27520))
(.left false 93750000000000000000000000
(.stop 95 t27916 t27520)
(.stop 95 t27917 t27520)))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t27912 t27521)
(.right true 267187500000000000000000000
(.stop 95 t27913 t27523)
(.stop 95 t27913 t27522)))
(.left false 93750000000000000000000000
(.stop 95 t27916 t27521)
(.stop 95 t27917 t27521)))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27894 t27524)
(.stop 95 t27894 t27513))
(.stop 63 t27896 t27918))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27894 t27525)
(.left false 62500000000000000000000000
(.stop 95 t27919 t27552)
(.stop 95 t27920 t27552)))
(.stop 95 t27896 t27921))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t27847 t27524)
(.stop 95 t27848 t27524))
(.left false 187500000000000000000000000
(.stop 95 t27847 t27525)
(.stop 127 t27848 t27525)))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27922 t27515)
(.stop 95 t27923 t27515))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27902 t27527)
(.stop 127 t27902 t27526))
(.stop 127 t27903 t27515)))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27922 t27529)
(.stop 127 t27922 t27528))
(.stop 95 t27923 t27518))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27902 t27529)
(.right false 696093750000000000000000000
(.stop 127 t27902 t27530)
(.stop 127 t27902 t27531)))
(.left true 326440429687500000000000000
(.stop 127 t27924 t27518)
(.stop 95 t27925 t27518)))))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27904 t27527)
(.right false 644531250000000000000000000
(.stop 127 t27904 t27534)
(.stop 159 t27904 t27535)))
(.left true 326440429687500000000000000
(.stop 127 t27926 t27515)
(.stop 95 t27927 t27515)))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27906 t27527)
(.right false 644531250000000000000000000
(.stop 159 t27906 t27534)
(.left false 234375000000000000000000000
(.stop 159 t27928 t27535)
(.stop 159 t27929 t27535))))
(.right true 267187500000000000000000000
(.stop 95 t27907 t27527)
(.stop 159 t27907 t27526))))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27904 t27529)
(.right false 696093750000000000000000000
(.left false 203125000000000000000000000
(.stop 127 t27930 t27530)
(.stop 159 t27931 t27530))
(.left false 203125000000000000000000000
(.stop 127 t27930 t27531)
(.stop 159 t27931 t27531))))
(.right true 267187500000000000000000000
(.stop 95 t27905 t27529)
(.left true 326440429687500000000000000
(.stop 127 t27926 t27528)
(.stop 95 t27927 t27528))))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27906 t27529)
(.right false 696093750000000000000000000
(.left false 234375000000000000000000000
(.stop 159 t27928 t27530)
(.stop 191 t27929 t27530))
(.left false 234375000000000000000000000
(.stop 255 t27928 t27531)
(.stop 319 t27929 t27531))))
(.right true 267187500000000000000000000
(.stop 95 t27907 t27529)
(.left true 326440429687500000000000000
(.stop 127 t27932 t27528)
(.stop 95 t27933 t27528)))))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27922 t27545)
(.stop 127 t27922 t27544))
(.stop 127 t27923 t27520))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27902 t27545)
(.right false 747656250000000000000000000
(.stop 159 t27902 t27547)
(.left false 171875000000000000000000000
(.stop 127 t27934 t27549)
(.stop 127 t27935 t27549))))
(.right true 267187500000000000000000000
(.stop 95 t27903 t27545)
(.stop 127 t27903 t27544))))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27922 t27523)
(.stop 159 t27922 t27522))
(.right true 267187500000000000000000000
(.stop 95 t27923 t27523)
(.stop 127 t27923 t27522)))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27902 t27523)
(.right false 799218750000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t27934 t27550)
(.stop 127 t27935 t27550))
(.left false 171875000000000000000000000
(.stop 127 t27934 t27551)
(.stop 127 t27935 t27551))))
(.right true 267187500000000000000000000
(.stop 95 t27903 t27523)
(.left true 326440429687500000000000000
(.stop 127 t27924 t27522)
(.stop 95 t27925 t27522))))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27904 t27545)
(.right false 747656250000000000000000000
(.left false 203125000000000000000000000
(.stop 159 t27930 t27547)
(.stop 191 t27931 t27547))
(.left false 203125000000000000000000000
(.stop 159 t27930 t27549)
(.stop 255 t27931 t27549))))
(.right true 267187500000000000000000000
(.stop 95 t27905 t27545)
(.left true 326440429687500000000000000
(.stop 127 t27926 t27544)
(.stop 95 t27927 t27544))))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27906 t27545)
(.right false 747656250000000000000000000
(.left false 234375000000000000000000000
(.stop 255 t27928 t27547)
(.left true 289604492187500000000000000
(.stop 191 t27936 t27547)
(.stop 159 t27937 t27547)))
(.left false 234375000000000000000000000
(.stop 319 t27928 t27549)
(.left true 289604492187500000000000000
(.stop 191 t27936 t27549)
(.stop 159 t27937 t27549)))))
(.right true 267187500000000000000000000
(.stop 95 t27907 t27545)
(.left true 326440429687500000000000000
(.stop 159 t27932 t27544)
(.stop 95 t27933 t27544)))))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27904 t27523)
(.right false 799218750000000000000000000
(.left false 203125000000000000000000000
(.stop 159 t27930 t27550)
(.stop 191 t27931 t27550))
(.left false 203125000000000000000000000
(.stop 159 t27930 t27551)
(.stop 159 t27931 t27551))))
(.right true 267187500000000000000000000
(.stop 95 t27905 t27523)
(.left true 326440429687500000000000000
(.stop 127 t27926 t27522)
(.stop 95 t27927 t27522))))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27906 t27523)
(.right false 799218750000000000000000000
(.left false 234375000000000000000000000
(.stop 255 t27928 t27550)
(.stop 255 t27929 t27550))
(.left false 234375000000000000000000000
(.stop 159 t27928 t27551)
(.stop 159 t27929 t27551))))
(.right true 267187500000000000000000000
(.stop 95 t27907 t27523)
(.left true 326440429687500000000000000
(.stop 159 t27932 t27522)
(.stop 95 t27933 t27522)))))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27849 t27524)
(.left false 187500000000000000000000000
(.stop 95 t27908 t27513)
(.right false 670312500000000000000000000
(.stop 95 t27909 t27515)
(.stop 95 t27909 t27518))))
(.left false 187500000000000000000000000
(.stop 63 t27938 t27918)
(.stop 63 t27939 t27918)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27849 t27525)
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t27908 t27520)
(.stop 95 t27908 t27521))
(.right false 773437500000000000000000000
(.stop 127 t27909 t27520)
(.left true 400112304687500000000000000
(.stop 95 t27940 t27521)
(.stop 95 t27941 t27521)))))
(.left false 187500000000000000000000000
(.stop 63 t27938 t27921)
(.stop 95 t27939 t27921)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t27851 t27942)
(.left true 745449218750000000000000000
(.stop 47 t27943 t27942)
(.stop 47 t27944 t27942)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t27945 t27946)
(.stop 47 t27947 t27946))
(.left true 745449218750000000000000000
(.stop 63 t27943 t27946)
(.stop 47 t27944 t27946))))
(.right false 618750000000000000000000000
(.stop 31 t27855 t27942)
(.stop 47 t27855 t27946))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27857 t27465)
(.right true 124687500000000000000000000
(.stop 63 t27858 t27512)
(.stop 95 t27858 t27511)))
(.left false 312500000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t27857 t27489)
(.stop 95 t27857 t27488))
(.right true 124687500000000000000000000
(.stop 63 t27858 t27489)
(.stop 95 t27858 t27488))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27948 t27472)
(.stop 127 t27949 t27472))
(.left true 303417968750000000000000000
(.left false 281250000000000000000000000
(.stop 127 t27950 t27473)
(.stop 191 t27951 t27473))
(.left false 281250000000000000000000000
(.stop 95 t27952 t27473)
(.stop 127 t27953 t27473))))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 127 t27954 t27472)
(.stop 159 t27955 t27472))
(.left false 343750000000000000000000000
(.stop 127 t27956 t27472)
(.stop 127 t27957 t27472)))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27861 t27493)
(.left false 343750000000000000000000000
(.stop 159 t27954 t27492)
(.stop 159 t27955 t27492)))
(.left false 343750000000000000000000000
(.stop 159 t27956 t27473)
(.stop 191 t27957 t27473)))))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.left false 281250000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27950 t27481)
(.stop 159 t27950 t27480))
(.right true 267187500000000000000000000
(.stop 95 t27951 t27481)
(.stop 159 t27951 t27480)))
(.left false 281250000000000000000000000
(.stop 127 t27952 t27469)
(.right true 267187500000000000000000000
(.stop 95 t27953 t27481)
(.stop 127 t27953 t27480))))
(.left true 303417968750000000000000000
(.left false 281250000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27950 t27483)
(.right false 592968750000000000000000000
(.stop 159 t27950 t27484)
(.stop 159 t27950 t27485)))
(.right true 267187500000000000000000000
(.stop 127 t27951 t27483)
(.right false 592968750000000000000000000
(.stop 159 t27951 t27484)
(.stop 191 t27951 t27485))))
(.left false 281250000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27952 t27483)
(.stop 159 t27952 t27482))
(.right true 267187500000000000000000000
(.stop 95 t27953 t27483)
(.stop 159 t27953 t27482)))))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27861 t27481)
(.left false 343750000000000000000000000
(.stop 191 t27954 t27480)
(.stop 191 t27955 t27480)))
(.left false 343750000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27956 t27481)
(.stop 159 t27956 t27480))
(.right true 267187500000000000000000000
(.stop 127 t27957 t27481)
(.stop 159 t27957 t27480))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27861 t27483)
(.stop 127 t27862 t27483))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right false 592968750000000000000000000
(.stop 159 t27954 t27484)
(.stop 191 t27954 t27485))
(.stop 191 t27955 t27482))
(.left false 343750000000000000000000000
(.stop 191 t27956 t27482)
(.stop 191 t27957 t27482))))))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27863 t27465)
(.stop 95 t27863 t27464))
(.stop 63 t27958 t27895))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27864 t27465)
(.stop 127 t27864 t27464))
(.stop 63 t27959 t27895)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27863 t27471)
(.stop 255 t27863 t27467))
(.stop 63 t27958 t27897))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27864 t27471)
(.left true 400112304687500000000000000
(.stop 127 t27960 t27467)
(.stop 95 t27961 t27467)))
(.stop 95 t27959 t27897)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27865 t27512)
(.left false 437500000000000000000000000
(.stop 95 t27866 t27511)
(.stop 127 t27867 t27511)))
(.right true 124687500000000000000000000
(.stop 95 t27865 t27489)
(.left false 437500000000000000000000000
(.stop 127 t27866 t27488)
(.stop 127 t27867 t27488))))
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27875 t27495)
(.stop 191 t27875 t27494))
(.right true 267187500000000000000000000
(.stop 127 t27876 t27495)
(.stop 159 t27876 t27494)))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27875 t27493)
(.stop 127 t27876 t27493))
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27962 t27492)
(.stop 159 t27963 t27492))
(.left false 406250000000000000000000000
(.stop 159 t27877 t27492)
(.stop 159 t27878 t27492)))))
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27879 t27495)
(.stop 127 t27874 t27495))
(.left true 303417968750000000000000000
(.stop 255 t27879 t27494)
(.stop 191 t27874 t27494)))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27879 t27493)
(.stop 127 t27874 t27493))
(.left true 303417968750000000000000000
(.stop 255 t27879 t27492)
(.stop 255 t27874 t27492)))))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27875 t27481)
(.stop 127 t27876 t27481))
(.left true 303417968750000000000000000
(.stop 159 t27875 t27483)
(.stop 159 t27876 t27483)))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27962 t27480)
(.stop 159 t27963 t27480))
(.left false 406250000000000000000000000
(.stop 159 t27877 t27480)
(.stop 159 t27878 t27480)))
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 191 t27962 t27482)
(.stop 159 t27963 t27482))
(.left false 406250000000000000000000000
(.stop 159 t27877 t27482)
(.stop 159 t27878 t27482)))))
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27879 t27481)
(.stop 159 t27874 t27481))
(.left true 303417968750000000000000000
(.stop 159 t27879 t27483)
(.stop 159 t27874 t27483)))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t27879 t27480)
(.stop 255 t27874 t27480))
(.left true 303417968750000000000000000
(.stop 191 t27879 t27482)
(.stop 255 t27874 t27482)))))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27869 t27465)
(.stop 127 t27870 t27465))
(.left false 437500000000000000000000000
(.stop 95 t27869 t27471)
(.right true 124687500000000000000000000
(.stop 63 t27870 t27489)
(.stop 95 t27870 t27488))))
(.right false 515625000000000000000000000
(.stop 95 t27871 t27465)
(.stop 95 t27871 t27471)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t27869 t27472)
(.stop 127 t27869 t27473))
(.right false 464062500000000000000000000
(.stop 127 t27870 t27472)
(.stop 127 t27870 t27473)))
(.left false 437500000000000000000000000
(.stop 63 t27882 t27464)
(.stop 95 t27883 t27464)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 191 t27964 t27467)
(.stop 95 t27965 t27467))
(.left true 400112304687500000000000000
(.right true 267187500000000000000000000
(.stop 127 t27966 t27677)
(.stop 127 t27966 t27678))
(.stop 95 t27967 t27467)))
(.left false 437500000000000000000000000
(.stop 95 t27882 t27467)
(.stop 95 t27883 t27467)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t27857 t27564)
(.stop 95 t27858 t27564))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27857 t27553)
(.stop 95 t27858 t27553))
(.left false 312500000000000000000000000
(.stop 95 t27857 t27555)
(.stop 95 t27858 t27555))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t27950 t27527)
(.right false 644531250000000000000000000
(.stop 191 t27950 t27534)
(.left false 265625000000000000000000000
(.stop 159 t27968 t27535)
(.stop 191 t27969 t27535))))
(.right true 267187500000000000000000000
(.stop 95 t27952 t27527)
(.left true 326440429687500000000000000
(.stop 127 t27970 t27526)
(.stop 95 t27971 t27526))))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27951 t27527)
(.right false 644531250000000000000000000
(.stop 255 t27951 t27534)
(.left false 296875000000000000000000000
(.stop 191 t27972 t27535)
(.stop 159 t27973 t27535))))
(.right true 267187500000000000000000000
(.stop 95 t27953 t27527)
(.left true 326440429687500000000000000
(.stop 159 t27974 t27526)
(.stop 127 t27975 t27526)))))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27950 t27529)
(.right false 696093750000000000000000000
(.left false 265625000000000000000000000
(.stop 255 t27968 t27530)
(.stop 191 t27969 t27530))
(.left false 265625000000000000000000000
(.stop 255 t27968 t27531)
(.stop 255 t27969 t27531))))
(.right true 267187500000000000000000000
(.stop 95 t27952 t27529)
(.left true 326440429687500000000000000
(.stop 159 t27970 t27528)
(.stop 127 t27971 t27528))))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27951 t27529)
(.right false 696093750000000000000000000
(.left false 296875000000000000000000000
(.stop 191 t27972 t27530)
(.stop 191 t27973 t27530))
(.left false 296875000000000000000000000
(.stop 191 t27972 t27531)
(.stop 159 t27973 t27531))))
(.right true 267187500000000000000000000
(.stop 127 t27953 t27529)
(.left true 326440429687500000000000000
(.stop 159 t27974 t27528)
(.stop 127 t27975 t27528))))))
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27950 t27545)
(.right false 747656250000000000000000000
(.left false 265625000000000000000000000
(.stop 319 t27968 t27547)
(.stop 255 t27969 t27547))
(.left false 265625000000000000000000000
(.stop 255 t27968 t27549)
(.stop 191 t27969 t27549))))
(.right true 267187500000000000000000000
(.stop 95 t27952 t27545)
(.left true 326440429687500000000000000
(.stop 159 t27970 t27544)
(.stop 127 t27971 t27544))))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27951 t27545)
(.right false 747656250000000000000000000
(.left false 296875000000000000000000000
(.stop 191 t27972 t27547)
(.stop 159 t27973 t27547))
(.stop 255 t27951 t27549)))
(.right true 267187500000000000000000000
(.stop 127 t27953 t27545)
(.left true 326440429687500000000000000
(.stop 159 t27974 t27544)
(.stop 127 t27975 t27544)))))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t27950 t27523)
(.right false 799218750000000000000000000
(.left false 265625000000000000000000000
(.stop 191 t27968 t27550)
(.stop 159 t27969 t27550))
(.stop 255 t27950 t27551)))
(.right true 267187500000000000000000000
(.stop 95 t27952 t27523)
(.left true 326440429687500000000000000
(.stop 159 t27970 t27522)
(.stop 127 t27971 t27522))))
(.right true 267187500000000000000000000
(.stop 159 t27976 t27523)
(.left true 303417968750000000000000000
(.right false 799218750000000000000000000
(.stop 191 t27951 t27550)
(.stop 159 t27951 t27551))
(.left true 326440429687500000000000000
(.stop 159 t27974 t27522)
(.stop 127 t27975 t27522)))))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27861 t27527)
(.stop 127 t27862 t27527))
(.left true 303417968750000000000000000
(.stop 159 t27861 t27529)
(.stop 159 t27862 t27529)))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right false 644531250000000000000000000
(.stop 191 t27954 t27534)
(.stop 191 t27954 t27535))
(.stop 255 t27955 t27526))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t27977 t27526)
(.stop 127 t27978 t27526))
(.stop 255 t27957 t27526)))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right false 696093750000000000000000000
(.stop 191 t27954 t27530)
(.stop 191 t27954 t27531))
(.stop 191 t27955 t27528))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t27977 t27528)
(.stop 127 t27978 t27528))
(.stop 255 t27957 t27528)))))
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27861 t27545)
(.stop 159 t27862 t27545))
(.left true 303417968750000000000000000
(.stop 159 t27861 t27523)
(.stop 159 t27862 t27523)))
(.left true 303417968750000000000000000
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.stop 255 t27954 t27544)
(.stop 159 t27955 t27544))
(.left false 343750000000000000000000000
(.stop 191 t27954 t27522)
(.stop 159 t27955 t27522)))
(.right false 773437500000000000000000000
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t27977 t27544)
(.stop 127 t27978 t27544))
(.stop 255 t27957 t27544))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t27977 t27522)
(.stop 127 t27978 t27522))
(.stop 191 t27957 t27522))))))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27863 t27524)
(.stop 95 t27863 t27525))
(.stop 63 t27958 t27981))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27864 t27524)
(.stop 95 t27864 t27525))
(.stop 95 t27959 t27981)))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.stop 127 t27979 t27513)
(.stop 95 t27980 t27513))
(.stop 63 t27958 t27513))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 95 t27979 t27520)
(.stop 127 t27979 t27521))
(.stop 95 t27980 t27552))
(.stop 63 t27958 t27552)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 670312500000000000000000000
(.stop 127 t27960 t27515)
(.stop 127 t27960 t27518))
(.stop 95 t27961 t27513))
(.stop 95 t27959 t27513))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 127 t27960 t27520)
(.stop 127 t27960 t27521))
(.stop 95 t27961 t27552))
(.stop 95 t27959 t27552))))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27865 t27554)
(.stop 95 t27865 t27556))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t27866 t27553)
(.stop 127 t27867 t27553))
(.left false 437500000000000000000000000
(.stop 95 t27866 t27555)
(.stop 127 t27867 t27555))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27875 t27527)
(.stop 159 t27876 t27527))
(.left true 303417968750000000000000000
(.stop 159 t27875 t27529)
(.stop 159 t27876 t27529)))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 191 t27962 t27526)
(.stop 159 t27963 t27526))
(.left false 406250000000000000000000000
(.stop 191 t27877 t27526)
(.stop 159 t27878 t27526)))
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27962 t27528)
(.stop 159 t27963 t27528))
(.left false 406250000000000000000000000
(.stop 191 t27877 t27528)
(.stop 159 t27878 t27528)))))
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 255 t27867 t27527)
(.stop 191 t27867 t27529))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27879 t27526)
(.stop 191 t27874 t27526))
(.left true 303417968750000000000000000
(.stop 159 t27879 t27528)
(.stop 191 t27874 t27528)))))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27875 t27545)
(.stop 159 t27876 t27545))
(.left true 303417968750000000000000000
(.stop 127 t27875 t27523)
(.stop 159 t27876 t27523)))
(.left true 303417968750000000000000000
(.right false 773437500000000000000000000
(.stop 255 t27875 t27544)
(.stop 191 t27875 t27522))
(.right false 773437500000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27877 t27544)
(.stop 159 t27878 t27544))
(.left false 406250000000000000000000000
(.stop 159 t27877 t27522)
(.stop 127 t27878 t27522)))))
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t27867 t27545)
(.stop 159 t27867 t27523))
(.left true 303417968750000000000000000
(.stop 255 t27879 t27566)
(.right false 773437500000000000000000000
(.stop 159 t27874 t27544)
(.stop 159 t27874 t27522)))))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27869 t27564)
(.stop 95 t27870 t27564))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27869 t27553)
(.stop 95 t27870 t27553))
(.left false 437500000000000000000000000
(.stop 95 t27869 t27555)
(.stop 95 t27870 t27555))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t27882 t27524)
(.stop 95 t27883 t27524))
(.left false 437500000000000000000000000
(.stop 63 t27882 t27525)
(.stop 95 t27883 t27525))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right true 267187500000000000000000000
(.stop 127 t27964 t27565)
(.stop 159 t27964 t27685))
(.stop 95 t27965 t27513))
(.right true 267187500000000000000000000
(.stop 159 t27870 t27565)
(.left true 400112304687500000000000000
(.stop 159 t27966 t27685)
(.stop 95 t27967 t27685))))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right true 267187500000000000000000000
(.stop 127 t27964 t27567)
(.stop 159 t27964 t27566))
(.stop 127 t27965 t27552))
(.right true 267187500000000000000000000
(.stop 159 t27870 t27567)
(.left true 400112304687500000000000000
(.stop 159 t27966 t27566)
(.stop 127 t27967 t27566)))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27882 t27513)
(.stop 95 t27883 t27513))
(.left false 437500000000000000000000000
(.stop 95 t27882 t27552)
(.stop 95 t27883 t27552))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t27885 t27942)
(.stop 47 t27886 t27942))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t27888 t27895)
(.stop 63 t27888 t27897))
(.stop 47 t27889 t27942)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t27885 t27918)
(.stop 63 t27885 t27921))
(.stop 47 t27886 t27946))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t27888 t27981)
(.stop 95 t27888 t27982))
(.stop 47 t27889 t27946))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t27890 t27942)
(.stop 31 t27890 t27946))
(.right false 618750000000000000000000000
(.stop 31 t27891 t27942)
(.stop 31 t27891 t27946)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t27983 t27852)
(.stop 23 t27984 t27852))
(.left true 2126796875000000000000000000
(.stop 31 t27983 t27985)
(.stop 23 t27984 t27985)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t27986 t27852)
(.stop 23 t27987 t27852))
(.left true 2126796875000000000000000000
(.stop 31 t27986 t27985)
(.stop 23 t27987 t27985))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t27988 t27989)
(.stop 15 t27990 t27989))
(.left true 3894921875000000000000000000
(.stop 23 t27991 t27989)
(.stop 23 t27992 t27989)))))
(.left false 750000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27993 t27428)
(.right false 51562500000000000000000000
(.stop 95 t27994 t27582)
(.stop 95 t27994 t27583)))
(.left false 562500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t27993 t27436)
(.right true 213750000000000000000000000
(.stop 95 t27993 t27576)
(.left true 303417968750000000000000000
(.stop 95 t27995 t27575)
(.stop 95 t27996 t27575))))
(.right false 154687500000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t27994 t27574)
(.stop 127 t27994 t27573))
(.right true 213750000000000000000000000
(.stop 127 t27994 t27576)
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.stop 95 t27997 t27577)
(.stop 127 t27997 t27579))
(.stop 159 t27998 t27575))))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 63 t27999 t27428)
(.stop 95 t28000 t27428))
(.stop 63 t28001 t27428))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t27999 t27430)
(.right false 154687500000000000000000000
(.stop 95 t28000 t27436)
(.stop 127 t28000 t27437)))
(.stop 95 t28001 t27430))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 687500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28002 t27582)
(.stop 127 t28002 t27583))
(.right false 51562500000000000000000000
(.stop 95 t28003 t27582)
(.left true 303417968750000000000000000
(.stop 127 t28004 t27583)
(.stop 127 t28005 t27583))))
(.left false 687500000000000000000000000
(.right false 154687500000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28002 t27574)
(.left true 303417968750000000000000000
(.stop 127 t28006 t27573)
(.stop 127 t28007 t27573)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28002 t27597)
(.stop 127 t28002 t27596))
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.stop 159 t28006 t27577)
(.left false 656250000000000000000000000
(.stop 127 t28008 t27579)
(.stop 159 t28009 t27579)))
(.left false 656250000000000000000000000
(.stop 127 t28010 t27575)
(.right false 180468750000000000000000000
(.stop 127 t28011 t27577)
(.stop 127 t28011 t27579))))))
(.right false 154687500000000000000000000
(.right true 213750000000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t28004 t27574)
(.stop 95 t28005 t27574))
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.stop 95 t28004 t27588)
(.stop 159 t28004 t27589))
(.left false 718750000000000000000000000
(.stop 127 t28012 t27573)
(.stop 159 t28013 t27573))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28003 t27597)
(.stop 127 t28003 t27596))
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t28014 t27577)
(.stop 127 t28015 t27577))
(.left false 718750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28014 t27601)
(.stop 159 t28014 t27600))
(.right true 267187500000000000000000000
(.stop 127 t28015 t27601)
(.right false 193359375000000000000000000
(.stop 127 t28015 t27652)
(.stop 159 t28015 t27653)))))
(.left false 718750000000000000000000000
(.right false 180468750000000000000000000
(.stop 127 t28012 t27577)
(.stop 159 t28012 t27579))
(.right false 180468750000000000000000000
(.stop 127 t28013 t27577)
(.left true 326440429687500000000000000
(.stop 127 t28016 t27579)
(.stop 95 t28017 t27579)))))))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28018 t27428)
(.right false 51562500000000000000000000
(.stop 95 t28019 t27582)
(.stop 95 t28019 t27583)))
(.left false 687500000000000000000000000
(.stop 63 t28020 t27428)
(.stop 95 t28021 t27428)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t28018 t27436)
(.right true 213750000000000000000000000
(.stop 95 t28018 t27576)
(.stop 95 t28018 t27575)))
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t28022 t27436)
(.stop 95 t28023 t27436))
(.right true 213750000000000000000000000
(.stop 95 t28019 t27576)
(.stop 127 t28019 t27575))))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27430)
(.stop 95 t28021 t27430))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27993 t27453)
(.right false 257812500000000000000000000
(.stop 95 t27993 t27619)
(.stop 95 t27993 t27620)))
(.right true 124687500000000000000000000
(.stop 95 t27994 t27453)
(.right false 257812500000000000000000000
(.stop 95 t27994 t27619)
(.stop 127 t27994 t27620))))
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.left false 531250000000000000000000000
(.stop 127 t28024 t27448)
(.stop 127 t28025 t27448))
(.stop 127 t27996 t27448))
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t28026 t27605)
(.stop 127 t28027 t27605))
(.left false 593750000000000000000000000
(.stop 127 t28026 t27606)
(.right true 267187500000000000000000000
(.stop 127 t28027 t27611)
(.stop 159 t28027 t27610))))
(.left false 593750000000000000000000000
(.stop 127 t28028 t27448)
(.right false 232031250000000000000000000
(.stop 127 t28029 t27605)
(.stop 127 t28029 t27606)))))
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.left false 531250000000000000000000000
(.stop 255 t28024 t27449)
(.right false 283593750000000000000000000
(.stop 127 t28025 t27613)
(.stop 159 t28025 t27615)))
(.left false 531250000000000000000000000
(.stop 127 t28030 t27449)
(.stop 159 t28031 t27449)))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t28026 t27618)
(.stop 127 t28027 t27618))
(.right false 283593750000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t28026 t27616)
(.stop 159 t28027 t27616))
(.left false 593750000000000000000000000
(.stop 159 t28026 t27617)
(.stop 191 t28027 t27617))))
(.left false 593750000000000000000000000
(.right false 283593750000000000000000000
(.stop 127 t28028 t27613)
(.stop 159 t28028 t27615))
(.right true 267187500000000000000000000
(.stop 127 t28029 t27618)
(.stop 191 t28029 t27672)))))))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27999 t27441)
(.right true 124687500000000000000000000
(.stop 95 t28000 t27453)
(.stop 95 t28000 t27452)))
(.left false 562500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t27999 t27448)
(.stop 95 t27999 t27449))
(.right false 257812500000000000000000000
(.stop 95 t28000 t27448)
(.stop 127 t28000 t27449))))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27419)
(.stop 95 t28033 t27419))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27993 t27463)
(.stop 95 t27994 t27463))
(.left false 562500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t27993 t27636)
(.stop 127 t27993 t27637))
(.right false 360937500000000000000000000
(.stop 127 t27994 t27636)
(.stop 127 t27994 t27637))))
(.left false 562500000000000000000000000
(.right false 360937500000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27995 t27461)
(.left false 531250000000000000000000000
(.stop 159 t28024 t27460)
(.stop 255 t28025 t27460)))
(.right true 267187500000000000000000000
(.stop 127 t27996 t27461)
(.left false 531250000000000000000000000
(.stop 127 t28030 t27460)
(.stop 159 t28031 t27460))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27995 t27459)
(.stop 159 t27996 t27459))
(.left true 303417968750000000000000000
(.left false 531250000000000000000000000
(.stop 191 t28024 t27458)
(.stop 191 t28025 t27458))
(.left false 531250000000000000000000000
(.stop 159 t28030 t27458)
(.stop 159 t28031 t27458)))))
(.right false 360937500000000000000000000
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.left false 593750000000000000000000000
(.stop 159 t28026 t27461)
(.stop 159 t28027 t27461))
(.stop 191 t27998 t27461))
(.left true 303417968750000000000000000
(.left false 593750000000000000000000000
(.right false 335156250000000000000000000
(.stop 159 t28026 t27634)
(.stop 159 t28026 t27635))
(.right false 335156250000000000000000000
(.stop 191 t28027 t27634)
(.stop 159 t28027 t27635)))
(.left false 593750000000000000000000000
(.stop 191 t28028 t27460)
(.stop 255 t28029 t27460))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27997 t27459)
(.stop 159 t27998 t27459))
(.left true 303417968750000000000000000
(.left false 593750000000000000000000000
(.stop 191 t28026 t27458)
(.stop 255 t28027 t27458))
(.left false 593750000000000000000000000
(.stop 159 t28028 t27458)
(.stop 191 t28029 t27458)))))))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27999 t27463)
(.stop 95 t27999 t27462))
(.right true 124687500000000000000000000
(.stop 95 t28000 t27463)
(.stop 95 t28000 t27462)))
(.left false 562500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t27999 t27442)
(.stop 127 t27999 t27443))
(.right false 360937500000000000000000000
(.stop 127 t28000 t27442)
(.stop 127 t28000 t27443))))
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t28032 t27426)
(.stop 95 t28033 t27426))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27423)
(.stop 95 t28033 t27423))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28002 t27453)
(.stop 127 t28003 t27453))
(.left false 687500000000000000000000000
(.right false 257812500000000000000000000
(.stop 127 t28002 t27619)
(.stop 127 t28002 t27620))
(.right false 257812500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28004 t27619)
(.stop 127 t28005 t27619))
(.stop 159 t28003 t27620))))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.left false 656250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28008 t27625)
(.stop 127 t28008 t27624))
(.right true 267187500000000000000000000
(.stop 127 t28009 t27625)
(.stop 191 t28009 t27624)))
(.left false 656250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28008 t27611)
(.stop 159 t28008 t27610))
(.right true 267187500000000000000000000
(.stop 127 t28009 t27611)
(.right false 244921875000000000000000000
(.stop 159 t28009 t27626)
(.stop 191 t28009 t27627)))))
(.left false 656250000000000000000000000
(.right false 232031250000000000000000000
(.stop 127 t28010 t27605)
(.stop 159 t28010 t27606))
(.right false 232031250000000000000000000
(.stop 191 t28011 t27605)
(.left true 326440429687500000000000000
(.stop 127 t28034 t27606)
(.stop 127 t28035 t27606)))))
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.left false 718750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28014 t27625)
(.right false 219140625000000000000000000
(.stop 159 t28014 t27628)
(.stop 191 t28014 t27629)))
(.right true 267187500000000000000000000
(.stop 127 t28015 t27625)
(.right false 219140625000000000000000000
(.stop 191 t28015 t27628)
(.stop 191 t28015 t27629))))
(.left false 718750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28014 t27611)
(.right false 244921875000000000000000000
(.stop 191 t28014 t27626)
(.stop 255 t28014 t27627)))
(.right true 267187500000000000000000000
(.stop 127 t28015 t27611)
(.right false 244921875000000000000000000
(.stop 255 t28015 t27626)
(.stop 255 t28015 t27627)))))
(.left false 718750000000000000000000000
(.right false 232031250000000000000000000
(.left true 326440429687500000000000000
(.stop 127 t28036 t27605)
(.stop 127 t28037 t27605))
(.left true 326440429687500000000000000
(.stop 159 t28036 t27606)
(.stop 127 t28037 t27606)))
(.right false 232031250000000000000000000
(.left true 326440429687500000000000000
(.stop 127 t28016 t27605)
(.stop 127 t28017 t27605))
(.left true 326440429687500000000000000
(.stop 159 t28016 t27606)
(.stop 127 t28017 t27606))))))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t28008 t27618)
(.stop 191 t28009 t27618))
(.right false 283593750000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t28008 t27616)
(.right false 270703125000000000000000000
(.stop 191 t28009 t27630)
(.stop 191 t28009 t27631)))
(.left false 656250000000000000000000000
(.stop 255 t28008 t27617)
(.stop 255 t28009 t27617))))
(.right true 267187500000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t28010 t27618)
(.stop 159 t28011 t27618))
(.left false 656250000000000000000000000
(.right false 283593750000000000000000000
(.stop 159 t28010 t27616)
(.stop 159 t28010 t27617))
(.right false 283593750000000000000000000
(.stop 159 t28011 t27616)
(.stop 159 t28011 t27617)))))
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.right false 283593750000000000000000000
(.stop 191 t28004 t27632)
(.stop 159 t28004 t27633))
(.right false 283593750000000000000000000
(.left false 718750000000000000000000000
(.right false 270703125000000000000000000
(.stop 191 t28014 t27630)
(.stop 191 t28014 t27631))
(.right false 270703125000000000000000000
(.stop 255 t28015 t27630)
(.stop 191 t28015 t27631)))
(.left false 718750000000000000000000000
(.stop 255 t28014 t27617)
(.stop 255 t28015 t27617))))
(.right true 267187500000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t28012 t27618)
(.stop 191 t28013 t27618))
(.left false 718750000000000000000000000
(.right false 283593750000000000000000000
(.stop 191 t28012 t27616)
(.stop 159 t28012 t27617))
(.right false 283593750000000000000000000
(.stop 191 t28013 t27616)
(.stop 159 t28013 t27617))))))))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28018 t27453)
(.stop 127 t28018 t27452))
(.right true 124687500000000000000000000
(.stop 95 t28019 t27453)
(.right false 257812500000000000000000000
(.stop 95 t28019 t27619)
(.stop 95 t28019 t27620))))
(.left false 687500000000000000000000000
(.right false 257812500000000000000000000
(.stop 127 t28018 t27448)
(.stop 159 t28018 t27449))
(.right false 257812500000000000000000000
(.stop 191 t28019 t27448)
(.left true 400112304687500000000000000
(.stop 127 t28022 t27449)
(.stop 95 t28023 t27449)))))
(.left false 687500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28020 t27441)
(.stop 95 t28020 t27439))
(.right true 213750000000000000000000000
(.stop 95 t28021 t27441)
(.stop 95 t28021 t27439)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28002 t27463)
(.stop 127 t28003 t27463))
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t28002 t27636)
(.stop 127 t28002 t27637))
(.right false 360937500000000000000000000
(.stop 127 t28003 t27636)
(.stop 127 t28003 t27637))))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.left false 656250000000000000000000000
(.stop 159 t28008 t27461)
(.stop 159 t28009 t27461))
(.left false 656250000000000000000000000
(.stop 159 t28010 t27461)
(.stop 159 t28011 t27461)))
(.left true 303417968750000000000000000
(.right false 335156250000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t28008 t27634)
(.stop 191 t28009 t27634))
(.stop 319 t28006 t27635))
(.left false 656250000000000000000000000
(.right false 335156250000000000000000000
(.stop 159 t28010 t27634)
(.stop 159 t28010 t27635))
(.right false 335156250000000000000000000
(.stop 159 t28011 t27634)
(.stop 159 t28011 t27635)))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.left false 718750000000000000000000000
(.stop 159 t28014 t27461)
(.stop 159 t28015 t27461))
(.left false 718750000000000000000000000
(.stop 159 t28012 t27461)
(.stop 159 t28013 t27461)))
(.left true 303417968750000000000000000
(.right false 335156250000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t28014 t27634)
(.stop 159 t28015 t27634))
(.stop 255 t28004 t27635))
(.left false 718750000000000000000000000
(.right false 335156250000000000000000000
(.stop 159 t28012 t27634)
(.stop 159 t28012 t27635))
(.stop 319 t28013 t27460)))))
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t28006 t27459)
(.stop 159 t28007 t27459))
(.left true 303417968750000000000000000
(.right false 386718750000000000000000000
(.stop 191 t28006 t27640)
(.stop 159 t28006 t27641))
(.left false 656250000000000000000000000
(.stop 191 t28010 t27458)
(.stop 159 t28011 t27458))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t28004 t27459)
(.stop 159 t28005 t27459))
(.left true 303417968750000000000000000
(.stop 255 t28004 t27458)
(.stop 255 t28005 t27458))))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28018 t27463)
(.stop 95 t28019 t27463))
(.left false 687500000000000000000000000
(.stop 127 t28018 t27462)
(.stop 127 t28019 t27462)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27426)
(.stop 95 t28021 t27426)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 159 t28018 t27442)
(.stop 159 t28018 t27443))
(.right false 360937500000000000000000000
(.stop 191 t28019 t27442)
(.stop 159 t28019 t27443)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27423)
(.stop 95 t28021 t27423))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t28038 t27417)
(.stop 47 t28039 t27417))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t28038 t27419)
(.stop 63 t28038 t27422))
(.stop 47 t28039 t27854)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t28040 t27417)
(.stop 47 t28041 t27417))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t28040 t27419)
(.stop 95 t28040 t27422))
(.stop 47 t28041 t27854))))
(.left false 625000000000000000000000000
(.stop 47 t28042 t27852)
(.stop 63 t28043 t27852))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27993 t27512)
(.stop 95 t27994 t27512))
(.left false 562500000000000000000000000
(.stop 95 t27993 t27489)
(.stop 95 t27994 t27489)))
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t27993 t27511)
(.right false 464062500000000000000000000
(.stop 127 t27994 t27679)
(.stop 127 t27994 t27680)))
(.left false 562500000000000000000000000
(.stop 127 t27993 t27488)
(.stop 127 t27994 t27488))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 127 t28046 t27512)
(.left false 562500000000000000000000000
(.stop 95 t27999 t27511)
(.stop 95 t28000 t27511)))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27465)
(.stop 95 t28033 t27465)))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 127 t28046 t27489)
(.left false 562500000000000000000000000
(.stop 95 t27999 t27488)
(.stop 95 t28000 t27488)))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27471)
(.stop 95 t28033 t27471)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27995 t27495)
(.stop 159 t27996 t27495))
(.left true 303417968750000000000000000
(.stop 255 t27995 t27494)
(.stop 255 t27996 t27494)))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27995 t27493)
(.stop 159 t27996 t27493))
(.left true 303417968750000000000000000
(.stop 191 t27995 t27492)
(.stop 191 t27996 t27492))))
(.right true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27997 t27495)
(.stop 159 t27998 t27495))
(.stop 191 t27994 t27493))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t27997 t27494)
(.stop 191 t27998 t27494))
(.stop 255 t27994 t27492))))
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t27993 t27481)
(.stop 159 t27993 t27483))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27995 t27480)
(.stop 191 t27996 t27480))
(.stop 191 t27993 t27482)))
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t27994 t27481)
(.stop 159 t27994 t27483))
(.right false 567187500000000000000000000
(.stop 191 t27994 t27480)
(.stop 159 t27994 t27482)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t27999 t27472)
(.stop 159 t27999 t27473))
(.right false 464062500000000000000000000
(.stop 159 t28000 t27472)
(.stop 159 t28000 t27473)))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27464)
(.stop 95 t28033 t27464)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27999 t27677)
(.left true 400112304687500000000000000
(.stop 159 t28044 t27678)
(.stop 95 t28045 t27678)))
(.right true 267187500000000000000000000
(.stop 159 t28000 t27677)
(.stop 191 t28000 t27678)))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27467)
(.stop 95 t28033 t27467))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28002 t27512)
(.stop 95 t28003 t27512))
(.left false 687500000000000000000000000
(.stop 95 t28002 t27489)
(.stop 127 t28003 t27489)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t28002 t27679)
(.stop 127 t28002 t27680))
(.right false 464062500000000000000000000
(.stop 127 t28003 t27679)
(.stop 127 t28003 t27680)))
(.left false 687500000000000000000000000
(.stop 127 t28002 t27488)
(.stop 127 t28003 t27488))))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28018 t27512)
(.stop 95 t28019 t27512))
(.left false 687500000000000000000000000
(.stop 95 t28018 t27489)
(.stop 95 t28019 t27489)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t28048)
(.stop 95 t28021 t28048)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28018 t27511)
(.stop 127 t28019 t27511))
(.stop 127 t28047 t27511))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28018 t27488)
(.stop 127 t28019 t27488))
(.stop 127 t28047 t27488)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 255 t28002 t27495)
(.stop 159 t28002 t27493))
(.right false 464062500000000000000000000
(.stop 159 t28003 t27495)
(.stop 159 t28003 t27493)))
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t28006 t27494)
(.stop 191 t28007 t27494))
(.stop 191 t28002 t27492))
(.right false 464062500000000000000000000
(.stop 255 t28003 t27494)
(.stop 159 t28003 t27492))))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t28002 t27677)
(.stop 191 t28003 t27677))
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t28002 t27480)
(.stop 159 t28002 t27482))
(.stop 191 t28003 t27678))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t28018 t27697)
(.right false 464062500000000000000000000
(.stop 127 t28018 t27494)
(.stop 127 t28018 t27492)))
(.right true 267187500000000000000000000
(.stop 159 t28019 t27697)
(.stop 255 t28019 t27699)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27464)
(.stop 127 t28021 t27464)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t28018 t27677)
(.stop 159 t28018 t27678))
(.right true 267187500000000000000000000
(.stop 159 t28019 t27677)
(.stop 159 t28019 t27678)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27467)
(.stop 127 t28021 t27467)))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27993 t27554)
(.stop 95 t27994 t27554))
(.left false 562500000000000000000000000
(.stop 95 t27993 t27556)
(.stop 95 t27994 t27556)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t27993 t27553)
(.stop 127 t27994 t27553))
(.left false 562500000000000000000000000
(.stop 127 t27993 t27555)
(.stop 127 t27994 t27555))))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27999 t27564)
(.right false 721875000000000000000000000
(.stop 95 t28000 t27554)
(.stop 95 t28000 t27556)))
(.left false 562500000000000000000000000
(.stop 63 t28032 t27564)
(.stop 95 t28033 t27564)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27999 t27553)
(.stop 95 t28000 t27553))
(.left false 562500000000000000000000000
(.stop 95 t27999 t27555)
(.stop 95 t28000 t27555)))
(.right false 721875000000000000000000000
(.stop 95 t28001 t27553)
(.stop 95 t28001 t27555)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t27993 t27527)
(.stop 159 t27993 t27529))
(.stop 159 t27994 t27565))
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 191 t27993 t27526)
(.stop 159 t27993 t27528))
(.stop 191 t27994 t27685)))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t27993 t27567)
(.stop 159 t27994 t27567))
(.left false 562500000000000000000000000
(.stop 255 t27993 t27566)
(.stop 191 t27994 t27566))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27999 t27565)
(.stop 255 t27999 t27685))
(.right true 267187500000000000000000000
(.stop 127 t28000 t27565)
(.stop 159 t28000 t27685)))
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t27999 t27567)
(.stop 191 t27999 t27566))
(.right true 267187500000000000000000000
(.stop 127 t28000 t27567)
(.stop 159 t28000 t27566))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t28032 t27513)
(.stop 95 t28033 t27513))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27552)
(.stop 127 t28033 t27552))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28002 t27554)
(.stop 127 t28003 t27554))
(.left false 687500000000000000000000000
(.stop 95 t28002 t27556)
(.right true 66796875000000000000000000
(.stop 95 t28003 t27690)
(.stop 95 t28003 t27689))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28002 t27553)
(.stop 127 t28003 t27553))
(.left false 687500000000000000000000000
(.stop 127 t28002 t27555)
(.stop 127 t28003 t27555))))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28018 t27554)
(.stop 95 t28019 t27554))
(.left false 687500000000000000000000000
(.stop 95 t28018 t27556)
(.stop 127 t28019 t27556)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27564)
(.stop 127 t28021 t27564)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28018 t27553)
(.stop 127 t28019 t27553))
(.left false 687500000000000000000000000
(.stop 95 t28018 t27555)
(.stop 127 t28019 t27555)))
(.right false 721875000000000000000000000
(.stop 127 t28047 t27553)
(.stop 127 t28047 t27555)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28002 t27565)
(.stop 159 t28003 t27565))
(.left false 687500000000000000000000000
(.stop 159 t28002 t27685)
(.stop 159 t28003 t27685)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28002 t27567)
(.stop 159 t28003 t27567))
(.left false 687500000000000000000000000
(.stop 159 t28002 t27566)
(.stop 159 t28003 t27566))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28018 t27565)
(.stop 127 t28019 t27565))
(.left false 687500000000000000000000000
(.stop 159 t28018 t27685)
(.stop 127 t28019 t27685)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28018 t27567)
(.stop 127 t28019 t27567))
(.left false 687500000000000000000000000
(.stop 127 t28018 t27566)
(.stop 127 t28019 t27566))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28020 t27513)
(.stop 127 t28021 t27513))
(.left false 687500000000000000000000000
(.stop 127 t28020 t27552)
(.stop 127 t28021 t27552))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28038 t27895)
(.stop 95 t28038 t27897))
(.stop 47 t28039 t27942))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28040 t27465)
(.stop 95 t28040 t27471))
(.right false 515625000000000000000000000
(.stop 95 t28040 t27464)
(.stop 95 t28040 t27467)))
(.stop 63 t28041 t27942)))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28038 t27981)
(.right false 721875000000000000000000000
(.stop 63 t28038 t27513)
(.stop 63 t28038 t27552)))
(.stop 47 t28039 t27946))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28040 t27564)
(.stop 95 t28040 t27695))
(.right false 721875000000000000000000000
(.stop 95 t28040 t27513)
(.stop 95 t28040 t27552)))
(.stop 95 t28041 t27946))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t28042 t27942)
(.stop 47 t28042 t27946))
(.right false 618750000000000000000000000
(.stop 47 t28043 t27942)
(.stop 47 t28043 t27946))))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t28049 t27852)
(.stop 23 t28050 t27852))
(.left false 625000000000000000000000000
(.stop 23 t28049 t27985)
(.stop 31 t28050 t27985)))
(.right false 412500000000000000000000000
(.stop 23 t28051 t27852)
(.stop 63 t28051 t27985)))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t28052 t27989)
(.stop 23 t28053 t27989))
(.left false 625000000000000000000000000
(.stop 15 t28054 t27989)
(.stop 15 t28055 t27989)))))
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28056 t27582)
(.left true 303417968750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28057 t27586)
(.stop 95 t28057 t27585))
(.left false 781250000000000000000000000
(.stop 127 t28058 t27583)
(.stop 127 t28059 t27583))))
(.right false 51562500000000000000000000
(.stop 95 t28060 t27582)
(.left true 303417968750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28061 t27586)
(.stop 95 t28061 t27585))
(.left false 843750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28062 t27586)
(.stop 95 t28062 t27585))
(.right true 213750000000000000000000000
(.stop 95 t28063 t27586)
(.stop 95 t28063 t27585))))))
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28057 t27574)
(.stop 127 t28070 t27574))
(.right true 124687500000000000000000000
(.stop 95 t28056 t27597)
(.stop 159 t28056 t27596)))
(.right false 154687500000000000000000000
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.stop 127 t28057 t27588)
(.left false 781250000000000000000000000
(.stop 127 t28064 t27589)
(.stop 127 t28065 t27589)))
(.left false 781250000000000000000000000
(.right false 128906250000000000000000000
(.stop 95 t28058 t27588)
(.stop 127 t28058 t27589))
(.right false 128906250000000000000000000
(.stop 95 t28059 t27588)
(.stop 127 t28059 t27589))))
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t28064 t27577)
(.stop 191 t28065 t27577))
(.left false 781250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28064 t27601)
(.right false 193359375000000000000000000
(.stop 127 t28064 t27652)
(.stop 159 t28064 t27653)))
(.right true 267187500000000000000000000
(.stop 127 t28065 t27601)
(.right false 193359375000000000000000000
(.stop 127 t28065 t27652)
(.stop 159 t28065 t27653)))))
(.left false 781250000000000000000000000
(.right false 180468750000000000000000000
(.stop 159 t28058 t27577)
(.left true 326440429687500000000000000
(.stop 127 t28066 t27579)
(.stop 127 t28067 t27579)))
(.right false 180468750000000000000000000
(.stop 159 t28059 t27577)
(.left true 326440429687500000000000000
(.stop 127 t28068 t27579)
(.stop 127 t28069 t27579)))))))
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28060 t27655)
(.stop 127 t28060 t27654))
(.right true 124687500000000000000000000
(.stop 95 t28060 t27597)
(.left true 303417968750000000000000000
(.stop 95 t28061 t27596)
(.stop 127 t28077 t27596))))
(.right false 154687500000000000000000000
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.stop 127 t28061 t27588)
(.left false 843750000000000000000000000
(.stop 127 t28071 t27589)
(.stop 127 t28072 t27589)))
(.left false 843750000000000000000000000
(.right false 128906250000000000000000000
(.stop 95 t28062 t27588)
(.stop 127 t28062 t27589))
(.right false 128906250000000000000000000
(.stop 95 t28063 t27588)
(.stop 127 t28063 t27589))))
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t28071 t27577)
(.stop 127 t28072 t27577))
(.left false 843750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28071 t27601)
(.stop 159 t28071 t27600))
(.stop 191 t28072 t27579)))
(.left false 843750000000000000000000000
(.right false 180468750000000000000000000
(.stop 191 t28062 t27577)
(.left true 326440429687500000000000000
(.stop 127 t28073 t27579)
(.stop 127 t28074 t27579)))
(.right false 180468750000000000000000000
(.stop 159 t28063 t27577)
(.left true 326440429687500000000000000
(.stop 127 t28075 t27579)
(.stop 127 t28076 t27579)))))))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28078 t27582)
(.stop 127 t28078 t27583))
(.right false 51562500000000000000000000
(.stop 95 t28079 t27582)
(.left true 400112304687500000000000000
(.stop 95 t28080 t27583)
(.stop 95 t28081 t27583))))
(.left false 812500000000000000000000000
(.stop 95 t28082 t27428)
(.stop 95 t28083 t27428)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28078 t27574)
(.stop 127 t28078 t27573))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28078 t27597)
(.stop 95 t28078 t27596))
(.left true 400112304687500000000000000
(.stop 95 t28084 t27575)
(.stop 95 t28085 t27575))))
(.right false 154687500000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t28079 t27574)
(.left true 400112304687500000000000000
(.stop 95 t28080 t27573)
(.stop 95 t28081 t27573)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28079 t27597)
(.stop 95 t28079 t27596))
(.left true 400112304687500000000000000
(.stop 127 t28080 t27575)
(.stop 95 t28081 t27575)))))
(.left false 812500000000000000000000000
(.stop 127 t28082 t27430)
(.right false 154687500000000000000000000
(.stop 95 t28083 t27436)
(.stop 95 t28083 t27437))))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28086 t27582)
(.left true 303417968750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28087 t27586)
(.stop 127 t28087 t27585))
(.left false 906250000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t28088 t27586)
(.stop 95 t28088 t27585))
(.right true 213750000000000000000000000
(.stop 95 t28089 t27586)
(.stop 95 t28089 t27585)))))
(.right false 51562500000000000000000000
(.stop 95 t28090 t27582)
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t28091 t27583)
(.stop 127 t28092 t27583))
(.left true 303417968750000000000000000
(.stop 95 t28093 t27583)
(.stop 127 t28094 t27583)))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28086 t27655)
(.stop 127 t28086 t27654))
(.right true 124687500000000000000000000
(.stop 95 t28086 t27597)
(.left true 303417968750000000000000000
(.stop 127 t28087 t27596)
(.stop 127 t28097 t27596))))
(.right false 154687500000000000000000000
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.stop 127 t28087 t27588)
(.left false 906250000000000000000000000
(.stop 127 t28095 t27589)
(.stop 127 t28096 t27589)))
(.left false 906250000000000000000000000
(.right false 128906250000000000000000000
(.stop 95 t28088 t27588)
(.stop 127 t28088 t27589))
(.stop 255 t28089 t27573)))
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t28095 t27577)
(.stop 127 t28096 t27577))
(.left false 906250000000000000000000000
(.stop 127 t28095 t27579)
(.stop 127 t28096 t27579)))
(.left false 906250000000000000000000000
(.right false 180468750000000000000000000
(.stop 127 t28088 t27577)
(.stop 159 t28088 t27579))
(.right false 180468750000000000000000000
(.stop 127 t28089 t27577)
(.stop 127 t28089 t27579))))))
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28090 t27655)
(.stop 127 t28090 t27654))
(.right true 124687500000000000000000000
(.stop 95 t28090 t27597)
(.stop 127 t28090 t27596)))
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28091 t27573)
(.stop 127 t28092 t27573))
(.left true 303417968750000000000000000
(.stop 127 t28093 t27573)
(.stop 127 t28094 t27573)))
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28091 t27575)
(.stop 191 t28092 t27575))
(.left true 303417968750000000000000000
(.stop 127 t28093 t27575)
(.stop 127 t28094 t27575)))))))
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.left true 450761718750000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28098 t27582)
(.left true 400112304687500000000000000
(.stop 95 t28099 t27583)
(.stop 95 t28100 t27583)))
(.stop 95 t28101 t27428))
(.left true 450761718750000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28102 t27582)
(.left true 400112304687500000000000000
(.stop 95 t28103 t27583)
(.stop 95 t28104 t27583)))
(.stop 95 t28105 t27428)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t28098 t27574)
(.left true 400112304687500000000000000
(.stop 95 t28099 t27573)
(.stop 95 t28100 t27573)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28098 t27597)
(.stop 127 t28098 t27596))
(.left true 400112304687500000000000000
(.stop 127 t28099 t27575)
(.stop 95 t28100 t27575))))
(.right true 213750000000000000000000000
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t28103 t27574)
(.stop 95 t28104 t27574))
(.right true 124687500000000000000000000
(.stop 95 t28102 t27597)
(.stop 127 t28102 t27596)))
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t28103 t27573)
(.stop 95 t28104 t27573))
(.left true 400112304687500000000000000
(.stop 127 t28103 t27575)
(.stop 95 t28104 t27575)))))
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t28101 t27436)
(.stop 95 t28101 t27437))
(.right false 154687500000000000000000000
(.stop 95 t28105 t27436)
(.stop 127 t28105 t27437)))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t28056 t27670)
(.stop 95 t28056 t27671))
(.right false 257812500000000000000000000
(.stop 95 t28060 t27670)
(.stop 95 t28060 t27671)))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28057 t27619)
(.stop 127 t28070 t27619))
(.stop 159 t28056 t27620))
(.right false 257812500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28061 t27619)
(.stop 127 t28077 t27619))
(.stop 159 t28060 t27620))))
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.left false 781250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28064 t27625)
(.right false 219140625000000000000000000
(.stop 191 t28064 t27628)
(.stop 191 t28064 t27629)))
(.right true 267187500000000000000000000
(.stop 127 t28065 t27625)
(.right false 219140625000000000000000000
(.stop 159 t28065 t27628)
(.stop 191 t28065 t27629))))
(.left false 781250000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28064 t27611)
(.right false 244921875000000000000000000
(.stop 255 t28064 t27626)
(.stop 191 t28064 t27627)))
(.right true 267187500000000000000000000
(.stop 127 t28065 t27611)
(.right false 244921875000000000000000000
(.stop 191 t28065 t27626)
(.stop 159 t28065 t27627)))))
(.right false 232031250000000000000000000
(.left false 781250000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t28066 t27605)
(.stop 127 t28067 t27605))
(.left true 326440429687500000000000000
(.stop 159 t28068 t27605)
(.stop 127 t28069 t27605)))
(.left false 781250000000000000000000000
(.left true 326440429687500000000000000
(.stop 191 t28066 t27606)
(.stop 127 t28067 t27606))
(.left true 326440429687500000000000000
(.stop 191 t28068 t27606)
(.stop 127 t28069 t27606)))))
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.left false 843750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28071 t27625)
(.stop 191 t28071 t27624))
(.right true 267187500000000000000000000
(.stop 127 t28072 t27625)
(.stop 159 t28072 t27624)))
(.left false 843750000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28071 t27611)
(.stop 191 t28071 t27610))
(.right true 267187500000000000000000000
(.stop 127 t28072 t27611)
(.stop 159 t28072 t27610))))
(.right false 232031250000000000000000000
(.left false 843750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t28073 t27605)
(.stop 127 t28074 t27605))
(.left true 326440429687500000000000000
(.stop 127 t28075 t27605)
(.stop 127 t28076 t27605)))
(.left false 843750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t28073 t27606)
(.stop 127 t28074 t27606))
(.left true 326440429687500000000000000
(.stop 159 t28075 t27606)
(.stop 127 t28076 t27606))))))
(.left false 812500000000000000000000000
(.left true 303417968750000000000000000
(.right true 267187500000000000000000000
(.right false 283593750000000000000000000
(.stop 191 t28057 t27632)
(.stop 159 t28057 t27633))
(.right false 283593750000000000000000000
(.left false 781250000000000000000000000
(.right false 270703125000000000000000000
(.stop 191 t28064 t27630)
(.stop 159 t28064 t27631))
(.stop 191 t28065 t27616))
(.left false 781250000000000000000000000
(.stop 191 t28064 t27617)
(.stop 159 t28065 t27617))))
(.right true 267187500000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t28058 t27618)
(.stop 191 t28059 t27618))
(.right false 283593750000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t28058 t27616)
(.stop 159 t28059 t27616))
(.left false 781250000000000000000000000
(.stop 159 t28058 t27617)
(.stop 159 t28059 t27617)))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.stop 159 t28061 t27632)
(.stop 127 t28061 t27633))
(.left false 843750000000000000000000000
(.stop 159 t28062 t27618)
(.stop 159 t28063 t27618)))
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t28071 t27616)
(.stop 159 t28072 t27616))
(.stop 191 t28061 t27617))
(.right false 283593750000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t28062 t27616)
(.stop 159 t28063 t27616))
(.stop 191 t28077 t27617)))))))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28078 t27453)
(.right false 257812500000000000000000000
(.stop 95 t28078 t27619)
(.stop 95 t28078 t27620)))
(.right true 124687500000000000000000000
(.stop 127 t28079 t27453)
(.right false 257812500000000000000000000
(.stop 127 t28079 t27619)
(.stop 127 t28079 t27620))))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28084 t27448)
(.stop 95 t28085 t27448))
(.left true 400112304687500000000000000
(.stop 127 t28084 t27449)
(.stop 95 t28085 t27449)))
(.right false 257812500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28080 t27448)
(.stop 95 t28081 t27448))
(.left true 400112304687500000000000000
(.stop 127 t28080 t27449)
(.stop 95 t28081 t27449)))))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t28082 t27441)
(.right true 124687500000000000000000000
(.stop 95 t28083 t27453)
(.stop 95 t28083 t27452)))
(.left false 812500000000000000000000000
(.stop 127 t28082 t27439)
(.stop 159 t28083 t27439)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28056 t27463)
(.stop 127 t28060 t27463))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t28056 t27636)
(.stop 127 t28056 t27637))
(.right false 360937500000000000000000000
(.stop 127 t28060 t27636)
(.stop 127 t28060 t27637))))
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t28057 t27461)
(.stop 255 t28070 t27461))
(.left true 303417968750000000000000000
(.right false 335156250000000000000000000
(.stop 255 t28057 t27634)
(.stop 159 t28057 t27635))
(.left false 781250000000000000000000000
(.stop 255 t28058 t27460)
(.stop 191 t28059 t27460))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t28061 t27461)
(.stop 159 t28077 t27461))
(.left true 303417968750000000000000000
(.right false 335156250000000000000000000
(.stop 159 t28061 t27634)
(.stop 159 t28061 t27635))
(.stop 319 t28077 t27460))))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t28056 t27459)
(.left true 303417968750000000000000000
(.stop 191 t28057 t27458)
(.stop 191 t28070 t27458)))
(.right true 267187500000000000000000000
(.stop 159 t28060 t27459)
(.stop 255 t28060 t27458)))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t28078 t27463)
(.stop 127 t28079 t27463))
(.left false 812500000000000000000000000
(.stop 159 t28078 t27462)
(.stop 159 t28079 t27462)))
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28082 t27463)
(.stop 95 t28082 t27462))
(.right true 124687500000000000000000000
(.stop 95 t28083 t27463)
(.stop 95 t28083 t27462))))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 255 t28078 t27442)
(.stop 159 t28078 t27443))
(.right false 360937500000000000000000000
(.stop 159 t28079 t27442)
(.stop 159 t28079 t27443)))
(.left false 812500000000000000000000000
(.stop 127 t28082 t27423)
(.stop 127 t28083 t27423))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28086 t27674)
(.stop 127 t28086 t27673))
(.right true 66796875000000000000000000
(.stop 95 t28090 t27674)
(.stop 95 t28090 t27673)))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 159 t28086 t27619)
(.stop 127 t28086 t27620))
(.right false 257812500000000000000000000
(.stop 127 t28090 t27619)
(.stop 127 t28090 t27620))))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t28095 t27605)
(.stop 127 t28096 t27605))
(.left false 906250000000000000000000000
(.stop 191 t28095 t27606)
(.stop 159 t28096 t27606)))
(.left false 906250000000000000000000000
(.right false 232031250000000000000000000
(.stop 159 t28088 t27605)
(.stop 159 t28088 t27606))
(.right false 232031250000000000000000000
(.stop 127 t28089 t27605)
(.stop 127 t28089 t27606))))
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.stop 127 t28091 t27605)
(.stop 127 t28091 t27606))
(.right false 232031250000000000000000000
(.stop 127 t28092 t27605)
(.stop 127 t28092 t27606)))
(.left true 303417968750000000000000000
(.stop 159 t28093 t27448)
(.stop 159 t28094 t27448))))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t28087 t27618)
(.stop 191 t28097 t27618))
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.stop 159 t28087 t27616)
(.stop 159 t28087 t27617))
(.left false 906250000000000000000000000
(.stop 191 t28088 t27672)
(.stop 159 t28089 t27672))))
(.right true 267187500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28106 t27618)
(.stop 127 t28107 t27618))
(.left true 303417968750000000000000000
(.stop 191 t28106 t27672)
(.stop 191 t28107 t27672))))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 127 t28098 t27453)
(.right false 257812500000000000000000000
(.stop 127 t28098 t27619)
(.stop 127 t28098 t27620)))
(.right true 124687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t28103 t27453)
(.stop 95 t28104 t27453))
(.right false 257812500000000000000000000
(.stop 127 t28102 t27619)
(.stop 95 t28102 t27620))))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28101 t27453)
(.stop 95 t28101 t27452))
(.right true 124687500000000000000000000
(.stop 95 t28105 t27453)
(.stop 95 t28105 t27452))))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28099 t27448)
(.stop 95 t28100 t27448))
(.stop 359 t28098 t27449))
(.right false 257812500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28103 t27448)
(.stop 95 t28104 t27448))
(.stop 159 t28102 t27449)))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t28101 t27448)
(.stop 95 t28101 t27449))
(.right false 257812500000000000000000000
(.stop 95 t28105 t27448)
(.stop 95 t28105 t27449))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t28086 t27463)
(.right true 66796875000000000000000000
(.stop 95 t28090 t27676)
(.stop 95 t28090 t27675)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t28086 t27636)
(.stop 127 t28086 t27637))
(.right false 360937500000000000000000000
(.stop 127 t28090 t27636)
(.stop 127 t28090 t27637))))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28098 t27676)
(.stop 95 t28098 t27675))
(.right true 66796875000000000000000000
(.stop 95 t28102 t27676)
(.stop 95 t28102 t27675)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t28098 t27636)
(.stop 127 t28098 t27637))
(.stop 159 t28102 t27462)))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t28101 t27463)
(.stop 95 t28101 t27462))
(.right true 124687500000000000000000000
(.stop 95 t28105 t27463)
(.stop 95 t28105 t27462)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t28086 t27461)
(.left true 303417968750000000000000000
(.stop 191 t28087 t27460)
(.stop 159 t28097 t27460)))
(.right true 267187500000000000000000000
(.stop 159 t28090 t27461)
(.stop 191 t28090 t27460)))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28086 t27459)
(.stop 159 t28086 t27458))
(.right true 267187500000000000000000000
(.stop 127 t28090 t27459)
(.stop 159 t28090 t27458))))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 159 t28098 t27442)
(.stop 127 t28098 t27443))
(.right false 360937500000000000000000000
(.stop 127 t28102 t27442)
(.stop 127 t28102 t27443)))
(.left false 937500000000000000000000000
(.stop 127 t28101 t27423)
(.stop 159 t28105 t27423))))))))
(.left false 875000000000000000000000000
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t28108 t27417)
(.stop 95 t28109 t27417))
(.stop 47 t28110 t27417))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t28108 t27419)
(.stop 63 t28109 t27419))
(.right true 213750000000000000000000000
(.stop 127 t28111 t27426)
(.stop 95 t28111 t27423)))
(.stop 95 t28110 t27854)))
(.left true 1187480468750000000000000000
(.stop 47 t28112 t27852)
(.stop 31 t28113 t27852)))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t28114 t27417)
(.right false 103125000000000000000000000
(.stop 63 t28115 t27428)
(.stop 63 t28115 t27430)))
(.stop 63 t28116 t27417))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t28114 t27419)
(.stop 127 t28115 t27419))
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t28114 t27426)
(.stop 95 t28115 t27426))
(.stop 127 t28117 t27423)))
(.right false 309375000000000000000000000
(.stop 63 t28116 t27419)
(.stop 95 t28116 t27422))))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28118 t27417)
(.stop 47 t28118 t27854))
(.stop 31 t28119 t27852)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28056 t27512)
(.right true 66796875000000000000000000
(.stop 95 t28060 t27703)
(.stop 95 t28060 t27702)))
(.left false 812500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28056 t27705)
(.stop 95 t28056 t27704))
(.right true 66796875000000000000000000
(.stop 95 t28060 t27705)
(.stop 95 t28060 t27704))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t28056 t27511)
(.stop 159 t28060 t27511))
(.left false 812500000000000000000000000
(.stop 127 t28056 t27488)
(.stop 127 t28060 t27488))))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28078 t27512)
(.right true 66796875000000000000000000
(.stop 95 t28079 t27703)
(.stop 95 t28079 t27702)))
(.left false 812500000000000000000000000
(.stop 127 t28078 t27489)
(.right true 66796875000000000000000000
(.stop 95 t28079 t27705)
(.stop 95 t28079 t27704))))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28082 t27512)
(.stop 95 t28082 t27489))
(.right false 515625000000000000000000000
(.stop 95 t28083 t27512)
(.stop 95 t28083 t27489))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28078 t27511)
(.stop 127 t28079 t27511))
(.left false 812500000000000000000000000
(.stop 95 t28082 t27511)
(.stop 95 t28083 t27511)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28078 t27488)
(.stop 127 t28079 t27488))
(.left false 812500000000000000000000000
(.stop 95 t28082 t27488)
(.stop 95 t28083 t27488))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t28056 t27495)
(.stop 127 t28056 t27493))
(.right false 464062500000000000000000000
(.stop 127 t28060 t27495)
(.stop 127 t28060 t27493)))
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.stop 191 t28056 t27494)
(.stop 159 t28056 t27492))
(.right false 464062500000000000000000000
(.stop 159 t28060 t27494)
(.stop 127 t28060 t27492))))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t28078 t27697)
(.stop 191 t28078 t27699))
(.right true 267187500000000000000000000
(.stop 159 t28079 t27697)
(.stop 159 t28079 t27699)))
(.left false 812500000000000000000000000
(.stop 127 t28082 t27464)
(.stop 127 t28083 t27464))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t28056 t27677)
(.stop 159 t28060 t27677))
(.left false 812500000000000000000000000
(.stop 159 t28056 t27678)
(.stop 159 t28060 t27678)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28078 t27677)
(.stop 127 t28079 t27677))
(.left false 812500000000000000000000000
(.stop 159 t28078 t27678)
(.stop 127 t28079 t27678)))
(.left false 812500000000000000000000000
(.stop 127 t28082 t27467)
(.stop 127 t28083 t27467))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28086 t27703)
(.stop 95 t28086 t27702))
(.right true 66796875000000000000000000
(.stop 95 t28090 t27703)
(.stop 95 t28090 t27702)))
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28086 t27705)
(.stop 95 t28086 t27704))
(.right true 66796875000000000000000000
(.stop 95 t28090 t27705)
(.stop 95 t28090 t27704))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t28086 t27511)
(.stop 127 t28090 t27511))
(.left false 937500000000000000000000000
(.stop 127 t28086 t27488)
(.stop 127 t28090 t27488))))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28098 t27703)
(.stop 95 t28098 t27702))
(.right true 66796875000000000000000000
(.stop 95 t28098 t27705)
(.stop 95 t28098 t27704)))
(.right false 515625000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28102 t27703)
(.stop 95 t28102 t27702))
(.right true 66796875000000000000000000
(.stop 95 t28102 t27705)
(.stop 95 t28102 t27704))))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28101 t27512)
(.stop 127 t28101 t27489))
(.right false 515625000000000000000000000
(.stop 127 t28105 t27512)
(.stop 127 t28105 t27489))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t28098 t27511)
(.stop 127 t28102 t27511))
(.left false 937500000000000000000000000
(.stop 95 t28101 t27511)
(.stop 95 t28105 t27511)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t28098 t27488)
(.stop 127 t28102 t27488))
(.left false 937500000000000000000000000
(.stop 95 t28101 t27488)
(.stop 95 t28105 t27488))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t28086 t27697)
(.stop 159 t28090 t27697))
(.left false 937500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t28086 t27494)
(.stop 127 t28086 t27492))
(.stop 319 t28090 t27699)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t28098 t27697)
(.stop 159 t28098 t27699))
(.right true 267187500000000000000000000
(.stop 127 t28102 t27697)
(.stop 127 t28102 t27699)))
(.left false 937500000000000000000000000
(.stop 127 t28101 t27464)
(.stop 127 t28105 t27464))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 319 t28120 t27677)
(.stop 255 t28120 t27678))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t28098 t27677)
(.stop 127 t28102 t27677))
(.stop 191 t28121 t27678))
(.left false 937500000000000000000000000
(.stop 127 t28101 t27467)
(.stop 127 t28105 t27467)))))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28056 t27711)
(.stop 95 t28056 t27710))
(.right true 66796875000000000000000000
(.stop 95 t28060 t27711)
(.stop 95 t28060 t27710)))
(.left false 812500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28056 t27690)
(.stop 95 t28056 t27689))
(.right true 66796875000000000000000000
(.stop 95 t28060 t27690)
(.stop 95 t28060 t27689))))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28056 t27553)
(.stop 127 t28060 t27553))
(.left false 812500000000000000000000000
(.stop 127 t28056 t27555)
(.stop 127 t28060 t27555))))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28078 t27711)
(.stop 95 t28078 t27710))
(.right true 66796875000000000000000000
(.stop 95 t28078 t27690)
(.stop 95 t28078 t27689)))
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28079 t27711)
(.stop 95 t28079 t27710))
(.right true 66796875000000000000000000
(.stop 95 t28079 t27690)
(.stop 95 t28079 t27689))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28082 t27554)
(.stop 95 t28082 t27556))
(.right false 721875000000000000000000000
(.stop 95 t28083 t27554)
(.stop 95 t28083 t27556))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28078 t27553)
(.stop 127 t28079 t27553))
(.left false 812500000000000000000000000
(.stop 127 t28078 t27555)
(.stop 127 t28079 t27555)))
(.right false 721875000000000000000000000
(.stop 159 t28124 t27553)
(.stop 159 t28124 t27555)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t28122 t27565)
(.stop 191 t28122 t27685))
(.right true 267187500000000000000000000
(.stop 191 t28122 t27567)
(.stop 159 t28122 t27566)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28078 t27565)
(.stop 127 t28079 t27565))
(.stop 191 t28123 t27685))
(.right true 267187500000000000000000000
(.stop 191 t28123 t27567)
(.stop 159 t28123 t27566)))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t28082 t27513)
(.stop 127 t28083 t27513))
(.right true 267187500000000000000000000
(.stop 159 t28124 t27567)
(.stop 159 t28124 t27566))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28086 t27711)
(.stop 95 t28086 t27710))
(.right true 66796875000000000000000000
(.stop 95 t28090 t27711)
(.stop 95 t28090 t27710)))
(.left false 937500000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28086 t27690)
(.stop 95 t28086 t27689))
(.right true 66796875000000000000000000
(.stop 95 t28090 t27690)
(.stop 95 t28090 t27689))))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28098 t27711)
(.stop 95 t28098 t27710))
(.right true 66796875000000000000000000
(.stop 95 t28098 t27690)
(.stop 95 t28098 t27689)))
(.right false 721875000000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t28102 t27711)
(.stop 95 t28102 t27710))
(.right true 66796875000000000000000000
(.stop 95 t28102 t27690)
(.stop 95 t28102 t27689))))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28101 t27554)
(.stop 127 t28101 t27556))
(.right false 721875000000000000000000000
(.stop 159 t28105 t27554)
(.right true 66796875000000000000000000
(.stop 95 t28105 t27690)
(.stop 95 t28105 t27689))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t28086 t27553)
(.stop 127 t28090 t27553))
(.stop 159 t28120 t27555))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t28098 t27553)
(.stop 127 t28102 t27553))
(.left false 937500000000000000000000000
(.stop 127 t28098 t27555)
(.stop 127 t28102 t27555)))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t28101 t27553)
(.stop 95 t28105 t27553))
(.left false 937500000000000000000000000
(.stop 95 t28101 t27555)
(.stop 95 t28105 t27555))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 159 t28120 t27565)
(.stop 159 t28120 t27567))
(.right false 721875000000000000000000000
(.stop 159 t28120 t27685)
(.stop 127 t28120 t27566)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t28121 t27565)
(.stop 159 t28121 t27685))
(.right true 267187500000000000000000000
(.stop 159 t28121 t27567)
(.stop 127 t28121 t27566)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t28125 t27565)
(.stop 127 t28125 t27685))
(.right true 267187500000000000000000000
(.stop 127 t28125 t27567)
(.stop 127 t28125 t27566))))))))
(.left false 875000000000000000000000000
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t28108 t27465)
(.stop 95 t28109 t27465))
(.left false 812500000000000000000000000
(.stop 95 t28108 t27471)
(.stop 95 t28109 t27471)))
(.right false 515625000000000000000000000
(.stop 95 t28111 t27464)
(.stop 95 t28111 t27467)))
(.right true 213750000000000000000000000
(.stop 63 t28110 t28127)
(.stop 63 t28110 t28126)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t28108 t27564)
(.stop 95 t28109 t27564))
(.stop 159 t28111 t27695))
(.right false 721875000000000000000000000
(.stop 95 t28111 t27513)
(.stop 95 t28111 t27552)))
(.right true 213750000000000000000000000
(.stop 95 t28110 t27981)
(.stop 63 t28110 t27982))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28112 t27942)
(.stop 31 t28113 t27942))
(.left true 1187480468750000000000000000
(.stop 47 t28112 t27946)
(.stop 31 t28113 t27946))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28114 t27465)
(.stop 95 t28114 t27471))
(.right true 124687500000000000000000000
(.stop 95 t28115 t28048)
(.stop 95 t28115 t28128)))
(.right false 515625000000000000000000000
(.stop 127 t28117 t27464)
(.stop 127 t28117 t27467)))
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t28129 t28127)
(.stop 63 t28130 t28127))
(.stop 95 t28116 t28126)))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t28114 t27564)
(.stop 95 t28115 t27564))
(.left false 937500000000000000000000000
(.stop 95 t28114 t27695)
(.stop 95 t28115 t27695)))
(.left false 937500000000000000000000000
(.stop 63 t28129 t27981)
(.stop 95 t28130 t27981)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t28117 t27513)
(.left false 937500000000000000000000000
(.stop 95 t28114 t27552)
(.stop 95 t28115 t27552)))
(.stop 95 t28116 t27982))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28118 t27942)
(.stop 31 t28119 t27942))
(.left true 1187480468750000000000000000
(.stop 63 t28118 t27946)
(.stop 31 t28119 t27946)))))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t28131 t27852)
(.stop 31 t28131 t27985))
(.right false 412500000000000000000000000
(.stop 23 t28132 t27852)
(.stop 23 t28132 t27985)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t28133 t27852)
(.right false 618750000000000000000000000
(.stop 31 t28133 t27942)
(.stop 31 t28133 t27946)))
(.right false 412500000000000000000000000
(.stop 23 t28134 t27852)
(.stop 23 t28134 t27985))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t28135 t27989)
(.stop 23 t28136 t27989))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t28137 t27852)
(.stop 23 t28137 t27985))
(.right false 412500000000000000000000000
(.stop 15 t28138 t27852)
(.left true 4429042968750000000000000000
(.stop 11 t28139 t27985)
(.stop 11 t28140 t27985)))))))))

theorem tree01_ok : Route.test 92 359 63366600622210 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t27843 t27718)
(.stop 47 t27844 t27718))
(.left true 358671875000000000000000000
(.stop 95 t27845 t27718)
(.stop 63 t27846 t27718)))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t27843 t27719)
(.stop 63 t27844 t27719))
(.left true 358671875000000000000000000
(.stop 95 t27843 t27720)
(.stop 63 t27844 t27720)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 95 t27845 t27719)
(.left false 187500000000000000000000000
(.stop 95 t27847 t27720)
(.stop 127 t27848 t27720)))
(.right false 309375000000000000000000000
(.stop 95 t27846 t27719)
(.left true 450761718750000000000000000
(.stop 63 t27849 t27720)
(.stop 47 t27850 t27720))))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t28141 t27718)
(.left false 125000000000000000000000000
(.stop 47 t27851 t28142)
(.stop 47 t27853 t28142)))
(.stop 47 t27855 t28143)))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t27856 t27723)
(.left false 312500000000000000000000000
(.stop 63 t27857 t27724)
(.stop 95 t27858 t27724)))
(.left true 450761718750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t27859 t27723)
(.stop 63 t27859 t27724))
(.stop 63 t27860 t27718)))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 127 t27865 t27723)
(.left false 437500000000000000000000000
(.stop 95 t27866 t27724)
(.right false 154687500000000000000000000
(.stop 95 t27867 t27725)
(.stop 95 t27867 t27726))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t27868 t27723)
(.stop 63 t27871 t27723))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 63 t27869 t27724)
(.stop 95 t27870 t27724))
(.stop 63 t27871 t27724)))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27857 t27719)
(.right false 257812500000000000000000000
(.stop 95 t27858 t27727)
(.stop 95 t27858 t27728)))
(.left true 450761718750000000000000000
(.stop 95 t27859 t27719)
(.stop 63 t27860 t27719)))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t27857 t27721)
(.stop 127 t27857 t27722))
(.right false 360937500000000000000000000
(.stop 159 t27858 t27721)
(.left true 303417968750000000000000000
(.stop 159 t27861 t27722)
(.stop 127 t27862 t27722))))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27863 t27720)
(.stop 95 t27864 t27720))
(.stop 63 t27860 t27720))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t27866 t27727)
(.left true 303417968750000000000000000
(.stop 127 t27875 t27728)
(.stop 95 t27876 t27728)))
(.right false 257812500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27879 t27727)
(.stop 95 t27874 t27727))
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.stop 127 t27879 t27729)
(.stop 159 t27879 t27730))
(.stop 159 t27874 t27728))))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27869 t27719)
(.stop 127 t27870 t27719))
(.stop 95 t27871 t27719)))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t27875 t27721)
(.stop 127 t27876 t27721))
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 159 t27962 t27722)
(.stop 191 t27963 t27722))
(.stop 255 t27876 t27722)))
(.right false 360937500000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27879 t27731)
(.stop 159 t27879 t27732))
(.left false 468750000000000000000000000
(.stop 127 t27880 t27721)
(.stop 159 t27881 t27721)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 255 t27879 t27733)
(.stop 191 t27879 t27734))
(.left false 468750000000000000000000000
(.stop 159 t27880 t27722)
(.stop 191 t27881 t27722)))))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t27869 t27720)
(.right false 360937500000000000000000000
(.stop 95 t27870 t27721)
(.stop 127 t27870 t27722)))
(.stop 95 t27871 t27720))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t27884 t27718)
(.stop 63 t27884 t28142))
(.right false 206250000000000000000000000
(.stop 63 t27887 t27718)
(.left true 745449218750000000000000000
(.stop 63 t27888 t28142)
(.stop 47 t27889 t28142))))
(.left false 375000000000000000000000000
(.stop 31 t27890 t28143)
(.stop 31 t27891 t28143)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t27892 t27735)
(.stop 95 t27893 t27735))
(.left false 62500000000000000000000000
(.stop 95 t27892 t27736)
(.right false 567187500000000000000000000
(.stop 95 t27893 t27737)
(.stop 95 t27893 t27738))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t27894 t27735)
(.stop 47 t27896 t27735))
(.left true 450761718750000000000000000
(.stop 95 t27894 t27736)
(.stop 63 t27896 t27736))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t27847 t27739)
(.stop 95 t27847 t27740))
(.right false 464062500000000000000000000
(.stop 127 t27848 t27739)
(.left false 218750000000000000000000000
(.stop 95 t27898 t27740)
(.stop 159 t27899 t27740))))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t27900 t27737)
(.stop 127 t27901 t27737))
(.left false 156250000000000000000000000
(.stop 127 t27900 t27738)
(.left true 303417968750000000000000000
(.stop 127 t27902 t27738)
(.stop 95 t27903 t27738))))
(.right false 567187500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27904 t27737)
(.stop 95 t27905 t27737))
(.left true 303417968750000000000000000
(.stop 159 t27906 t27737)
(.stop 127 t27907 t27737)))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27904 t27743)
(.stop 127 t27904 t27744))
(.stop 127 t27905 t27738))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27906 t27743)
(.stop 127 t27906 t27744))
(.stop 159 t27907 t27738))))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t27908 t27735)
(.stop 95 t27909 t27735))
(.stop 63 t27850 t27735))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t27908 t27736)
(.stop 95 t27909 t27736))
(.stop 63 t27850 t27736)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t27892 t27760)
(.stop 95 t27892 t27761))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t27910 t27760)
(.stop 95 t27911 t27760))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t27912 t27761)
(.stop 95 t27913 t27761))
(.stop 95 t27911 t27761))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t27914 t27762)
(.stop 95 t27915 t27762))
(.left true 303417968750000000000000000
(.stop 95 t27914 t27763)
(.stop 95 t27915 t27763)))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t27912 t27762)
(.stop 127 t27913 t27762))
(.left false 93750000000000000000000000
(.stop 95 t27916 t27762)
(.stop 95 t27917 t27762)))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t27912 t27763)
(.stop 159 t27913 t27763))
(.left false 93750000000000000000000000
(.stop 95 t27916 t27763)
(.stop 95 t27917 t27763))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 63 t27919 t27759)
(.stop 95 t27920 t27759))
(.stop 63 t27896 t27759))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 95 t27919 t27798)
(.stop 95 t27920 t27798))
(.stop 63 t27896 t27798))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27922 t27760)
(.stop 95 t27923 t27760))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27902 t27764)
(.stop 127 t27902 t27765))
(.stop 127 t27903 t27760)))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27922 t27766)
(.stop 127 t27922 t27767))
(.stop 95 t27923 t27761))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.stop 127 t27902 t27768)
(.stop 127 t27902 t27769))
(.right false 696093750000000000000000000
(.stop 127 t27902 t27770)
(.stop 127 t27902 t27771)))
(.left true 326440429687500000000000000
(.stop 127 t27924 t27761)
(.stop 95 t27925 t27761)))))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 127 t27904 t27772)
(.stop 159 t27904 t27773))
(.stop 159 t27904 t27765))
(.left true 326440429687500000000000000
(.stop 127 t27926 t27760)
(.stop 95 t27927 t27760)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 159 t27906 t27772)
(.left false 234375000000000000000000000
(.stop 159 t27928 t27773)
(.stop 159 t27929 t27773)))
(.right false 644531250000000000000000000
(.stop 127 t27906 t27774)
(.stop 159 t27906 t27775)))
(.left true 326440429687500000000000000
(.stop 159 t27932 t27760)
(.stop 95 t27933 t27760))))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.left false 203125000000000000000000000
(.stop 127 t27930 t27768)
(.stop 159 t27931 t27768))
(.left false 203125000000000000000000000
(.stop 127 t27930 t27769)
(.stop 159 t27931 t27769)))
(.right false 696093750000000000000000000
(.stop 127 t27904 t27770)
(.stop 159 t27904 t27771)))
(.left true 326440429687500000000000000
(.stop 159 t27926 t27761)
(.stop 95 t27927 t27761)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.left false 234375000000000000000000000
(.stop 159 t27928 t27768)
(.stop 191 t27929 t27768))
(.left false 234375000000000000000000000
(.stop 191 t27928 t27769)
(.stop 255 t27929 t27769)))
(.right false 696093750000000000000000000
(.stop 159 t27906 t27770)
(.stop 191 t27906 t27771)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 127 t27932 t27766)
(.stop 127 t27932 t27767))
(.stop 95 t27933 t27761))))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 127 t27922 t27778)
(.stop 127 t27922 t27779))
(.stop 127 t27923 t27762))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.stop 159 t27902 t27780)
(.stop 191 t27902 t27781))
(.right false 747656250000000000000000000
(.stop 127 t27902 t27782)
(.stop 127 t27902 t27783)))
(.left true 326440429687500000000000000
(.stop 127 t27924 t27762)
(.stop 95 t27925 t27762))))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27922 t27784)
(.right false 799218750000000000000000000
(.stop 127 t27922 t27785)
(.stop 127 t27922 t27786)))
(.left true 326440429687500000000000000
(.stop 127 t28144 t27763)
(.stop 95 t28145 t27763)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.stop 255 t27902 t27787)
(.stop 191 t27902 t27788))
(.right false 799218750000000000000000000
(.stop 159 t27902 t27785)
(.stop 159 t27902 t27786)))
(.left true 326440429687500000000000000
(.stop 159 t27924 t27763)
(.stop 95 t27925 t27763)))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.left false 203125000000000000000000000
(.stop 159 t27930 t27780)
(.stop 191 t27931 t27780))
(.left false 203125000000000000000000000
(.stop 159 t27930 t27781)
(.stop 191 t27931 t27781)))
(.right false 747656250000000000000000000
(.stop 191 t27904 t27782)
(.stop 191 t27904 t27783)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 127 t27926 t27778)
(.stop 127 t27926 t27779))
(.stop 95 t27927 t27762)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.left false 234375000000000000000000000
(.stop 191 t27928 t27780)
(.stop 255 t27929 t27780))
(.left false 234375000000000000000000000
(.stop 255 t27928 t27781)
(.stop 255 t27929 t27781)))
(.right false 747656250000000000000000000
(.stop 255 t27906 t27782)
(.right true 315937500000000000000000000
(.stop 159 t27906 t27791)
(.stop 127 t27906 t27792))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 127 t27932 t27778)
(.stop 127 t27932 t27779))
(.stop 127 t27933 t27762))))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.left false 203125000000000000000000000
(.stop 159 t27930 t27787)
(.stop 191 t27931 t27787))
(.left false 203125000000000000000000000
(.stop 159 t27930 t27788)
(.stop 159 t27931 t27788)))
(.right false 799218750000000000000000000
(.stop 255 t27904 t27785)
(.stop 159 t27904 t27786)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 127 t27926 t27784)
(.stop 127 t27926 t27797))
(.stop 95 t27927 t27763)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.left false 234375000000000000000000000
(.stop 191 t27928 t27787)
(.stop 191 t27929 t27787))
(.left false 234375000000000000000000000
(.stop 159 t27928 t27788)
(.stop 159 t27929 t27788)))
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 159 t27906 t27793)
(.stop 127 t27906 t27794))
(.stop 191 t27906 t27786)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27932 t27784)
(.stop 127 t27932 t27797))
(.stop 127 t27933 t27763)))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t27908 t27759)
(.right false 670312500000000000000000000
(.stop 95 t27909 t27760)
(.stop 95 t27909 t27761)))
(.stop 63 t27850 t27759))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t27908 t27762)
(.stop 95 t27908 t27763))
(.right false 773437500000000000000000000
(.stop 127 t27909 t27762)
(.stop 127 t27909 t27763)))
(.stop 95 t27850 t27798))))))
(.right false 618750000000000000000000000
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t27851 t28146)
(.stop 63 t27853 t28146))
(.stop 31 t27855 t28146))
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t27851 t28147)
(.left true 745449218750000000000000000
(.stop 47 t27943 t28147)
(.stop 47 t27944 t28147)))
(.stop 47 t27855 t28147))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t27948 t27739)
(.stop 127 t27949 t27739))
(.left true 303417968750000000000000000
(.left false 281250000000000000000000000
(.stop 127 t27950 t27740)
(.stop 159 t27951 t27740))
(.left false 281250000000000000000000000
(.stop 95 t27952 t27740)
(.stop 127 t27953 t27740))))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 127 t27954 t27739)
(.stop 159 t27955 t27739))
(.left false 343750000000000000000000000
(.stop 127 t27956 t27739)
(.stop 127 t27957 t27739)))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 319 t27954 t27740)
(.right true 298750000000000000000000000
(.stop 159 t27955 t27747)
(.stop 127 t27955 t27748)))
(.left false 343750000000000000000000000
(.stop 159 t27956 t27740)
(.stop 159 t27957 t27740)))))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27950 t27741)
(.stop 127 t27950 t27742))
(.right true 298750000000000000000000000
(.stop 159 t27951 t27741)
(.stop 127 t27951 t27742)))
(.left false 281250000000000000000000000
(.stop 127 t27952 t27737)
(.stop 191 t27953 t27737)))
(.left true 303417968750000000000000000
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.right false 592968750000000000000000000
(.stop 159 t27950 t27745)
(.stop 159 t27950 t27746))
(.stop 159 t27950 t27744))
(.right true 298750000000000000000000000
(.right false 592968750000000000000000000
(.stop 159 t27951 t27745)
(.stop 191 t27951 t27746))
(.stop 191 t27951 t27744)))
(.left false 281250000000000000000000000
(.left true 326440429687500000000000000
(.stop 127 t27970 t27738)
(.stop 95 t27971 t27738))
(.left true 326440429687500000000000000
(.stop 159 t27974 t27738)
(.stop 127 t27975 t27738)))))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27954 t27741)
(.stop 159 t27954 t27742))
(.right true 298750000000000000000000000
(.stop 191 t27955 t27741)
(.stop 159 t27955 t27742)))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t27977 t27737)
(.stop 127 t27978 t27737))
(.left true 326440429687500000000000000
(.stop 159 t28148 t27737)
(.stop 127 t28149 t27737))))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.right false 592968750000000000000000000
(.stop 159 t27954 t27745)
(.stop 191 t27954 t27746))
(.stop 191 t27954 t27744))
(.right true 298750000000000000000000000
(.stop 191 t27955 t27743)
(.stop 159 t27955 t27744)))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 191 t27977 t27738)
(.stop 127 t27978 t27738))
(.left true 326440429687500000000000000
(.stop 191 t28148 t27738)
(.stop 127 t28149 t27738)))))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t27863 t27735)
(.stop 63 t27958 t27735))
(.left true 450761718750000000000000000
(.stop 127 t27864 t27735)
(.stop 63 t27959 t27735)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27863 t27737)
(.stop 95 t27863 t27738))
(.stop 63 t27958 t27736))
(.left true 450761718750000000000000000
(.right false 567187500000000000000000000
(.stop 127 t27864 t27737)
(.stop 127 t27864 t27738))
(.stop 63 t27959 t27736)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 191 t27962 t27739)
(.stop 255 t27963 t27739))
(.left false 406250000000000000000000000
(.stop 159 t27877 t27739)
(.stop 159 t27878 t27739)))
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27962 t27747)
(.stop 159 t27962 t27748))
(.stop 255 t27963 t27740))
(.left false 406250000000000000000000000
(.stop 191 t27877 t27740)
(.stop 191 t27878 t27740))))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.left false 468750000000000000000000000
(.stop 255 t27872 t27739)
(.stop 319 t27873 t27739))
(.left false 468750000000000000000000000
(.stop 159 t27880 t27739)
(.stop 191 t27881 t27739)))
(.left true 303417968750000000000000000
(.left false 468750000000000000000000000
(.stop 255 t27872 t27740)
(.stop 191 t27873 t27740))
(.left false 468750000000000000000000000
(.stop 191 t27880 t27740)
(.stop 191 t27881 t27740)))))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27962 t27741)
(.stop 159 t27962 t27742))
(.stop 255 t27963 t27737))
(.left false 406250000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t28150 t27737)
(.stop 127 t28151 t27737))
(.stop 255 t27878 t27737)))
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27962 t27743)
(.stop 159 t27962 t27744))
(.stop 191 t27963 t27738))
(.left false 406250000000000000000000000
(.left true 326440429687500000000000000
(.stop 159 t28150 t27738)
(.stop 127 t28151 t27738))
(.stop 255 t27878 t27738))))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.left false 468750000000000000000000000
(.stop 191 t27872 t27737)
(.stop 191 t27873 t27737))
(.left false 468750000000000000000000000
(.stop 191 t27880 t27737)
(.stop 191 t27881 t27737)))
(.left true 303417968750000000000000000
(.stop 255 t27879 t27738)
(.left false 468750000000000000000000000
(.stop 191 t27880 t27738)
(.stop 159 t27881 t27738))))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t27869 t27739)
(.stop 127 t27869 t27740))
(.right false 464062500000000000000000000
(.stop 127 t27870 t27739)
(.stop 127 t27870 t27740)))
(.left false 437500000000000000000000000
(.stop 63 t27882 t27735)
(.stop 95 t27883 t27735)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t27869 t27737)
(.stop 159 t27869 t27738))
(.right false 567187500000000000000000000
(.stop 127 t27870 t27737)
(.stop 159 t27870 t27738)))
(.left false 437500000000000000000000000
(.stop 95 t27882 t27736)
(.stop 95 t27883 t27736))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 191 t27950 t27772)
(.left false 265625000000000000000000000
(.stop 159 t27968 t27773)
(.stop 191 t27969 t27773)))
(.right false 644531250000000000000000000
(.stop 159 t27950 t27774)
(.stop 159 t27950 t27775)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 127 t27970 t27764)
(.stop 127 t27970 t27765))
(.stop 127 t27971 t27760)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 255 t27951 t27772)
(.stop 319 t27951 t27773))
(.right false 644531250000000000000000000
(.stop 159 t27951 t27774)
(.stop 159 t27951 t27775)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27974 t27764)
(.stop 127 t27974 t27765))
(.stop 127 t27975 t27760))))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.left false 265625000000000000000000000
(.stop 191 t27968 t27768)
(.stop 191 t27969 t27768))
(.left false 265625000000000000000000000
(.stop 255 t27968 t27769)
(.stop 191 t27969 t27769)))
(.right false 696093750000000000000000000
(.stop 191 t27950 t27770)
(.stop 255 t27950 t27771)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27970 t27766)
(.stop 127 t27970 t27767))
(.stop 127 t27971 t27761)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.stop 319 t27951 t27768)
(.stop 359 t27951 t27769))
(.right false 696093750000000000000000000
(.stop 191 t27951 t27770)
(.stop 191 t27951 t27771)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27974 t27766)
(.stop 127 t27974 t27767))
(.stop 127 t27975 t27761)))))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.right false 644531250000000000000000000
(.stop 191 t27954 t27772)
(.stop 191 t27954 t27773))
(.stop 191 t27954 t27765))
(.right true 298750000000000000000000000
(.stop 191 t27955 t27764)
(.stop 191 t27955 t27765)))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 359 t27977 t27760)
(.stop 127 t27978 t27760))
(.left true 326440429687500000000000000
(.stop 191 t28148 t27760)
(.stop 127 t28149 t27760))))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.right false 696093750000000000000000000
(.stop 191 t27954 t27768)
(.stop 191 t27954 t27769))
(.stop 255 t27954 t27767))
(.right true 298750000000000000000000000
(.stop 191 t27955 t27766)
(.stop 159 t27955 t27767)))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27977 t27766)
(.stop 127 t27977 t27767))
(.stop 127 t27978 t27761))
(.left true 326440429687500000000000000
(.stop 191 t28148 t27761)
(.stop 127 t28149 t27761))))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.left false 265625000000000000000000000
(.stop 255 t27968 t27780)
(.stop 191 t27969 t27780))
(.left false 265625000000000000000000000
(.stop 191 t27968 t27781)
(.stop 191 t27969 t27781)))
(.right false 747656250000000000000000000
(.stop 255 t27950 t27782)
(.stop 255 t27950 t27783)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27970 t27778)
(.stop 127 t27970 t27779))
(.stop 127 t27971 t27762)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 747656250000000000000000000
(.stop 255 t27951 t27780)
(.stop 255 t27951 t27781))
(.right false 747656250000000000000000000
(.stop 191 t27951 t27782)
(.stop 159 t27951 t27783)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27974 t27778)
(.stop 127 t27974 t27779))
(.stop 127 t27975 t27762))))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.left false 265625000000000000000000000
(.stop 191 t27968 t27787)
(.stop 159 t27969 t27787))
(.stop 255 t27950 t27788))
(.right false 799218750000000000000000000
(.stop 191 t27950 t27785)
(.stop 159 t27950 t27786)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27970 t27784)
(.stop 127 t27970 t27797))
(.stop 127 t27971 t27763)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 799218750000000000000000000
(.stop 191 t27951 t27787)
(.stop 159 t27951 t27788))
(.stop 255 t27951 t27797))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 159 t27974 t27784)
(.stop 127 t27974 t27797))
(.stop 127 t27975 t27763)))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.right true 298750000000000000000000000
(.stop 255 t27954 t27778)
(.stop 191 t27954 t27779))
(.stop 255 t27955 t27762))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 319 t27977 t27762)
(.stop 127 t27978 t27762))
(.left true 326440429687500000000000000
(.stop 191 t28148 t27762)
(.stop 159 t28149 t27762))))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 359 t27954 t27763)
(.stop 191 t27955 t27763))
(.left false 343750000000000000000000000
(.left true 326440429687500000000000000
(.stop 255 t27977 t27763)
(.stop 159 t27978 t27763))
(.stop 319 t27957 t27763))))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27863 t27760)
(.stop 127 t27863 t27761))
(.stop 63 t27958 t27759))
(.left true 450761718750000000000000000
(.right false 773437500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t27979 t27762)
(.stop 95 t27980 t27762))
(.left true 400112304687500000000000000
(.stop 127 t27979 t27763)
(.stop 95 t27980 t27763)))
(.stop 95 t27958 t27798)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27864 t27760)
(.left true 400112304687500000000000000
(.stop 127 t27960 t27761)
(.stop 95 t27961 t27761)))
(.stop 95 t27959 t27759))
(.left true 450761718750000000000000000
(.right false 773437500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t27960 t27762)
(.stop 95 t27961 t27762))
(.left true 400112304687500000000000000
(.stop 127 t27960 t27763)
(.stop 95 t27961 t27763)))
(.stop 95 t27959 t27798)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 255 t27962 t27760)
(.stop 191 t27963 t27760))
(.left false 406250000000000000000000000
(.left true 326440429687500000000000000
(.stop 191 t28150 t27760)
(.stop 127 t28151 t27760))
(.stop 191 t27878 t27760)))
(.left true 303417968750000000000000000
(.left false 406250000000000000000000000
(.stop 191 t27962 t27761)
(.stop 159 t27963 t27761))
(.left false 406250000000000000000000000
(.stop 319 t27877 t27761)
(.stop 191 t27878 t27761))))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t27879 t27760)
(.stop 319 t27874 t27760))
(.left true 303417968750000000000000000
(.stop 191 t27879 t27761)
(.stop 255 t27874 t27761))))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 319 t27875 t27762)
(.left false 406250000000000000000000000
(.stop 191 t27877 t27762)
(.stop 159 t27878 t27762)))
(.left true 303417968750000000000000000
(.stop 255 t27875 t27763)
(.left false 406250000000000000000000000
(.stop 159 t27877 t27763)
(.stop 159 t27878 t27763))))
(.right false 773437500000000000000000000
(.stop 255 t27867 t27762)
(.stop 255 t27867 t27763))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 191 t27869 t27760)
(.left true 400112304687500000000000000
(.stop 127 t27964 t27761)
(.stop 95 t27965 t27761)))
(.left true 400112304687500000000000000
(.stop 191 t27966 t27759)
(.stop 127 t27967 t27759)))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 127 t27964 t27762)
(.stop 127 t27964 t27763))
(.stop 127 t27965 t27798))
(.left true 400112304687500000000000000
(.stop 191 t27966 t27798)
(.stop 127 t27967 t27798))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t27882 t27759)
(.stop 95 t27883 t27759))
(.left false 437500000000000000000000000
(.stop 95 t27882 t27798)
(.stop 95 t27883 t27798)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t27885 t28146)
(.stop 47 t27886 t28146))
(.left true 745449218750000000000000000
(.stop 95 t27888 t28146)
(.stop 47 t27889 t28146)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t27885 t28147)
(.stop 47 t27886 t28147))
(.left true 745449218750000000000000000
(.stop 95 t27888 t28147)
(.stop 47 t27889 t28147))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t27890 t28146)
(.stop 31 t27891 t28146))
(.left false 375000000000000000000000000
(.stop 31 t27890 t28147)
(.stop 31 t27891 t28147)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t27983 t28143)
(.stop 23 t27984 t28143))
(.left true 2126796875000000000000000000
(.stop 31 t27983 t28152)
(.stop 23 t27984 t28152)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t27986 t28143)
(.stop 23 t27987 t28143))
(.left true 2126796875000000000000000000
(.stop 31 t27986 t28152)
(.stop 23 t27987 t28152))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t27988 t28153)
(.stop 23 t27990 t28153))
(.left true 3894921875000000000000000000
(.stop 23 t27991 t28153)
(.stop 23 t27992 t28153)))))
(.left false 750000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27993 t27723)
(.right false 51562500000000000000000000
(.stop 95 t27994 t27799)
(.stop 95 t27994 t27800)))
(.left false 562500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t27993 t27725)
(.left true 303417968750000000000000000
(.stop 127 t27995 t27726)
(.stop 95 t27996 t27726)))
(.right false 154687500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t27997 t27725)
(.stop 95 t27998 t27725))
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.stop 127 t27997 t27801)
(.right true 298750000000000000000000000
(.stop 127 t27997 t27805)
(.stop 95 t27997 t27806)))
(.right false 180468750000000000000000000
(.stop 127 t27998 t27801)
(.stop 159 t27998 t27802))))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 63 t27999 t27723)
(.stop 95 t28000 t27723))
(.stop 63 t28001 t27723))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t27999 t27724)
(.right false 154687500000000000000000000
(.stop 95 t28000 t27725)
(.stop 95 t28000 t27726)))
(.stop 95 t28001 t27724))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 687500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28002 t27799)
(.left true 303417968750000000000000000
(.stop 95 t28006 t27800)
(.stop 95 t28007 t27800)))
(.right false 51562500000000000000000000
(.stop 95 t28003 t27799)
(.left true 303417968750000000000000000
(.stop 127 t28004 t27800)
(.left false 718750000000000000000000000
(.stop 95 t28012 t27800)
(.stop 95 t28013 t27800)))))
(.right false 154687500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.stop 95 t28006 t27809)
(.stop 159 t28006 t27842))
(.right false 128906250000000000000000000
(.stop 95 t28007 t27809)
(.stop 127 t28007 t27842)))
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28004 t27812)
(.stop 95 t28004 t27813))
(.right true 298750000000000000000000000
(.stop 127 t28004 t27810)
(.stop 95 t28004 t27811)))
(.right false 128906250000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t28012 t27809)
(.stop 127 t28013 t27809))
(.left false 718750000000000000000000000
(.stop 127 t28012 t27842)
(.right true 298750000000000000000000000
(.stop 127 t28013 t27810)
(.stop 95 t28013 t27811))))))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28006 t27803)
(.stop 95 t28006 t27804))
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t28008 t27805)
(.stop 127 t28009 t27805))
(.stop 127 t28006 t27806)))
(.right false 180468750000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t28010 t27801)
(.stop 127 t28011 t27801))
(.left false 656250000000000000000000000
(.stop 127 t28010 t27802)
(.right true 298750000000000000000000000
(.stop 127 t28011 t27805)
(.stop 95 t28011 t27806)))))
(.left true 303417968750000000000000000
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t28014 t27803)
(.stop 127 t28015 t27803))
(.stop 127 t28004 t27804))
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t28014 t27805)
(.right false 193359375000000000000000000
(.stop 127 t28015 t27814)
(.stop 159 t28015 t27815)))
(.left false 718750000000000000000000000
(.stop 127 t28014 t27806)
(.stop 127 t28015 t27806))))
(.right false 180468750000000000000000000
(.left false 718750000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28012 t27803)
(.stop 95 t28012 t27804))
(.right true 298750000000000000000000000
(.stop 127 t28013 t27803)
(.stop 95 t28013 t27804)))
(.left false 718750000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28012 t27805)
(.stop 95 t28012 t27806))
(.right true 298750000000000000000000000
(.stop 159 t28013 t27805)
(.stop 127 t28013 t27806))))))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t28018 t27723)
(.right false 51562500000000000000000000
(.stop 95 t28019 t27799)
(.stop 95 t28019 t27800)))
(.left false 687500000000000000000000000
(.stop 63 t28020 t27723)
(.stop 95 t28021 t27723)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t28018 t27725)
(.stop 127 t28018 t27726))
(.right false 154687500000000000000000000
(.stop 159 t28019 t27725)
(.left true 400112304687500000000000000
(.stop 127 t28022 t27726)
(.stop 95 t28023 t27726))))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27724)
(.stop 95 t28021 t27724))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.stop 127 t27995 t27820)
(.right true 298750000000000000000000000
(.stop 127 t27995 t27818)
(.stop 127 t27995 t27819)))
(.left false 531250000000000000000000000
(.stop 127 t28030 t27727)
(.stop 127 t28031 t27727)))
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27997 t27816)
(.stop 127 t27997 t27817))
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t28026 t27818)
(.stop 159 t28027 t27818))
(.stop 127 t27997 t27819)))
(.right false 232031250000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t28028 t27820)
(.stop 127 t28029 t27820))
(.left false 593750000000000000000000000
(.stop 127 t28028 t27821)
(.right true 298750000000000000000000000
(.stop 127 t28029 t27818)
(.stop 95 t28029 t27819))))))
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t27995 t27822)
(.stop 127 t27995 t27823))
(.right true 298750000000000000000000000
(.stop 191 t27995 t27824)
(.stop 127 t27995 t27825)))
(.left false 531250000000000000000000000
(.stop 159 t28030 t27728)
(.right false 283593750000000000000000000
(.stop 127 t28031 t27729)
(.stop 159 t28031 t27730))))
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t28026 t27822)
(.stop 159 t28027 t27822))
(.stop 191 t27997 t27823))
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t28026 t27824)
(.stop 191 t28027 t27824))
(.stop 255 t27997 t27825)))
(.right false 283593750000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t28028 t27729)
(.right true 298750000000000000000000000
(.stop 127 t28029 t27822)
(.stop 127 t28029 t27823)))
(.left false 593750000000000000000000000
(.stop 191 t28028 t27730)
(.right true 298750000000000000000000000
(.stop 159 t28029 t27824)
(.stop 127 t28029 t27825)))))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t27999 t27727)
(.stop 95 t27999 t27728))
(.right false 257812500000000000000000000
(.stop 127 t28000 t27727)
(.stop 127 t28000 t27728)))
(.left false 562500000000000000000000000
(.stop 63 t28032 t27719)
(.stop 95 t28033 t27719))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t28024 t27731)
(.stop 255 t28025 t27731))
(.right false 335156250000000000000000000
(.stop 159 t27995 t27834)
(.stop 159 t27995 t27835)))
(.left false 531250000000000000000000000
(.stop 191 t28030 t27721)
(.right true 298750000000000000000000000
(.stop 159 t28031 t27731)
(.stop 127 t28031 t27732))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t28026 t27832)
(.stop 191 t28027 t27832))
(.stop 255 t27997 t27833))
(.right false 335156250000000000000000000
(.stop 255 t27997 t27834)
(.stop 191 t27997 t27835)))
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t28028 t27731)
(.stop 255 t28029 t27731))
(.left false 593750000000000000000000000
(.stop 127 t28028 t27732)
(.stop 159 t28029 t27732)))))
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t28024 t27733)
(.stop 191 t28025 t27733))
(.right false 386718750000000000000000000
(.stop 159 t27995 t27836)
(.stop 159 t27995 t27837)))
(.left false 531250000000000000000000000
(.stop 255 t28030 t27722)
(.right true 298750000000000000000000000
(.stop 159 t28031 t27733)
(.stop 127 t28031 t27734))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t28026 t27733)
(.stop 255 t28027 t27733))
(.right false 386718750000000000000000000
(.stop 191 t27997 t27836)
(.stop 159 t27997 t27837)))
(.right true 298750000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t28028 t27733)
(.stop 191 t28029 t27733))
(.stop 191 t27998 t27734)))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t27999 t27721)
(.stop 127 t27999 t27722))
(.right false 360937500000000000000000000
(.stop 127 t28000 t27721)
(.stop 127 t28000 t27722)))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27720)
(.stop 95 t28033 t27720)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t28008 t27816)
(.stop 255 t28009 t27816))
(.left false 656250000000000000000000000
(.stop 127 t28008 t27817)
(.stop 127 t28009 t27817)))
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t28008 t27818)
(.right false 244921875000000000000000000
(.stop 191 t28009 t27826)
(.stop 191 t28009 t27827)))
(.left false 656250000000000000000000000
(.stop 127 t28008 t27819)
(.stop 159 t28009 t27819))))
(.right false 232031250000000000000000000
(.left false 656250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28010 t27816)
(.stop 95 t28010 t27817))
(.right true 298750000000000000000000000
(.stop 127 t28011 t27816)
(.stop 127 t28011 t27817)))
(.left false 656250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28010 t27818)
(.stop 127 t28010 t27819))
(.right true 298750000000000000000000000
(.stop 159 t28011 t27818)
(.stop 127 t28011 t27819)))))
(.left true 303417968750000000000000000
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.right false 219140625000000000000000000
(.stop 159 t28014 t27828)
(.stop 255 t28014 t27829))
(.right false 219140625000000000000000000
(.stop 191 t28015 t27828)
(.stop 255 t28015 t27829)))
(.left false 718750000000000000000000000
(.stop 127 t28014 t27817)
(.stop 159 t28015 t27817)))
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.right false 244921875000000000000000000
(.stop 255 t28014 t27826)
(.stop 255 t28014 t27827))
(.right false 244921875000000000000000000
(.stop 255 t28015 t27826)
(.stop 255 t28015 t27827)))
(.left false 718750000000000000000000000
(.stop 159 t28014 t27819)
(.stop 159 t28015 t27819))))
(.right false 232031250000000000000000000
(.left false 718750000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t28012 t27816)
(.stop 127 t28012 t27817))
(.right true 298750000000000000000000000
(.stop 191 t28013 t27816)
(.stop 127 t28013 t27817)))
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t28012 t27818)
(.stop 255 t28013 t27818))
(.stop 255 t28005 t27819)))))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t28008 t27822)
(.right false 270703125000000000000000000
(.stop 191 t28009 t27830)
(.stop 191 t28009 t27831)))
(.left false 656250000000000000000000000
(.stop 159 t28008 t27823)
(.stop 159 t28009 t27823)))
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t28008 t27824)
(.stop 255 t28009 t27824))
(.left false 656250000000000000000000000
(.stop 159 t28008 t27825)
(.stop 159 t28009 t27825))))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t28010 t27822)
(.stop 159 t28011 t27822))
(.stop 159 t28007 t27823))
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t28010 t27824)
(.stop 159 t28011 t27824))
(.stop 159 t28007 t27825))))
(.left true 303417968750000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.right false 270703125000000000000000000
(.stop 255 t28014 t27830)
(.stop 191 t28014 t27831))
(.right false 270703125000000000000000000
(.stop 255 t28015 t27830)
(.stop 191 t28015 t27831)))
(.left false 718750000000000000000000000
(.stop 191 t28014 t27823)
(.stop 191 t28015 t27823)))
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t28014 t27824)
(.stop 255 t28015 t27824))
(.left false 718750000000000000000000000
(.stop 191 t28014 t27825)
(.stop 191 t28015 t27825))))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t28012 t27822)
(.stop 191 t28013 t27822))
(.stop 255 t28005 t27823))
(.right true 298750000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t28012 t27824)
(.stop 159 t28013 t27824))
(.stop 191 t28005 t27825))))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28018 t27727)
(.left true 400112304687500000000000000
(.stop 127 t28022 t27727)
(.stop 95 t28023 t27727)))
(.left false 687500000000000000000000000
(.stop 191 t28018 t27728)
(.left true 400112304687500000000000000
(.stop 127 t28022 t27728)
(.stop 95 t28023 t27728))))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27719)
(.stop 127 t28021 t27719))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t28008 t27832)
(.stop 191 t28009 t27832))
(.stop 255 t28006 t27833))
(.right false 335156250000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t28008 t27834)
(.stop 159 t28009 t27834))
(.stop 255 t28006 t27835)))
(.right true 298750000000000000000000000
(.left false 656250000000000000000000000
(.right false 335156250000000000000000000
(.stop 159 t28010 t27832)
(.stop 159 t28010 t27833))
(.right false 335156250000000000000000000
(.stop 159 t28011 t27832)
(.stop 159 t28011 t27833)))
(.right false 335156250000000000000000000
(.stop 159 t28007 t27834)
(.stop 159 t28007 t27835))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t28014 t27832)
(.stop 159 t28015 t27832))
(.stop 191 t28004 t27833))
(.right false 335156250000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t28014 t27834)
(.stop 159 t28015 t27834))
(.stop 255 t28004 t27835)))
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t28012 t27832)
(.stop 159 t28013 t27832))
(.stop 191 t28005 t27833))
(.right false 335156250000000000000000000
(.stop 159 t28005 t27834)
(.stop 159 t28005 t27835)))))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 386718750000000000000000000
(.stop 191 t28006 t27838)
(.stop 159 t28006 t27839))
(.right false 386718750000000000000000000
(.stop 191 t28006 t27836)
(.stop 159 t28006 t27837)))
(.right true 298750000000000000000000000
(.stop 359 t28007 t27733)
(.stop 255 t28007 t27734)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 255 t28004 t27733)
(.right false 386718750000000000000000000
(.stop 191 t28004 t27836)
(.stop 159 t28004 t27837)))
(.right true 298750000000000000000000000
(.stop 255 t28005 t27733)
(.stop 191 t28005 t27734)))))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 159 t28018 t27721)
(.stop 159 t28018 t27722))
(.right false 360937500000000000000000000
(.stop 191 t28019 t27721)
(.stop 159 t28019 t27722)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27720)
(.stop 127 t28021 t27720)))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t28038 t27718)
(.stop 47 t28039 t27718))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t28038 t27719)
(.stop 63 t28038 t27720))
(.stop 47 t28039 t28142)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t28040 t27718)
(.stop 47 t28041 t27718))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t28040 t27719)
(.stop 63 t28040 t27720))
(.stop 47 t28041 t28142))))
(.left false 625000000000000000000000000
(.stop 47 t28042 t28143)
(.left true 1187480468750000000000000000
(.stop 47 t28154 t28143)
(.stop 31 t28155 t28143)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 255 t27995 t27751)
(.stop 255 t27995 t27752))
(.left false 531250000000000000000000000
(.stop 191 t28030 t27739)
(.stop 191 t28031 t27739)))
(.left true 303417968750000000000000000
(.stop 319 t27995 t27740)
(.left false 531250000000000000000000000
(.stop 191 t28030 t27740)
(.stop 159 t28031 t27740))))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 191 t27997 t27751)
(.stop 255 t27997 t27752))
(.right true 298750000000000000000000000
(.stop 191 t27998 t27751)
(.stop 159 t27998 t27752)))
(.left true 303417968750000000000000000
(.stop 191 t27997 t27740)
(.stop 191 t27998 t27740))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t27999 t27739)
(.stop 127 t27999 t27740))
(.right false 464062500000000000000000000
(.stop 159 t28000 t27739)
(.stop 159 t28000 t27740)))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27735)
(.stop 95 t28033 t27735))))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t27995 t27737)
(.stop 255 t27996 t27737))
(.stop 255 t27993 t27738))
(.right false 567187500000000000000000000
(.stop 255 t27994 t27737)
(.stop 159 t27994 t27738)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t27999 t27737)
(.stop 159 t27999 t27738))
(.right false 567187500000000000000000000
(.stop 159 t28000 t27737)
(.stop 127 t28000 t27738)))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27736)
(.stop 95 t28033 t27736)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 319 t28006 t27739)
(.stop 255 t28007 t27739))
(.left true 303417968750000000000000000
(.stop 191 t28004 t27739)
(.stop 191 t28005 t27739)))
(.left false 687500000000000000000000000
(.stop 255 t28002 t27740)
(.stop 191 t28003 t27740)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t28018 t27739)
(.stop 127 t28018 t27740))
(.right false 464062500000000000000000000
(.stop 127 t28019 t27739)
(.stop 127 t28019 t27740)))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27735)
(.stop 127 t28021 t27735))))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t28002 t27737)
(.stop 159 t28002 t27738))
(.right false 567187500000000000000000000
(.stop 159 t28003 t27737)
(.stop 159 t28003 t27738)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 191 t28018 t27736)
(.stop 159 t28019 t27736))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27736)
(.stop 127 t28021 t27736))))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 191 t27993 t27760)
(.stop 159 t27993 t27761))
(.stop 255 t27994 t27759))
(.left false 562500000000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t27993 t27762)
(.stop 159 t27993 t27763))
(.stop 191 t27994 t27798)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t28044 t27759)
(.stop 127 t28045 t27759))
(.stop 191 t28000 t27759))
(.left false 562500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t28044 t27798)
(.stop 127 t28045 t27798))
(.stop 159 t28000 t27798)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t28032 t27759)
(.stop 95 t28033 t27759))
(.left false 562500000000000000000000000
(.stop 95 t28032 t27798)
(.stop 127 t28033 t27798)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28002 t27759)
(.stop 159 t28003 t27759))
(.left false 687500000000000000000000000
(.stop 159 t28002 t27798)
(.stop 127 t28003 t27798)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t28018 t27759)
(.stop 127 t28019 t27759))
(.left false 687500000000000000000000000
(.stop 127 t28020 t27759)
(.stop 95 t28021 t27759)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t28018 t27798)
(.stop 127 t28019 t27798))
(.left false 687500000000000000000000000
(.stop 95 t28020 t27798)
(.stop 95 t28021 t27798)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28038 t27735)
(.stop 63 t28038 t27736))
(.stop 47 t28039 t28146))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28040 t27735)
(.stop 95 t28040 t27736))
(.stop 47 t28041 t28146)))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28038 t27759)
(.stop 63 t28038 t27798))
(.stop 47 t28039 t28147))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28040 t27759)
(.stop 95 t28040 t27798))
(.stop 63 t28041 t28147))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28042 t28146)
(.stop 47 t28042 t28147))
(.right false 618750000000000000000000000
(.stop 47 t28043 t28146)
(.stop 47 t28043 t28147))))))
(.left true 2937187500000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t28049 t28143)
(.stop 23 t28050 t28143))
(.stop 23 t28051 t28143))
(.left true 2126796875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t28049 t28152)
(.stop 23 t28050 t28152))
(.stop 23 t28051 t28152)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t28156 t28143)
(.stop 23 t28156 t28152))
(.left false 625000000000000000000000000
(.stop 15 t28054 t28153)
(.stop 15 t28055 t28153)))))
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28056 t27799)
(.left true 303417968750000000000000000
(.right false 77343750000000000000000000
(.stop 95 t28057 t27807)
(.stop 127 t28057 t27808))
(.left false 781250000000000000000000000
(.stop 127 t28058 t27800)
(.right false 77343750000000000000000000
(.stop 95 t28059 t27807)
(.stop 95 t28059 t27808)))))
(.right false 51562500000000000000000000
(.stop 127 t28060 t27799)
(.left true 303417968750000000000000000
(.right false 77343750000000000000000000
(.stop 95 t28061 t27807)
(.stop 127 t28061 t27808))
(.left false 843750000000000000000000000
(.right false 77343750000000000000000000
(.stop 95 t28062 t27807)
(.stop 95 t28062 t27808))
(.right false 77343750000000000000000000
(.stop 95 t28063 t27807)
(.stop 95 t28063 t27808))))))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t28078 t27799)
(.left true 400112304687500000000000000
(.stop 95 t28084 t27800)
(.stop 95 t28085 t27800)))
(.right false 51562500000000000000000000
(.stop 95 t28079 t27799)
(.left true 400112304687500000000000000
(.stop 95 t28080 t27800)
(.stop 95 t28081 t27800))))
(.left false 812500000000000000000000000
(.stop 95 t28082 t27723)
(.stop 95 t28083 t27723))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28057 t27812)
(.stop 95 t28057 t27813))
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t28064 t27810)
(.stop 127 t28065 t27810))
(.stop 127 t28057 t27811)))
(.right false 128906250000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t28058 t27809)
(.stop 127 t28059 t27809))
(.left false 781250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28058 t27810)
(.stop 95 t28058 t27811))
(.right true 298750000000000000000000000
(.stop 127 t28059 t27810)
(.stop 95 t28059 t27811)))))
(.left true 303417968750000000000000000
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28061 t27812)
(.stop 95 t28061 t27813))
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t28071 t27810)
(.stop 127 t28072 t27810))
(.stop 127 t28061 t27811)))
(.right false 128906250000000000000000000
(.left false 843750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t28062 t27812)
(.stop 95 t28062 t27813))
(.right true 298750000000000000000000000
(.stop 95 t28063 t27812)
(.stop 95 t28063 t27813)))
(.left false 843750000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28062 t27810)
(.stop 95 t28062 t27811))
(.right true 298750000000000000000000000
(.stop 127 t28063 t27810)
(.stop 95 t28063 t27811))))))
(.left false 812500000000000000000000000
(.right false 180468750000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t28064 t27803)
(.stop 127 t28065 t27803))
(.left false 781250000000000000000000000
(.stop 127 t28064 t27804)
(.stop 127 t28065 t27804)))
(.left false 781250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28058 t27803)
(.stop 95 t28058 t27804))
(.right true 298750000000000000000000000
(.stop 127 t28059 t27803)
(.stop 127 t28059 t27804))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 193359375000000000000000000
(.stop 127 t28064 t27814)
(.stop 159 t28064 t27815))
(.right false 193359375000000000000000000
(.stop 159 t28065 t27814)
(.stop 159 t28065 t27815)))
(.left false 781250000000000000000000000
(.stop 127 t28064 t27806)
(.stop 127 t28065 t27806)))
(.left false 781250000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t28058 t27805)
(.stop 127 t28058 t27806))
(.right true 298750000000000000000000000
(.stop 191 t28059 t27805)
(.stop 127 t28059 t27806)))))
(.right false 180468750000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t28071 t27803)
(.stop 127 t28072 t27803))
(.left false 843750000000000000000000000
(.stop 127 t28071 t27804)
(.stop 127 t28072 t27804)))
(.left false 843750000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28062 t27803)
(.stop 127 t28062 t27804))
(.right true 298750000000000000000000000
(.stop 127 t28063 t27803)
(.stop 127 t28063 t27804))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t28071 t27805)
(.stop 159 t28072 t27805))
(.left false 843750000000000000000000000
(.stop 127 t28071 t27806)
(.stop 127 t28072 t27806)))
(.left false 843750000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t28062 t27805)
(.stop 127 t28062 t27806))
(.right true 298750000000000000000000000
(.stop 159 t28063 t27805)
(.stop 127 t28063 t27806)))))))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t28084 t27725)
(.stop 95 t28085 t27725))
(.left true 400112304687500000000000000
(.stop 127 t28084 t27726)
(.stop 95 t28085 t27726)))
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28080 t27725)
(.stop 95 t28081 t27725))
(.left true 400112304687500000000000000
(.stop 127 t28080 t27726)
(.stop 95 t28081 t27726))))
(.left false 812500000000000000000000000
(.stop 95 t28082 t27724)
(.right false 154687500000000000000000000
(.stop 95 t28083 t27725)
(.stop 95 t28083 t27726))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t28087 t27799)
(.stop 95 t28097 t27799))
(.left true 303417968750000000000000000
(.right false 77343750000000000000000000
(.stop 95 t28087 t27807)
(.stop 127 t28087 t27808))
(.left false 906250000000000000000000000
(.right false 77343750000000000000000000
(.stop 95 t28088 t27807)
(.stop 95 t28088 t27808))
(.right false 77343750000000000000000000
(.stop 95 t28089 t27807)
(.stop 95 t28089 t27808)))))
(.right false 51562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t28157 t27799)
(.stop 95 t28158 t27799))
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28091 t27800)
(.stop 127 t28092 t27800))
(.left true 303417968750000000000000000
(.stop 95 t28093 t27800)
(.stop 127 t28094 t27800)))))
(.left false 937500000000000000000000000
(.left true 450761718750000000000000000
(.right false 51562500000000000000000000
(.stop 127 t28098 t27799)
(.left true 400112304687500000000000000
(.stop 95 t28099 t27800)
(.stop 95 t28100 t27800)))
(.stop 95 t28101 t27723))
(.left true 450761718750000000000000000
(.right false 51562500000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t28103 t27799)
(.stop 95 t28104 t27799))
(.left true 400112304687500000000000000
(.stop 95 t28103 t27800)
(.stop 95 t28104 t27800)))
(.stop 127 t28105 t27723))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.right false 128906250000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28087 t27812)
(.stop 95 t28087 t27813))
(.left false 906250000000000000000000000
(.stop 159 t28088 t27809)
(.stop 127 t28089 t27809)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 159 t28087 t27810)
(.stop 127 t28087 t27811))
(.left false 906250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28088 t27810)
(.stop 95 t28088 t27811))
(.right true 298750000000000000000000000
(.stop 127 t28089 t27810)
(.stop 95 t28089 t27811)))))
(.right false 128906250000000000000000000
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t28091 t27809)
(.stop 127 t28092 t27809))
(.stop 127 t28158 t27809))
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28091 t27842)
(.stop 127 t28092 t27842))
(.left true 303417968750000000000000000
(.stop 127 t28093 t27842)
(.stop 127 t28094 t27842)))))
(.left false 937500000000000000000000000
(.right false 180468750000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t28095 t27803)
(.stop 127 t28096 t27803))
(.left false 906250000000000000000000000
(.stop 127 t28095 t27804)
(.stop 127 t28096 t27804)))
(.left false 906250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28088 t27803)
(.stop 127 t28088 t27804))
(.right true 298750000000000000000000000
(.stop 127 t28089 t27803)
(.stop 95 t28089 t27804))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t28095 t27805)
(.stop 127 t28096 t27805))
(.left false 906250000000000000000000000
(.stop 127 t28095 t27806)
(.stop 127 t28096 t27806)))
(.left false 906250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28088 t27805)
(.stop 127 t28088 t27806))
(.right true 298750000000000000000000000
(.stop 127 t28089 t27805)
(.stop 127 t28089 t27806)))))
(.right false 180468750000000000000000000
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28091 t27801)
(.stop 127 t28092 t27801))
(.left true 303417968750000000000000000
(.stop 127 t28093 t27801)
(.stop 127 t28094 t27801)))
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t28091 t27802)
(.stop 159 t28092 t27802))
(.left true 303417968750000000000000000
(.stop 127 t28093 t27802)
(.stop 127 t28094 t27802))))))
(.left false 937500000000000000000000000
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28099 t27725)
(.stop 95 t28100 t27725))
(.left true 400112304687500000000000000
(.stop 159 t28099 t27726)
(.stop 95 t28100 t27726)))
(.right false 154687500000000000000000000
(.stop 95 t28101 t27725)
(.stop 95 t28101 t27726)))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28103 t27725)
(.stop 95 t28104 t27725))
(.left true 400112304687500000000000000
(.stop 127 t28103 t27726)
(.stop 95 t28104 t27726)))
(.right false 154687500000000000000000000
(.stop 95 t28105 t27725)
(.stop 95 t28105 t27726)))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.right false 232031250000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 219140625000000000000000000
(.stop 255 t28064 t27828)
(.stop 255 t28064 t27829))
(.right false 219140625000000000000000000
(.stop 191 t28065 t27828)
(.stop 191 t28065 t27829)))
(.left false 781250000000000000000000000
(.stop 159 t28064 t27817)
(.stop 159 t28065 t27817)))
(.left false 781250000000000000000000000
(.right true 298750000000000000000000000
(.stop 255 t28058 t27816)
(.stop 127 t28058 t27817))
(.right true 298750000000000000000000000
(.left true 326440429687500000000000000
(.stop 127 t28068 t27816)
(.stop 127 t28069 t27816))
(.stop 127 t28059 t27817))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 244921875000000000000000000
(.stop 255 t28064 t27826)
(.stop 255 t28064 t27827))
(.right false 244921875000000000000000000
(.stop 191 t28065 t27826)
(.stop 191 t28065 t27827)))
(.left false 781250000000000000000000000
(.stop 191 t28064 t27819)
(.stop 191 t28065 t27819)))
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t28058 t27818)
(.stop 255 t28059 t27818))
(.left false 781250000000000000000000000
(.stop 127 t28058 t27819)
(.stop 127 t28059 t27819)))))
(.right false 232031250000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t28071 t27816)
(.stop 159 t28072 t27816))
(.left false 843750000000000000000000000
(.stop 159 t28071 t27817)
(.stop 159 t28072 t27817)))
(.left false 843750000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t28062 t27816)
(.stop 127 t28062 t27817))
(.right true 298750000000000000000000000
(.stop 159 t28063 t27816)
(.stop 127 t28063 t27817))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t28071 t27818)
(.stop 159 t28072 t27818))
(.left false 843750000000000000000000000
(.stop 159 t28071 t27819)
(.stop 159 t28072 t27819)))
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t28062 t27818)
(.stop 159 t28063 t27818))
(.left false 843750000000000000000000000
(.stop 127 t28062 t27819)
(.stop 127 t28063 t27819))))))
(.left false 812500000000000000000000000
(.right false 283593750000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.right false 270703125000000000000000000
(.stop 191 t28064 t27830)
(.stop 159 t28064 t27831))
(.stop 191 t28065 t27822))
(.left false 781250000000000000000000000
(.stop 255 t28064 t27823)
(.stop 191 t28065 t27823)))
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t28058 t27822)
(.stop 159 t28059 t27822))
(.left false 781250000000000000000000000
(.stop 127 t28058 t27823)
(.stop 127 t28059 t27823))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t28064 t27824)
(.stop 159 t28065 t27824))
(.left false 781250000000000000000000000
(.stop 191 t28064 t27825)
(.stop 159 t28065 t27825)))
(.right true 298750000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t28058 t27824)
(.stop 159 t28059 t27824))
(.stop 191 t28070 t27825))))
(.right false 283593750000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t28071 t27822)
(.stop 159 t28072 t27822))
(.left false 843750000000000000000000000
(.stop 159 t28071 t27823)
(.stop 159 t28072 t27823)))
(.right true 298750000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t28062 t27822)
(.stop 159 t28063 t27822))
(.stop 255 t28077 t27823)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 191 t28061 t27824)
(.left false 843750000000000000000000000
(.stop 159 t28071 t27825)
(.stop 159 t28072 t27825)))
(.right true 298750000000000000000000000
(.stop 191 t28077 t27824)
(.stop 159 t28077 t27825))))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28084 t27727)
(.stop 95 t28085 t27727))
(.left true 400112304687500000000000000
(.stop 159 t28080 t27727)
(.stop 95 t28081 t27727)))
(.left false 812500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28084 t27728)
(.stop 95 t28085 t27728))
(.left true 400112304687500000000000000
(.stop 127 t28080 t27728)
(.stop 95 t28081 t27728))))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t28082 t27727)
(.stop 95 t28082 t27728))
(.right false 257812500000000000000000000
(.stop 95 t28083 t27727)
(.stop 95 t28083 t27728)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.stop 255 t28057 t27832)
(.stop 159 t28057 t27833))
(.right false 335156250000000000000000000
(.stop 319 t28057 t27834)
(.stop 191 t28057 t27835)))
(.right true 298750000000000000000000000
(.right false 335156250000000000000000000
(.stop 191 t28070 t27832)
(.stop 159 t28070 t27833))
(.right false 335156250000000000000000000
(.stop 159 t28070 t27834)
(.stop 159 t28070 t27835))))
(.right true 298750000000000000000000000
(.left true 303417968750000000000000000
(.stop 319 t28061 t27731)
(.stop 255 t28077 t27731))
(.left true 303417968750000000000000000
(.right false 335156250000000000000000000
(.stop 191 t28061 t27834)
(.stop 159 t28061 t27835))
(.right false 335156250000000000000000000
(.stop 159 t28077 t27834)
(.stop 159 t28077 t27835)))))
(.left false 812500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 191 t28057 t27733)
(.stop 255 t28057 t27734))
(.right true 298750000000000000000000000
(.stop 191 t28070 t27733)
(.stop 191 t28070 t27734)))
(.right true 298750000000000000000000000
(.stop 255 t28060 t27733)
(.left true 303417968750000000000000000
(.stop 191 t28061 t27734)
(.stop 159 t28077 t27734)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t28078 t27721)
(.stop 159 t28079 t27721))
(.left false 812500000000000000000000000
(.stop 159 t28078 t27722)
(.stop 127 t28079 t27722)))
(.left false 812500000000000000000000000
(.stop 127 t28082 t27720)
(.stop 127 t28083 t27720)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.right false 232031250000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t28095 t27816)
(.stop 127 t28096 t27816))
(.left false 906250000000000000000000000
(.stop 127 t28095 t27817)
(.stop 127 t28096 t27817)))
(.left false 906250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28088 t27816)
(.stop 127 t28088 t27817))
(.right true 298750000000000000000000000
(.stop 127 t28089 t27816)
(.stop 127 t28089 t27817))))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 255 t28087 t27818)
(.left false 906250000000000000000000000
(.stop 127 t28095 t27819)
(.stop 127 t28096 t27819)))
(.left false 906250000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t28088 t27818)
(.stop 127 t28088 t27819))
(.stop 191 t28089 t27821))))
(.right false 232031250000000000000000000
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t28091 t27820)
(.stop 159 t28092 t27820))
(.left true 303417968750000000000000000
(.stop 127 t28093 t27820)
(.stop 127 t28094 t27820)))
(.left false 968750000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t28091 t27821)
(.stop 159 t28092 t27821))
(.stop 255 t28158 t27821))))
(.left false 937500000000000000000000000
(.right false 283593750000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 159 t28087 t27822)
(.stop 191 t28087 t27823))
(.right true 298750000000000000000000000
(.stop 159 t28097 t27822)
(.stop 159 t28097 t27823)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 159 t28087 t27824)
(.stop 159 t28087 t27825))
(.stop 359 t28097 t27730)))
(.right false 283593750000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t28106 t27729)
(.stop 191 t28107 t27729))
(.left true 303417968750000000000000000
(.stop 159 t28106 t27730)
(.stop 159 t28107 t27730)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t28099 t27727)
(.stop 95 t28100 t27727))
(.left true 400112304687500000000000000
(.stop 127 t28103 t27727)
(.stop 95 t28104 t27727)))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t28099 t27728)
(.stop 95 t28100 t27728))
(.stop 159 t28102 t27728)))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t28101 t27727)
(.stop 95 t28101 t27728))
(.right false 257812500000000000000000000
(.stop 95 t28105 t27727)
(.stop 95 t28105 t27728)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t28087 t27731)
(.stop 159 t28097 t27731))
(.left true 303417968750000000000000000
(.stop 255 t28087 t27732)
(.stop 191 t28097 t27732)))
(.right true 298750000000000000000000000
(.stop 255 t28090 t27731)
(.right false 335156250000000000000000000
(.stop 159 t28090 t27834)
(.stop 159 t28090 t27835))))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t28086 t27733)
(.stop 255 t28086 t27734))
(.stop 255 t28090 t27722)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 159 t28098 t27721)
(.stop 127 t28098 t27722))
(.right false 360937500000000000000000000
(.stop 127 t28102 t27721)
(.stop 127 t28102 t27722)))
(.left false 937500000000000000000000000
(.stop 127 t28101 t27720)
(.stop 127 t28105 t27720)))))))
(.left false 875000000000000000000000000
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 95 t28111 t27723)
(.stop 95 t28111 t27724))
(.stop 47 t28110 t27718))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t28111 t27719)
(.stop 47 t28110 t27719))
(.left true 745449218750000000000000000
(.stop 95 t28111 t27720)
(.stop 47 t28110 t27720))))
(.right false 206250000000000000000000000
(.stop 47 t28159 t27718)
(.stop 47 t28159 t28142)))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t28114 t27723)
(.stop 63 t28115 t27723))
(.left false 937500000000000000000000000
(.stop 63 t28114 t27724)
(.stop 63 t28115 t27724)))
(.stop 63 t28116 t27718))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t28114 t27719)
(.stop 95 t28115 t27719))
(.stop 63 t28116 t27719))
(.left true 745449218750000000000000000
(.stop 127 t28117 t27720)
(.stop 63 t28116 t27720))))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28118 t27718)
(.stop 31 t28119 t27718))
(.left true 1187480468750000000000000000
(.stop 47 t28118 t28142)
(.stop 31 t28119 t28142))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t28056 t27739)
(.stop 255 t28060 t27739))
(.left false 812500000000000000000000000
(.stop 191 t28056 t27740)
(.stop 159 t28060 t27740)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t28078 t27739)
(.stop 127 t28078 t27740))
(.right false 464062500000000000000000000
(.stop 127 t28079 t27739)
(.stop 127 t28079 t27740)))
(.left false 812500000000000000000000000
(.stop 127 t28082 t27735)
(.stop 127 t28083 t27735))))
(.left true 358671875000000000000000000
(.left false 812500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t28056 t27737)
(.stop 127 t28056 t27738))
(.stop 319 t28060 t27736))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t28078 t27736)
(.stop 127 t28079 t27736))
(.stop 191 t28124 t27736))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t28086 t27739)
(.stop 191 t28090 t27739))
(.left false 937500000000000000000000000
(.stop 159 t28086 t27740)
(.stop 159 t28090 t27740)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 191 t28098 t27735)
(.stop 159 t28102 t27735))
(.left false 937500000000000000000000000
(.stop 127 t28101 t27735)
(.stop 127 t28105 t27735))))
(.left true 358671875000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t28086 t27736)
(.stop 191 t28090 t27736))
(.left true 450761718750000000000000000
(.stop 191 t28121 t27736)
(.stop 159 t28125 t27736)))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 255 t28122 t27759)
(.stop 159 t28122 t27798))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t28123 t27759)
(.stop 159 t28124 t27759))
(.left true 450761718750000000000000000
(.stop 159 t28123 t27798)
(.stop 127 t28124 t27798))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 191 t28120 t27759)
(.stop 127 t28120 t27798))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t28121 t27759)
(.stop 127 t28125 t27759))
(.left true 450761718750000000000000000
(.stop 127 t28121 t27798)
(.stop 127 t28125 t27798))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 948046875000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28111 t27735)
(.stop 95 t28111 t27736))
(.stop 63 t28110 t28146))
(.stop 47 t28159 t28146))
(.left true 948046875000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28111 t27759)
(.stop 95 t28111 t27798))
(.stop 63 t28110 t28147))
(.stop 47 t28159 t28147)))
(.right false 618750000000000000000000000
(.left true 948046875000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28117 t27735)
(.stop 95 t28117 t27736))
(.stop 95 t28116 t28146))
(.left true 1187480468750000000000000000
(.stop 47 t28118 t28146)
(.stop 31 t28119 t28146)))
(.left true 948046875000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28117 t27759)
(.stop 95 t28117 t27798))
(.stop 95 t28116 t28147))
(.stop 95 t28160 t28147))))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t28131 t28143)
(.stop 23 t28132 t28143))
(.left true 2126796875000000000000000000
(.stop 31 t28131 t28152)
(.stop 23 t28132 t28152)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t28133 t28143)
(.right false 618750000000000000000000000
(.stop 31 t28133 t28146)
(.stop 31 t28133 t28147)))
(.right false 412500000000000000000000000
(.stop 23 t28134 t28143)
(.stop 23 t28134 t28152))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t28135 t28143)
(.stop 15 t28135 t28152))
(.right false 412500000000000000000000000
(.stop 11 t28136 t28143)
(.stop 11 t28136 t28152)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t28137 t28143)
(.stop 15 t28137 t28152))
(.right false 412500000000000000000000000
(.stop 15 t28138 t28143)
(.stop 15 t28138 t28152))))))))

theorem tree00_ok : Route.test 92 359 63366600622210 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R054
