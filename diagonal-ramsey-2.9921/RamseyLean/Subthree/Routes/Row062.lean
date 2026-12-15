import Subthree.CheckedTree
import Subthree.Sides.Part380
import Subthree.Sides.Part381
import Subthree.Sides.Part382
import Subthree.Sides.Part383
import Subthree.Sides.Part384
import Subthree.Sides.Part385
import Subthree.Sides.Part386
import Subthree.Sides.Part387
import Subthree.Sides.Part388
import Subthree.Sides.Part389
import Subthree.Sides.Part390
import Subthree.Sides.Part391
import Subthree.Sides.Part392

/-! All 8178 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R062
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b5,12,12,0,88207375,62070428353716⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,0⟩
def gy : Grid := ⟨240,92,0,0⟩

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

def t31471 : Card gx false := ⟨Group380.side31471,Group380.side31471_sound⟩
def t31472 : Card gy true := ⟨Group380.side31472,Group380.side31472_sound⟩
def t31473 : Card gx false := ⟨Group380.side31473,Group380.side31473_sound⟩
def t31474 : Card gx false := ⟨Group380.side31474,Group380.side31474_sound⟩
def t31475 : Card gy true := ⟨Group380.side31475,Group380.side31475_sound⟩
def t31476 : Card gy true := ⟨Group380.side31476,Group380.side31476_sound⟩
def t31477 : Card gx false := ⟨Group380.side31477,Group380.side31477_sound⟩
def t31478 : Card gx false := ⟨Group380.side31478,Group380.side31478_sound⟩
def t31479 : Card gy true := ⟨Group380.side31479,Group380.side31479_sound⟩
def t31480 : Card gy true := ⟨Group380.side31480,Group380.side31480_sound⟩
def t31481 : Card gx false := ⟨Group380.side31481,Group380.side31481_sound⟩
def t31482 : Card gy true := ⟨Group380.side31482,Group380.side31482_sound⟩
def t31483 : Card gy true := ⟨Group380.side31483,Group380.side31483_sound⟩
def t31484 : Card gx false := ⟨Group380.side31484,Group380.side31484_sound⟩
def t31485 : Card gy true := ⟨Group380.side31485,Group380.side31485_sound⟩
def t31486 : Card gx false := ⟨Group380.side31486,Group380.side31486_sound⟩
def t31487 : Card gy true := ⟨Group380.side31487,Group380.side31487_sound⟩
def t31488 : Card gx false := ⟨Group380.side31488,Group380.side31488_sound⟩
def t31489 : Card gy true := ⟨Group380.side31489,Group380.side31489_sound⟩
def t31490 : Card gy true := ⟨Group380.side31490,Group380.side31490_sound⟩
def t31491 : Card gx false := ⟨Group380.side31491,Group380.side31491_sound⟩
def t31492 : Card gx false := ⟨Group380.side31492,Group380.side31492_sound⟩
def t31493 : Card gx false := ⟨Group380.side31493,Group380.side31493_sound⟩
def t31494 : Card gy true := ⟨Group380.side31494,Group380.side31494_sound⟩
def t31495 : Card gy true := ⟨Group380.side31495,Group380.side31495_sound⟩
def t31496 : Card gy true := ⟨Group380.side31496,Group380.side31496_sound⟩
def t31497 : Card gx false := ⟨Group380.side31497,Group380.side31497_sound⟩
def t31498 : Card gy true := ⟨Group380.side31498,Group380.side31498_sound⟩
def t31499 : Card gx false := ⟨Group380.side31499,Group380.side31499_sound⟩
def t31500 : Card gy true := ⟨Group380.side31500,Group380.side31500_sound⟩
def t31501 : Card gy true := ⟨Group380.side31501,Group380.side31501_sound⟩
def t31502 : Card gx false := ⟨Group380.side31502,Group380.side31502_sound⟩
def t31503 : Card gx false := ⟨Group380.side31503,Group380.side31503_sound⟩
def t31504 : Card gy true := ⟨Group380.side31504,Group380.side31504_sound⟩
def t31505 : Card gy true := ⟨Group380.side31505,Group380.side31505_sound⟩
def t31506 : Card gx false := ⟨Group380.side31506,Group380.side31506_sound⟩
def t31507 : Card gy true := ⟨Group380.side31507,Group380.side31507_sound⟩
def t31508 : Card gy true := ⟨Group380.side31508,Group380.side31508_sound⟩
def t31509 : Card gx false := ⟨Group380.side31509,Group380.side31509_sound⟩
def t31510 : Card gx false := ⟨Group381.side31510,Group381.side31510_sound⟩
def t31511 : Card gy true := ⟨Group381.side31511,Group381.side31511_sound⟩
def t31512 : Card gx false := ⟨Group381.side31512,Group381.side31512_sound⟩
def t31513 : Card gy true := ⟨Group381.side31513,Group381.side31513_sound⟩
def t31514 : Card gy true := ⟨Group381.side31514,Group381.side31514_sound⟩
def t31515 : Card gy true := ⟨Group381.side31515,Group381.side31515_sound⟩
def t31516 : Card gx false := ⟨Group381.side31516,Group381.side31516_sound⟩
def t31517 : Card gx false := ⟨Group381.side31517,Group381.side31517_sound⟩
def t31518 : Card gx false := ⟨Group381.side31518,Group381.side31518_sound⟩
def t31519 : Card gx false := ⟨Group381.side31519,Group381.side31519_sound⟩
def t31520 : Card gy true := ⟨Group381.side31520,Group381.side31520_sound⟩
def t31521 : Card gy true := ⟨Group381.side31521,Group381.side31521_sound⟩
def t31522 : Card gx false := ⟨Group381.side31522,Group381.side31522_sound⟩
def t31523 : Card gx false := ⟨Group381.side31523,Group381.side31523_sound⟩
def t31524 : Card gx false := ⟨Group381.side31524,Group381.side31524_sound⟩
def t31525 : Card gy true := ⟨Group381.side31525,Group381.side31525_sound⟩
def t31526 : Card gy true := ⟨Group381.side31526,Group381.side31526_sound⟩
def t31527 : Card gy true := ⟨Group381.side31527,Group381.side31527_sound⟩
def t31528 : Card gy true := ⟨Group381.side31528,Group381.side31528_sound⟩
def t31529 : Card gx false := ⟨Group381.side31529,Group381.side31529_sound⟩
def t31530 : Card gy true := ⟨Group381.side31530,Group381.side31530_sound⟩
def t31531 : Card gx false := ⟨Group381.side31531,Group381.side31531_sound⟩
def t31532 : Card gy true := ⟨Group381.side31532,Group381.side31532_sound⟩
def t31533 : Card gx false := ⟨Group381.side31533,Group381.side31533_sound⟩
def t31534 : Card gx false := ⟨Group381.side31534,Group381.side31534_sound⟩
def t31535 : Card gx false := ⟨Group381.side31535,Group381.side31535_sound⟩
def t31536 : Card gx false := ⟨Group381.side31536,Group381.side31536_sound⟩
def t31537 : Card gy true := ⟨Group381.side31537,Group381.side31537_sound⟩
def t31538 : Card gy true := ⟨Group381.side31538,Group381.side31538_sound⟩
def t31539 : Card gy true := ⟨Group381.side31539,Group381.side31539_sound⟩
def t31540 : Card gy true := ⟨Group381.side31540,Group381.side31540_sound⟩
def t31541 : Card gx false := ⟨Group381.side31541,Group381.side31541_sound⟩
def t31542 : Card gx false := ⟨Group381.side31542,Group381.side31542_sound⟩
def t31543 : Card gx false := ⟨Group381.side31543,Group381.side31543_sound⟩
def t31544 : Card gx false := ⟨Group381.side31544,Group381.side31544_sound⟩
def t31545 : Card gx false := ⟨Group381.side31545,Group381.side31545_sound⟩
def t31546 : Card gx false := ⟨Group381.side31546,Group381.side31546_sound⟩
def t31547 : Card gy true := ⟨Group381.side31547,Group381.side31547_sound⟩
def t31548 : Card gy true := ⟨Group381.side31548,Group381.side31548_sound⟩
def t31549 : Card gx false := ⟨Group381.side31549,Group381.side31549_sound⟩
def t31550 : Card gx false := ⟨Group381.side31550,Group381.side31550_sound⟩
def t31551 : Card gy true := ⟨Group381.side31551,Group381.side31551_sound⟩
def t31552 : Card gx false := ⟨Group381.side31552,Group381.side31552_sound⟩
def t31553 : Card gx false := ⟨Group381.side31553,Group381.side31553_sound⟩
def t31554 : Card gy true := ⟨Group381.side31554,Group381.side31554_sound⟩
def t31555 : Card gy true := ⟨Group381.side31555,Group381.side31555_sound⟩
def t31556 : Card gy true := ⟨Group381.side31556,Group381.side31556_sound⟩
def t31557 : Card gy true := ⟨Group381.side31557,Group381.side31557_sound⟩
def t31558 : Card gy true := ⟨Group381.side31558,Group381.side31558_sound⟩
def t31559 : Card gy true := ⟨Group381.side31559,Group381.side31559_sound⟩
def t31560 : Card gx false := ⟨Group381.side31560,Group381.side31560_sound⟩
def t31561 : Card gx false := ⟨Group381.side31561,Group381.side31561_sound⟩
def t31562 : Card gy true := ⟨Group381.side31562,Group381.side31562_sound⟩
def t31563 : Card gy true := ⟨Group381.side31563,Group381.side31563_sound⟩
def t31564 : Card gy true := ⟨Group381.side31564,Group381.side31564_sound⟩
def t31565 : Card gy true := ⟨Group381.side31565,Group381.side31565_sound⟩
def t31566 : Card gy true := ⟨Group381.side31566,Group381.side31566_sound⟩
def t31567 : Card gy true := ⟨Group381.side31567,Group381.side31567_sound⟩
def t31568 : Card gx false := ⟨Group381.side31568,Group381.side31568_sound⟩
def t31569 : Card gy true := ⟨Group381.side31569,Group381.side31569_sound⟩
def t31570 : Card gx false := ⟨Group381.side31570,Group381.side31570_sound⟩
def t31571 : Card gy true := ⟨Group381.side31571,Group381.side31571_sound⟩
def t31572 : Card gy true := ⟨Group381.side31572,Group381.side31572_sound⟩
def t31573 : Card gy true := ⟨Group381.side31573,Group381.side31573_sound⟩
def t31574 : Card gy true := ⟨Group381.side31574,Group381.side31574_sound⟩
def t31575 : Card gx false := ⟨Group381.side31575,Group381.side31575_sound⟩
def t31576 : Card gx false := ⟨Group381.side31576,Group381.side31576_sound⟩
def t31577 : Card gy true := ⟨Group381.side31577,Group381.side31577_sound⟩
def t31578 : Card gy true := ⟨Group381.side31578,Group381.side31578_sound⟩
def t31579 : Card gx false := ⟨Group381.side31579,Group381.side31579_sound⟩
def t31580 : Card gx false := ⟨Group381.side31580,Group381.side31580_sound⟩
def t31581 : Card gx false := ⟨Group381.side31581,Group381.side31581_sound⟩
def t31582 : Card gx false := ⟨Group381.side31582,Group381.side31582_sound⟩
def t31583 : Card gy true := ⟨Group381.side31583,Group381.side31583_sound⟩
def t31584 : Card gy true := ⟨Group381.side31584,Group381.side31584_sound⟩
def t31585 : Card gy true := ⟨Group381.side31585,Group381.side31585_sound⟩
def t31586 : Card gy true := ⟨Group381.side31586,Group381.side31586_sound⟩
def t31587 : Card gx false := ⟨Group381.side31587,Group381.side31587_sound⟩
def t31588 : Card gx false := ⟨Group382.side31588,Group382.side31588_sound⟩
def t31589 : Card gx false := ⟨Group382.side31589,Group382.side31589_sound⟩
def t31590 : Card gx false := ⟨Group382.side31590,Group382.side31590_sound⟩
def t31591 : Card gx false := ⟨Group382.side31591,Group382.side31591_sound⟩
def t31592 : Card gx false := ⟨Group382.side31592,Group382.side31592_sound⟩
def t31593 : Card gx false := ⟨Group382.side31593,Group382.side31593_sound⟩
def t31594 : Card gx false := ⟨Group382.side31594,Group382.side31594_sound⟩
def t31595 : Card gx false := ⟨Group382.side31595,Group382.side31595_sound⟩
def t31596 : Card gx false := ⟨Group382.side31596,Group382.side31596_sound⟩
def t31597 : Card gx false := ⟨Group382.side31597,Group382.side31597_sound⟩
def t31598 : Card gx false := ⟨Group382.side31598,Group382.side31598_sound⟩
def t31599 : Card gx false := ⟨Group382.side31599,Group382.side31599_sound⟩
def t31600 : Card gx false := ⟨Group382.side31600,Group382.side31600_sound⟩
def t31601 : Card gx false := ⟨Group382.side31601,Group382.side31601_sound⟩
def t31602 : Card gy true := ⟨Group382.side31602,Group382.side31602_sound⟩
def t31603 : Card gx false := ⟨Group382.side31603,Group382.side31603_sound⟩
def t31604 : Card gy true := ⟨Group382.side31604,Group382.side31604_sound⟩
def t31605 : Card gx false := ⟨Group382.side31605,Group382.side31605_sound⟩
def t31606 : Card gy true := ⟨Group382.side31606,Group382.side31606_sound⟩
def t31607 : Card gx false := ⟨Group382.side31607,Group382.side31607_sound⟩
def t31608 : Card gy true := ⟨Group382.side31608,Group382.side31608_sound⟩
def t31609 : Card gx false := ⟨Group382.side31609,Group382.side31609_sound⟩
def t31610 : Card gx false := ⟨Group382.side31610,Group382.side31610_sound⟩
def t31611 : Card gy true := ⟨Group382.side31611,Group382.side31611_sound⟩
def t31612 : Card gy true := ⟨Group382.side31612,Group382.side31612_sound⟩
def t31613 : Card gy true := ⟨Group382.side31613,Group382.side31613_sound⟩
def t31614 : Card gy true := ⟨Group382.side31614,Group382.side31614_sound⟩
def t31615 : Card gx false := ⟨Group382.side31615,Group382.side31615_sound⟩
def t31616 : Card gx false := ⟨Group382.side31616,Group382.side31616_sound⟩
def t31617 : Card gy true := ⟨Group382.side31617,Group382.side31617_sound⟩
def t31618 : Card gy true := ⟨Group382.side31618,Group382.side31618_sound⟩
def t31619 : Card gy true := ⟨Group382.side31619,Group382.side31619_sound⟩
def t31620 : Card gx false := ⟨Group382.side31620,Group382.side31620_sound⟩
def t31621 : Card gx false := ⟨Group382.side31621,Group382.side31621_sound⟩
def t31622 : Card gx false := ⟨Group382.side31622,Group382.side31622_sound⟩
def t31623 : Card gx false := ⟨Group382.side31623,Group382.side31623_sound⟩
def t31624 : Card gx false := ⟨Group382.side31624,Group382.side31624_sound⟩
def t31625 : Card gy true := ⟨Group382.side31625,Group382.side31625_sound⟩
def t31626 : Card gy true := ⟨Group382.side31626,Group382.side31626_sound⟩
def t31627 : Card gx false := ⟨Group382.side31627,Group382.side31627_sound⟩
def t31628 : Card gy true := ⟨Group382.side31628,Group382.side31628_sound⟩
def t31629 : Card gy true := ⟨Group382.side31629,Group382.side31629_sound⟩
def t31630 : Card gy true := ⟨Group382.side31630,Group382.side31630_sound⟩
def t31631 : Card gy true := ⟨Group382.side31631,Group382.side31631_sound⟩
def t31632 : Card gx false := ⟨Group382.side31632,Group382.side31632_sound⟩
def t31633 : Card gx false := ⟨Group382.side31633,Group382.side31633_sound⟩
def t31634 : Card gx false := ⟨Group382.side31634,Group382.side31634_sound⟩
def t31635 : Card gx false := ⟨Group382.side31635,Group382.side31635_sound⟩
def t31636 : Card gy true := ⟨Group382.side31636,Group382.side31636_sound⟩
def t31637 : Card gy true := ⟨Group382.side31637,Group382.side31637_sound⟩
def t31638 : Card gy true := ⟨Group382.side31638,Group382.side31638_sound⟩
def t31639 : Card gy true := ⟨Group382.side31639,Group382.side31639_sound⟩
def t31640 : Card gy true := ⟨Group382.side31640,Group382.side31640_sound⟩
def t31641 : Card gy true := ⟨Group382.side31641,Group382.side31641_sound⟩
def t31642 : Card gx false := ⟨Group382.side31642,Group382.side31642_sound⟩
def t31643 : Card gx false := ⟨Group382.side31643,Group382.side31643_sound⟩
def t31644 : Card gy true := ⟨Group382.side31644,Group382.side31644_sound⟩
def t31645 : Card gy true := ⟨Group382.side31645,Group382.side31645_sound⟩
def t31646 : Card gx false := ⟨Group382.side31646,Group382.side31646_sound⟩
def t31647 : Card gy true := ⟨Group382.side31647,Group382.side31647_sound⟩
def t31648 : Card gy true := ⟨Group382.side31648,Group382.side31648_sound⟩
def t31649 : Card gx false := ⟨Group382.side31649,Group382.side31649_sound⟩
def t31650 : Card gx false := ⟨Group382.side31650,Group382.side31650_sound⟩
def t31651 : Card gx false := ⟨Group382.side31651,Group382.side31651_sound⟩
def t31652 : Card gx false := ⟨Group382.side31652,Group382.side31652_sound⟩
def t31653 : Card gx false := ⟨Group382.side31653,Group382.side31653_sound⟩
def t31654 : Card gx false := ⟨Group382.side31654,Group382.side31654_sound⟩
def t31655 : Card gy true := ⟨Group382.side31655,Group382.side31655_sound⟩
def t31656 : Card gy true := ⟨Group382.side31656,Group382.side31656_sound⟩
def t31657 : Card gx false := ⟨Group382.side31657,Group382.side31657_sound⟩
def t31658 : Card gx false := ⟨Group382.side31658,Group382.side31658_sound⟩
def t31659 : Card gx false := ⟨Group382.side31659,Group382.side31659_sound⟩
def t31660 : Card gx false := ⟨Group382.side31660,Group382.side31660_sound⟩
def t31661 : Card gx false := ⟨Group382.side31661,Group382.side31661_sound⟩
def t31662 : Card gx false := ⟨Group382.side31662,Group382.side31662_sound⟩
def t31663 : Card gx false := ⟨Group382.side31663,Group382.side31663_sound⟩
def t31664 : Card gy true := ⟨Group382.side31664,Group382.side31664_sound⟩
def t31665 : Card gy true := ⟨Group382.side31665,Group382.side31665_sound⟩
def t31666 : Card gx false := ⟨Group383.side31666,Group383.side31666_sound⟩
def t31667 : Card gx false := ⟨Group383.side31667,Group383.side31667_sound⟩
def t31668 : Card gx false := ⟨Group383.side31668,Group383.side31668_sound⟩
def t31669 : Card gx false := ⟨Group383.side31669,Group383.side31669_sound⟩
def t31670 : Card gy true := ⟨Group383.side31670,Group383.side31670_sound⟩
def t31671 : Card gy true := ⟨Group383.side31671,Group383.side31671_sound⟩
def t31672 : Card gx false := ⟨Group383.side31672,Group383.side31672_sound⟩
def t31673 : Card gx false := ⟨Group383.side31673,Group383.side31673_sound⟩
def t31674 : Card gy true := ⟨Group383.side31674,Group383.side31674_sound⟩
def t31675 : Card gy true := ⟨Group383.side31675,Group383.side31675_sound⟩
def t31676 : Card gy true := ⟨Group383.side31676,Group383.side31676_sound⟩
def t31677 : Card gy true := ⟨Group383.side31677,Group383.side31677_sound⟩
def t31678 : Card gx false := ⟨Group383.side31678,Group383.side31678_sound⟩
def t31679 : Card gx false := ⟨Group383.side31679,Group383.side31679_sound⟩
def t31680 : Card gx false := ⟨Group383.side31680,Group383.side31680_sound⟩
def t31681 : Card gx false := ⟨Group383.side31681,Group383.side31681_sound⟩
def t31682 : Card gy true := ⟨Group383.side31682,Group383.side31682_sound⟩
def t31683 : Card gy true := ⟨Group383.side31683,Group383.side31683_sound⟩
def t31684 : Card gy true := ⟨Group383.side31684,Group383.side31684_sound⟩
def t31685 : Card gy true := ⟨Group383.side31685,Group383.side31685_sound⟩
def t31686 : Card gy true := ⟨Group383.side31686,Group383.side31686_sound⟩
def t31687 : Card gy true := ⟨Group383.side31687,Group383.side31687_sound⟩
def t31688 : Card gy true := ⟨Group383.side31688,Group383.side31688_sound⟩
def t31689 : Card gy true := ⟨Group383.side31689,Group383.side31689_sound⟩
def t31690 : Card gy true := ⟨Group383.side31690,Group383.side31690_sound⟩
def t31691 : Card gy true := ⟨Group383.side31691,Group383.side31691_sound⟩
def t31692 : Card gy true := ⟨Group383.side31692,Group383.side31692_sound⟩
def t31693 : Card gy true := ⟨Group383.side31693,Group383.side31693_sound⟩
def t31694 : Card gy true := ⟨Group383.side31694,Group383.side31694_sound⟩
def t31695 : Card gx false := ⟨Group383.side31695,Group383.side31695_sound⟩
def t31696 : Card gy true := ⟨Group383.side31696,Group383.side31696_sound⟩
def t31697 : Card gx false := ⟨Group383.side31697,Group383.side31697_sound⟩
def t31698 : Card gy true := ⟨Group383.side31698,Group383.side31698_sound⟩
def t31699 : Card gy true := ⟨Group383.side31699,Group383.side31699_sound⟩
def t31700 : Card gy true := ⟨Group383.side31700,Group383.side31700_sound⟩
def t31701 : Card gy true := ⟨Group383.side31701,Group383.side31701_sound⟩
def t31702 : Card gx false := ⟨Group383.side31702,Group383.side31702_sound⟩
def t31703 : Card gy true := ⟨Group383.side31703,Group383.side31703_sound⟩
def t31704 : Card gx false := ⟨Group383.side31704,Group383.side31704_sound⟩
def t31705 : Card gx false := ⟨Group383.side31705,Group383.side31705_sound⟩
def t31706 : Card gx false := ⟨Group383.side31706,Group383.side31706_sound⟩
def t31707 : Card gx false := ⟨Group383.side31707,Group383.side31707_sound⟩
def t31708 : Card gx false := ⟨Group383.side31708,Group383.side31708_sound⟩
def t31709 : Card gx false := ⟨Group383.side31709,Group383.side31709_sound⟩
def t31710 : Card gx false := ⟨Group383.side31710,Group383.side31710_sound⟩
def t31711 : Card gx false := ⟨Group383.side31711,Group383.side31711_sound⟩
def t31712 : Card gx false := ⟨Group383.side31712,Group383.side31712_sound⟩
def t31713 : Card gx false := ⟨Group383.side31713,Group383.side31713_sound⟩
def t31714 : Card gx false := ⟨Group383.side31714,Group383.side31714_sound⟩
def t31715 : Card gx false := ⟨Group383.side31715,Group383.side31715_sound⟩
def t31716 : Card gy true := ⟨Group383.side31716,Group383.side31716_sound⟩
def t31717 : Card gy true := ⟨Group383.side31717,Group383.side31717_sound⟩
def t31718 : Card gy true := ⟨Group383.side31718,Group383.side31718_sound⟩
def t31719 : Card gy true := ⟨Group383.side31719,Group383.side31719_sound⟩
def t31720 : Card gy true := ⟨Group383.side31720,Group383.side31720_sound⟩
def t31721 : Card gy true := ⟨Group383.side31721,Group383.side31721_sound⟩
def t31722 : Card gy true := ⟨Group383.side31722,Group383.side31722_sound⟩
def t31723 : Card gy true := ⟨Group383.side31723,Group383.side31723_sound⟩
def t31724 : Card gy true := ⟨Group383.side31724,Group383.side31724_sound⟩
def t31725 : Card gy true := ⟨Group383.side31725,Group383.side31725_sound⟩
def t31726 : Card gy true := ⟨Group383.side31726,Group383.side31726_sound⟩
def t31727 : Card gy true := ⟨Group383.side31727,Group383.side31727_sound⟩
def t31728 : Card gy true := ⟨Group383.side31728,Group383.side31728_sound⟩
def t31729 : Card gy true := ⟨Group383.side31729,Group383.side31729_sound⟩
def t31730 : Card gy true := ⟨Group383.side31730,Group383.side31730_sound⟩
def t31731 : Card gy true := ⟨Group383.side31731,Group383.side31731_sound⟩
def t31732 : Card gx false := ⟨Group383.side31732,Group383.side31732_sound⟩
def t31733 : Card gx false := ⟨Group383.side31733,Group383.side31733_sound⟩
def t31734 : Card gx false := ⟨Group383.side31734,Group383.side31734_sound⟩
def t31735 : Card gx false := ⟨Group383.side31735,Group383.side31735_sound⟩
def t31736 : Card gx false := ⟨Group383.side31736,Group383.side31736_sound⟩
def t31737 : Card gx false := ⟨Group383.side31737,Group383.side31737_sound⟩
def t31738 : Card gx false := ⟨Group383.side31738,Group383.side31738_sound⟩
def t31739 : Card gx false := ⟨Group383.side31739,Group383.side31739_sound⟩
def t31740 : Card gx false := ⟨Group383.side31740,Group383.side31740_sound⟩
def t31741 : Card gy true := ⟨Group383.side31741,Group383.side31741_sound⟩
def t31742 : Card gx false := ⟨Group383.side31742,Group383.side31742_sound⟩
def t31743 : Card gy true := ⟨Group383.side31743,Group383.side31743_sound⟩
def t31744 : Card gy true := ⟨Group383.side31744,Group383.side31744_sound⟩
def t31745 : Card gy true := ⟨Group383.side31745,Group383.side31745_sound⟩
def t31746 : Card gy true := ⟨Group383.side31746,Group383.side31746_sound⟩
def t31747 : Card gy true := ⟨Group383.side31747,Group383.side31747_sound⟩
def t31748 : Card gy true := ⟨Group383.side31748,Group383.side31748_sound⟩
def t31749 : Card gy true := ⟨Group383.side31749,Group383.side31749_sound⟩
def t31750 : Card gy true := ⟨Group383.side31750,Group383.side31750_sound⟩
def t31751 : Card gy true := ⟨Group383.side31751,Group383.side31751_sound⟩
def t31752 : Card gy true := ⟨Group383.side31752,Group383.side31752_sound⟩
def t31753 : Card gx false := ⟨Group383.side31753,Group383.side31753_sound⟩
def t31754 : Card gy true := ⟨Group383.side31754,Group383.side31754_sound⟩
def t31755 : Card gy true := ⟨Group383.side31755,Group383.side31755_sound⟩
def t31756 : Card gy true := ⟨Group383.side31756,Group383.side31756_sound⟩
def t31757 : Card gy true := ⟨Group383.side31757,Group383.side31757_sound⟩
def t31758 : Card gy true := ⟨Group383.side31758,Group383.side31758_sound⟩
def t31759 : Card gy true := ⟨Group383.side31759,Group383.side31759_sound⟩
def t31760 : Card gy true := ⟨Group383.side31760,Group383.side31760_sound⟩
def t31761 : Card gy true := ⟨Group384.side31761,Group384.side31761_sound⟩
def t31762 : Card gy true := ⟨Group384.side31762,Group384.side31762_sound⟩
def t31763 : Card gy true := ⟨Group384.side31763,Group384.side31763_sound⟩
def t31764 : Card gy true := ⟨Group384.side31764,Group384.side31764_sound⟩
def t31765 : Card gy true := ⟨Group384.side31765,Group384.side31765_sound⟩
def t31766 : Card gy true := ⟨Group384.side31766,Group384.side31766_sound⟩
def t31767 : Card gy true := ⟨Group384.side31767,Group384.side31767_sound⟩
def t31768 : Card gy true := ⟨Group384.side31768,Group384.side31768_sound⟩
def t31769 : Card gy true := ⟨Group384.side31769,Group384.side31769_sound⟩
def t31770 : Card gy true := ⟨Group384.side31770,Group384.side31770_sound⟩
def t31771 : Card gy true := ⟨Group384.side31771,Group384.side31771_sound⟩
def t31772 : Card gy true := ⟨Group384.side31772,Group384.side31772_sound⟩
def t31773 : Card gy true := ⟨Group384.side31773,Group384.side31773_sound⟩
def t31774 : Card gy true := ⟨Group384.side31774,Group384.side31774_sound⟩
def t31775 : Card gy true := ⟨Group384.side31775,Group384.side31775_sound⟩
def t31776 : Card gy true := ⟨Group384.side31776,Group384.side31776_sound⟩
def t31777 : Card gy true := ⟨Group384.side31777,Group384.side31777_sound⟩
def t31778 : Card gy true := ⟨Group384.side31778,Group384.side31778_sound⟩
def t31779 : Card gy true := ⟨Group384.side31779,Group384.side31779_sound⟩
def t31780 : Card gy true := ⟨Group384.side31780,Group384.side31780_sound⟩
def t31781 : Card gx false := ⟨Group384.side31781,Group384.side31781_sound⟩
def t31782 : Card gy true := ⟨Group384.side31782,Group384.side31782_sound⟩
def t31783 : Card gy true := ⟨Group384.side31783,Group384.side31783_sound⟩
def t31784 : Card gy true := ⟨Group384.side31784,Group384.side31784_sound⟩
def t31785 : Card gy true := ⟨Group384.side31785,Group384.side31785_sound⟩
def t31786 : Card gy true := ⟨Group384.side31786,Group384.side31786_sound⟩
def t31787 : Card gy true := ⟨Group384.side31787,Group384.side31787_sound⟩
def t31788 : Card gy true := ⟨Group384.side31788,Group384.side31788_sound⟩
def t31789 : Card gy true := ⟨Group384.side31789,Group384.side31789_sound⟩
def t31790 : Card gx false := ⟨Group384.side31790,Group384.side31790_sound⟩
def t31791 : Card gy true := ⟨Group384.side31791,Group384.side31791_sound⟩
def t31792 : Card gy true := ⟨Group384.side31792,Group384.side31792_sound⟩
def t31793 : Card gy true := ⟨Group384.side31793,Group384.side31793_sound⟩
def t31794 : Card gy true := ⟨Group384.side31794,Group384.side31794_sound⟩
def t31795 : Card gy true := ⟨Group384.side31795,Group384.side31795_sound⟩
def t31796 : Card gy true := ⟨Group384.side31796,Group384.side31796_sound⟩
def t31797 : Card gx false := ⟨Group384.side31797,Group384.side31797_sound⟩
def t31798 : Card gy true := ⟨Group384.side31798,Group384.side31798_sound⟩
def t31799 : Card gy true := ⟨Group384.side31799,Group384.side31799_sound⟩
def t31800 : Card gx false := ⟨Group384.side31800,Group384.side31800_sound⟩
def t31801 : Card gy true := ⟨Group384.side31801,Group384.side31801_sound⟩
def t31802 : Card gy true := ⟨Group384.side31802,Group384.side31802_sound⟩
def t31803 : Card gy true := ⟨Group384.side31803,Group384.side31803_sound⟩
def t31804 : Card gy true := ⟨Group384.side31804,Group384.side31804_sound⟩
def t31805 : Card gy true := ⟨Group384.side31805,Group384.side31805_sound⟩
def t31806 : Card gy true := ⟨Group384.side31806,Group384.side31806_sound⟩
def t31807 : Card gy true := ⟨Group384.side31807,Group384.side31807_sound⟩
def t31808 : Card gy true := ⟨Group384.side31808,Group384.side31808_sound⟩
def t31809 : Card gy true := ⟨Group384.side31809,Group384.side31809_sound⟩
def t31810 : Card gy true := ⟨Group384.side31810,Group384.side31810_sound⟩
def t31811 : Card gy true := ⟨Group384.side31811,Group384.side31811_sound⟩
def t31812 : Card gy true := ⟨Group384.side31812,Group384.side31812_sound⟩
def t31813 : Card gy true := ⟨Group384.side31813,Group384.side31813_sound⟩
def t31814 : Card gy true := ⟨Group384.side31814,Group384.side31814_sound⟩
def t31815 : Card gy true := ⟨Group384.side31815,Group384.side31815_sound⟩
def t31816 : Card gy true := ⟨Group384.side31816,Group384.side31816_sound⟩
def t31817 : Card gy true := ⟨Group384.side31817,Group384.side31817_sound⟩
def t31818 : Card gy true := ⟨Group384.side31818,Group384.side31818_sound⟩
def t31819 : Card gy true := ⟨Group384.side31819,Group384.side31819_sound⟩
def t31820 : Card gy true := ⟨Group384.side31820,Group384.side31820_sound⟩
def t31821 : Card gy true := ⟨Group384.side31821,Group384.side31821_sound⟩
def t31822 : Card gy true := ⟨Group384.side31822,Group384.side31822_sound⟩
def t31823 : Card gy true := ⟨Group384.side31823,Group384.side31823_sound⟩
def t31824 : Card gy true := ⟨Group384.side31824,Group384.side31824_sound⟩
def t31825 : Card gy true := ⟨Group384.side31825,Group384.side31825_sound⟩
def t31826 : Card gy true := ⟨Group384.side31826,Group384.side31826_sound⟩
def t31827 : Card gy true := ⟨Group384.side31827,Group384.side31827_sound⟩
def t31828 : Card gy true := ⟨Group384.side31828,Group384.side31828_sound⟩
def t31829 : Card gx false := ⟨Group384.side31829,Group384.side31829_sound⟩
def t31830 : Card gx false := ⟨Group384.side31830,Group384.side31830_sound⟩
def t31831 : Card gy true := ⟨Group384.side31831,Group384.side31831_sound⟩
def t31832 : Card gy true := ⟨Group384.side31832,Group384.side31832_sound⟩
def t31833 : Card gx false := ⟨Group384.side31833,Group384.side31833_sound⟩
def t31834 : Card gy true := ⟨Group384.side31834,Group384.side31834_sound⟩
def t31835 : Card gy true := ⟨Group384.side31835,Group384.side31835_sound⟩
def t31836 : Card gy true := ⟨Group384.side31836,Group384.side31836_sound⟩
def t31837 : Card gy true := ⟨Group384.side31837,Group384.side31837_sound⟩
def t31838 : Card gy true := ⟨Group384.side31838,Group384.side31838_sound⟩
def t31839 : Card gy true := ⟨Group384.side31839,Group384.side31839_sound⟩
def t31840 : Card gy true := ⟨Group384.side31840,Group384.side31840_sound⟩
def t31841 : Card gy true := ⟨Group384.side31841,Group384.side31841_sound⟩
def t31842 : Card gy true := ⟨Group384.side31842,Group384.side31842_sound⟩
def t31843 : Card gy true := ⟨Group384.side31843,Group384.side31843_sound⟩
def t31844 : Card gy true := ⟨Group384.side31844,Group384.side31844_sound⟩
def t31845 : Card gy true := ⟨Group384.side31845,Group384.side31845_sound⟩
def t31846 : Card gy true := ⟨Group384.side31846,Group384.side31846_sound⟩
def t31847 : Card gy true := ⟨Group384.side31847,Group384.side31847_sound⟩
def t31848 : Card gy true := ⟨Group384.side31848,Group384.side31848_sound⟩
def t31849 : Card gy true := ⟨Group384.side31849,Group384.side31849_sound⟩
def t31850 : Card gy true := ⟨Group384.side31850,Group384.side31850_sound⟩
def t31851 : Card gy true := ⟨Group384.side31851,Group384.side31851_sound⟩
def t31852 : Card gy true := ⟨Group384.side31852,Group384.side31852_sound⟩
def t31853 : Card gy true := ⟨Group384.side31853,Group384.side31853_sound⟩
def t31854 : Card gy true := ⟨Group384.side31854,Group384.side31854_sound⟩
def t31855 : Card gy true := ⟨Group384.side31855,Group384.side31855_sound⟩
def t31856 : Card gy true := ⟨Group385.side31856,Group385.side31856_sound⟩
def t31857 : Card gy true := ⟨Group385.side31857,Group385.side31857_sound⟩
def t31858 : Card gy true := ⟨Group385.side31858,Group385.side31858_sound⟩
def t31859 : Card gy true := ⟨Group385.side31859,Group385.side31859_sound⟩
def t31860 : Card gy true := ⟨Group385.side31860,Group385.side31860_sound⟩
def t31861 : Card gy true := ⟨Group385.side31861,Group385.side31861_sound⟩
def t31862 : Card gy true := ⟨Group385.side31862,Group385.side31862_sound⟩
def t31863 : Card gy true := ⟨Group385.side31863,Group385.side31863_sound⟩
def t31864 : Card gy true := ⟨Group385.side31864,Group385.side31864_sound⟩
def t31865 : Card gy true := ⟨Group385.side31865,Group385.side31865_sound⟩
def t31866 : Card gy true := ⟨Group385.side31866,Group385.side31866_sound⟩
def t31867 : Card gy true := ⟨Group385.side31867,Group385.side31867_sound⟩
def t31868 : Card gy true := ⟨Group385.side31868,Group385.side31868_sound⟩
def t31869 : Card gy true := ⟨Group385.side31869,Group385.side31869_sound⟩
def t31870 : Card gy true := ⟨Group385.side31870,Group385.side31870_sound⟩
def t31871 : Card gy true := ⟨Group385.side31871,Group385.side31871_sound⟩
def t31872 : Card gy true := ⟨Group385.side31872,Group385.side31872_sound⟩
def t31873 : Card gy true := ⟨Group385.side31873,Group385.side31873_sound⟩
def t31874 : Card gy true := ⟨Group385.side31874,Group385.side31874_sound⟩
def t31875 : Card gy true := ⟨Group385.side31875,Group385.side31875_sound⟩
def t31876 : Card gy true := ⟨Group385.side31876,Group385.side31876_sound⟩
def t31877 : Card gy true := ⟨Group385.side31877,Group385.side31877_sound⟩
def t31878 : Card gy true := ⟨Group385.side31878,Group385.side31878_sound⟩
def t31879 : Card gy true := ⟨Group385.side31879,Group385.side31879_sound⟩
def t31880 : Card gy true := ⟨Group385.side31880,Group385.side31880_sound⟩
def t31881 : Card gy true := ⟨Group385.side31881,Group385.side31881_sound⟩
def t31882 : Card gy true := ⟨Group385.side31882,Group385.side31882_sound⟩
def t31883 : Card gy true := ⟨Group385.side31883,Group385.side31883_sound⟩
def t31884 : Card gy true := ⟨Group385.side31884,Group385.side31884_sound⟩
def t31885 : Card gy true := ⟨Group385.side31885,Group385.side31885_sound⟩
def t31886 : Card gy true := ⟨Group385.side31886,Group385.side31886_sound⟩
def t31887 : Card gy true := ⟨Group385.side31887,Group385.side31887_sound⟩
def t31888 : Card gy true := ⟨Group385.side31888,Group385.side31888_sound⟩
def t31889 : Card gy true := ⟨Group385.side31889,Group385.side31889_sound⟩
def t31890 : Card gx false := ⟨Group385.side31890,Group385.side31890_sound⟩
def t31891 : Card gy true := ⟨Group385.side31891,Group385.side31891_sound⟩
def t31892 : Card gy true := ⟨Group385.side31892,Group385.side31892_sound⟩
def t31893 : Card gy true := ⟨Group385.side31893,Group385.side31893_sound⟩
def t31894 : Card gy true := ⟨Group385.side31894,Group385.side31894_sound⟩
def t31895 : Card gy true := ⟨Group385.side31895,Group385.side31895_sound⟩
def t31896 : Card gy true := ⟨Group385.side31896,Group385.side31896_sound⟩
def t31897 : Card gy true := ⟨Group385.side31897,Group385.side31897_sound⟩
def t31898 : Card gy true := ⟨Group385.side31898,Group385.side31898_sound⟩
def t31899 : Card gy true := ⟨Group385.side31899,Group385.side31899_sound⟩
def t31900 : Card gy true := ⟨Group385.side31900,Group385.side31900_sound⟩
def t31901 : Card gy true := ⟨Group385.side31901,Group385.side31901_sound⟩
def t31902 : Card gy true := ⟨Group385.side31902,Group385.side31902_sound⟩
def t31903 : Card gy true := ⟨Group385.side31903,Group385.side31903_sound⟩
def t31904 : Card gy true := ⟨Group385.side31904,Group385.side31904_sound⟩
def t31905 : Card gy true := ⟨Group385.side31905,Group385.side31905_sound⟩
def t31906 : Card gy true := ⟨Group385.side31906,Group385.side31906_sound⟩
def t31907 : Card gy true := ⟨Group385.side31907,Group385.side31907_sound⟩
def t31908 : Card gx false := ⟨Group385.side31908,Group385.side31908_sound⟩
def t31909 : Card gy true := ⟨Group385.side31909,Group385.side31909_sound⟩
def t31910 : Card gy true := ⟨Group385.side31910,Group385.side31910_sound⟩
def t31911 : Card gy true := ⟨Group385.side31911,Group385.side31911_sound⟩
def t31912 : Card gy true := ⟨Group385.side31912,Group385.side31912_sound⟩
def t31913 : Card gy true := ⟨Group385.side31913,Group385.side31913_sound⟩
def t31914 : Card gy true := ⟨Group385.side31914,Group385.side31914_sound⟩
def t31915 : Card gy true := ⟨Group385.side31915,Group385.side31915_sound⟩
def t31916 : Card gy true := ⟨Group385.side31916,Group385.side31916_sound⟩
def t31917 : Card gy true := ⟨Group385.side31917,Group385.side31917_sound⟩
def t31918 : Card gy true := ⟨Group385.side31918,Group385.side31918_sound⟩
def t31919 : Card gy true := ⟨Group385.side31919,Group385.side31919_sound⟩
def t31920 : Card gy true := ⟨Group385.side31920,Group385.side31920_sound⟩
def t31921 : Card gy true := ⟨Group385.side31921,Group385.side31921_sound⟩
def t31922 : Card gy true := ⟨Group385.side31922,Group385.side31922_sound⟩
def t31923 : Card gy true := ⟨Group385.side31923,Group385.side31923_sound⟩
def t31924 : Card gy true := ⟨Group385.side31924,Group385.side31924_sound⟩
def t31925 : Card gy true := ⟨Group385.side31925,Group385.side31925_sound⟩
def t31926 : Card gy true := ⟨Group385.side31926,Group385.side31926_sound⟩
def t31927 : Card gy true := ⟨Group385.side31927,Group385.side31927_sound⟩
def t31928 : Card gy true := ⟨Group385.side31928,Group385.side31928_sound⟩
def t31929 : Card gy true := ⟨Group385.side31929,Group385.side31929_sound⟩
def t31930 : Card gy true := ⟨Group385.side31930,Group385.side31930_sound⟩
def t31931 : Card gy true := ⟨Group385.side31931,Group385.side31931_sound⟩
def t31932 : Card gy true := ⟨Group385.side31932,Group385.side31932_sound⟩
def t31933 : Card gy true := ⟨Group385.side31933,Group385.side31933_sound⟩
def t31934 : Card gy true := ⟨Group385.side31934,Group385.side31934_sound⟩
def t31935 : Card gy true := ⟨Group385.side31935,Group385.side31935_sound⟩
def t31936 : Card gy true := ⟨Group385.side31936,Group385.side31936_sound⟩
def t31937 : Card gy true := ⟨Group385.side31937,Group385.side31937_sound⟩
def t31938 : Card gy true := ⟨Group385.side31938,Group385.side31938_sound⟩
def t31939 : Card gy true := ⟨Group385.side31939,Group385.side31939_sound⟩
def t31940 : Card gy true := ⟨Group385.side31940,Group385.side31940_sound⟩
def t31941 : Card gy true := ⟨Group385.side31941,Group385.side31941_sound⟩
def t31942 : Card gy true := ⟨Group385.side31942,Group385.side31942_sound⟩
def t31943 : Card gy true := ⟨Group385.side31943,Group385.side31943_sound⟩
def t31944 : Card gy true := ⟨Group386.side31944,Group386.side31944_sound⟩
def t31945 : Card gy true := ⟨Group386.side31945,Group386.side31945_sound⟩
def t31946 : Card gy true := ⟨Group386.side31946,Group386.side31946_sound⟩
def t31947 : Card gy true := ⟨Group386.side31947,Group386.side31947_sound⟩
def t31948 : Card gy true := ⟨Group386.side31948,Group386.side31948_sound⟩
def t31949 : Card gy true := ⟨Group386.side31949,Group386.side31949_sound⟩
def t31950 : Card gy true := ⟨Group386.side31950,Group386.side31950_sound⟩
def t31951 : Card gy true := ⟨Group386.side31951,Group386.side31951_sound⟩
def t31952 : Card gy true := ⟨Group386.side31952,Group386.side31952_sound⟩
def t31953 : Card gy true := ⟨Group386.side31953,Group386.side31953_sound⟩
def t31954 : Card gy true := ⟨Group386.side31954,Group386.side31954_sound⟩
def t31955 : Card gy true := ⟨Group386.side31955,Group386.side31955_sound⟩
def t31956 : Card gy true := ⟨Group386.side31956,Group386.side31956_sound⟩
def t31957 : Card gy true := ⟨Group386.side31957,Group386.side31957_sound⟩
def t31958 : Card gy true := ⟨Group386.side31958,Group386.side31958_sound⟩
def t31959 : Card gy true := ⟨Group386.side31959,Group386.side31959_sound⟩
def t31960 : Card gy true := ⟨Group386.side31960,Group386.side31960_sound⟩
def t31961 : Card gy true := ⟨Group386.side31961,Group386.side31961_sound⟩
def t31962 : Card gy true := ⟨Group386.side31962,Group386.side31962_sound⟩
def t31963 : Card gy true := ⟨Group386.side31963,Group386.side31963_sound⟩
def t31964 : Card gx false := ⟨Group386.side31964,Group386.side31964_sound⟩
def t31965 : Card gy true := ⟨Group386.side31965,Group386.side31965_sound⟩
def t31966 : Card gx false := ⟨Group386.side31966,Group386.side31966_sound⟩
def t31967 : Card gy true := ⟨Group386.side31967,Group386.side31967_sound⟩
def t31968 : Card gy true := ⟨Group386.side31968,Group386.side31968_sound⟩
def t31969 : Card gy true := ⟨Group386.side31969,Group386.side31969_sound⟩
def t31970 : Card gy true := ⟨Group386.side31970,Group386.side31970_sound⟩
def t31971 : Card gy true := ⟨Group386.side31971,Group386.side31971_sound⟩
def t31972 : Card gy true := ⟨Group386.side31972,Group386.side31972_sound⟩
def t31973 : Card gx false := ⟨Group386.side31973,Group386.side31973_sound⟩
def t31974 : Card gx false := ⟨Group386.side31974,Group386.side31974_sound⟩
def t31975 : Card gy true := ⟨Group386.side31975,Group386.side31975_sound⟩
def t31976 : Card gy true := ⟨Group386.side31976,Group386.side31976_sound⟩
def t31977 : Card gy true := ⟨Group386.side31977,Group386.side31977_sound⟩
def t31978 : Card gy true := ⟨Group386.side31978,Group386.side31978_sound⟩
def t31979 : Card gy true := ⟨Group386.side31979,Group386.side31979_sound⟩
def t31980 : Card gy true := ⟨Group386.side31980,Group386.side31980_sound⟩
def t31981 : Card gy true := ⟨Group386.side31981,Group386.side31981_sound⟩
def t31982 : Card gy true := ⟨Group386.side31982,Group386.side31982_sound⟩
def t31983 : Card gy true := ⟨Group386.side31983,Group386.side31983_sound⟩
def t31984 : Card gy true := ⟨Group386.side31984,Group386.side31984_sound⟩
def t31985 : Card gy true := ⟨Group386.side31985,Group386.side31985_sound⟩
def t31986 : Card gy true := ⟨Group386.side31986,Group386.side31986_sound⟩
def t31987 : Card gy true := ⟨Group386.side31987,Group386.side31987_sound⟩
def t31988 : Card gy true := ⟨Group386.side31988,Group386.side31988_sound⟩
def t31989 : Card gy true := ⟨Group386.side31989,Group386.side31989_sound⟩
def t31990 : Card gy true := ⟨Group386.side31990,Group386.side31990_sound⟩
def t31991 : Card gy true := ⟨Group386.side31991,Group386.side31991_sound⟩
def t31992 : Card gy true := ⟨Group386.side31992,Group386.side31992_sound⟩
def t31993 : Card gy true := ⟨Group386.side31993,Group386.side31993_sound⟩
def t31994 : Card gy true := ⟨Group386.side31994,Group386.side31994_sound⟩
def t31995 : Card gy true := ⟨Group386.side31995,Group386.side31995_sound⟩
def t31996 : Card gy true := ⟨Group386.side31996,Group386.side31996_sound⟩
def t31997 : Card gy true := ⟨Group386.side31997,Group386.side31997_sound⟩
def t31998 : Card gy true := ⟨Group386.side31998,Group386.side31998_sound⟩
def t31999 : Card gy true := ⟨Group386.side31999,Group386.side31999_sound⟩
def t32000 : Card gy true := ⟨Group386.side32000,Group386.side32000_sound⟩
def t32001 : Card gy true := ⟨Group386.side32001,Group386.side32001_sound⟩
def t32002 : Card gx false := ⟨Group386.side32002,Group386.side32002_sound⟩
def t32003 : Card gx false := ⟨Group386.side32003,Group386.side32003_sound⟩
def t32004 : Card gy true := ⟨Group386.side32004,Group386.side32004_sound⟩
def t32005 : Card gy true := ⟨Group386.side32005,Group386.side32005_sound⟩
def t32006 : Card gx false := ⟨Group386.side32006,Group386.side32006_sound⟩
def t32007 : Card gx false := ⟨Group386.side32007,Group386.side32007_sound⟩
def t32008 : Card gy true := ⟨Group386.side32008,Group386.side32008_sound⟩
def t32009 : Card gy true := ⟨Group386.side32009,Group386.side32009_sound⟩
def t32010 : Card gy true := ⟨Group386.side32010,Group386.side32010_sound⟩
def t32011 : Card gy true := ⟨Group386.side32011,Group386.side32011_sound⟩
def t32012 : Card gy true := ⟨Group386.side32012,Group386.side32012_sound⟩
def t32013 : Card gy true := ⟨Group386.side32013,Group386.side32013_sound⟩
def t32014 : Card gx false := ⟨Group386.side32014,Group386.side32014_sound⟩
def t32015 : Card gx false := ⟨Group386.side32015,Group386.side32015_sound⟩
def t32016 : Card gx false := ⟨Group386.side32016,Group386.side32016_sound⟩
def t32017 : Card gx false := ⟨Group386.side32017,Group386.side32017_sound⟩
def t32018 : Card gx false := ⟨Group386.side32018,Group386.side32018_sound⟩
def t32019 : Card gx false := ⟨Group386.side32019,Group386.side32019_sound⟩
def t32020 : Card gy true := ⟨Group386.side32020,Group386.side32020_sound⟩
def t32021 : Card gy true := ⟨Group386.side32021,Group386.side32021_sound⟩
def t32022 : Card gy true := ⟨Group386.side32022,Group386.side32022_sound⟩
def t32023 : Card gy true := ⟨Group386.side32023,Group386.side32023_sound⟩
def t32024 : Card gy true := ⟨Group386.side32024,Group386.side32024_sound⟩
def t32025 : Card gy true := ⟨Group386.side32025,Group386.side32025_sound⟩
def t32026 : Card gy true := ⟨Group387.side32026,Group387.side32026_sound⟩
def t32027 : Card gy true := ⟨Group387.side32027,Group387.side32027_sound⟩
def t32028 : Card gy true := ⟨Group387.side32028,Group387.side32028_sound⟩
def t32029 : Card gy true := ⟨Group387.side32029,Group387.side32029_sound⟩
def t32030 : Card gy true := ⟨Group387.side32030,Group387.side32030_sound⟩
def t32031 : Card gy true := ⟨Group387.side32031,Group387.side32031_sound⟩
def t32032 : Card gy true := ⟨Group387.side32032,Group387.side32032_sound⟩
def t32033 : Card gy true := ⟨Group387.side32033,Group387.side32033_sound⟩
def t32034 : Card gy true := ⟨Group387.side32034,Group387.side32034_sound⟩
def t32035 : Card gy true := ⟨Group387.side32035,Group387.side32035_sound⟩
def t32036 : Card gy true := ⟨Group387.side32036,Group387.side32036_sound⟩
def t32037 : Card gy true := ⟨Group387.side32037,Group387.side32037_sound⟩
def t32038 : Card gy true := ⟨Group387.side32038,Group387.side32038_sound⟩
def t32039 : Card gy true := ⟨Group387.side32039,Group387.side32039_sound⟩
def t32040 : Card gx false := ⟨Group387.side32040,Group387.side32040_sound⟩
def t32041 : Card gx false := ⟨Group387.side32041,Group387.side32041_sound⟩
def t32042 : Card gx false := ⟨Group387.side32042,Group387.side32042_sound⟩
def t32043 : Card gx false := ⟨Group387.side32043,Group387.side32043_sound⟩
def t32044 : Card gy true := ⟨Group387.side32044,Group387.side32044_sound⟩
def t32045 : Card gy true := ⟨Group387.side32045,Group387.side32045_sound⟩
def t32046 : Card gy true := ⟨Group387.side32046,Group387.side32046_sound⟩
def t32047 : Card gx false := ⟨Group387.side32047,Group387.side32047_sound⟩
def t32048 : Card gx false := ⟨Group387.side32048,Group387.side32048_sound⟩
def t32049 : Card gy true := ⟨Group387.side32049,Group387.side32049_sound⟩
def t32050 : Card gy true := ⟨Group387.side32050,Group387.side32050_sound⟩
def t32051 : Card gy true := ⟨Group387.side32051,Group387.side32051_sound⟩
def t32052 : Card gy true := ⟨Group387.side32052,Group387.side32052_sound⟩
def t32053 : Card gy true := ⟨Group387.side32053,Group387.side32053_sound⟩
def t32054 : Card gy true := ⟨Group387.side32054,Group387.side32054_sound⟩
def t32055 : Card gy true := ⟨Group387.side32055,Group387.side32055_sound⟩
def t32056 : Card gy true := ⟨Group387.side32056,Group387.side32056_sound⟩
def t32057 : Card gy true := ⟨Group387.side32057,Group387.side32057_sound⟩
def t32058 : Card gy true := ⟨Group387.side32058,Group387.side32058_sound⟩
def t32059 : Card gy true := ⟨Group387.side32059,Group387.side32059_sound⟩
def t32060 : Card gy true := ⟨Group387.side32060,Group387.side32060_sound⟩
def t32061 : Card gy true := ⟨Group387.side32061,Group387.side32061_sound⟩
def t32062 : Card gy true := ⟨Group387.side32062,Group387.side32062_sound⟩
def t32063 : Card gy true := ⟨Group387.side32063,Group387.side32063_sound⟩
def t32064 : Card gy true := ⟨Group387.side32064,Group387.side32064_sound⟩
def t32065 : Card gx false := ⟨Group387.side32065,Group387.side32065_sound⟩
def t32066 : Card gx false := ⟨Group387.side32066,Group387.side32066_sound⟩
def t32067 : Card gy true := ⟨Group387.side32067,Group387.side32067_sound⟩
def t32068 : Card gx false := ⟨Group387.side32068,Group387.side32068_sound⟩
def t32069 : Card gx false := ⟨Group387.side32069,Group387.side32069_sound⟩
def t32070 : Card gx false := ⟨Group387.side32070,Group387.side32070_sound⟩
def t32071 : Card gx false := ⟨Group387.side32071,Group387.side32071_sound⟩
def t32072 : Card gy true := ⟨Group387.side32072,Group387.side32072_sound⟩
def t32073 : Card gy true := ⟨Group387.side32073,Group387.side32073_sound⟩
def t32074 : Card gx false := ⟨Group387.side32074,Group387.side32074_sound⟩
def t32075 : Card gx false := ⟨Group387.side32075,Group387.side32075_sound⟩
def t32076 : Card gx false := ⟨Group387.side32076,Group387.side32076_sound⟩
def t32077 : Card gx false := ⟨Group387.side32077,Group387.side32077_sound⟩
def t32078 : Card gy true := ⟨Group387.side32078,Group387.side32078_sound⟩
def t32079 : Card gy true := ⟨Group387.side32079,Group387.side32079_sound⟩
def t32080 : Card gy true := ⟨Group387.side32080,Group387.side32080_sound⟩
def t32081 : Card gy true := ⟨Group387.side32081,Group387.side32081_sound⟩
def t32082 : Card gy true := ⟨Group387.side32082,Group387.side32082_sound⟩
def t32083 : Card gy true := ⟨Group387.side32083,Group387.side32083_sound⟩
def t32084 : Card gy true := ⟨Group387.side32084,Group387.side32084_sound⟩
def t32085 : Card gy true := ⟨Group387.side32085,Group387.side32085_sound⟩
def t32086 : Card gy true := ⟨Group387.side32086,Group387.side32086_sound⟩
def t32087 : Card gy true := ⟨Group387.side32087,Group387.side32087_sound⟩
def t32088 : Card gy true := ⟨Group387.side32088,Group387.side32088_sound⟩
def t32089 : Card gy true := ⟨Group387.side32089,Group387.side32089_sound⟩
def t32090 : Card gy true := ⟨Group387.side32090,Group387.side32090_sound⟩
def t32091 : Card gy true := ⟨Group387.side32091,Group387.side32091_sound⟩
def t32092 : Card gy true := ⟨Group387.side32092,Group387.side32092_sound⟩
def t32093 : Card gy true := ⟨Group387.side32093,Group387.side32093_sound⟩
def t32094 : Card gy true := ⟨Group387.side32094,Group387.side32094_sound⟩
def t32095 : Card gy true := ⟨Group387.side32095,Group387.side32095_sound⟩
def t32096 : Card gy true := ⟨Group387.side32096,Group387.side32096_sound⟩
def t32097 : Card gy true := ⟨Group387.side32097,Group387.side32097_sound⟩
def t32098 : Card gy true := ⟨Group387.side32098,Group387.side32098_sound⟩
def t32099 : Card gy true := ⟨Group387.side32099,Group387.side32099_sound⟩
def t32100 : Card gy true := ⟨Group387.side32100,Group387.side32100_sound⟩
def t32101 : Card gy true := ⟨Group387.side32101,Group387.side32101_sound⟩
def t32102 : Card gy true := ⟨Group387.side32102,Group387.side32102_sound⟩
def t32103 : Card gy true := ⟨Group387.side32103,Group387.side32103_sound⟩
def t32104 : Card gy true := ⟨Group387.side32104,Group387.side32104_sound⟩
def t32105 : Card gy true := ⟨Group387.side32105,Group387.side32105_sound⟩
def t32106 : Card gx false := ⟨Group387.side32106,Group387.side32106_sound⟩
def t32107 : Card gx false := ⟨Group387.side32107,Group387.side32107_sound⟩
def t32108 : Card gx false := ⟨Group387.side32108,Group387.side32108_sound⟩
def t32109 : Card gx false := ⟨Group387.side32109,Group387.side32109_sound⟩
def t32110 : Card gx false := ⟨Group387.side32110,Group387.side32110_sound⟩
def t32111 : Card gx false := ⟨Group387.side32111,Group387.side32111_sound⟩
def t32112 : Card gx false := ⟨Group387.side32112,Group387.side32112_sound⟩
def t32113 : Card gx false := ⟨Group387.side32113,Group387.side32113_sound⟩
def t32114 : Card gx false := ⟨Group387.side32114,Group387.side32114_sound⟩
def t32115 : Card gx false := ⟨Group387.side32115,Group387.side32115_sound⟩
def t32116 : Card gx false := ⟨Group387.side32116,Group387.side32116_sound⟩
def t32117 : Card gy true := ⟨Group387.side32117,Group387.side32117_sound⟩
def t32118 : Card gx false := ⟨Group387.side32118,Group387.side32118_sound⟩
def t32119 : Card gx false := ⟨Group387.side32119,Group387.side32119_sound⟩
def t32120 : Card gx false := ⟨Group387.side32120,Group387.side32120_sound⟩
def t32121 : Card gx false := ⟨Group387.side32121,Group387.side32121_sound⟩
def t32122 : Card gx false := ⟨Group387.side32122,Group387.side32122_sound⟩
def t32123 : Card gx false := ⟨Group387.side32123,Group387.side32123_sound⟩
def t32124 : Card gx false := ⟨Group387.side32124,Group387.side32124_sound⟩
def t32125 : Card gx false := ⟨Group387.side32125,Group387.side32125_sound⟩
def t32126 : Card gx false := ⟨Group387.side32126,Group387.side32126_sound⟩
def t32127 : Card gx false := ⟨Group387.side32127,Group387.side32127_sound⟩
def t32128 : Card gx false := ⟨Group387.side32128,Group387.side32128_sound⟩
def t32129 : Card gx false := ⟨Group387.side32129,Group387.side32129_sound⟩
def t32130 : Card gx false := ⟨Group387.side32130,Group387.side32130_sound⟩
def t32131 : Card gx false := ⟨Group387.side32131,Group387.side32131_sound⟩
def t32132 : Card gx false := ⟨Group387.side32132,Group387.side32132_sound⟩
def t32133 : Card gx false := ⟨Group387.side32133,Group387.side32133_sound⟩
def t32134 : Card gx false := ⟨Group387.side32134,Group387.side32134_sound⟩
def t32135 : Card gx false := ⟨Group387.side32135,Group387.side32135_sound⟩
def t32136 : Card gx false := ⟨Group387.side32136,Group387.side32136_sound⟩
def t32137 : Card gx false := ⟨Group387.side32137,Group387.side32137_sound⟩
def t32138 : Card gx false := ⟨Group387.side32138,Group387.side32138_sound⟩
def t32139 : Card gx false := ⟨Group387.side32139,Group387.side32139_sound⟩
def t32140 : Card gx false := ⟨Group387.side32140,Group387.side32140_sound⟩
def t32141 : Card gx false := ⟨Group387.side32141,Group387.side32141_sound⟩
def t32142 : Card gx false := ⟨Group387.side32142,Group387.side32142_sound⟩
def t32143 : Card gx false := ⟨Group387.side32143,Group387.side32143_sound⟩
def t32144 : Card gx false := ⟨Group387.side32144,Group387.side32144_sound⟩
def t32145 : Card gy true := ⟨Group387.side32145,Group387.side32145_sound⟩
def t32146 : Card gx false := ⟨Group387.side32146,Group387.side32146_sound⟩
def t32147 : Card gx false := ⟨Group388.side32147,Group388.side32147_sound⟩
def t32148 : Card gx false := ⟨Group388.side32148,Group388.side32148_sound⟩
def t32149 : Card gx false := ⟨Group388.side32149,Group388.side32149_sound⟩
def t32150 : Card gx false := ⟨Group388.side32150,Group388.side32150_sound⟩
def t32151 : Card gx false := ⟨Group388.side32151,Group388.side32151_sound⟩
def t32152 : Card gx false := ⟨Group388.side32152,Group388.side32152_sound⟩
def t32153 : Card gy true := ⟨Group388.side32153,Group388.side32153_sound⟩
def t32154 : Card gx false := ⟨Group388.side32154,Group388.side32154_sound⟩
def t32155 : Card gx false := ⟨Group388.side32155,Group388.side32155_sound⟩
def t32156 : Card gx false := ⟨Group388.side32156,Group388.side32156_sound⟩
def t32157 : Card gx false := ⟨Group388.side32157,Group388.side32157_sound⟩
def t32158 : Card gx false := ⟨Group388.side32158,Group388.side32158_sound⟩
def t32159 : Card gx false := ⟨Group388.side32159,Group388.side32159_sound⟩
def t32160 : Card gy true := ⟨Group388.side32160,Group388.side32160_sound⟩
def t32161 : Card gx false := ⟨Group388.side32161,Group388.side32161_sound⟩
def t32162 : Card gx false := ⟨Group388.side32162,Group388.side32162_sound⟩
def t32163 : Card gy true := ⟨Group388.side32163,Group388.side32163_sound⟩
def t32164 : Card gx false := ⟨Group388.side32164,Group388.side32164_sound⟩
def t32165 : Card gx false := ⟨Group388.side32165,Group388.side32165_sound⟩
def t32166 : Card gx false := ⟨Group388.side32166,Group388.side32166_sound⟩
def t32167 : Card gx false := ⟨Group388.side32167,Group388.side32167_sound⟩
def t32168 : Card gx false := ⟨Group388.side32168,Group388.side32168_sound⟩
def t32169 : Card gx false := ⟨Group388.side32169,Group388.side32169_sound⟩
def t32170 : Card gx false := ⟨Group388.side32170,Group388.side32170_sound⟩
def t32171 : Card gx false := ⟨Group388.side32171,Group388.side32171_sound⟩
def t32172 : Card gx false := ⟨Group388.side32172,Group388.side32172_sound⟩
def t32173 : Card gx false := ⟨Group388.side32173,Group388.side32173_sound⟩
def t32174 : Card gx false := ⟨Group388.side32174,Group388.side32174_sound⟩
def t32175 : Card gx false := ⟨Group388.side32175,Group388.side32175_sound⟩
def t32176 : Card gx false := ⟨Group388.side32176,Group388.side32176_sound⟩
def t32177 : Card gx false := ⟨Group388.side32177,Group388.side32177_sound⟩
def t32178 : Card gx false := ⟨Group388.side32178,Group388.side32178_sound⟩
def t32179 : Card gx false := ⟨Group388.side32179,Group388.side32179_sound⟩
def t32180 : Card gx false := ⟨Group388.side32180,Group388.side32180_sound⟩
def t32181 : Card gx false := ⟨Group388.side32181,Group388.side32181_sound⟩
def t32182 : Card gx false := ⟨Group388.side32182,Group388.side32182_sound⟩
def t32183 : Card gx false := ⟨Group388.side32183,Group388.side32183_sound⟩
def t32184 : Card gx false := ⟨Group388.side32184,Group388.side32184_sound⟩
def t32185 : Card gx false := ⟨Group388.side32185,Group388.side32185_sound⟩
def t32186 : Card gx false := ⟨Group388.side32186,Group388.side32186_sound⟩
def t32187 : Card gx false := ⟨Group388.side32187,Group388.side32187_sound⟩
def t32188 : Card gx false := ⟨Group388.side32188,Group388.side32188_sound⟩
def t32189 : Card gx false := ⟨Group388.side32189,Group388.side32189_sound⟩
def t32190 : Card gx false := ⟨Group388.side32190,Group388.side32190_sound⟩
def t32191 : Card gx false := ⟨Group388.side32191,Group388.side32191_sound⟩
def t32192 : Card gy true := ⟨Group388.side32192,Group388.side32192_sound⟩
def t32193 : Card gx false := ⟨Group388.side32193,Group388.side32193_sound⟩
def t32194 : Card gy true := ⟨Group388.side32194,Group388.side32194_sound⟩
def t32195 : Card gx false := ⟨Group388.side32195,Group388.side32195_sound⟩
def t32196 : Card gx false := ⟨Group388.side32196,Group388.side32196_sound⟩
def t32197 : Card gy true := ⟨Group388.side32197,Group388.side32197_sound⟩
def t32198 : Card gx false := ⟨Group388.side32198,Group388.side32198_sound⟩
def t32199 : Card gx false := ⟨Group388.side32199,Group388.side32199_sound⟩
def t32200 : Card gx false := ⟨Group388.side32200,Group388.side32200_sound⟩
def t32201 : Card gx false := ⟨Group388.side32201,Group388.side32201_sound⟩
def t32202 : Card gx false := ⟨Group388.side32202,Group388.side32202_sound⟩
def t32203 : Card gx false := ⟨Group388.side32203,Group388.side32203_sound⟩
def t32204 : Card gx false := ⟨Group388.side32204,Group388.side32204_sound⟩
def t32205 : Card gx false := ⟨Group388.side32205,Group388.side32205_sound⟩
def t32206 : Card gx false := ⟨Group388.side32206,Group388.side32206_sound⟩
def t32207 : Card gx false := ⟨Group388.side32207,Group388.side32207_sound⟩
def t32208 : Card gx false := ⟨Group388.side32208,Group388.side32208_sound⟩
def t32209 : Card gx false := ⟨Group388.side32209,Group388.side32209_sound⟩
def t32210 : Card gx false := ⟨Group388.side32210,Group388.side32210_sound⟩
def t32211 : Card gx false := ⟨Group388.side32211,Group388.side32211_sound⟩
def t32212 : Card gx false := ⟨Group388.side32212,Group388.side32212_sound⟩
def t32213 : Card gx false := ⟨Group388.side32213,Group388.side32213_sound⟩
def t32214 : Card gx false := ⟨Group388.side32214,Group388.side32214_sound⟩
def t32215 : Card gx false := ⟨Group388.side32215,Group388.side32215_sound⟩
def t32216 : Card gx false := ⟨Group388.side32216,Group388.side32216_sound⟩
def t32217 : Card gx false := ⟨Group388.side32217,Group388.side32217_sound⟩
def t32218 : Card gx false := ⟨Group388.side32218,Group388.side32218_sound⟩
def t32219 : Card gx false := ⟨Group388.side32219,Group388.side32219_sound⟩
def t32220 : Card gx false := ⟨Group388.side32220,Group388.side32220_sound⟩
def t32221 : Card gx false := ⟨Group388.side32221,Group388.side32221_sound⟩
def t32222 : Card gx false := ⟨Group388.side32222,Group388.side32222_sound⟩
def t32223 : Card gx false := ⟨Group388.side32223,Group388.side32223_sound⟩
def t32224 : Card gx false := ⟨Group388.side32224,Group388.side32224_sound⟩
def t32225 : Card gx false := ⟨Group388.side32225,Group388.side32225_sound⟩
def t32226 : Card gx false := ⟨Group388.side32226,Group388.side32226_sound⟩
def t32227 : Card gx false := ⟨Group388.side32227,Group388.side32227_sound⟩
def t32228 : Card gx false := ⟨Group388.side32228,Group388.side32228_sound⟩
def t32229 : Card gx false := ⟨Group388.side32229,Group388.side32229_sound⟩
def t32230 : Card gx false := ⟨Group388.side32230,Group388.side32230_sound⟩
def t32231 : Card gx false := ⟨Group388.side32231,Group388.side32231_sound⟩
def t32232 : Card gx false := ⟨Group388.side32232,Group388.side32232_sound⟩
def t32233 : Card gx false := ⟨Group388.side32233,Group388.side32233_sound⟩
def t32234 : Card gx false := ⟨Group388.side32234,Group388.side32234_sound⟩
def t32235 : Card gx false := ⟨Group388.side32235,Group388.side32235_sound⟩
def t32236 : Card gx false := ⟨Group388.side32236,Group388.side32236_sound⟩
def t32237 : Card gx false := ⟨Group388.side32237,Group388.side32237_sound⟩
def t32238 : Card gx false := ⟨Group388.side32238,Group388.side32238_sound⟩
def t32239 : Card gx false := ⟨Group389.side32239,Group389.side32239_sound⟩
def t32240 : Card gx false := ⟨Group389.side32240,Group389.side32240_sound⟩
def t32241 : Card gx false := ⟨Group389.side32241,Group389.side32241_sound⟩
def t32242 : Card gx false := ⟨Group389.side32242,Group389.side32242_sound⟩
def t32243 : Card gx false := ⟨Group389.side32243,Group389.side32243_sound⟩
def t32244 : Card gx false := ⟨Group389.side32244,Group389.side32244_sound⟩
def t32245 : Card gx false := ⟨Group389.side32245,Group389.side32245_sound⟩
def t32246 : Card gx false := ⟨Group389.side32246,Group389.side32246_sound⟩
def t32247 : Card gx false := ⟨Group389.side32247,Group389.side32247_sound⟩
def t32248 : Card gx false := ⟨Group389.side32248,Group389.side32248_sound⟩
def t32249 : Card gx false := ⟨Group389.side32249,Group389.side32249_sound⟩
def t32250 : Card gx false := ⟨Group389.side32250,Group389.side32250_sound⟩
def t32251 : Card gx false := ⟨Group389.side32251,Group389.side32251_sound⟩
def t32252 : Card gx false := ⟨Group389.side32252,Group389.side32252_sound⟩
def t32253 : Card gy true := ⟨Group389.side32253,Group389.side32253_sound⟩
def t32254 : Card gx false := ⟨Group389.side32254,Group389.side32254_sound⟩
def t32255 : Card gx false := ⟨Group389.side32255,Group389.side32255_sound⟩
def t32256 : Card gx false := ⟨Group389.side32256,Group389.side32256_sound⟩
def t32257 : Card gx false := ⟨Group389.side32257,Group389.side32257_sound⟩
def t32258 : Card gx false := ⟨Group389.side32258,Group389.side32258_sound⟩
def t32259 : Card gx false := ⟨Group389.side32259,Group389.side32259_sound⟩
def t32260 : Card gx false := ⟨Group389.side32260,Group389.side32260_sound⟩
def t32261 : Card gx false := ⟨Group389.side32261,Group389.side32261_sound⟩
def t32262 : Card gx false := ⟨Group389.side32262,Group389.side32262_sound⟩
def t32263 : Card gx false := ⟨Group389.side32263,Group389.side32263_sound⟩
def t32264 : Card gx false := ⟨Group389.side32264,Group389.side32264_sound⟩
def t32265 : Card gx false := ⟨Group389.side32265,Group389.side32265_sound⟩
def t32266 : Card gx false := ⟨Group389.side32266,Group389.side32266_sound⟩
def t32267 : Card gx false := ⟨Group389.side32267,Group389.side32267_sound⟩
def t32268 : Card gx false := ⟨Group389.side32268,Group389.side32268_sound⟩
def t32269 : Card gx false := ⟨Group389.side32269,Group389.side32269_sound⟩
def t32270 : Card gx false := ⟨Group389.side32270,Group389.side32270_sound⟩
def t32271 : Card gy true := ⟨Group389.side32271,Group389.side32271_sound⟩
def t32272 : Card gx false := ⟨Group389.side32272,Group389.side32272_sound⟩
def t32273 : Card gx false := ⟨Group389.side32273,Group389.side32273_sound⟩
def t32274 : Card gx false := ⟨Group389.side32274,Group389.side32274_sound⟩
def t32275 : Card gx false := ⟨Group389.side32275,Group389.side32275_sound⟩
def t32276 : Card gx false := ⟨Group389.side32276,Group389.side32276_sound⟩
def t32277 : Card gx false := ⟨Group389.side32277,Group389.side32277_sound⟩
def t32278 : Card gx false := ⟨Group389.side32278,Group389.side32278_sound⟩
def t32279 : Card gx false := ⟨Group389.side32279,Group389.side32279_sound⟩
def t32280 : Card gx false := ⟨Group389.side32280,Group389.side32280_sound⟩
def t32281 : Card gx false := ⟨Group389.side32281,Group389.side32281_sound⟩
def t32282 : Card gx false := ⟨Group389.side32282,Group389.side32282_sound⟩
def t32283 : Card gx false := ⟨Group389.side32283,Group389.side32283_sound⟩
def t32284 : Card gx false := ⟨Group389.side32284,Group389.side32284_sound⟩
def t32285 : Card gx false := ⟨Group389.side32285,Group389.side32285_sound⟩
def t32286 : Card gx false := ⟨Group389.side32286,Group389.side32286_sound⟩
def t32287 : Card gx false := ⟨Group389.side32287,Group389.side32287_sound⟩
def t32288 : Card gx false := ⟨Group389.side32288,Group389.side32288_sound⟩
def t32289 : Card gx false := ⟨Group389.side32289,Group389.side32289_sound⟩
def t32290 : Card gx false := ⟨Group389.side32290,Group389.side32290_sound⟩
def t32291 : Card gx false := ⟨Group389.side32291,Group389.side32291_sound⟩
def t32292 : Card gx false := ⟨Group389.side32292,Group389.side32292_sound⟩
def t32293 : Card gx false := ⟨Group389.side32293,Group389.side32293_sound⟩
def t32294 : Card gx false := ⟨Group389.side32294,Group389.side32294_sound⟩
def t32295 : Card gx false := ⟨Group389.side32295,Group389.side32295_sound⟩
def t32296 : Card gx false := ⟨Group389.side32296,Group389.side32296_sound⟩
def t32297 : Card gx false := ⟨Group389.side32297,Group389.side32297_sound⟩
def t32298 : Card gx false := ⟨Group389.side32298,Group389.side32298_sound⟩
def t32299 : Card gx false := ⟨Group389.side32299,Group389.side32299_sound⟩
def t32300 : Card gx false := ⟨Group389.side32300,Group389.side32300_sound⟩
def t32301 : Card gx false := ⟨Group389.side32301,Group389.side32301_sound⟩
def t32302 : Card gx false := ⟨Group389.side32302,Group389.side32302_sound⟩
def t32303 : Card gx false := ⟨Group389.side32303,Group389.side32303_sound⟩
def t32304 : Card gx false := ⟨Group389.side32304,Group389.side32304_sound⟩
def t32305 : Card gx false := ⟨Group389.side32305,Group389.side32305_sound⟩
def t32306 : Card gx false := ⟨Group389.side32306,Group389.side32306_sound⟩
def t32307 : Card gx false := ⟨Group389.side32307,Group389.side32307_sound⟩
def t32308 : Card gx false := ⟨Group389.side32308,Group389.side32308_sound⟩
def t32309 : Card gx false := ⟨Group389.side32309,Group389.side32309_sound⟩
def t32310 : Card gx false := ⟨Group389.side32310,Group389.side32310_sound⟩
def t32311 : Card gx false := ⟨Group389.side32311,Group389.side32311_sound⟩
def t32312 : Card gx false := ⟨Group389.side32312,Group389.side32312_sound⟩
def t32313 : Card gx false := ⟨Group389.side32313,Group389.side32313_sound⟩
def t32314 : Card gx false := ⟨Group389.side32314,Group389.side32314_sound⟩
def t32315 : Card gx false := ⟨Group389.side32315,Group389.side32315_sound⟩
def t32316 : Card gx false := ⟨Group389.side32316,Group389.side32316_sound⟩
def t32317 : Card gx false := ⟨Group389.side32317,Group389.side32317_sound⟩
def t32318 : Card gx false := ⟨Group389.side32318,Group389.side32318_sound⟩
def t32319 : Card gx false := ⟨Group389.side32319,Group389.side32319_sound⟩
def t32320 : Card gx false := ⟨Group389.side32320,Group389.side32320_sound⟩
def t32321 : Card gx false := ⟨Group389.side32321,Group389.side32321_sound⟩
def t32322 : Card gx false := ⟨Group389.side32322,Group389.side32322_sound⟩
def t32323 : Card gx false := ⟨Group389.side32323,Group389.side32323_sound⟩
def t32324 : Card gx false := ⟨Group389.side32324,Group389.side32324_sound⟩
def t32325 : Card gx false := ⟨Group389.side32325,Group389.side32325_sound⟩
def t32326 : Card gx false := ⟨Group389.side32326,Group389.side32326_sound⟩
def t32327 : Card gx false := ⟨Group389.side32327,Group389.side32327_sound⟩
def t32328 : Card gy true := ⟨Group389.side32328,Group389.side32328_sound⟩
def t32329 : Card gy true := ⟨Group389.side32329,Group389.side32329_sound⟩
def t32330 : Card gx false := ⟨Group390.side32330,Group390.side32330_sound⟩
def t32331 : Card gx false := ⟨Group390.side32331,Group390.side32331_sound⟩
def t32332 : Card gx false := ⟨Group390.side32332,Group390.side32332_sound⟩
def t32333 : Card gx false := ⟨Group390.side32333,Group390.side32333_sound⟩
def t32334 : Card gx false := ⟨Group390.side32334,Group390.side32334_sound⟩
def t32335 : Card gx false := ⟨Group390.side32335,Group390.side32335_sound⟩
def t32336 : Card gy true := ⟨Group390.side32336,Group390.side32336_sound⟩
def t32337 : Card gy true := ⟨Group390.side32337,Group390.side32337_sound⟩
def t32338 : Card gx false := ⟨Group390.side32338,Group390.side32338_sound⟩
def t32339 : Card gx false := ⟨Group390.side32339,Group390.side32339_sound⟩
def t32340 : Card gx false := ⟨Group390.side32340,Group390.side32340_sound⟩
def t32341 : Card gx false := ⟨Group390.side32341,Group390.side32341_sound⟩
def t32342 : Card gx false := ⟨Group390.side32342,Group390.side32342_sound⟩
def t32343 : Card gx false := ⟨Group390.side32343,Group390.side32343_sound⟩
def t32344 : Card gx false := ⟨Group390.side32344,Group390.side32344_sound⟩
def t32345 : Card gx false := ⟨Group390.side32345,Group390.side32345_sound⟩
def t32346 : Card gx false := ⟨Group390.side32346,Group390.side32346_sound⟩
def t32347 : Card gx false := ⟨Group390.side32347,Group390.side32347_sound⟩
def t32348 : Card gx false := ⟨Group390.side32348,Group390.side32348_sound⟩
def t32349 : Card gx false := ⟨Group390.side32349,Group390.side32349_sound⟩
def t32350 : Card gx false := ⟨Group390.side32350,Group390.side32350_sound⟩
def t32351 : Card gx false := ⟨Group390.side32351,Group390.side32351_sound⟩
def t32352 : Card gx false := ⟨Group390.side32352,Group390.side32352_sound⟩
def t32353 : Card gx false := ⟨Group390.side32353,Group390.side32353_sound⟩
def t32354 : Card gx false := ⟨Group390.side32354,Group390.side32354_sound⟩
def t32355 : Card gx false := ⟨Group390.side32355,Group390.side32355_sound⟩
def t32356 : Card gx false := ⟨Group390.side32356,Group390.side32356_sound⟩
def t32357 : Card gx false := ⟨Group390.side32357,Group390.side32357_sound⟩
def t32358 : Card gx false := ⟨Group390.side32358,Group390.side32358_sound⟩
def t32359 : Card gx false := ⟨Group390.side32359,Group390.side32359_sound⟩
def t32360 : Card gx false := ⟨Group390.side32360,Group390.side32360_sound⟩
def t32361 : Card gx false := ⟨Group390.side32361,Group390.side32361_sound⟩
def t32362 : Card gx false := ⟨Group390.side32362,Group390.side32362_sound⟩
def t32363 : Card gx false := ⟨Group390.side32363,Group390.side32363_sound⟩
def t32364 : Card gx false := ⟨Group390.side32364,Group390.side32364_sound⟩
def t32365 : Card gy true := ⟨Group390.side32365,Group390.side32365_sound⟩
def t32366 : Card gy true := ⟨Group390.side32366,Group390.side32366_sound⟩
def t32367 : Card gx false := ⟨Group390.side32367,Group390.side32367_sound⟩
def t32368 : Card gx false := ⟨Group390.side32368,Group390.side32368_sound⟩
def t32369 : Card gy true := ⟨Group390.side32369,Group390.side32369_sound⟩
def t32370 : Card gy true := ⟨Group390.side32370,Group390.side32370_sound⟩
def t32371 : Card gx false := ⟨Group390.side32371,Group390.side32371_sound⟩
def t32372 : Card gx false := ⟨Group390.side32372,Group390.side32372_sound⟩
def t32373 : Card gx false := ⟨Group390.side32373,Group390.side32373_sound⟩
def t32374 : Card gx false := ⟨Group390.side32374,Group390.side32374_sound⟩
def t32375 : Card gx false := ⟨Group390.side32375,Group390.side32375_sound⟩
def t32376 : Card gx false := ⟨Group390.side32376,Group390.side32376_sound⟩
def t32377 : Card gy true := ⟨Group390.side32377,Group390.side32377_sound⟩
def t32378 : Card gy true := ⟨Group390.side32378,Group390.side32378_sound⟩
def t32379 : Card gy true := ⟨Group390.side32379,Group390.side32379_sound⟩
def t32380 : Card gy true := ⟨Group390.side32380,Group390.side32380_sound⟩
def t32381 : Card gy true := ⟨Group390.side32381,Group390.side32381_sound⟩
def t32382 : Card gy true := ⟨Group390.side32382,Group390.side32382_sound⟩
def t32383 : Card gx false := ⟨Group390.side32383,Group390.side32383_sound⟩
def t32384 : Card gx false := ⟨Group390.side32384,Group390.side32384_sound⟩
def t32385 : Card gx false := ⟨Group390.side32385,Group390.side32385_sound⟩
def t32386 : Card gx false := ⟨Group390.side32386,Group390.side32386_sound⟩
def t32387 : Card gx false := ⟨Group390.side32387,Group390.side32387_sound⟩
def t32388 : Card gx false := ⟨Group390.side32388,Group390.side32388_sound⟩
def t32389 : Card gx false := ⟨Group390.side32389,Group390.side32389_sound⟩
def t32390 : Card gx false := ⟨Group390.side32390,Group390.side32390_sound⟩
def t32391 : Card gx false := ⟨Group390.side32391,Group390.side32391_sound⟩
def t32392 : Card gx false := ⟨Group390.side32392,Group390.side32392_sound⟩
def t32393 : Card gx false := ⟨Group390.side32393,Group390.side32393_sound⟩
def t32394 : Card gx false := ⟨Group390.side32394,Group390.side32394_sound⟩
def t32395 : Card gx false := ⟨Group390.side32395,Group390.side32395_sound⟩
def t32396 : Card gx false := ⟨Group390.side32396,Group390.side32396_sound⟩
def t32397 : Card gx false := ⟨Group390.side32397,Group390.side32397_sound⟩
def t32398 : Card gx false := ⟨Group390.side32398,Group390.side32398_sound⟩
def t32399 : Card gx false := ⟨Group390.side32399,Group390.side32399_sound⟩
def t32400 : Card gx false := ⟨Group390.side32400,Group390.side32400_sound⟩
def t32401 : Card gx false := ⟨Group390.side32401,Group390.side32401_sound⟩
def t32402 : Card gx false := ⟨Group390.side32402,Group390.side32402_sound⟩
def t32403 : Card gy true := ⟨Group390.side32403,Group390.side32403_sound⟩
def t32404 : Card gy true := ⟨Group390.side32404,Group390.side32404_sound⟩
def t32405 : Card gy true := ⟨Group390.side32405,Group390.side32405_sound⟩
def t32406 : Card gy true := ⟨Group390.side32406,Group390.side32406_sound⟩
def t32407 : Card gx false := ⟨Group390.side32407,Group390.side32407_sound⟩
def t32408 : Card gx false := ⟨Group390.side32408,Group390.side32408_sound⟩
def t32409 : Card gx false := ⟨Group390.side32409,Group390.side32409_sound⟩
def t32410 : Card gy true := ⟨Group390.side32410,Group390.side32410_sound⟩
def t32411 : Card gy true := ⟨Group390.side32411,Group390.side32411_sound⟩
def t32412 : Card gx false := ⟨Group390.side32412,Group390.side32412_sound⟩
def t32413 : Card gx false := ⟨Group391.side32413,Group391.side32413_sound⟩
def t32414 : Card gx false := ⟨Group391.side32414,Group391.side32414_sound⟩
def t32415 : Card gx false := ⟨Group391.side32415,Group391.side32415_sound⟩
def t32416 : Card gx false := ⟨Group391.side32416,Group391.side32416_sound⟩
def t32417 : Card gx false := ⟨Group391.side32417,Group391.side32417_sound⟩
def t32418 : Card gx false := ⟨Group391.side32418,Group391.side32418_sound⟩
def t32419 : Card gx false := ⟨Group391.side32419,Group391.side32419_sound⟩
def t32420 : Card gx false := ⟨Group391.side32420,Group391.side32420_sound⟩
def t32421 : Card gx false := ⟨Group391.side32421,Group391.side32421_sound⟩
def t32422 : Card gx false := ⟨Group391.side32422,Group391.side32422_sound⟩
def t32423 : Card gx false := ⟨Group391.side32423,Group391.side32423_sound⟩
def t32424 : Card gx false := ⟨Group391.side32424,Group391.side32424_sound⟩
def t32425 : Card gx false := ⟨Group391.side32425,Group391.side32425_sound⟩
def t32426 : Card gx false := ⟨Group391.side32426,Group391.side32426_sound⟩
def t32427 : Card gx false := ⟨Group391.side32427,Group391.side32427_sound⟩
def t32428 : Card gy true := ⟨Group391.side32428,Group391.side32428_sound⟩
def t32429 : Card gy true := ⟨Group391.side32429,Group391.side32429_sound⟩
def t32430 : Card gx false := ⟨Group391.side32430,Group391.side32430_sound⟩
def t32431 : Card gy true := ⟨Group391.side32431,Group391.side32431_sound⟩
def t32432 : Card gy true := ⟨Group391.side32432,Group391.side32432_sound⟩
def t32433 : Card gy true := ⟨Group391.side32433,Group391.side32433_sound⟩
def t32434 : Card gy true := ⟨Group391.side32434,Group391.side32434_sound⟩
def t32435 : Card gx false := ⟨Group391.side32435,Group391.side32435_sound⟩
def t32436 : Card gx false := ⟨Group391.side32436,Group391.side32436_sound⟩
def t32437 : Card gy true := ⟨Group391.side32437,Group391.side32437_sound⟩
def t32438 : Card gy true := ⟨Group391.side32438,Group391.side32438_sound⟩
def t32439 : Card gy true := ⟨Group391.side32439,Group391.side32439_sound⟩
def t32440 : Card gy true := ⟨Group391.side32440,Group391.side32440_sound⟩
def t32441 : Card gx false := ⟨Group391.side32441,Group391.side32441_sound⟩
def t32442 : Card gx false := ⟨Group391.side32442,Group391.side32442_sound⟩
def t32443 : Card gx false := ⟨Group391.side32443,Group391.side32443_sound⟩
def t32444 : Card gx false := ⟨Group391.side32444,Group391.side32444_sound⟩
def t32445 : Card gx false := ⟨Group391.side32445,Group391.side32445_sound⟩
def t32446 : Card gx false := ⟨Group391.side32446,Group391.side32446_sound⟩
def t32447 : Card gx false := ⟨Group391.side32447,Group391.side32447_sound⟩
def t32448 : Card gx false := ⟨Group391.side32448,Group391.side32448_sound⟩
def t32449 : Card gx false := ⟨Group391.side32449,Group391.side32449_sound⟩
def t32450 : Card gx false := ⟨Group391.side32450,Group391.side32450_sound⟩
def t32451 : Card gx false := ⟨Group391.side32451,Group391.side32451_sound⟩
def t32452 : Card gx false := ⟨Group391.side32452,Group391.side32452_sound⟩
def t32453 : Card gx false := ⟨Group391.side32453,Group391.side32453_sound⟩
def t32454 : Card gx false := ⟨Group391.side32454,Group391.side32454_sound⟩
def t32455 : Card gx false := ⟨Group391.side32455,Group391.side32455_sound⟩
def t32456 : Card gx false := ⟨Group391.side32456,Group391.side32456_sound⟩
def t32457 : Card gx false := ⟨Group391.side32457,Group391.side32457_sound⟩
def t32458 : Card gx false := ⟨Group391.side32458,Group391.side32458_sound⟩
def t32459 : Card gx false := ⟨Group391.side32459,Group391.side32459_sound⟩
def t32460 : Card gx false := ⟨Group391.side32460,Group391.side32460_sound⟩
def t32461 : Card gx false := ⟨Group391.side32461,Group391.side32461_sound⟩
def t32462 : Card gx false := ⟨Group391.side32462,Group391.side32462_sound⟩
def t32463 : Card gx false := ⟨Group391.side32463,Group391.side32463_sound⟩
def t32464 : Card gx false := ⟨Group391.side32464,Group391.side32464_sound⟩
def t32465 : Card gx false := ⟨Group391.side32465,Group391.side32465_sound⟩
def t32466 : Card gx false := ⟨Group391.side32466,Group391.side32466_sound⟩
def t32467 : Card gx false := ⟨Group391.side32467,Group391.side32467_sound⟩
def t32468 : Card gx false := ⟨Group391.side32468,Group391.side32468_sound⟩
def t32469 : Card gy true := ⟨Group391.side32469,Group391.side32469_sound⟩
def t32470 : Card gx false := ⟨Group391.side32470,Group391.side32470_sound⟩
def t32471 : Card gx false := ⟨Group391.side32471,Group391.side32471_sound⟩
def t32472 : Card gy true := ⟨Group391.side32472,Group391.side32472_sound⟩
def t32473 : Card gy true := ⟨Group391.side32473,Group391.side32473_sound⟩
def t32474 : Card gy true := ⟨Group391.side32474,Group391.side32474_sound⟩
def t32475 : Card gy true := ⟨Group391.side32475,Group391.side32475_sound⟩
def t32476 : Card gy true := ⟨Group391.side32476,Group391.side32476_sound⟩
def t32477 : Card gy true := ⟨Group391.side32477,Group391.side32477_sound⟩
def t32478 : Card gx false := ⟨Group391.side32478,Group391.side32478_sound⟩
def t32479 : Card gy true := ⟨Group391.side32479,Group391.side32479_sound⟩
def t32480 : Card gx false := ⟨Group391.side32480,Group391.side32480_sound⟩
def t32481 : Card gx false := ⟨Group391.side32481,Group391.side32481_sound⟩
def t32482 : Card gx false := ⟨Group391.side32482,Group391.side32482_sound⟩
def t32483 : Card gx false := ⟨Group391.side32483,Group391.side32483_sound⟩
def t32484 : Card gx false := ⟨Group391.side32484,Group391.side32484_sound⟩
def t32485 : Card gy true := ⟨Group391.side32485,Group391.side32485_sound⟩
def t32486 : Card gx false := ⟨Group391.side32486,Group391.side32486_sound⟩
def t32487 : Card gx false := ⟨Group391.side32487,Group391.side32487_sound⟩
def t32488 : Card gx false := ⟨Group391.side32488,Group391.side32488_sound⟩
def t32489 : Card gx false := ⟨Group391.side32489,Group391.side32489_sound⟩
def t32490 : Card gy true := ⟨Group391.side32490,Group391.side32490_sound⟩
def t32491 : Card gy true := ⟨Group391.side32491,Group391.side32491_sound⟩
def t32492 : Card gy true := ⟨Group391.side32492,Group391.side32492_sound⟩
def t32493 : Card gy true := ⟨Group391.side32493,Group391.side32493_sound⟩
def t32494 : Card gx false := ⟨Group391.side32494,Group391.side32494_sound⟩
def t32495 : Card gy true := ⟨Group391.side32495,Group391.side32495_sound⟩
def t32496 : Card gx false := ⟨Group391.side32496,Group391.side32496_sound⟩
def t32497 : Card gx false := ⟨Group391.side32497,Group391.side32497_sound⟩
def t32498 : Card gy true := ⟨Group391.side32498,Group391.side32498_sound⟩
def t32499 : Card gy true := ⟨Group391.side32499,Group391.side32499_sound⟩
def t32500 : Card gx false := ⟨Group391.side32500,Group391.side32500_sound⟩
def t32501 : Card gx false := ⟨Group391.side32501,Group391.side32501_sound⟩
def t32502 : Card gy true := ⟨Group391.side32502,Group391.side32502_sound⟩
def t32503 : Card gx false := ⟨Group391.side32503,Group391.side32503_sound⟩
def t32504 : Card gy true := ⟨Group391.side32504,Group391.side32504_sound⟩
def t32505 : Card gy true := ⟨Group391.side32505,Group391.side32505_sound⟩
def t32506 : Card gx false := ⟨Group391.side32506,Group391.side32506_sound⟩
def t32507 : Card gy true := ⟨Group391.side32507,Group391.side32507_sound⟩
def t32508 : Card gy true := ⟨Group391.side32508,Group391.side32508_sound⟩
def t32509 : Card gy true := ⟨Group391.side32509,Group391.side32509_sound⟩
def t32510 : Card gy true := ⟨Group391.side32510,Group391.side32510_sound⟩
def t32511 : Card gy true := ⟨Group391.side32511,Group391.side32511_sound⟩
def t32512 : Card gy true := ⟨Group391.side32512,Group391.side32512_sound⟩
def t32513 : Card gy true := ⟨Group391.side32513,Group391.side32513_sound⟩
def t32514 : Card gy true := ⟨Group391.side32514,Group391.side32514_sound⟩
def t32515 : Card gy true := ⟨Group391.side32515,Group391.side32515_sound⟩
def t32516 : Card gx false := ⟨Group391.side32516,Group391.side32516_sound⟩
def t32517 : Card gx false := ⟨Group391.side32517,Group391.side32517_sound⟩
def t32518 : Card gy true := ⟨Group391.side32518,Group391.side32518_sound⟩
def t32519 : Card gy true := ⟨Group391.side32519,Group391.side32519_sound⟩
def t32520 : Card gy true := ⟨Group391.side32520,Group391.side32520_sound⟩
def t32521 : Card gx false := ⟨Group391.side32521,Group391.side32521_sound⟩
def t32522 : Card gx false := ⟨Group391.side32522,Group391.side32522_sound⟩
def t32523 : Card gx false := ⟨Group391.side32523,Group391.side32523_sound⟩
def t32524 : Card gx false := ⟨Group391.side32524,Group391.side32524_sound⟩
def t32525 : Card gy true := ⟨Group391.side32525,Group391.side32525_sound⟩
def t32526 : Card gy true := ⟨Group391.side32526,Group391.side32526_sound⟩
def t32527 : Card gy true := ⟨Group391.side32527,Group391.side32527_sound⟩
def t32528 : Card gy true := ⟨Group391.side32528,Group391.side32528_sound⟩
def t32529 : Card gx false := ⟨Group391.side32529,Group391.side32529_sound⟩
def t32530 : Card gx false := ⟨Group391.side32530,Group391.side32530_sound⟩
def t32531 : Card gx false := ⟨Group391.side32531,Group391.side32531_sound⟩
def t32532 : Card gx false := ⟨Group391.side32532,Group391.side32532_sound⟩
def t32533 : Card gx false := ⟨Group391.side32533,Group391.side32533_sound⟩
def t32534 : Card gx false := ⟨Group391.side32534,Group391.side32534_sound⟩
def t32535 : Card gx false := ⟨Group391.side32535,Group391.side32535_sound⟩
def t32536 : Card gx false := ⟨Group391.side32536,Group391.side32536_sound⟩
def t32537 : Card gx false := ⟨Group391.side32537,Group391.side32537_sound⟩
def t32538 : Card gx false := ⟨Group391.side32538,Group391.side32538_sound⟩
def t32539 : Card gy true := ⟨Group391.side32539,Group391.side32539_sound⟩
def t32540 : Card gy true := ⟨Group391.side32540,Group391.side32540_sound⟩
def t32541 : Card gy true := ⟨Group391.side32541,Group391.side32541_sound⟩
def t32542 : Card gy true := ⟨Group391.side32542,Group391.side32542_sound⟩
def t32543 : Card gy true := ⟨Group391.side32543,Group391.side32543_sound⟩
def t32544 : Card gy true := ⟨Group391.side32544,Group391.side32544_sound⟩
def t32545 : Card gy true := ⟨Group391.side32545,Group391.side32545_sound⟩
def t32546 : Card gy true := ⟨Group391.side32546,Group391.side32546_sound⟩
def t32547 : Card gx false := ⟨Group391.side32547,Group391.side32547_sound⟩
def t32548 : Card gx false := ⟨Group391.side32548,Group391.side32548_sound⟩
def t32549 : Card gy true := ⟨Group391.side32549,Group391.side32549_sound⟩
def t32550 : Card gy true := ⟨Group391.side32550,Group391.side32550_sound⟩
def t32551 : Card gy true := ⟨Group391.side32551,Group391.side32551_sound⟩
def t32552 : Card gy true := ⟨Group391.side32552,Group391.side32552_sound⟩
def t32553 : Card gy true := ⟨Group391.side32553,Group391.side32553_sound⟩
def t32554 : Card gy true := ⟨Group391.side32554,Group391.side32554_sound⟩
def t32555 : Card gy true := ⟨Group391.side32555,Group391.side32555_sound⟩
def t32556 : Card gy true := ⟨Group391.side32556,Group391.side32556_sound⟩
def t32557 : Card gy true := ⟨Group391.side32557,Group391.side32557_sound⟩
def t32558 : Card gy true := ⟨Group391.side32558,Group391.side32558_sound⟩
def t32559 : Card gy true := ⟨Group391.side32559,Group391.side32559_sound⟩
def t32560 : Card gy true := ⟨Group391.side32560,Group391.side32560_sound⟩
def t32561 : Card gy true := ⟨Group391.side32561,Group391.side32561_sound⟩
def t32562 : Card gy true := ⟨Group391.side32562,Group391.side32562_sound⟩
def t32563 : Card gy true := ⟨Group391.side32563,Group391.side32563_sound⟩
def t32564 : Card gy true := ⟨Group391.side32564,Group391.side32564_sound⟩
def t32565 : Card gx false := ⟨Group391.side32565,Group391.side32565_sound⟩
def t32566 : Card gx false := ⟨Group391.side32566,Group391.side32566_sound⟩
def t32567 : Card gx false := ⟨Group391.side32567,Group391.side32567_sound⟩
def t32568 : Card gx false := ⟨Group391.side32568,Group391.side32568_sound⟩
def t32569 : Card gx false := ⟨Group391.side32569,Group391.side32569_sound⟩
def t32570 : Card gx false := ⟨Group391.side32570,Group391.side32570_sound⟩
def t32571 : Card gx false := ⟨Group391.side32571,Group391.side32571_sound⟩
def t32572 : Card gx false := ⟨Group391.side32572,Group391.side32572_sound⟩
def t32573 : Card gx false := ⟨Group391.side32573,Group391.side32573_sound⟩
def t32574 : Card gy true := ⟨Group391.side32574,Group391.side32574_sound⟩
def t32575 : Card gy true := ⟨Group391.side32575,Group391.side32575_sound⟩
def t32576 : Card gx false := ⟨Group391.side32576,Group391.side32576_sound⟩
def t32577 : Card gx false := ⟨Group391.side32577,Group391.side32577_sound⟩
def t32578 : Card gx false := ⟨Group391.side32578,Group391.side32578_sound⟩
def t32579 : Card gy true := ⟨Group391.side32579,Group391.side32579_sound⟩
def t32580 : Card gy true := ⟨Group391.side32580,Group391.side32580_sound⟩
def t32581 : Card gy true := ⟨Group392.side32581,Group392.side32581_sound⟩
def t32582 : Card gy true := ⟨Group392.side32582,Group392.side32582_sound⟩
def t32583 : Card gx false := ⟨Group392.side32583,Group392.side32583_sound⟩
def t32584 : Card gx false := ⟨Group392.side32584,Group392.side32584_sound⟩
def t32585 : Card gx false := ⟨Group392.side32585,Group392.side32585_sound⟩
def t32586 : Card gx false := ⟨Group392.side32586,Group392.side32586_sound⟩
def t32587 : Card gy true := ⟨Group392.side32587,Group392.side32587_sound⟩
def t32588 : Card gy true := ⟨Group392.side32588,Group392.side32588_sound⟩
def t32589 : Card gy true := ⟨Group392.side32589,Group392.side32589_sound⟩
def t32590 : Card gy true := ⟨Group392.side32590,Group392.side32590_sound⟩
def t32591 : Card gy true := ⟨Group392.side32591,Group392.side32591_sound⟩
def t32592 : Card gy true := ⟨Group392.side32592,Group392.side32592_sound⟩
def t32593 : Card gy true := ⟨Group392.side32593,Group392.side32593_sound⟩
def t32594 : Card gy true := ⟨Group392.side32594,Group392.side32594_sound⟩
def t32595 : Card gy true := ⟨Group392.side32595,Group392.side32595_sound⟩
def t32596 : Card gy true := ⟨Group392.side32596,Group392.side32596_sound⟩
def t32597 : Card gx false := ⟨Group392.side32597,Group392.side32597_sound⟩
def t32598 : Card gx false := ⟨Group392.side32598,Group392.side32598_sound⟩
def t32599 : Card gx false := ⟨Group392.side32599,Group392.side32599_sound⟩
def t32600 : Card gx false := ⟨Group392.side32600,Group392.side32600_sound⟩
def t32601 : Card gx false := ⟨Group392.side32601,Group392.side32601_sound⟩
def t32602 : Card gx false := ⟨Group392.side32602,Group392.side32602_sound⟩
def t32603 : Card gx false := ⟨Group392.side32603,Group392.side32603_sound⟩
def t32604 : Card gx false := ⟨Group392.side32604,Group392.side32604_sound⟩
def t32605 : Card gy true := ⟨Group392.side32605,Group392.side32605_sound⟩
def t32606 : Card gy true := ⟨Group392.side32606,Group392.side32606_sound⟩
def t32607 : Card gx false := ⟨Group392.side32607,Group392.side32607_sound⟩
def t32608 : Card gx false := ⟨Group392.side32608,Group392.side32608_sound⟩
def t32609 : Card gx false := ⟨Group392.side32609,Group392.side32609_sound⟩
def t32610 : Card gx false := ⟨Group392.side32610,Group392.side32610_sound⟩
def t32611 : Card gx false := ⟨Group392.side32611,Group392.side32611_sound⟩
def t32612 : Card gx false := ⟨Group392.side32612,Group392.side32612_sound⟩
def t32613 : Card gx false := ⟨Group392.side32613,Group392.side32613_sound⟩
def t32614 : Card gx false := ⟨Group392.side32614,Group392.side32614_sound⟩
def t32615 : Card gx false := ⟨Group392.side32615,Group392.side32615_sound⟩
def t32616 : Card gx false := ⟨Group392.side32616,Group392.side32616_sound⟩
def t32617 : Card gx false := ⟨Group392.side32617,Group392.side32617_sound⟩
def t32618 : Card gx false := ⟨Group392.side32618,Group392.side32618_sound⟩
def t32619 : Card gx false := ⟨Group392.side32619,Group392.side32619_sound⟩
def t32620 : Card gx false := ⟨Group392.side32620,Group392.side32620_sound⟩
def t32621 : Card gx false := ⟨Group392.side32621,Group392.side32621_sound⟩
def t32622 : Card gx false := ⟨Group392.side32622,Group392.side32622_sound⟩
def t32623 : Card gy true := ⟨Group392.side32623,Group392.side32623_sound⟩
def t32624 : Card gx false := ⟨Group392.side32624,Group392.side32624_sound⟩
def t32625 : Card gy true := ⟨Group392.side32625,Group392.side32625_sound⟩
def t32626 : Card gx false := ⟨Group392.side32626,Group392.side32626_sound⟩
def t32627 : Card gx false := ⟨Group392.side32627,Group392.side32627_sound⟩
def t32628 : Card gy true := ⟨Group392.side32628,Group392.side32628_sound⟩
def t32629 : Card gy true := ⟨Group392.side32629,Group392.side32629_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t31471 t31472)
(.stop 63 t31473 t31472))
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t31474 t31475)
(.stop 63 t31474 t31476))
(.right false 125000000000000000000000000
(.stop 63 t31477 t31475)
(.left true 255000000000000000000000000
(.stop 63 t31481 t31476)
(.right false 187500000000000000000000000
(.stop 63 t31478 t31479)
(.stop 95 t31478 t31480))))))
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t31471 t31482)
(.stop 63 t31473 t31482))
(.left false 125000000000000000000000000
(.stop 63 t31471 t31483)
(.right true 255000000000000000000000000
(.stop 63 t31473 t31487)
(.left false 187500000000000000000000000
(.stop 63 t31484 t31485)
(.stop 95 t31486 t31485)))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31491 t31482)
(.right true 255000000000000000000000000
(.stop 63 t31488 t31490)
(.stop 95 t31488 t31489)))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31491 t31487)
(.stop 95 t31488 t31487))
(.left true 255000000000000000000000000
(.stop 127 t31491 t31485)
(.left false 312500000000000000000000000
(.stop 95 t31492 t31485)
(.right false 437500000000000000000000000
(.stop 95 t31493 t31494)
(.stop 95 t31493 t31495))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t31481 t31490)
(.stop 95 t31481 t31489))
(.right true 255000000000000000000000000
(.stop 127 t31478 t31490)
(.right false 312500000000000000000000000
(.stop 95 t31478 t31496)
(.left false 437500000000000000000000000
(.stop 95 t31497 t31498)
(.stop 95 t31499 t31498)))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t31481 t31487)
(.left true 148750000000000000000000000
(.stop 63 t31503 t31485)
(.stop 95 t31502 t31485)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31478 t31501)
(.stop 95 t31478 t31500))
(.left false 437500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t31497 t31494)
(.stop 95 t31497 t31495))
(.right false 437500000000000000000000000
(.stop 95 t31499 t31494)
(.stop 159 t31499 t31495)))))))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t31471 t31505)
(.stop 95 t31471 t31504))
(.right true 255000000000000000000000000
(.stop 63 t31473 t31505)
(.left false 187500000000000000000000000
(.stop 95 t31484 t31504)
(.left true 255000000000000000000000000
(.stop 95 t31509 t31504)
(.right false 562500000000000000000000000
(.stop 63 t31506 t31507)
(.stop 95 t31506 t31508))))))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t31471 t31515)
(.left false 62500000000000000000000000
(.stop 95 t31510 t31511)
(.right false 687500000000000000000000000
(.stop 63 t31512 t31513)
(.stop 95 t31512 t31514))))
(.right true 255000000000000000000000000
(.stop 95 t31473 t31515)
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31484 t31513)
(.left true 255000000000000000000000000
(.stop 95 t31517 t31514)
(.stop 95 t31516 t31514)))
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31509 t31513)
(.stop 95 t31509 t31514))
(.right false 687500000000000000000000000
(.stop 95 t31506 t31513)
(.left false 218750000000000000000000000
(.stop 95 t31518 t31514)
(.stop 127 t31519 t31514))))))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31491 t31505)
(.right true 148750000000000000000000000
(.stop 63 t31488 t31526)
(.stop 95 t31488 t31525)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31524 t31504)
(.left false 312500000000000000000000000
(.stop 95 t31522 t31504)
(.stop 95 t31523 t31504)))
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31492 t31507)
(.stop 95 t31492 t31508))
(.right false 562500000000000000000000000
(.stop 95 t31493 t31507)
(.right true 318750000000000000000000000
(.stop 95 t31493 t31521)
(.stop 127 t31493 t31520))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31491 t31515)
(.right true 148750000000000000000000000
(.stop 63 t31488 t31538)
(.stop 95 t31488 t31537)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31524 t31511)
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31522 t31513)
(.stop 95 t31522 t31514))
(.right false 687500000000000000000000000
(.stop 95 t31523 t31513)
(.stop 95 t31523 t31514))))
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31492 t31528)
(.stop 127 t31492 t31527))
(.right true 318750000000000000000000000
(.stop 95 t31492 t31532)
(.left false 281250000000000000000000000
(.stop 127 t31529 t31530)
(.stop 127 t31531 t31530))))
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31493 t31528)
(.left true 318750000000000000000000000
(.stop 95 t31534 t31527)
(.stop 127 t31533 t31527)))
(.right true 318750000000000000000000000
(.stop 95 t31493 t31532)
(.left true 318750000000000000000000000
(.stop 127 t31534 t31530)
(.left false 343750000000000000000000000
(.stop 127 t31535 t31530)
(.stop 127 t31536 t31530)))))))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31481 t31505)
(.right true 148750000000000000000000000
(.stop 63 t31478 t31526)
(.stop 95 t31478 t31525)))
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31481 t31538)
(.stop 63 t31481 t31537))
(.right true 148750000000000000000000000
(.stop 63 t31478 t31538)
(.stop 127 t31478 t31537))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31503 t31504)
(.right false 562500000000000000000000000
(.stop 95 t31502 t31507)
(.stop 95 t31502 t31508)))
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31497 t31540)
(.stop 127 t31497 t31539))
(.right true 318750000000000000000000000
(.stop 95 t31497 t31521)
(.stop 159 t31497 t31520)))
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31499 t31540)
(.stop 127 t31499 t31539))
(.right true 318750000000000000000000000
(.stop 127 t31499 t31521)
(.left true 318750000000000000000000000
(.stop 127 t31542 t31520)
(.stop 127 t31541 t31520))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31503 t31511)
(.right false 687500000000000000000000000
(.stop 127 t31502 t31513)
(.left false 437500000000000000000000000
(.stop 95 t31545 t31514)
(.stop 95 t31546 t31514))))
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31497 t31528)
(.left true 318750000000000000000000000
(.stop 127 t31544 t31527)
(.stop 159 t31543 t31527)))
(.right true 318750000000000000000000000
(.stop 127 t31497 t31532)
(.left true 318750000000000000000000000
(.stop 127 t31544 t31530)
(.stop 159 t31543 t31530))))
(.right true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t31499 t31528)
(.stop 127 t31499 t31532))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31542 t31527)
(.stop 127 t31541 t31527))
(.left true 318750000000000000000000000
(.stop 127 t31542 t31530)
(.stop 159 t31541 t31530))))))))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t31471 t31551)
(.left false 62500000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t31510 t31547)
(.stop 95 t31510 t31548))
(.right false 812500000000000000000000000
(.stop 95 t31512 t31547)
(.left true 255000000000000000000000000
(.stop 95 t31550 t31548)
(.stop 95 t31549 t31548)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t31473 t31563)
(.stop 63 t31473 t31562))
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31517 t31547)
(.left false 156250000000000000000000000
(.stop 95 t31552 t31547)
(.stop 95 t31553 t31547)))
(.left true 255000000000000000000000000
(.stop 127 t31517 t31548)
(.left false 156250000000000000000000000
(.stop 127 t31552 t31548)
(.right true 318750000000000000000000000
(.stop 95 t31553 t31555)
(.stop 95 t31553 t31554)))))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t31547)
(.stop 95 t31560 t31547))
(.left true 148750000000000000000000000
(.stop 95 t31561 t31548)
(.stop 95 t31560 t31548)))
(.right false 812500000000000000000000000
(.left false 218750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31518 t31557)
(.stop 95 t31518 t31556))
(.right true 318750000000000000000000000
(.stop 95 t31519 t31557)
(.stop 127 t31519 t31556)))
(.left false 218750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31518 t31555)
(.right false 843750000000000000000000000
(.stop 95 t31518 t31558)
(.stop 127 t31518 t31559)))
(.right true 318750000000000000000000000
(.stop 95 t31519 t31555)
(.right false 843750000000000000000000000
(.stop 127 t31519 t31558)
(.stop 127 t31519 t31559)))))))))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t31471 t31572)
(.left false 62500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31510 t31564)
(.stop 95 t31510 t31565))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31550 t31564)
(.right true 318750000000000000000000000
(.stop 63 t31549 t31567)
(.stop 95 t31549 t31566)))
(.left true 255000000000000000000000000
(.stop 127 t31550 t31565)
(.right true 318750000000000000000000000
(.stop 63 t31549 t31571)
(.left false 93750000000000000000000000
(.stop 95 t31568 t31569)
(.stop 95 t31570 t31569)))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t31473 t31584)
(.stop 95 t31473 t31583))
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31576 t31564)
(.stop 95 t31575 t31564))
(.left false 156250000000000000000000000
(.right true 318750000000000000000000000
(.stop 63 t31552 t31567)
(.stop 95 t31552 t31566))
(.right true 318750000000000000000000000
(.stop 95 t31553 t31567)
(.right false 906250000000000000000000000
(.stop 95 t31553 t31573)
(.stop 95 t31553 t31574)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31576 t31565)
(.stop 127 t31575 t31565))
(.left false 156250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31552 t31571)
(.stop 159 t31552 t31569))
(.right true 318750000000000000000000000
(.stop 95 t31553 t31571)
(.right false 968750000000000000000000000
(.stop 127 t31553 t31577)
(.stop 127 t31553 t31578))))))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t31564)
(.stop 127 t31560 t31564))
(.left true 148750000000000000000000000
(.stop 95 t31561 t31565)
(.right true 318750000000000000000000000
(.stop 95 t31560 t31571)
(.stop 95 t31560 t31569))))
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31506 t31567)
(.left false 218750000000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t31518 t31573)
(.stop 159 t31518 t31574))
(.right false 906250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31580 t31573)
(.stop 127 t31579 t31573))
(.left true 318750000000000000000000000
(.stop 95 t31580 t31574)
(.stop 127 t31579 t31574)))))
(.right true 318750000000000000000000000
(.stop 95 t31506 t31571)
(.left false 218750000000000000000000000
(.right false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31582 t31577)
(.stop 127 t31581 t31577))
(.left true 318750000000000000000000000
(.stop 95 t31582 t31578)
(.stop 127 t31581 t31578)))
(.right false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31580 t31577)
(.stop 127 t31579 t31577))
(.left true 318750000000000000000000000
(.stop 127 t31580 t31578)
(.stop 159 t31579 t31578)))))))))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31474 t31563)
(.left true 255000000000000000000000000
(.stop 63 t31491 t31562)
(.stop 95 t31488 t31562)))
(.right true 148750000000000000000000000
(.stop 63 t31474 t31584)
(.left true 255000000000000000000000000
(.stop 63 t31491 t31583)
(.stop 95 t31488 t31583))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31524 t31547)
(.stop 95 t31524 t31548))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31522 t31547)
(.stop 95 t31522 t31548))
(.right false 812500000000000000000000000
(.stop 95 t31523 t31547)
(.stop 95 t31523 t31548))))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31492 t31557)
(.left false 281250000000000000000000000
(.right false 781250000000000000000000000
(.stop 127 t31529 t31585)
(.stop 127 t31529 t31586))
(.left true 318750000000000000000000000
(.stop 127 t31588 t31556)
(.stop 159 t31587 t31556))))
(.right true 318750000000000000000000000
(.stop 95 t31492 t31555)
(.left false 281250000000000000000000000
(.right false 843750000000000000000000000
(.stop 159 t31529 t31558)
(.left true 318750000000000000000000000
(.stop 95 t31590 t31559)
(.stop 127 t31589 t31559)))
(.left true 318750000000000000000000000
(.stop 127 t31588 t31554)
(.right false 843750000000000000000000000
(.stop 127 t31587 t31558)
(.stop 127 t31587 t31559))))))
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31493 t31557)
(.left true 318750000000000000000000000
(.stop 159 t31534 t31556)
(.left false 343750000000000000000000000
(.stop 159 t31535 t31556)
(.stop 127 t31536 t31556))))
(.right true 318750000000000000000000000
(.stop 127 t31493 t31555)
(.left true 318750000000000000000000000
(.stop 191 t31534 t31554)
(.left false 343750000000000000000000000
(.stop 159 t31535 t31554)
(.stop 159 t31536 t31554)))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t31593 t31564)
(.stop 95 t31594 t31564))
(.left false 312500000000000000000000000
(.stop 95 t31593 t31565)
(.stop 95 t31594 t31565)))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31522 t31564)
(.right true 318750000000000000000000000
(.stop 95 t31522 t31571)
(.stop 95 t31522 t31569)))
(.right false 937500000000000000000000000
(.stop 127 t31523 t31564)
(.stop 127 t31523 t31565))))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31492 t31567)
(.left false 281250000000000000000000000
(.right false 906250000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31590 t31573)
(.stop 127 t31589 t31573))
(.left true 318750000000000000000000000
(.stop 127 t31590 t31574)
(.stop 159 t31589 t31574)))
(.left true 318750000000000000000000000
(.stop 127 t31588 t31566)
(.right false 906250000000000000000000000
(.stop 159 t31587 t31573)
(.stop 159 t31587 t31574)))))
(.right true 318750000000000000000000000
(.stop 95 t31492 t31571)
(.left false 281250000000000000000000000
(.right false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31590 t31577)
(.stop 159 t31589 t31577))
(.left true 318750000000000000000000000
(.stop 127 t31590 t31578)
(.stop 159 t31589 t31578)))
(.left true 318750000000000000000000000
(.stop 127 t31588 t31569)
(.right false 968750000000000000000000000
(.stop 159 t31587 t31577)
(.stop 159 t31587 t31578))))))
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31493 t31567)
(.left true 318750000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t31591 t31566)
(.stop 127 t31592 t31566))
(.left false 343750000000000000000000000
(.stop 191 t31535 t31566)
(.stop 159 t31536 t31566))))
(.right true 318750000000000000000000000
(.stop 127 t31493 t31571)
(.left true 318750000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t31591 t31569)
(.stop 127 t31592 t31569))
(.left false 343750000000000000000000000
(.stop 191 t31535 t31569)
(.stop 159 t31536 t31569)))))))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31481 t31563)
(.stop 95 t31481 t31562))
(.right true 148750000000000000000000000
(.stop 63 t31478 t31563)
(.stop 127 t31478 t31562)))
(.left true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31481 t31584)
(.stop 95 t31481 t31583))
(.right true 148750000000000000000000000
(.stop 63 t31478 t31584)
(.stop 127 t31478 t31583))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31503 t31547)
(.stop 95 t31503 t31548))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31545 t31547)
(.stop 95 t31545 t31548))
(.right false 812500000000000000000000000
(.stop 95 t31546 t31547)
(.stop 95 t31546 t31548))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31503 t31564)
(.left true 79687500000000000000000000
(.stop 95 t31598 t31565)
(.stop 95 t31597 t31565)))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t31545 t31564)
(.stop 95 t31546 t31564))
(.left false 437500000000000000000000000
(.stop 95 t31545 t31565)
(.stop 95 t31546 t31565)))))
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31497 t31557)
(.stop 127 t31497 t31555))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31544 t31556)
(.stop 191 t31543 t31556))
(.left true 318750000000000000000000000
(.stop 127 t31544 t31554)
(.left false 406250000000000000000000000
(.stop 127 t31595 t31554)
(.stop 127 t31596 t31554)))))
(.right true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31499 t31557)
(.stop 127 t31499 t31555))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31542 t31556)
(.stop 127 t31542 t31554))
(.right false 812500000000000000000000000
(.stop 159 t31541 t31556)
(.stop 159 t31541 t31554)))))
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31497 t31567)
(.stop 127 t31497 t31571))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31544 t31566)
(.stop 255 t31543 t31566))
(.left true 318750000000000000000000000
(.stop 127 t31544 t31569)
(.stop 191 t31543 t31569))))
(.right true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31499 t31567)
(.stop 127 t31499 t31571))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31542 t31566)
(.stop 127 t31542 t31569))
(.right false 937500000000000000000000000
(.stop 127 t31541 t31566)
(.stop 127 t31541 t31569))))))))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t31600 t31475)
(.stop 95 t31599 t31475))
(.left true 255000000000000000000000000
(.stop 63 t31600 t31476)
(.right false 187500000000000000000000000
(.stop 95 t31599 t31479)
(.right true 255000000000000000000000000
(.stop 95 t31599 t31604)
(.left false 562500000000000000000000000
(.stop 63 t31601 t31602)
(.stop 95 t31603 t31602))))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31610 t31475)
(.right false 62500000000000000000000000
(.stop 95 t31605 t31606)
(.left false 687500000000000000000000000
(.stop 63 t31607 t31608)
(.stop 95 t31609 t31608))))
(.left true 255000000000000000000000000
(.stop 95 t31610 t31476)
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31607 t31479)
(.right true 255000000000000000000000000
(.stop 95 t31609 t31612)
(.stop 95 t31609 t31611)))
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31607 t31604)
(.stop 95 t31609 t31604))
(.left false 687500000000000000000000000
(.stop 95 t31607 t31602)
(.right false 218750000000000000000000000
(.stop 95 t31609 t31613)
(.stop 127 t31609 t31614))))))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t31600 t31490)
(.left true 148750000000000000000000000
(.stop 63 t31621 t31489)
(.stop 95 t31620 t31489)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31599 t31619)
(.right false 312500000000000000000000000
(.stop 95 t31599 t31617)
(.stop 95 t31599 t31618)))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31601 t31496)
(.stop 95 t31603 t31496))
(.left false 562500000000000000000000000
(.stop 95 t31601 t31498)
(.left true 318750000000000000000000000
(.stop 95 t31616 t31498)
(.stop 127 t31615 t31498))))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t31610 t31490)
(.left true 148750000000000000000000000
(.stop 63 t31633 t31489)
(.stop 95 t31632 t31489)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31605 t31619)
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31607 t31617)
(.stop 95 t31609 t31617))
(.left false 687500000000000000000000000
(.stop 95 t31607 t31618)
(.stop 95 t31609 t31618))))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31623 t31496)
(.stop 127 t31622 t31496))
(.left true 318750000000000000000000000
(.stop 95 t31627 t31496)
(.right false 281250000000000000000000000
(.stop 127 t31624 t31625)
(.stop 127 t31624 t31626))))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31623 t31498)
(.right true 318750000000000000000000000
(.stop 95 t31622 t31629)
(.stop 127 t31622 t31628)))
(.left true 318750000000000000000000000
(.stop 95 t31627 t31498)
(.right true 318750000000000000000000000
(.stop 127 t31624 t31629)
(.right false 343750000000000000000000000
(.stop 127 t31624 t31630)
(.stop 127 t31624 t31631)))))))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t31600 t31487)
(.left true 148750000000000000000000000
(.stop 63 t31621 t31485)
(.stop 95 t31620 t31485)))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31633 t31487)
(.stop 63 t31632 t31487))
(.left true 148750000000000000000000000
(.stop 63 t31633 t31485)
(.stop 127 t31632 t31485))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31599 t31501)
(.left false 562500000000000000000000000
(.stop 95 t31601 t31500)
(.stop 95 t31603 t31500)))
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31635 t31494)
(.stop 127 t31634 t31494))
(.left true 318750000000000000000000000
(.stop 95 t31616 t31494)
(.stop 159 t31615 t31494)))
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31635 t31495)
(.stop 127 t31634 t31495))
(.left true 318750000000000000000000000
(.stop 127 t31616 t31495)
(.right true 318750000000000000000000000
(.stop 127 t31615 t31637)
(.stop 127 t31615 t31636))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31605 t31501)
(.left false 687500000000000000000000000
(.stop 127 t31607 t31500)
(.right false 437500000000000000000000000
(.stop 95 t31609 t31640)
(.stop 95 t31609 t31641))))
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31623 t31494)
(.right true 318750000000000000000000000
(.stop 127 t31622 t31639)
(.stop 159 t31622 t31638)))
(.left true 318750000000000000000000000
(.stop 127 t31627 t31494)
(.right true 318750000000000000000000000
(.stop 127 t31624 t31639)
(.stop 159 t31624 t31638))))
(.left true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31623 t31495)
(.stop 127 t31627 t31495))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31622 t31637)
(.stop 127 t31622 t31636))
(.right true 318750000000000000000000000
(.stop 127 t31624 t31637)
(.stop 159 t31624 t31636))))))))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31646 t31475)
(.right false 62500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t31642 t31606)
(.stop 95 t31643 t31606))
(.left false 812500000000000000000000000
(.stop 95 t31642 t31608)
(.right true 255000000000000000000000000
(.stop 95 t31643 t31645)
(.stop 95 t31643 t31644)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t31658 t31476)
(.stop 63 t31657 t31476))
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t31642 t31612)
(.right false 156250000000000000000000000
(.stop 95 t31642 t31647)
(.stop 95 t31642 t31648)))
(.right true 255000000000000000000000000
(.stop 127 t31643 t31612)
(.right false 156250000000000000000000000
(.stop 127 t31643 t31647)
(.left true 318750000000000000000000000
(.stop 95 t31650 t31648)
(.stop 95 t31649 t31648)))))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31642 t31656)
(.stop 95 t31642 t31655))
(.right true 148750000000000000000000000
(.stop 95 t31643 t31656)
(.stop 95 t31643 t31655)))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31652 t31613)
(.stop 95 t31651 t31613))
(.left true 318750000000000000000000000
(.stop 95 t31652 t31614)
(.stop 127 t31651 t31614)))
(.right false 218750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31650 t31613)
(.left false 843750000000000000000000000
(.stop 95 t31653 t31613)
(.stop 127 t31654 t31613)))
(.left true 318750000000000000000000000
(.stop 95 t31650 t31614)
(.left false 843750000000000000000000000
(.stop 127 t31653 t31614)
(.stop 127 t31654 t31614)))))))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31667 t31475)
(.right false 62500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31659 t31606)
(.stop 95 t31660 t31606))
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t31659 t31645)
(.left true 318750000000000000000000000
(.stop 63 t31662 t31644)
(.stop 95 t31661 t31644)))
(.right true 255000000000000000000000000
(.stop 127 t31660 t31645)
(.left true 318750000000000000000000000
(.stop 63 t31666 t31644)
(.right false 93750000000000000000000000
(.stop 95 t31663 t31664)
(.stop 95 t31663 t31665)))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t31679 t31476)
(.stop 95 t31678 t31476))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31659 t31671)
(.stop 95 t31659 t31670))
(.right false 156250000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t31662 t31647)
(.stop 95 t31661 t31647))
(.left true 318750000000000000000000000
(.stop 95 t31662 t31648)
(.left false 906250000000000000000000000
(.stop 95 t31668 t31648)
(.stop 95 t31669 t31648)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31660 t31671)
(.stop 127 t31660 t31670))
(.right false 156250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31666 t31647)
(.stop 159 t31663 t31647))
(.left true 318750000000000000000000000
(.stop 95 t31666 t31648)
(.left false 968750000000000000000000000
(.stop 127 t31672 t31648)
(.stop 127 t31673 t31648))))))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31659 t31656)
(.stop 127 t31659 t31655))
(.right true 148750000000000000000000000
(.stop 95 t31660 t31656)
(.left true 318750000000000000000000000
(.stop 95 t31666 t31655)
(.stop 95 t31663 t31655))))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31662 t31602)
(.right false 218750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t31668 t31613)
(.stop 159 t31669 t31613))
(.left false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31668 t31675)
(.stop 127 t31668 t31674))
(.right true 318750000000000000000000000
(.stop 95 t31669 t31675)
(.stop 127 t31669 t31674)))))
(.left true 318750000000000000000000000
(.stop 95 t31666 t31602)
(.right false 218750000000000000000000000
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31672 t31677)
(.stop 127 t31672 t31676))
(.right true 318750000000000000000000000
(.stop 95 t31673 t31677)
(.stop 127 t31673 t31676)))
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31672 t31675)
(.stop 127 t31672 t31674))
(.right true 318750000000000000000000000
(.stop 127 t31673 t31675)
(.stop 159 t31673 t31674)))))))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31482)
(.right true 255000000000000000000000000
(.stop 63 t31657 t31490)
(.stop 95 t31657 t31489)))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31482)
(.right true 255000000000000000000000000
(.stop 63 t31678 t31490)
(.stop 95 t31678 t31489))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31642 t31619)
(.stop 95 t31643 t31619))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31642 t31617)
(.stop 95 t31643 t31617))
(.left false 812500000000000000000000000
(.stop 95 t31642 t31618)
(.stop 95 t31643 t31618))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31652 t31496)
(.right false 281250000000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t31680 t31625)
(.stop 127 t31681 t31625))
(.right true 318750000000000000000000000
(.stop 127 t31651 t31683)
(.stop 159 t31651 t31682))))
(.left true 318750000000000000000000000
(.stop 95 t31650 t31496)
(.right false 281250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t31653 t31625)
(.right true 318750000000000000000000000
(.stop 95 t31654 t31685)
(.stop 127 t31654 t31684)))
(.right true 318750000000000000000000000
(.stop 127 t31649 t31683)
(.left false 843750000000000000000000000
(.stop 127 t31653 t31682)
(.stop 127 t31654 t31682))))))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31652 t31498)
(.right true 318750000000000000000000000
(.stop 159 t31651 t31629)
(.right false 343750000000000000000000000
(.stop 159 t31651 t31630)
(.stop 127 t31651 t31631))))
(.left true 318750000000000000000000000
(.stop 127 t31650 t31498)
(.right true 318750000000000000000000000
(.stop 191 t31649 t31629)
(.right false 343750000000000000000000000
(.stop 159 t31649 t31630)
(.stop 159 t31649 t31631)))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t31659 t31688)
(.stop 95 t31659 t31689))
(.right false 312500000000000000000000000
(.stop 95 t31660 t31688)
(.stop 95 t31660 t31689)))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31659 t31617)
(.left true 318750000000000000000000000
(.stop 95 t31666 t31617)
(.stop 95 t31663 t31617)))
(.left false 937500000000000000000000000
(.stop 127 t31659 t31618)
(.stop 127 t31660 t31618))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31662 t31496)
(.right false 281250000000000000000000000
(.left false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31668 t31685)
(.stop 127 t31668 t31684))
(.right true 318750000000000000000000000
(.stop 127 t31669 t31685)
(.stop 159 t31669 t31684)))
(.right true 318750000000000000000000000
(.stop 127 t31661 t31683)
(.left false 906250000000000000000000000
(.stop 159 t31668 t31682)
(.stop 159 t31669 t31682)))))
(.left true 318750000000000000000000000
(.stop 95 t31666 t31496)
(.right false 281250000000000000000000000
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31672 t31685)
(.stop 159 t31672 t31684))
(.right true 318750000000000000000000000
(.stop 127 t31673 t31685)
(.stop 159 t31673 t31684)))
(.right true 318750000000000000000000000
(.stop 127 t31663 t31683)
(.left false 968750000000000000000000000
(.stop 159 t31672 t31682)
(.stop 159 t31673 t31682))))))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31662 t31498)
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t31661 t31686)
(.stop 127 t31661 t31687))
(.right false 343750000000000000000000000
(.stop 191 t31661 t31630)
(.stop 159 t31661 t31631))))
(.left true 318750000000000000000000000
(.stop 127 t31666 t31498)
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t31663 t31686)
(.stop 127 t31663 t31687))
(.right false 343750000000000000000000000
(.stop 191 t31663 t31630)
(.stop 159 t31663 t31631)))))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31487)
(.stop 95 t31657 t31487))
(.left true 148750000000000000000000000
(.stop 63 t31658 t31485)
(.stop 127 t31657 t31485)))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31679 t31487)
(.stop 95 t31678 t31487))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31485)
(.stop 127 t31678 t31485))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31642 t31501)
(.stop 95 t31643 t31501))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31642 t31640)
(.stop 95 t31643 t31640))
(.left false 812500000000000000000000000
(.stop 95 t31642 t31641)
(.stop 95 t31643 t31641))))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31659 t31501)
(.right true 79687500000000000000000000
(.stop 95 t31660 t31693)
(.stop 95 t31660 t31692)))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t31659 t31640)
(.stop 95 t31659 t31641))
(.right false 437500000000000000000000000
(.stop 95 t31660 t31640)
(.stop 95 t31660 t31641)))))
(.left false 875000000000000000000000000
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31652 t31494)
(.stop 127 t31650 t31494))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31651 t31639)
(.stop 191 t31651 t31638))
(.right true 318750000000000000000000000
(.stop 127 t31649 t31639)
(.right false 406250000000000000000000000
(.stop 127 t31649 t31690)
(.stop 127 t31649 t31691)))))
(.left true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31652 t31495)
(.stop 127 t31650 t31495))
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31651 t31637)
(.stop 127 t31649 t31637))
(.left false 812500000000000000000000000
(.stop 159 t31651 t31636)
(.stop 159 t31649 t31636)))))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31662 t31494)
(.stop 127 t31666 t31494))
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31661 t31639)
(.stop 255 t31661 t31638))
(.right true 318750000000000000000000000
(.stop 127 t31663 t31639)
(.stop 191 t31663 t31638))))
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31662 t31495)
(.stop 127 t31666 t31495))
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31661 t31637)
(.stop 127 t31663 t31637))
(.left false 937500000000000000000000000
(.stop 127 t31661 t31636)
(.stop 127 t31663 t31636)))))))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31621 t31505)
(.stop 95 t31620 t31505))
(.left true 148750000000000000000000000
(.stop 95 t31621 t31504)
(.right false 562500000000000000000000000
(.stop 95 t31620 t31507)
(.stop 95 t31620 t31508))))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31633 t31505)
(.stop 95 t31632 t31505))
(.left true 148750000000000000000000000
(.stop 95 t31633 t31504)
(.right false 562500000000000000000000000
(.stop 95 t31632 t31507)
(.stop 95 t31632 t31508)))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31600 t31538)
(.stop 95 t31600 t31537))
(.left true 148750000000000000000000000
(.stop 63 t31633 t31515)
(.stop 95 t31632 t31515)))
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31621 t31511)
(.right false 687500000000000000000000000
(.stop 127 t31620 t31513)
(.stop 127 t31620 t31514)))
(.left true 148750000000000000000000000
(.stop 95 t31633 t31511)
(.right false 687500000000000000000000000
(.stop 95 t31632 t31513)
(.stop 95 t31632 t31514))))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31599 t31526)
(.left false 562500000000000000000000000
(.stop 95 t31601 t31525)
(.stop 95 t31603 t31525)))
(.right true 148750000000000000000000000
(.stop 95 t31599 t31538)
(.left false 562500000000000000000000000
(.stop 95 t31601 t31537)
(.stop 95 t31603 t31537))))
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31605 t31526)
(.left false 687500000000000000000000000
(.stop 127 t31607 t31525)
(.stop 127 t31609 t31525)))
(.right true 148750000000000000000000000
(.stop 95 t31605 t31538)
(.left false 687500000000000000000000000
(.stop 95 t31607 t31537)
(.stop 95 t31609 t31537)))))
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31635 t31507)
(.stop 191 t31634 t31507))
(.right true 318750000000000000000000000
(.stop 127 t31601 t31521)
(.left true 318750000000000000000000000
(.stop 127 t31635 t31520)
(.stop 127 t31634 t31520))))
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31616 t31507)
(.right true 318750000000000000000000000
(.stop 127 t31615 t31540)
(.stop 127 t31615 t31539)))
(.left true 318750000000000000000000000
(.stop 127 t31616 t31508)
(.right true 318750000000000000000000000
(.stop 127 t31615 t31521)
(.stop 127 t31615 t31520)))))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t31601 t31528)
(.stop 127 t31601 t31532))
(.right false 687500000000000000000000000
(.stop 127 t31603 t31528)
(.stop 127 t31603 t31532)))
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t31635 t31694)
(.stop 159 t31616 t31694))
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t31634 t31527)
(.stop 127 t31634 t31530))
(.stop 191 t31615 t31694)))))
(.right false 625000000000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31623 t31507)
(.stop 127 t31627 t31507))
(.left false 687500000000000000000000000
(.stop 127 t31623 t31508)
(.stop 127 t31627 t31508)))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 255 t31695 t31540)
(.stop 159 t31695 t31521))
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31622 t31539)
(.stop 127 t31624 t31539))
(.stop 191 t31695 t31520))))
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31623 t31696)
(.stop 127 t31627 t31696))
(.right false 687500000000000000000000000
(.stop 127 t31697 t31527)
(.stop 127 t31697 t31530)))
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31622 t31696)
(.stop 127 t31624 t31696))
(.left false 687500000000000000000000000
(.stop 159 t31622 t31694)
(.stop 159 t31624 t31694))))))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31600 t31563)
(.stop 95 t31600 t31562))
(.right true 148750000000000000000000000
(.stop 63 t31600 t31584)
(.stop 95 t31600 t31583)))
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t31610 t31563)
(.stop 95 t31610 t31562))
(.right true 148750000000000000000000000
(.stop 63 t31610 t31584)
(.stop 95 t31610 t31583))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31621 t31547)
(.stop 95 t31621 t31548))
(.right false 812500000000000000000000000
(.stop 127 t31620 t31547)
(.stop 127 t31620 t31548)))
(.left true 148750000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31704 t31703)
(.stop 95 t31702 t31703))
(.right false 812500000000000000000000000
(.stop 127 t31632 t31547)
(.stop 127 t31632 t31548))))
(.left true 148750000000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31710 t31564)
(.stop 95 t31709 t31564))
(.left true 79687500000000000000000000
(.stop 95 t31710 t31565)
(.stop 95 t31709 t31565)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31704 t31564)
(.stop 95 t31702 t31564))
(.left true 79687500000000000000000000
(.stop 95 t31704 t31565)
(.stop 95 t31702 t31565))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31705 t31564)
(.stop 95 t31706 t31564))
(.left true 207187500000000000000000000
(.stop 95 t31708 t31565)
(.stop 95 t31707 t31565)))
(.right false 937500000000000000000000000
(.stop 127 t31632 t31564)
(.stop 127 t31632 t31565))))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t31599 t31563)
(.left false 562500000000000000000000000
(.stop 95 t31601 t31562)
(.stop 95 t31603 t31562)))
(.right true 148750000000000000000000000
(.stop 95 t31599 t31584)
(.left false 562500000000000000000000000
(.stop 95 t31601 t31583)
(.stop 95 t31603 t31583))))
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t31605 t31563)
(.stop 95 t31605 t31584))
(.right false 875000000000000000000000000
(.stop 191 t31605 t31562)
(.stop 127 t31605 t31583))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31601 t31557)
(.stop 127 t31601 t31555))
(.left true 318750000000000000000000000
(.stop 127 t31616 t31699)
(.stop 127 t31615 t31699)))
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t31635 t31698)
(.stop 127 t31616 t31698))
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31634 t31556)
(.stop 127 t31634 t31554))
(.stop 159 t31615 t31698))))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31601 t31567)
(.stop 127 t31601 t31571))
(.left true 318750000000000000000000000
(.stop 127 t31616 t31701)
(.stop 127 t31615 t31701)))
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t31700)
(.stop 127 t31616 t31700))
(.left false 562500000000000000000000000
(.stop 159 t31634 t31700)
(.stop 159 t31615 t31700)))))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31697 t31699)
(.left false 687500000000000000000000000
(.stop 127 t31622 t31699)
(.stop 127 t31624 t31699)))
(.left true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31623 t31698)
(.stop 127 t31627 t31698))
(.left false 687500000000000000000000000
(.stop 127 t31622 t31698)
(.stop 127 t31624 t31698))))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31697 t31701)
(.stop 191 t31695 t31701))
(.left true 318750000000000000000000000
(.stop 191 t31697 t31700)
(.left false 687500000000000000000000000
(.stop 127 t31622 t31700)
(.stop 127 t31624 t31700)))))))))
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31505)
(.stop 95 t31657 t31505))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31505)
(.stop 95 t31678 t31505)))
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31515)
(.stop 95 t31657 t31515))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31515)
(.stop 95 t31678 t31515))))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31642 t31526)
(.stop 95 t31643 t31526))
(.left false 812500000000000000000000000
(.stop 127 t31642 t31525)
(.stop 127 t31643 t31525)))
(.right true 148750000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t31715 t31717)
(.stop 95 t31715 t31716))
(.left false 812500000000000000000000000
(.stop 127 t31642 t31537)
(.stop 127 t31643 t31537))))
(.right true 148750000000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t31659 t31723)
(.stop 95 t31659 t31722))
(.right true 79687500000000000000000000
(.stop 95 t31660 t31723)
(.stop 95 t31660 t31722)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t31659 t31717)
(.stop 95 t31659 t31716))
(.right true 79687500000000000000000000
(.stop 95 t31660 t31717)
(.stop 95 t31660 t31716))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31659 t31718)
(.stop 95 t31659 t31719))
(.right true 207187500000000000000000000
(.stop 95 t31660 t31721)
(.stop 95 t31660 t31720)))
(.left false 937500000000000000000000000
(.stop 127 t31659 t31537)
(.stop 127 t31660 t31537))))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31658 t31504)
(.right false 562500000000000000000000000
(.stop 95 t31657 t31507)
(.stop 95 t31657 t31508)))
(.left true 148750000000000000000000000
(.stop 95 t31679 t31504)
(.right false 562500000000000000000000000
(.stop 95 t31678 t31507)
(.stop 95 t31678 t31508))))
(.left true 148750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t31658 t31511)
(.stop 95 t31679 t31511))
(.left false 875000000000000000000000000
(.stop 191 t31657 t31511)
(.stop 127 t31678 t31511))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31652 t31507)
(.stop 127 t31650 t31507))
(.right true 318750000000000000000000000
(.stop 127 t31712 t31521)
(.stop 127 t31712 t31520)))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t31711 t31540)
(.stop 127 t31711 t31521))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31651 t31539)
(.stop 127 t31649 t31539))
(.stop 159 t31711 t31520))))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31662 t31507)
(.stop 127 t31666 t31507))
(.right true 318750000000000000000000000
(.stop 127 t31714 t31521)
(.stop 127 t31714 t31520)))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t31713 t31540)
(.stop 127 t31713 t31521))
(.right false 562500000000000000000000000
(.stop 159 t31713 t31539)
(.stop 159 t31713 t31520)))))
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31712 t31696)
(.right false 687500000000000000000000000
(.stop 127 t31712 t31527)
(.stop 127 t31712 t31530)))
(.right true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t31711 t31528)
(.stop 127 t31711 t31532))
(.right false 687500000000000000000000000
(.stop 127 t31711 t31527)
(.stop 127 t31711 t31530))))
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31714 t31696)
(.stop 191 t31714 t31694))
(.right true 318750000000000000000000000
(.stop 191 t31713 t31696)
(.right false 687500000000000000000000000
(.stop 127 t31713 t31527)
(.stop 127 t31713 t31530))))))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31551)
(.stop 95 t31657 t31551))
(.right true 148750000000000000000000000
(.stop 63 t31646 t31584)
(.stop 95 t31646 t31583)))
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31679 t31551)
(.stop 95 t31678 t31551))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31572)
(.stop 95 t31678 t31572))))
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.left false 875000000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31738 t31703)
(.stop 95 t31737 t31703))
(.left true 79687500000000000000000000
(.stop 95 t31740 t31703)
(.stop 95 t31739 t31703)))
(.left false 875000000000000000000000000
(.left true 207187500000000000000000000
(.stop 95 t31734 t31703)
(.stop 95 t31733 t31703))
(.left true 207187500000000000000000000
(.stop 95 t31736 t31703)
(.stop 95 t31735 t31703))))
(.left true 148750000000000000000000000
(.left false 875000000000000000000000000
(.left true 79687500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31738 t31564)
(.stop 95 t31738 t31565))
(.stop 95 t31737 t31741))
(.left true 79687500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31740 t31564)
(.stop 95 t31740 t31565))
(.stop 95 t31739 t31741)))
(.left false 875000000000000000000000000
(.left true 207187500000000000000000000
(.stop 95 t31734 t31741)
(.stop 95 t31733 t31741))
(.left true 207187500000000000000000000
(.stop 95 t31736 t31741)
(.stop 95 t31735 t31741))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t31715 t31729)
(.stop 95 t31715 t31728))
(.right true 79687500000000000000000000
(.stop 95 t31715 t31731)
(.stop 95 t31715 t31730)))
(.right false 875000000000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t31715 t31725)
(.stop 95 t31715 t31724))
(.right true 207187500000000000000000000
(.stop 95 t31715 t31727)
(.stop 95 t31715 t31726))))
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.right true 79687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31659 t31729)
(.stop 95 t31660 t31729))
(.stop 95 t31732 t31728))
(.right true 79687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31659 t31731)
(.stop 95 t31660 t31731))
(.stop 95 t31732 t31730)))
(.right false 875000000000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t31732 t31725)
(.stop 95 t31732 t31724))
(.right true 207187500000000000000000000
(.stop 95 t31732 t31727)
(.stop 95 t31732 t31726)))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31712 t31699)
(.stop 159 t31712 t31698))
(.right true 318750000000000000000000000
(.stop 159 t31711 t31699)
(.stop 159 t31711 t31698)))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31712 t31701)
(.stop 159 t31711 t31701))
(.left true 318750000000000000000000000
(.stop 127 t31712 t31700)
(.stop 127 t31711 t31700))))
(.right false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t31714 t31699)
(.stop 159 t31714 t31698))
(.right true 318750000000000000000000000
(.stop 127 t31713 t31699)
(.stop 127 t31713 t31698)))
(.left true 318750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t31714 t31701)
(.stop 127 t31714 t31700))
(.right true 318750000000000000000000000
(.stop 127 t31713 t31701)
(.stop 127 t31713 t31700)))))))))))

theorem tree11_ok : Route.test 92 359 62070428353716 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t31742 t31743)
(.right true 412812500000000000000000000
(.stop 63 t31742 t31744)
(.stop 47 t31742 t31745)))
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t31474 t31746)
(.stop 47 t31474 t31747))
(.right true 412812500000000000000000000
(.stop 63 t31477 t31746)
(.stop 63 t31477 t31747)))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t31474 t31744)
(.stop 63 t31474 t31745))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31481 t31744)
(.right false 187500000000000000000000000
(.stop 63 t31478 t31748)
(.stop 63 t31478 t31749)))
(.right true 503828125000000000000000000
(.stop 95 t31477 t31750)
(.stop 47 t31477 t31751))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t31742 t31752)
(.right false 125000000000000000000000000
(.stop 47 t31753 t31754)
(.stop 47 t31753 t31755)))
(.left false 250000000000000000000000000
(.stop 31 t31742 t31756)
(.stop 31 t31753 t31756))))
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t31471 t31757)
(.stop 63 t31473 t31757))
(.left false 125000000000000000000000000
(.stop 47 t31471 t31758)
(.stop 63 t31473 t31758)))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t31471 t31759)
(.stop 63 t31471 t31760))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t31473 t31761)
(.stop 95 t31473 t31762))
(.right true 503828125000000000000000000
(.stop 95 t31473 t31763)
(.stop 63 t31473 t31764)))))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31491 t31757)
(.right false 312500000000000000000000000
(.stop 63 t31488 t31765)
(.stop 95 t31488 t31766)))
(.right true 503828125000000000000000000
(.stop 95 t31474 t31767)
(.stop 47 t31474 t31768)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31481 t31757)
(.right false 312500000000000000000000000
(.stop 95 t31478 t31765)
(.left false 437500000000000000000000000
(.stop 95 t31497 t31766)
(.stop 95 t31499 t31766))))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t31477 t31769)
(.stop 47 t31477 t31770))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31481 t31771)
(.stop 95 t31478 t31771))
(.stop 63 t31477 t31772)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t31491 t31761)
(.stop 95 t31491 t31762))
(.left false 312500000000000000000000000
(.stop 95 t31492 t31759)
(.right false 437500000000000000000000000
(.stop 95 t31493 t31761)
(.stop 95 t31493 t31762))))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31491 t31763)
(.right false 437500000000000000000000000
(.stop 63 t31488 t31773)
(.stop 95 t31488 t31774)))
(.stop 95 t31474 t31764)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31503 t31759)
(.stop 127 t31502 t31759))
(.right false 437500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t31497 t31761)
(.stop 127 t31499 t31761))
(.left false 437500000000000000000000000
(.stop 127 t31497 t31762)
(.stop 159 t31499 t31762))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t31481 t31773)
(.stop 95 t31481 t31774))
(.stop 63 t31481 t31764))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t31478 t31773)
(.left false 437500000000000000000000000
(.stop 95 t31497 t31774)
(.stop 95 t31499 t31774)))
(.stop 95 t31478 t31764)))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t31742 t31775)
(.stop 95 t31742 t31776))
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t31753 t31777)
(.stop 31 t31753 t31778))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t31474 t31779)
(.stop 47 t31474 t31780))
(.right true 795078125000000000000000000
(.stop 47 t31477 t31779)
(.stop 47 t31477 t31780)))))
(.right false 375000000000000000000000000
(.stop 31 t31781 t31782)
(.stop 47 t31781 t31783)))))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31600 t31746)
(.stop 95 t31599 t31746))
(.left true 255000000000000000000000000
(.stop 47 t31600 t31747)
(.stop 63 t31599 t31747)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31610 t31746)
(.right false 62500000000000000000000000
(.stop 95 t31605 t31784)
(.left false 687500000000000000000000000
(.stop 63 t31607 t31785)
(.stop 95 t31609 t31785))))
(.left true 255000000000000000000000000
(.stop 63 t31610 t31747)
(.right true 503828125000000000000000000
(.stop 63 t31605 t31786)
(.stop 47 t31605 t31787)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31600 t31744)
(.right false 187500000000000000000000000
(.stop 95 t31599 t31748)
(.left false 562500000000000000000000000
(.stop 95 t31601 t31749)
(.stop 95 t31603 t31749))))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t31600 t31750)
(.right false 187500000000000000000000000
(.stop 63 t31599 t31788)
(.stop 63 t31599 t31789)))
(.stop 63 t31790 t31751)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31610 t31744)
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31607 t31748)
(.right false 156250000000000000000000000
(.stop 95 t31609 t31791)
(.stop 95 t31609 t31792)))
(.left false 687500000000000000000000000
(.right false 218750000000000000000000000
(.stop 95 t31607 t31793)
(.stop 95 t31607 t31794))
(.right false 218750000000000000000000000
(.stop 127 t31609 t31793)
(.right true 358203125000000000000000000
(.stop 127 t31609 t31795)
(.stop 95 t31609 t31796))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t31610 t31750)
(.stop 47 t31610 t31751))
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t31605 t31788)
(.stop 95 t31605 t31789))
(.stop 63 t31605 t31751))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t31790 t31754)
(.stop 47 t31797 t31754))
(.left false 625000000000000000000000000
(.stop 47 t31790 t31755)
(.right true 795078125000000000000000000
(.stop 47 t31797 t31798)
(.stop 31 t31797 t31799))))
(.stop 47 t31800 t31756)))
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31646 t31746)
(.right false 62500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31642 t31784)
(.stop 95 t31643 t31784))
(.left false 812500000000000000000000000
(.stop 95 t31642 t31785)
(.right false 93750000000000000000000000
(.stop 95 t31643 t31801)
(.stop 127 t31643 t31802)))))
(.left true 255000000000000000000000000
(.stop 63 t31646 t31747)
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t31715 t31803)
(.stop 95 t31715 t31804))
(.stop 63 t31715 t31787))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31667 t31746)
(.right false 62500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31659 t31784)
(.right false 31250000000000000000000000
(.stop 95 t31660 t31805)
(.stop 95 t31660 t31806)))
(.left false 937500000000000000000000000
(.right false 93750000000000000000000000
(.stop 127 t31659 t31801)
(.right true 358203125000000000000000000
(.stop 95 t31659 t31807)
(.stop 95 t31659 t31808)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31660 t31809)
(.stop 95 t31660 t31810))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t31666 t31807)
(.stop 95 t31663 t31807))
(.left true 318750000000000000000000000
(.stop 63 t31666 t31808)
(.stop 95 t31663 t31808)))))))
(.left true 255000000000000000000000000
(.stop 63 t31667 t31747)
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t31732 t31803)
(.left false 937500000000000000000000000
(.stop 63 t31659 t31804)
(.stop 95 t31660 t31804)))
(.stop 63 t31732 t31787)))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t31658 t31744)
(.stop 63 t31657 t31744))
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t31642 t31791)
(.right true 358203125000000000000000000
(.stop 95 t31642 t31811)
(.stop 95 t31642 t31812)))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31643 t31813)
(.stop 95 t31643 t31814))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31650 t31811)
(.stop 95 t31649 t31811))
(.left true 318750000000000000000000000
(.stop 63 t31650 t31812)
(.stop 95 t31649 t31812)))))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31652 t31815)
(.stop 95 t31651 t31815))
(.stop 127 t31642 t31816))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31652 t31795)
(.stop 127 t31651 t31795))
(.left true 318750000000000000000000000
(.stop 95 t31652 t31796)
(.stop 95 t31651 t31796))))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31650 t31815)
(.stop 159 t31649 t31815))
(.left true 318750000000000000000000000
(.stop 95 t31650 t31816)
(.stop 127 t31649 t31816)))
(.left true 318750000000000000000000000
(.stop 95 t31650 t31794)
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t31653 t31795)
(.stop 127 t31654 t31795))
(.left false 843750000000000000000000000
(.stop 95 t31653 t31796)
(.stop 127 t31654 t31796))))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t31646 t31750)
(.stop 47 t31646 t31751))
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t31642 t31788)
(.stop 95 t31643 t31788))
(.left false 812500000000000000000000000
(.stop 95 t31642 t31789)
(.right true 453769531250000000000000000
(.stop 95 t31643 t31817)
(.stop 63 t31643 t31818))))
(.right false 187500000000000000000000000
(.stop 63 t31715 t31819)
(.stop 63 t31715 t31820)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t31679 t31744)
(.stop 63 t31678 t31744))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t31662 t31813)
(.stop 95 t31661 t31813))
(.left true 318750000000000000000000000
(.stop 63 t31662 t31814)
(.stop 95 t31661 t31814)))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31662 t31811)
(.left false 906250000000000000000000000
(.stop 95 t31668 t31811)
(.stop 95 t31669 t31811)))
(.left true 318750000000000000000000000
(.stop 95 t31662 t31812)
(.left false 906250000000000000000000000
(.stop 95 t31668 t31812)
(.stop 95 t31669 t31812)))))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31666 t31813)
(.stop 127 t31663 t31813))
(.left true 318750000000000000000000000
(.stop 63 t31666 t31814)
(.stop 127 t31663 t31814)))
(.left true 318750000000000000000000000
(.stop 95 t31666 t31792)
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31672 t31811)
(.stop 127 t31673 t31811))
(.left false 968750000000000000000000000
(.stop 95 t31672 t31812)
(.stop 127 t31673 t31812))))))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31662 t31793)
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t31668 t31815)
(.stop 127 t31669 t31815))
(.left false 906250000000000000000000000
(.stop 127 t31668 t31816)
(.stop 127 t31669 t31816))))
(.left true 318750000000000000000000000
(.stop 95 t31662 t31794)
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t31668 t31795)
(.stop 127 t31669 t31795))
(.left false 906250000000000000000000000
(.stop 159 t31668 t31796)
(.right true 380957031250000000000000000
(.stop 127 t31669 t31821)
(.stop 95 t31669 t31822))))))
(.right false 218750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31666 t31793)
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31672 t31815)
(.stop 127 t31673 t31815))
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t31672 t31823)
(.stop 95 t31672 t31824))
(.right true 380957031250000000000000000
(.stop 127 t31673 t31823)
(.stop 95 t31673 t31824)))))
(.left true 318750000000000000000000000
(.stop 95 t31666 t31794)
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t31672 t31795)
(.stop 159 t31673 t31795))
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t31672 t31821)
(.stop 95 t31672 t31822))
(.right true 380957031250000000000000000
(.stop 127 t31673 t31821)
(.stop 95 t31673 t31822)))))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t31667 t31750)
(.stop 63 t31667 t31751))
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31659 t31788)
(.right true 453769531250000000000000000
(.stop 95 t31660 t31825)
(.stop 63 t31660 t31826)))
(.stop 63 t31732 t31819))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31659 t31817)
(.stop 95 t31659 t31818))
(.right true 453769531250000000000000000
(.right false 218750000000000000000000000
(.stop 95 t31660 t31827)
(.stop 95 t31660 t31828))
(.stop 95 t31660 t31818)))
(.stop 95 t31732 t31820)))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t31829 t31754)
(.right true 795078125000000000000000000
(.stop 47 t31830 t31831)
(.stop 47 t31830 t31832)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t31829 t31798)
(.stop 47 t31829 t31799))
(.right true 795078125000000000000000000
(.stop 63 t31830 t31798)
(.stop 47 t31830 t31799))))
(.right false 125000000000000000000000000
(.stop 31 t31833 t31834)
(.stop 47 t31833 t31835)))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t31600 t31765)
(.stop 95 t31600 t31766))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31601 t31765)
(.right false 281250000000000000000000000
(.stop 95 t31603 t31836)
(.stop 95 t31603 t31837)))
(.left false 562500000000000000000000000
(.stop 127 t31601 t31766)
(.left true 318750000000000000000000000
(.stop 95 t31616 t31766)
(.stop 127 t31615 t31766)))))
(.right false 312500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31600 t31838)
(.right true 503828125000000000000000000
(.stop 95 t31599 t31769)
(.stop 63 t31599 t31770)))
(.left true 255000000000000000000000000
(.stop 95 t31600 t31839)
(.right true 503828125000000000000000000
(.stop 127 t31599 t31771)
(.stop 63 t31599 t31772)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31633 t31757)
(.stop 95 t31632 t31757))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.right false 281250000000000000000000000
(.stop 127 t31607 t31836)
(.left true 318750000000000000000000000
(.stop 95 t31623 t31837)
(.stop 127 t31622 t31837)))
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.stop 255 t31609 t31840)
(.stop 127 t31609 t31841))
(.left true 318750000000000000000000000
(.stop 95 t31627 t31837)
(.right true 358203125000000000000000000
(.stop 127 t31624 t31842)
(.stop 127 t31624 t31843)))))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31623 t31766)
(.right false 343750000000000000000000000
(.stop 127 t31622 t31844)
(.stop 127 t31622 t31845)))
(.left true 318750000000000000000000000
(.stop 127 t31627 t31766)
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t31624 t31846)
(.stop 127 t31624 t31847))
(.right true 358203125000000000000000000
(.stop 127 t31624 t31848)
(.stop 127 t31624 t31849)))))))
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t31610 t31838)
(.right true 503828125000000000000000000
(.stop 63 t31610 t31771)
(.stop 63 t31610 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31607 t31769)
(.stop 95 t31609 t31769))
(.stop 63 t31605 t31770))
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31607 t31771)
(.right true 453769531250000000000000000
(.stop 95 t31609 t31850)
(.stop 95 t31609 t31851)))
(.stop 63 t31605 t31772))))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31621 t31759)
(.right false 437500000000000000000000000
(.stop 95 t31620 t31761)
(.stop 95 t31620 t31762)))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31621 t31763)
(.stop 95 t31620 t31763))
(.stop 95 t31600 t31764)))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31633 t31759)
(.right false 437500000000000000000000000
(.stop 95 t31632 t31761)
(.stop 95 t31632 t31762)))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31633 t31763)
(.right false 437500000000000000000000000
(.stop 63 t31632 t31773)
(.stop 95 t31632 t31774)))
(.right false 437500000000000000000000000
(.stop 63 t31610 t31852)
(.stop 63 t31610 t31853)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31635 t31761)
(.stop 127 t31634 t31761))
(.left true 318750000000000000000000000
(.stop 95 t31616 t31761)
(.stop 191 t31615 t31761)))
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31635 t31762)
(.stop 127 t31634 t31762))
(.left true 318750000000000000000000000
(.stop 127 t31616 t31762)
(.stop 159 t31615 t31762))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31601 t31773)
(.stop 95 t31603 t31773))
(.left false 562500000000000000000000000
(.stop 95 t31601 t31774)
(.stop 127 t31603 t31774)))
(.right false 437500000000000000000000000
(.stop 63 t31599 t31852)
(.stop 95 t31599 t31853))))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31623 t31761)
(.right true 358203125000000000000000000
(.stop 159 t31622 t31854)
(.stop 159 t31622 t31855)))
(.left true 318750000000000000000000000
(.stop 127 t31627 t31761)
(.right true 358203125000000000000000000
(.stop 159 t31624 t31854)
(.right false 406250000000000000000000000
(.stop 127 t31624 t31856)
(.stop 127 t31624 t31857)))))
(.left true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31623 t31762)
(.stop 127 t31627 t31762))
(.left false 687500000000000000000000000
(.stop 191 t31622 t31762)
(.right true 358203125000000000000000000
(.stop 159 t31624 t31858)
(.stop 159 t31624 t31859)))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31607 t31773)
(.right true 453769531250000000000000000
(.stop 127 t31609 t31860)
(.stop 95 t31609 t31861)))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31623 t31774)
(.stop 127 t31622 t31774))
(.left true 318750000000000000000000000
(.stop 95 t31627 t31774)
(.stop 159 t31624 t31774))))
(.right false 437500000000000000000000000
(.stop 95 t31605 t31852)
(.stop 95 t31605 t31853)))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31757)
(.right false 312500000000000000000000000
(.stop 63 t31657 t31765)
(.stop 95 t31657 t31766)))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31757)
(.right false 312500000000000000000000000
(.stop 63 t31678 t31765)
(.stop 95 t31678 t31766))))
(.left false 875000000000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t31646 t31769)
(.stop 47 t31646 t31770))
(.right true 503828125000000000000000000
(.stop 95 t31646 t31771)
(.stop 63 t31646 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t31667 t31769)
(.stop 63 t31667 t31770))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31839)
(.right true 503828125000000000000000000
(.stop 63 t31678 t31771)
(.stop 63 t31678 t31772))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31652 t31836)
(.right true 358203125000000000000000000
(.stop 127 t31651 t31840)
(.stop 127 t31651 t31841)))
(.left true 318750000000000000000000000
(.stop 95 t31652 t31837)
(.right true 358203125000000000000000000
(.stop 159 t31651 t31842)
(.stop 159 t31651 t31843))))
(.right false 281250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31650 t31836)
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t31653 t31840)
(.stop 127 t31654 t31840))
(.left false 843750000000000000000000000
(.stop 127 t31653 t31841)
(.stop 127 t31654 t31841))))
(.left true 318750000000000000000000000
(.stop 95 t31650 t31837)
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t31653 t31842)
(.stop 127 t31654 t31842))
(.right true 380957031250000000000000000
(.stop 159 t31649 t31862)
(.stop 127 t31649 t31863))))))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31652 t31766)
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t31651 t31846)
(.stop 159 t31651 t31847))
(.right true 358203125000000000000000000
(.stop 127 t31651 t31848)
(.stop 159 t31651 t31849))))
(.left true 318750000000000000000000000
(.stop 127 t31650 t31766)
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t31649 t31846)
(.right true 380957031250000000000000000
(.stop 159 t31649 t31864)
(.stop 127 t31649 t31865)))
(.right true 358203125000000000000000000
(.stop 159 t31649 t31848)
(.stop 255 t31649 t31849))))))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t31642 t31866)
(.stop 95 t31642 t31867))
(.right true 453769531250000000000000000
(.stop 191 t31643 t31866)
(.stop 95 t31643 t31867)))
(.stop 95 t31715 t31770))
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31642 t31850)
(.stop 95 t31642 t31851))
(.right true 453769531250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31650 t31850)
(.stop 127 t31649 t31850))
(.stop 95 t31643 t31851)))
(.stop 95 t31715 t31772))))
(.right true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31662 t31765)
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t31668 t31840)
(.stop 159 t31669 t31840))
(.left false 906250000000000000000000000
(.stop 191 t31668 t31841)
(.right true 380957031250000000000000000
(.stop 127 t31669 t31868)
(.stop 95 t31669 t31869))))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t31668 t31842)
(.stop 159 t31669 t31842))
(.left false 906250000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t31668 t31862)
(.stop 127 t31668 t31863))
(.right true 380957031250000000000000000
(.stop 127 t31669 t31862)
(.stop 127 t31669 t31863))))))
(.left true 318750000000000000000000000
(.stop 127 t31666 t31765)
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t31672 t31840)
(.stop 159 t31673 t31840))
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t31672 t31868)
(.stop 127 t31672 t31869))
(.right true 380957031250000000000000000
(.stop 127 t31673 t31868)
(.stop 127 t31673 t31869))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t31672 t31842)
(.stop 159 t31673 t31842))
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t31672 t31862)
(.stop 127 t31672 t31863))
(.right true 380957031250000000000000000
(.stop 159 t31673 t31862)
(.stop 127 t31673 t31863)))))))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t31662 t31766)
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t31661 t31846)
(.right true 380957031250000000000000000
(.stop 191 t31661 t31864)
(.stop 159 t31661 t31865)))
(.right true 358203125000000000000000000
(.stop 159 t31661 t31848)
(.right true 380957031250000000000000000
(.stop 159 t31661 t31870)
(.stop 127 t31661 t31871)))))
(.left true 318750000000000000000000000
(.stop 191 t31666 t31766)
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 255 t31663 t31846)
(.left false 968750000000000000000000000
(.stop 191 t31672 t31847)
(.stop 191 t31673 t31847)))
(.right true 358203125000000000000000000
(.stop 159 t31663 t31848)
(.right true 380957031250000000000000000
(.stop 159 t31663 t31870)
(.stop 159 t31663 t31871)))))))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.stop 95 t31659 t31872)
(.stop 127 t31659 t31873))
(.stop 95 t31659 t31867))
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.stop 159 t31660 t31872)
(.left true 318750000000000000000000000
(.stop 95 t31666 t31873)
(.stop 95 t31663 t31873)))
(.stop 95 t31660 t31867)))
(.left false 937500000000000000000000000
(.stop 63 t31659 t31770)
(.stop 95 t31660 t31770)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31662 t31850)
(.stop 159 t31661 t31850))
(.stop 95 t31659 t31851))
(.right true 453769531250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31666 t31850)
(.right false 343750000000000000000000000
(.stop 127 t31663 t31874)
(.stop 127 t31663 t31875)))
(.stop 127 t31660 t31851)))
(.left false 937500000000000000000000000
(.stop 95 t31659 t31772)
(.stop 95 t31660 t31772)))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31759)
(.right false 437500000000000000000000000
(.stop 95 t31657 t31761)
(.stop 95 t31657 t31762)))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31763)
(.right false 437500000000000000000000000
(.stop 95 t31657 t31773)
(.stop 95 t31657 t31774)))
(.right false 437500000000000000000000000
(.stop 63 t31646 t31852)
(.stop 95 t31646 t31853))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31679 t31759)
(.right false 437500000000000000000000000
(.stop 95 t31678 t31761)
(.stop 95 t31678 t31762)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t31679 t31763)
(.stop 63 t31679 t31764))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t31678 t31773)
(.stop 95 t31678 t31774))
(.stop 95 t31678 t31764)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31652 t31761)
(.stop 159 t31650 t31761))
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t31651 t31854)
(.right false 406250000000000000000000000
(.stop 159 t31651 t31856)
(.stop 127 t31651 t31857)))
(.right true 358203125000000000000000000
(.stop 255 t31649 t31854)
(.right false 406250000000000000000000000
(.stop 159 t31649 t31856)
(.stop 127 t31649 t31857)))))
(.left true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31652 t31762)
(.stop 127 t31650 t31762))
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t31651 t31858)
(.stop 159 t31651 t31859))
(.right true 358203125000000000000000000
(.stop 159 t31649 t31858)
(.stop 159 t31649 t31859)))))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t31662 t31761)
(.stop 159 t31666 t31761))
(.left false 937500000000000000000000000
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 159 t31661 t31876)
(.stop 127 t31661 t31877))
(.right false 406250000000000000000000000
(.stop 159 t31661 t31856)
(.stop 127 t31661 t31857)))
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 159 t31663 t31876)
(.stop 127 t31663 t31877))
(.right false 406250000000000000000000000
(.stop 159 t31663 t31856)
(.stop 159 t31663 t31857)))))
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31662 t31762)
(.stop 159 t31666 t31762))
(.left false 937500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t31661 t31858)
(.stop 191 t31661 t31859))
(.right true 358203125000000000000000000
(.stop 159 t31663 t31858)
(.stop 255 t31663 t31859))))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31652 t31773)
(.right true 453769531250000000000000000
(.stop 127 t31651 t31860)
(.stop 95 t31651 t31861)))
(.left true 318750000000000000000000000
(.stop 95 t31650 t31773)
(.right true 453769531250000000000000000
(.stop 127 t31649 t31860)
(.stop 95 t31649 t31861))))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31652 t31774)
(.stop 191 t31651 t31774))
(.left true 318750000000000000000000000
(.stop 127 t31650 t31774)
(.right true 453769531250000000000000000
(.stop 127 t31649 t31878)
(.stop 95 t31649 t31879)))))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31642 t31852)
(.stop 95 t31643 t31852))
(.left false 812500000000000000000000000
(.stop 95 t31642 t31853)
(.stop 95 t31643 t31853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31662 t31773)
(.right true 453769531250000000000000000
(.stop 159 t31661 t31860)
(.stop 95 t31661 t31861)))
(.left true 318750000000000000000000000
(.stop 127 t31666 t31773)
(.right true 453769531250000000000000000
(.stop 191 t31663 t31860)
(.stop 127 t31663 t31861))))
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31662 t31774)
(.stop 127 t31666 t31774))
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31661 t31878)
(.stop 127 t31661 t31879))
(.right true 453769531250000000000000000
(.stop 159 t31663 t31878)
(.stop 127 t31663 t31879)))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31659 t31852)
(.stop 127 t31660 t31852))
(.left false 937500000000000000000000000
(.stop 127 t31659 t31853)
(.right true 562988281250000000000000000
(.stop 95 t31660 t31880)
(.stop 63 t31660 t31881))))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t31790 t31777)
(.stop 31 t31790 t31778))
(.right true 795078125000000000000000000
(.stop 63 t31797 t31777)
(.stop 47 t31797 t31778)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t31790 t31779)
(.stop 47 t31790 t31780))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t31610 t31779)
(.stop 63 t31605 t31779))
(.stop 47 t31797 t31780))))
(.right false 375000000000000000000000000
(.stop 31 t31800 t31782)
(.stop 47 t31800 t31783)))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 47 t31829 t31882)
(.stop 63 t31829 t31883))
(.stop 47 t31829 t31778))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t31667 t31777)
(.stop 63 t31732 t31777))
(.stop 47 t31830 t31778)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31646 t31779)
(.stop 63 t31715 t31779))
(.stop 47 t31829 t31780))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31667 t31779)
(.stop 95 t31732 t31779))
(.stop 47 t31830 t31780))))
(.right false 375000000000000000000000000
(.stop 47 t31833 t31782)
(.stop 47 t31833 t31783)))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t31781 t31884)
(.stop 23 t31781 t31885))
(.right true 2160312500000000000000000000
(.stop 31 t31781 t31886)
(.stop 23 t31781 t31887)))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t31800 t31884)
(.stop 23 t31800 t31885))
(.right true 2160312500000000000000000000
(.stop 23 t31833 t31884)
(.stop 23 t31833 t31885)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t31800 t31886)
(.stop 31 t31833 t31886))
(.left false 750000000000000000000000000
(.stop 23 t31800 t31887)
(.stop 23 t31833 t31887)))))
(.right false 250000000000000000000000000
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t31781 t31888)
(.stop 15 t31781 t31889))
(.right true 3907812500000000000000000000
(.stop 23 t31890 t31888)
(.stop 15 t31890 t31889)))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t31781 t31891)
(.stop 15 t31781 t31892))
(.right true 3907812500000000000000000000
(.stop 23 t31890 t31891)
(.stop 23 t31890 t31892))))))
(.right true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t31471 t31893)
(.right true 503828125000000000000000000
(.stop 63 t31471 t31894)
(.stop 63 t31471 t31895)))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t31484 t31896)
(.stop 95 t31484 t31897))
(.right false 562500000000000000000000000
(.stop 95 t31486 t31896)
(.left true 255000000000000000000000000
(.stop 63 t31509 t31897)
(.stop 95 t31506 t31897))))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31473 t31898)
(.left false 187500000000000000000000000
(.stop 63 t31484 t31899)
(.stop 95 t31486 t31899)))
(.right false 562500000000000000000000000
(.stop 63 t31473 t31900)
(.stop 63 t31473 t31901)))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31471 t31902)
(.left false 62500000000000000000000000
(.stop 63 t31510 t31903)
(.stop 95 t31512 t31903)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t31471 t31904)
(.stop 95 t31471 t31905))
(.right false 687500000000000000000000000
(.stop 63 t31471 t31906)
(.stop 63 t31471 t31907))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31484 t31902)
(.left true 255000000000000000000000000
(.stop 95 t31517 t31903)
(.stop 95 t31516 t31903)))
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31509 t31902)
(.stop 95 t31509 t31903))
(.right false 687500000000000000000000000
(.stop 95 t31506 t31902)
(.left false 218750000000000000000000000
(.stop 95 t31518 t31903)
(.stop 127 t31519 t31903)))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31484 t31904)
(.left true 255000000000000000000000000
(.stop 95 t31517 t31905)
(.stop 95 t31516 t31905)))
(.right false 687500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31509 t31904)
(.stop 95 t31506 t31904))
(.left true 255000000000000000000000000
(.stop 95 t31509 t31905)
(.stop 95 t31506 t31905))))
(.right false 687500000000000000000000000
(.stop 95 t31473 t31906)
(.left false 187500000000000000000000000
(.stop 63 t31484 t31907)
(.stop 95 t31486 t31907)))))))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31524 t31893)
(.right false 562500000000000000000000000
(.stop 95 t31908 t31896)
(.stop 95 t31908 t31897)))
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31492 t31896)
(.stop 127 t31492 t31897))
(.right false 562500000000000000000000000
(.stop 127 t31493 t31896)
(.left true 318750000000000000000000000
(.stop 95 t31534 t31897)
(.stop 127 t31533 t31897)))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31491 t31898)
(.stop 95 t31491 t31899))
(.stop 95 t31491 t31895))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t31492 t31898)
(.stop 95 t31492 t31899))
(.right false 562500000000000000000000000
(.stop 95 t31493 t31898)
(.stop 95 t31493 t31899)))
(.right false 562500000000000000000000000
(.stop 63 t31488 t31900)
(.stop 95 t31488 t31901)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31503 t31893)
(.right false 562500000000000000000000000
(.stop 95 t31502 t31896)
(.stop 95 t31502 t31897)))
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t31497 t31896)
(.left true 318750000000000000000000000
(.stop 127 t31544 t31897)
(.stop 159 t31543 t31897)))
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31542 t31896)
(.stop 127 t31541 t31896))
(.left true 318750000000000000000000000
(.stop 127 t31542 t31897)
(.stop 159 t31541 t31897)))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31503 t31894)
(.right false 562500000000000000000000000
(.stop 95 t31502 t31898)
(.stop 95 t31502 t31899)))
(.right false 562500000000000000000000000
(.stop 63 t31481 t31900)
(.stop 95 t31481 t31901)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t31497 t31898)
(.stop 95 t31499 t31898))
(.left false 437500000000000000000000000
(.stop 95 t31497 t31899)
(.stop 127 t31499 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t31478 t31900)
(.stop 95 t31478 t31901))))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t31524 t31902)
(.stop 95 t31524 t31903))
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31522 t31902)
(.stop 95 t31522 t31903))
(.right false 687500000000000000000000000
(.stop 95 t31523 t31902)
(.stop 95 t31523 t31903))))
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.left false 281250000000000000000000000
(.stop 95 t31529 t31902)
(.stop 127 t31531 t31902))
(.left false 281250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t31529 t31909)
(.stop 127 t31529 t31910))
(.right true 358203125000000000000000000
(.stop 127 t31531 t31909)
(.stop 127 t31531 t31910))))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31534 t31902)
(.left false 343750000000000000000000000
(.stop 127 t31535 t31902)
(.stop 127 t31536 t31902)))
(.left true 318750000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t31591 t31903)
(.stop 127 t31592 t31903))
(.left false 343750000000000000000000000
(.stop 255 t31535 t31903)
(.stop 191 t31536 t31903))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31524 t31904)
(.stop 95 t31908 t31904))
(.left true 148750000000000000000000000
(.stop 95 t31524 t31905)
(.left false 312500000000000000000000000
(.stop 95 t31522 t31905)
(.stop 95 t31523 t31905))))
(.right false 687500000000000000000000000
(.stop 95 t31491 t31906)
(.left true 148750000000000000000000000
(.stop 63 t31524 t31907)
(.stop 95 t31908 t31907))))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31492 t31904)
(.stop 127 t31492 t31905))
(.right false 687500000000000000000000000
(.stop 127 t31493 t31904)
(.right true 453769531250000000000000000
(.stop 127 t31493 t31911)
(.stop 95 t31493 t31912))))
(.right false 687500000000000000000000000
(.stop 95 t31488 t31906)
(.left false 312500000000000000000000000
(.stop 95 t31492 t31907)
(.stop 95 t31493 t31907))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31503 t31902)
(.stop 95 t31503 t31903))
(.right false 687500000000000000000000000
(.stop 127 t31502 t31902)
(.left false 437500000000000000000000000
(.stop 95 t31545 t31903)
(.stop 95 t31546 t31903))))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t31503 t31904)
(.stop 95 t31503 t31905))
(.right false 687500000000000000000000000
(.stop 95 t31502 t31904)
(.stop 159 t31502 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t31481 t31906)
(.left true 148750000000000000000000000
(.stop 63 t31503 t31907)
(.stop 95 t31502 t31907)))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31544 t31902)
(.right true 358203125000000000000000000
(.stop 159 t31543 t31913)
(.stop 159 t31543 t31914)))
(.left true 318750000000000000000000000
(.stop 159 t31544 t31903)
(.left false 406250000000000000000000000
(.stop 159 t31595 t31903)
(.stop 159 t31596 t31903))))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31542 t31902)
(.stop 159 t31541 t31902))
(.left true 318750000000000000000000000
(.stop 127 t31542 t31903)
(.stop 191 t31541 t31903))))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t31497 t31904)
(.left true 318750000000000000000000000
(.stop 127 t31544 t31905)
(.stop 127 t31543 t31905)))
(.right false 687500000000000000000000000
(.stop 159 t31499 t31904)
(.left true 318750000000000000000000000
(.stop 127 t31542 t31905)
(.stop 127 t31541 t31905))))
(.right false 687500000000000000000000000
(.stop 127 t31478 t31906)
(.left false 437500000000000000000000000
(.stop 95 t31497 t31907)
(.stop 95 t31499 t31907)))))))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t31742 t31915)
(.stop 47 t31742 t31916))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t31474 t31915)
(.stop 47 t31474 t31916))
(.right true 795078125000000000000000000
(.stop 95 t31477 t31915)
(.stop 47 t31477 t31916))))
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t31471 t31917)
(.stop 95 t31473 t31917))
(.stop 47 t31742 t31918))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t31474 t31919)
(.stop 63 t31474 t31920))
(.stop 47 t31474 t31918))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31481 t31917)
(.stop 95 t31478 t31917))
(.stop 47 t31477 t31918)))))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t31742 t31921)
(.stop 47 t31753 t31921))
(.left false 250000000000000000000000000
(.stop 47 t31742 t31922)
(.right true 1231953125000000000000000000
(.stop 47 t31753 t31923)
(.stop 31 t31753 t31924))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31621 t31893)
(.right false 562500000000000000000000000
(.stop 95 t31620 t31896)
(.stop 95 t31620 t31897)))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31621 t31894)
(.right false 562500000000000000000000000
(.stop 95 t31620 t31898)
(.stop 95 t31620 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t31600 t31900)
(.stop 95 t31600 t31901))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31633 t31893)
(.right false 562500000000000000000000000
(.stop 95 t31632 t31896)
(.stop 95 t31632 t31897)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t31633 t31894)
(.stop 63 t31633 t31895))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31632 t31898)
(.stop 95 t31632 t31899))
(.stop 95 t31632 t31895)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31635 t31896)
(.stop 159 t31634 t31896))
(.left true 318750000000000000000000000
(.stop 127 t31616 t31896)
(.stop 159 t31615 t31896)))
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t31897)
(.stop 127 t31616 t31897))
(.left false 562500000000000000000000000
(.stop 159 t31634 t31897)
(.stop 159 t31615 t31897))))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31601 t31898)
(.stop 127 t31603 t31898))
(.left false 562500000000000000000000000
(.stop 127 t31601 t31899)
(.stop 191 t31603 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t31599 t31900)
(.stop 127 t31599 t31901))))
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31623 t31896)
(.stop 127 t31627 t31896))
(.left false 687500000000000000000000000
(.stop 159 t31622 t31896)
(.stop 159 t31624 t31896)))
(.left true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31623 t31897)
(.stop 127 t31627 t31897))
(.left false 687500000000000000000000000
(.stop 127 t31622 t31897)
(.stop 127 t31624 t31897))))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t31697 t31898)
(.left false 687500000000000000000000000
(.stop 127 t31622 t31898)
(.stop 127 t31624 t31898)))
(.left true 318750000000000000000000000
(.stop 159 t31697 t31899)
(.left false 687500000000000000000000000
(.stop 127 t31622 t31899)
(.stop 127 t31624 t31899))))
(.right false 562500000000000000000000000
(.stop 127 t31605 t31900)
(.right true 562988281250000000000000000
(.stop 95 t31605 t31925)
(.stop 95 t31605 t31926)))))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31621 t31902)
(.stop 95 t31621 t31903))
(.right false 687500000000000000000000000
(.stop 127 t31620 t31902)
(.stop 127 t31620 t31903)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31621 t31904)
(.stop 95 t31621 t31905))
(.stop 127 t31621 t31927))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31620 t31904)
(.stop 95 t31620 t31905))
(.right false 687500000000000000000000000
(.stop 95 t31620 t31906)
(.stop 95 t31620 t31907)))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31633 t31928)
(.right false 687500000000000000000000000
(.stop 95 t31632 t31902)
(.stop 95 t31632 t31903)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31633 t31904)
(.stop 95 t31633 t31905))
(.stop 127 t31633 t31927))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31632 t31904)
(.stop 95 t31632 t31905))
(.right false 687500000000000000000000000
(.stop 95 t31632 t31906)
(.stop 95 t31632 t31907))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t31902)
(.stop 127 t31616 t31902))
(.left false 562500000000000000000000000
(.stop 127 t31635 t31903)
(.stop 127 t31616 t31903)))
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t31634 t31902)
(.stop 159 t31634 t31903))
(.right false 687500000000000000000000000
(.stop 127 t31615 t31902)
(.stop 127 t31615 t31903))))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t31601 t31904)
(.stop 191 t31603 t31904))
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t31905)
(.stop 127 t31616 t31905))
(.left false 562500000000000000000000000
(.stop 127 t31634 t31905)
(.stop 127 t31615 t31905))))
(.right false 687500000000000000000000000
(.stop 159 t31599 t31906)
(.left false 562500000000000000000000000
(.stop 95 t31601 t31907)
(.stop 95 t31603 t31907)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t31697 t31902)
(.stop 159 t31697 t31903))
(.right false 687500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31622 t31902)
(.stop 127 t31624 t31902))
(.stop 191 t31695 t31903)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t31697 t31904)
(.stop 127 t31697 t31905))
(.right false 687500000000000000000000000
(.stop 191 t31695 t31904)
(.stop 159 t31695 t31905)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31697 t31906)
(.stop 127 t31695 t31906))
(.left true 318750000000000000000000000
(.stop 127 t31697 t31907)
(.stop 127 t31695 t31907))))))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31658 t31893)
(.right false 562500000000000000000000000
(.stop 95 t31657 t31896)
(.stop 95 t31657 t31897)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t31658 t31894)
(.stop 63 t31658 t31895))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31657 t31898)
(.stop 95 t31657 t31899))
(.stop 127 t31657 t31895))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31679 t31893)
(.right false 562500000000000000000000000
(.stop 95 t31678 t31896)
(.stop 95 t31678 t31897)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t31679 t31894)
(.stop 63 t31679 t31895))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t31678 t31898)
(.stop 95 t31678 t31899))
(.right false 562500000000000000000000000
(.stop 95 t31678 t31900)
(.stop 95 t31678 t31901))))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31652 t31896)
(.stop 127 t31650 t31896))
(.stop 255 t31712 t31897))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t31651 t31896)
(.stop 191 t31649 t31896))
(.left false 812500000000000000000000000
(.stop 159 t31651 t31897)
(.stop 159 t31649 t31897))))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31662 t31896)
(.stop 127 t31666 t31896))
(.stop 255 t31714 t31897))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t31661 t31896)
(.stop 191 t31663 t31896))
(.left false 937500000000000000000000000
(.stop 159 t31661 t31897)
(.stop 159 t31663 t31897)))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31652 t31898)
(.stop 127 t31650 t31898))
(.left false 812500000000000000000000000
(.stop 159 t31651 t31898)
(.stop 159 t31649 t31898)))
(.left true 318750000000000000000000000
(.stop 159 t31712 t31899)
(.left false 812500000000000000000000000
(.stop 127 t31651 t31899)
(.stop 127 t31649 t31899))))
(.right false 562500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t31715 t31929)
(.stop 95 t31715 t31930))
(.left true 318750000000000000000000000
(.stop 95 t31712 t31901)
(.stop 127 t31711 t31901))))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31662 t31898)
(.stop 127 t31666 t31898))
(.left false 937500000000000000000000000
(.stop 159 t31661 t31898)
(.stop 159 t31663 t31898)))
(.left true 318750000000000000000000000
(.stop 159 t31714 t31899)
(.left false 937500000000000000000000000
(.stop 127 t31661 t31899)
(.stop 127 t31663 t31899))))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31659 t31929)
(.stop 95 t31659 t31930))
(.right true 562988281250000000000000000
(.stop 95 t31660 t31929)
(.stop 95 t31660 t31930)))
(.left true 318750000000000000000000000
(.stop 127 t31714 t31901)
(.right true 562988281250000000000000000
(.stop 127 t31713 t31925)
(.stop 95 t31713 t31926))))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t31658 t31928)
(.right false 687500000000000000000000000
(.stop 95 t31679 t31902)
(.stop 95 t31679 t31903)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31658 t31904)
(.stop 95 t31658 t31905))
(.stop 95 t31658 t31927))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31679 t31904)
(.stop 95 t31679 t31905))
(.right false 687500000000000000000000000
(.stop 63 t31679 t31906)
(.stop 95 t31679 t31907)))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31657 t31902)
(.stop 95 t31657 t31903))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31657 t31904)
(.stop 95 t31657 t31905))
(.right false 687500000000000000000000000
(.stop 95 t31657 t31906)
(.stop 95 t31657 t31907))))
(.right true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31678 t31902)
(.stop 95 t31678 t31903))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31678 t31904)
(.stop 95 t31678 t31905))
(.right false 687500000000000000000000000
(.stop 95 t31678 t31906)
(.stop 95 t31678 t31907))))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t31712 t31902)
(.stop 159 t31712 t31903))
(.right false 687500000000000000000000000
(.stop 191 t31711 t31902)
(.stop 159 t31711 t31903)))
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t31714 t31902)
(.stop 159 t31714 t31903))
(.right false 687500000000000000000000000
(.stop 191 t31713 t31902)
(.stop 159 t31713 t31903))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t31712 t31904)
(.stop 127 t31712 t31905))
(.right false 687500000000000000000000000
(.stop 159 t31711 t31904)
(.stop 159 t31711 t31905)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31712 t31906)
(.stop 127 t31711 t31906))
(.left true 318750000000000000000000000
(.stop 127 t31712 t31907)
(.stop 127 t31711 t31907))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t31714 t31904)
(.stop 127 t31714 t31905))
(.right false 687500000000000000000000000
(.stop 159 t31713 t31904)
(.stop 159 t31713 t31905)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31714 t31906)
(.stop 127 t31713 t31906))
(.left true 318750000000000000000000000
(.stop 127 t31714 t31907)
(.stop 127 t31713 t31907)))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31600 t31915)
(.stop 63 t31599 t31915))
(.stop 47 t31790 t31916))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31610 t31915)
(.stop 95 t31605 t31915))
(.stop 47 t31797 t31916)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t31600 t31919)
(.stop 63 t31600 t31920))
(.stop 95 t31599 t31917))
(.stop 63 t31790 t31918))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t31610 t31919)
(.stop 63 t31610 t31920))
(.right false 687500000000000000000000000
(.stop 63 t31605 t31919)
(.stop 95 t31605 t31920)))
(.stop 63 t31797 t31918))))
(.right false 625000000000000000000000000
(.stop 47 t31800 t31921)
(.right true 1231953125000000000000000000
(.stop 47 t31800 t31923)
(.stop 31 t31800 t31924))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31646 t31915)
(.stop 95 t31715 t31915))
(.stop 47 t31829 t31916))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31667 t31915)
(.right false 562500000000000000000000000
(.stop 63 t31732 t31931)
(.stop 95 t31732 t31932)))
(.stop 47 t31830 t31916)))
(.right true 1231953125000000000000000000
(.stop 47 t31833 t31933)
(.stop 31 t31833 t31934)))
(.right true 995312500000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31658 t31917)
(.stop 95 t31657 t31917))
(.left true 148750000000000000000000000
(.stop 63 t31679 t31917)
(.stop 95 t31678 t31917)))
(.left false 875000000000000000000000000
(.stop 47 t31646 t31918)
(.stop 63 t31667 t31918)))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t31715 t31919)
(.stop 95 t31715 t31920))
(.right false 687500000000000000000000000
(.stop 95 t31732 t31919)
(.stop 95 t31732 t31920)))
(.left false 875000000000000000000000000
(.stop 47 t31715 t31918)
(.stop 63 t31732 t31918))))
(.right true 1231953125000000000000000000
(.stop 63 t31833 t31923)
(.stop 31 t31833 t31924)))))))
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t31510 t31935)
(.stop 95 t31512 t31935))
(.left false 62500000000000000000000000
(.stop 95 t31510 t31936)
(.left true 255000000000000000000000000
(.stop 95 t31550 t31936)
(.left false 93750000000000000000000000
(.stop 95 t31568 t31936)
(.stop 95 t31570 t31936)))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t31510 t31937)
(.stop 95 t31512 t31937))
(.left false 62500000000000000000000000
(.stop 95 t31510 t31938)
(.right true 453769531250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31550 t31939)
(.stop 95 t31549 t31939))
(.stop 95 t31512 t31940))))
(.right false 812500000000000000000000000
(.stop 95 t31471 t31941)
(.left false 62500000000000000000000000
(.stop 95 t31510 t31942)
(.right true 562988281250000000000000000
(.stop 95 t31512 t31943)
(.stop 63 t31512 t31944))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31517 t31935)
(.left false 156250000000000000000000000
(.stop 95 t31552 t31935)
(.stop 95 t31553 t31935)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31576 t31936)
(.stop 95 t31575 t31936))
(.left false 156250000000000000000000000
(.stop 127 t31552 t31936)
(.right false 843750000000000000000000000
(.stop 95 t31553 t31945)
(.stop 127 t31553 t31946)))))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t31935)
(.stop 95 t31560 t31935))
(.left true 148750000000000000000000000
(.stop 95 t31561 t31936)
(.stop 95 t31560 t31936)))
(.right false 812500000000000000000000000
(.left false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31518 t31947)
(.stop 127 t31518 t31948))
(.right true 358203125000000000000000000
(.stop 127 t31519 t31947)
(.right false 781250000000000000000000000
(.stop 95 t31519 t31949)
(.stop 127 t31519 t31950))))
(.left false 218750000000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31518 t31951)
(.stop 127 t31518 t31952))
(.right true 358203125000000000000000000
(.stop 127 t31518 t31953)
(.right true 380957031250000000000000000
(.stop 127 t31518 t31954)
(.stop 127 t31518 t31955))))
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t31519 t31951)
(.stop 159 t31519 t31952))
(.right true 358203125000000000000000000
(.stop 127 t31519 t31953)
(.right true 380957031250000000000000000
(.stop 127 t31519 t31954)
(.stop 127 t31519 t31955))))))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31517 t31937)
(.right true 453769531250000000000000000
(.stop 95 t31516 t31956)
(.stop 95 t31516 t31957)))
(.left true 255000000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t31517 t31939)
(.stop 95 t31517 t31940))
(.right true 453769531250000000000000000
(.left false 156250000000000000000000000
(.stop 95 t31552 t31939)
(.stop 95 t31553 t31939))
(.stop 95 t31516 t31940))))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t31937)
(.stop 95 t31560 t31937))
(.right true 453769531250000000000000000
(.stop 127 t31506 t31956)
(.stop 95 t31506 t31957)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t31938)
(.stop 127 t31560 t31938))
(.right true 453769531250000000000000000
(.left false 218750000000000000000000000
(.stop 127 t31518 t31939)
(.right false 843750000000000000000000000
(.stop 95 t31519 t31958)
(.stop 95 t31519 t31959)))
(.stop 159 t31506 t31940)))))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t31484 t31941)
(.left true 255000000000000000000000000
(.stop 95 t31509 t31941)
(.stop 95 t31506 t31941)))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31484 t31943)
(.stop 63 t31484 t31944))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31509 t31943)
(.stop 63 t31509 t31944))
(.right true 562988281250000000000000000
(.stop 95 t31506 t31943)
(.stop 63 t31506 t31944))))))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t31510 t31960)
(.stop 95 t31510 t31961))
(.left true 255000000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t31550 t31960)
(.stop 95 t31550 t31961))
(.left false 93750000000000000000000000
(.stop 127 t31568 t31962)
(.right false 906250000000000000000000000
(.stop 95 t31570 t31960)
(.stop 95 t31570 t31961)))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t31510 t31963)
(.left false 31250000000000000000000000
(.stop 95 t31964 t31965)
(.stop 95 t31966 t31965)))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31550 t31969)
(.stop 95 t31550 t31970))
(.right true 358203125000000000000000000
(.stop 95 t31550 t31967)
(.left false 93750000000000000000000000
(.stop 95 t31973 t31968)
(.stop 95 t31974 t31968))))
(.left false 93750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31568 t31963)
(.right true 358203125000000000000000000
(.stop 95 t31568 t31967)
(.stop 95 t31568 t31968)))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31570 t31969)
(.stop 127 t31570 t31970))
(.right true 358203125000000000000000000
(.stop 95 t31570 t31967)
(.right true 380957031250000000000000000
(.stop 95 t31570 t31971)
(.stop 127 t31570 t31972))))))))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t31510 t31975)
(.stop 95 t31510 t31976))
(.right true 453769531250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31550 t31975)
(.right false 906250000000000000000000000
(.stop 95 t31549 t31977)
(.stop 127 t31549 t31978)))
(.right false 906250000000000000000000000
(.stop 95 t31512 t31979)
(.left true 255000000000000000000000000
(.stop 95 t31550 t31980)
(.stop 95 t31549 t31980)))))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31510 t31981)
(.stop 63 t31510 t31982))
(.right true 562988281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t31512 t31983)
(.stop 95 t31512 t31984))
(.stop 95 t31512 t31982))))
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31510 t31985)
(.stop 127 t31510 t31986))
(.right false 968750000000000000000000000
(.stop 95 t31510 t31987)
(.left false 31250000000000000000000000
(.stop 95 t31964 t31988)
(.stop 95 t31966 t31988))))
(.right true 453769531250000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31550 t31985)
(.left false 93750000000000000000000000
(.stop 95 t31973 t31986)
(.stop 95 t31974 t31986)))
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t31568 t31985)
(.stop 95 t31570 t31985))
(.left false 93750000000000000000000000
(.stop 95 t31568 t31986)
(.right true 432153320312500000000000000
(.stop 95 t31570 t31989)
(.stop 95 t31570 t31990)))))
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31550 t31987)
(.left false 93750000000000000000000000
(.stop 95 t31568 t31987)
(.stop 95 t31570 t31987)))
(.left true 255000000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t31973 t31988)
(.stop 95 t31974 t31988))
(.left false 93750000000000000000000000
(.stop 95 t31568 t31988)
(.stop 127 t31570 t31988))))))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31510 t31991)
(.stop 95 t31510 t31992))
(.stop 95 t31510 t31993))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31550 t31991)
(.stop 95 t31549 t31991))
(.left true 255000000000000000000000000
(.stop 95 t31550 t31992)
(.stop 95 t31549 t31992)))
(.stop 127 t31512 t31993))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31576 t31962)
(.right false 906250000000000000000000000
(.stop 95 t31575 t31960)
(.stop 95 t31575 t31961)))
(.left false 156250000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t31552 t31960)
(.right true 358203125000000000000000000
(.stop 95 t31552 t31994)
(.stop 127 t31552 t31995)))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31553 t31996)
(.stop 127 t31553 t31997))
(.right true 358203125000000000000000000
(.stop 127 t31553 t31994)
(.right true 380957031250000000000000000
(.stop 127 t31553 t31998)
(.stop 127 t31553 t31999))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31576 t31963)
(.stop 95 t31576 t31965))
(.right false 968750000000000000000000000
(.stop 127 t31575 t31963)
(.right true 358203125000000000000000000
(.stop 95 t31575 t31967)
(.stop 127 t31575 t31968))))
(.left false 156250000000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31552 t31969)
(.right true 380957031250000000000000000
(.stop 127 t31552 t32000)
(.stop 127 t31552 t32001)))
(.right true 358203125000000000000000000
(.stop 95 t31552 t31967)
(.right true 380957031250000000000000000
(.left false 140625000000000000000000000
(.stop 95 t32002 t31971)
(.stop 127 t32003 t31971))
(.left false 140625000000000000000000000
(.stop 127 t32002 t31972)
(.right false 984375000000000000000000000
(.stop 95 t32003 t32004)
(.stop 127 t32003 t32005))))))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t31553 t31969)
(.right true 380957031250000000000000000
(.left false 171875000000000000000000000
(.stop 127 t32006 t32000)
(.stop 127 t32007 t32000))
(.left false 171875000000000000000000000
(.stop 127 t32006 t32001)
(.right false 953125000000000000000000000
(.stop 127 t32007 t32008)
(.stop 127 t32007 t32009)))))
(.right true 358203125000000000000000000
(.left false 171875000000000000000000000
(.stop 127 t32006 t31967)
(.stop 127 t32007 t31967))
(.right true 380957031250000000000000000
(.left false 171875000000000000000000000
(.stop 127 t32006 t31971)
(.right false 984375000000000000000000000
(.stop 127 t32007 t32010)
(.stop 127 t32007 t32011)))
(.left false 171875000000000000000000000
(.right false 984375000000000000000000000
(.stop 127 t32006 t32004)
(.stop 127 t32006 t32005))
(.right false 984375000000000000000000000
(.stop 127 t32007 t32004)
(.stop 159 t32007 t32005)))))))))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t31962)
(.right false 906250000000000000000000000
(.stop 95 t31560 t31960)
(.stop 127 t31560 t31961)))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31561 t31963)
(.stop 95 t31561 t31965))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t31560 t31969)
(.stop 127 t31560 t31970))
(.right true 358203125000000000000000000
(.stop 95 t31560 t31967)
(.left false 218750000000000000000000000
(.stop 95 t32018 t31968)
(.stop 95 t32019 t31968))))))
(.right false 937500000000000000000000000
(.left false 218750000000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t31518 t31996)
(.right true 380957031250000000000000000
(.stop 127 t31518 t32012)
(.stop 127 t31518 t32013)))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31582 t31994)
(.stop 127 t31581 t31994))
(.right true 380957031250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31582 t31998)
(.stop 127 t31581 t31998))
(.left true 318750000000000000000000000
(.stop 95 t31582 t31999)
(.stop 127 t31581 t31999)))))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31580 t31996)
(.stop 127 t31579 t31996))
(.right true 380957031250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31580 t32012)
(.stop 127 t31579 t32012))
(.left true 318750000000000000000000000
(.stop 95 t31580 t32013)
(.stop 127 t31579 t32013))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31580 t31994)
(.stop 127 t31579 t31994))
(.right true 380957031250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31580 t31998)
(.stop 159 t31579 t31998))
(.left true 318750000000000000000000000
(.stop 127 t31580 t31999)
(.stop 159 t31579 t31999))))))
(.left false 218750000000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31582 t31969)
(.stop 127 t31581 t31969))
(.right true 380957031250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31582 t32000)
(.stop 159 t31581 t32000))
(.left true 318750000000000000000000000
(.stop 127 t31582 t32001)
(.left false 203125000000000000000000000
(.stop 127 t32014 t32001)
(.stop 127 t32015 t32001)))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31582 t31967)
(.stop 159 t31581 t31967))
(.right true 380957031250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31582 t31971)
(.left false 203125000000000000000000000
(.stop 127 t32014 t31971)
(.stop 127 t32015 t31971)))
(.left true 318750000000000000000000000
(.stop 127 t31582 t31972)
(.left false 203125000000000000000000000
(.stop 191 t32014 t31972)
(.stop 191 t32015 t31972))))))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31580 t31969)
(.stop 159 t31579 t31969))
(.right true 380957031250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31580 t32000)
(.stop 191 t31579 t32000))
(.left true 318750000000000000000000000
(.stop 127 t31580 t32001)
(.left false 234375000000000000000000000
(.stop 127 t32016 t32001)
(.stop 127 t32017 t32001)))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31580 t31967)
(.stop 159 t31579 t31967))
(.right true 380957031250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31580 t31971)
(.left false 234375000000000000000000000
(.stop 127 t32016 t31971)
(.stop 127 t32017 t31971)))
(.left true 318750000000000000000000000
(.stop 127 t31580 t31972)
(.left false 234375000000000000000000000
(.stop 159 t32016 t31972)
(.stop 127 t32017 t31972))))))))))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31576 t32020)
(.right true 453769531250000000000000000
(.stop 95 t31575 t31975)
(.stop 95 t31575 t31976)))
(.right true 453769531250000000000000000
(.left false 156250000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t31552 t31977)
(.stop 95 t31552 t31978))
(.right false 906250000000000000000000000
(.stop 95 t31553 t31977)
(.stop 127 t31553 t31978)))
(.right false 906250000000000000000000000
(.stop 95 t31516 t31979)
(.left false 156250000000000000000000000
(.stop 95 t31552 t31980)
(.stop 95 t31553 t31980)))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t32020)
(.right true 453769531250000000000000000
(.stop 127 t31560 t31975)
(.stop 127 t31560 t31976)))
(.right true 453769531250000000000000000
(.left false 218750000000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t31518 t31977)
(.stop 159 t31518 t31978))
(.right false 906250000000000000000000000
(.stop 127 t31519 t31977)
(.left true 318750000000000000000000000
(.stop 95 t31580 t31978)
(.stop 127 t31579 t31978))))
(.left false 218750000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t31518 t31979)
(.stop 95 t31518 t31980))
(.right false 906250000000000000000000000
(.stop 95 t31519 t31979)
(.stop 95 t31519 t31980))))))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31517 t31981)
(.stop 95 t31516 t31981))
(.stop 95 t31484 t31982))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t31981)
(.stop 95 t31560 t31981))
(.stop 95 t31509 t31982))
(.right true 562988281250000000000000000
(.stop 127 t31506 t31981)
(.stop 95 t31506 t31982)))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t31576 t32029)
(.right false 968750000000000000000000000
(.stop 95 t31576 t31987)
(.stop 95 t31576 t31988)))
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31575 t31985)
(.stop 95 t31575 t31986))
(.right false 968750000000000000000000000
(.stop 95 t31575 t31987)
(.stop 127 t31575 t31988))))
(.right true 453769531250000000000000000
(.left false 156250000000000000000000000
(.right false 968750000000000000000000000
(.right true 432153320312500000000000000
(.stop 127 t31552 t32021)
(.stop 95 t31552 t32022))
(.right true 432153320312500000000000000
(.right false 984375000000000000000000000
(.stop 127 t31552 t32023)
(.stop 127 t31552 t32024))
(.right false 984375000000000000000000000
(.stop 95 t31552 t32025)
(.stop 127 t31552 t32026))))
(.right false 968750000000000000000000000
(.right true 432153320312500000000000000
(.stop 159 t31553 t32021)
(.stop 127 t31553 t32022))
(.right true 432153320312500000000000000
(.left false 171875000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t32006 t32023)
(.stop 127 t32006 t32024))
(.right false 984375000000000000000000000
(.stop 127 t32007 t32023)
(.stop 127 t32007 t32024)))
(.right false 984375000000000000000000000
(.stop 127 t31553 t32025)
(.stop 127 t31553 t32026)))))
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t31552 t31987)
(.stop 127 t31553 t31987))
(.left false 156250000000000000000000000
(.right true 477661132812500000000000000
(.stop 95 t31552 t32027)
(.stop 95 t31552 t32028))
(.right true 477661132812500000000000000
(.stop 127 t31553 t32027)
(.stop 95 t31553 t32028))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t31561 t32029)
(.right false 968750000000000000000000000
(.stop 95 t31561 t31987)
(.stop 95 t31561 t31988)))
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31560 t31985)
(.stop 127 t31560 t31986))
(.right false 968750000000000000000000000
(.stop 95 t31560 t31987)
(.stop 127 t31560 t31988))))
(.right true 453769531250000000000000000
(.left false 218750000000000000000000000
(.right false 968750000000000000000000000
(.right true 432153320312500000000000000
(.left true 318750000000000000000000000
(.stop 95 t31582 t32021)
(.stop 127 t31581 t32021))
(.stop 127 t31518 t32022))
(.left true 318750000000000000000000000
(.stop 127 t31582 t31986)
(.right true 432153320312500000000000000
(.left false 203125000000000000000000000
(.stop 127 t32014 t31989)
(.stop 127 t32015 t31989))
(.stop 127 t31581 t31990))))
(.right false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31580 t31985)
(.stop 159 t31579 t31985))
(.left true 318750000000000000000000000
(.stop 127 t31580 t31986)
(.right true 432153320312500000000000000
(.stop 159 t31579 t31989)
(.stop 127 t31579 t31990)))))
(.right false 968750000000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t31518 t31987)
(.stop 127 t31519 t31987))
(.left false 218750000000000000000000000
(.right true 477661132812500000000000000
(.stop 127 t31518 t32027)
(.stop 95 t31518 t32028))
(.stop 127 t31519 t31988))))))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31517 t31991)
(.left true 148750000000000000000000000
(.stop 95 t31576 t31992)
(.stop 95 t31575 t31992)))
(.right false 968750000000000000000000000
(.stop 95 t31516 t31991)
(.left false 156250000000000000000000000
(.stop 95 t31552 t31992)
(.stop 95 t31553 t31992))))
(.left true 255000000000000000000000000
(.stop 95 t31517 t31993)
(.stop 95 t31516 t31993)))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31561 t32030)
(.right false 968750000000000000000000000
(.stop 95 t31560 t31991)
(.stop 95 t31560 t31992)))
(.left true 148750000000000000000000000
(.stop 95 t31561 t31993)
(.stop 95 t31560 t31993)))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 127 t31506 t31991)
(.stop 159 t31506 t31992))
(.stop 95 t31506 t31993)))))))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31524 t31935)
(.left false 312500000000000000000000000
(.stop 95 t31593 t31936)
(.stop 95 t31594 t31936)))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31522 t31935)
(.stop 127 t31522 t31936))
(.right false 812500000000000000000000000
(.stop 95 t31523 t31935)
(.stop 95 t31523 t31936))))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.left false 281250000000000000000000000
(.right true 358203125000000000000000000
(.right false 781250000000000000000000000
(.stop 127 t31529 t32031)
(.stop 127 t31529 t32032))
(.right false 781250000000000000000000000
(.stop 127 t31529 t31949)
(.stop 127 t31529 t31950)))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31588 t31947)
(.stop 159 t31587 t31947))
(.right false 781250000000000000000000000
(.stop 127 t31531 t31949)
(.left true 318750000000000000000000000
(.stop 95 t31588 t31950)
(.stop 127 t31587 t31950)))))
(.left false 281250000000000000000000000
(.right true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 159 t31529 t31951)
(.left true 318750000000000000000000000
(.stop 95 t31590 t31953)
(.stop 127 t31589 t31953)))
(.right false 843750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t31590 t31952)
(.stop 127 t31589 t31952))
(.left true 318750000000000000000000000
(.stop 127 t31590 t32033)
(.stop 159 t31589 t32033))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31588 t32034)
(.right false 843750000000000000000000000
(.stop 127 t31587 t31951)
(.stop 127 t31587 t31953)))
(.right false 843750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31588 t31952)
(.stop 127 t31587 t31952))
(.left true 318750000000000000000000000
(.stop 127 t31588 t32033)
(.stop 159 t31587 t32033))))))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t31591 t31935)
(.stop 127 t31592 t31935))
(.left false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t31535 t31947)
(.stop 159 t31535 t31948))
(.right true 358203125000000000000000000
(.stop 127 t31536 t31947)
(.stop 159 t31536 t31948))))
(.left true 318750000000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t31591 t31936)
(.stop 127 t31592 t31936))
(.left false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t31535 t32034)
(.right false 843750000000000000000000000
(.stop 127 t31535 t31952)
(.stop 127 t31535 t32033)))
(.right true 358203125000000000000000000
(.stop 159 t31536 t32034)
(.stop 159 t31536 t32035)))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31524 t31937)
(.left false 312500000000000000000000000
(.stop 95 t31593 t31938)
(.stop 95 t31594 t31938)))
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t31522 t31937)
(.stop 95 t31523 t31937))
(.left false 312500000000000000000000000
(.stop 127 t31522 t31938)
(.stop 127 t31523 t31938))))
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31524 t31941)
(.left false 312500000000000000000000000
(.stop 95 t31522 t31941)
(.stop 95 t31523 t31941)))
(.left true 148750000000000000000000000
(.stop 159 t31524 t31942)
(.left false 312500000000000000000000000
(.stop 95 t31522 t31942)
(.stop 95 t31523 t31942)))))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.right true 453769531250000000000000000
(.left false 281250000000000000000000000
(.stop 95 t31529 t31956)
(.stop 127 t31531 t31956))
(.stop 95 t31492 t31957))
(.right true 453769531250000000000000000
(.left false 281250000000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t31529 t31958)
(.stop 127 t31529 t31959))
(.stop 255 t31531 t31939))
(.left false 281250000000000000000000000
(.stop 95 t31529 t31940)
(.stop 127 t31531 t31940))))
(.right false 812500000000000000000000000
(.right true 453769531250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31534 t31956)
(.stop 127 t31533 t31956))
(.stop 127 t31493 t31957))
(.left true 318750000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31534 t31939)
(.stop 127 t31534 t31940))
(.right true 453769531250000000000000000
(.stop 191 t31533 t31939)
(.stop 127 t31533 t31940)))))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31492 t31941)
(.right true 562988281250000000000000000
(.stop 95 t31492 t31943)
(.stop 95 t31492 t31944)))
(.right false 812500000000000000000000000
(.stop 95 t31493 t31941)
(.stop 127 t31493 t31942))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t31593 t31962)
(.stop 95 t31594 t31962))
(.left false 312500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t32041 t32038)
(.stop 95 t32040 t32038))
(.left true 79687500000000000000000000
(.stop 95 t32043 t32038)
(.stop 95 t32042 t32038))))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t31522 t31960)
(.stop 127 t31522 t31961))
(.right false 968750000000000000000000000
(.stop 127 t31522 t31963)
(.stop 127 t31522 t31965)))
(.right false 937500000000000000000000000
(.stop 127 t31523 t31962)
(.stop 127 t31523 t32038))))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t31593 t32020)
(.stop 95 t31594 t32020))
(.left false 312500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31522 t31975)
(.stop 95 t31522 t31976))
(.stop 127 t31523 t32020)))
(.left true 148750000000000000000000000
(.right true 562988281250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t31593 t31981)
(.stop 95 t31594 t31981))
(.stop 95 t31524 t31982))
(.left false 312500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31522 t31981)
(.stop 95 t31522 t31982))
(.stop 127 t31523 t32044))))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.left false 312500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31593 t32029)
(.right false 968750000000000000000000000
(.stop 95 t31593 t31987)
(.stop 95 t31593 t31988)))
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t32043 t32029)
(.stop 95 t32043 t32039))
(.stop 95 t32042 t32045)))
(.left false 312500000000000000000000000
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31522 t31985)
(.stop 95 t31522 t31986))
(.stop 159 t31522 t32039))
(.right true 453769531250000000000000000
(.stop 127 t31523 t32029)
(.stop 127 t31523 t32039))))
(.left true 148750000000000000000000000
(.right true 562988281250000000000000000
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31593 t31991)
(.stop 95 t31593 t31992))
(.right false 968750000000000000000000000
(.stop 95 t31594 t31991)
(.stop 95 t31594 t31992)))
(.left false 312500000000000000000000000
(.stop 95 t31593 t31993)
(.stop 95 t31594 t31993)))
(.left false 312500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31522 t32030)
(.stop 95 t31522 t31993))
(.right true 562988281250000000000000000
(.stop 95 t31523 t32030)
(.stop 95 t31523 t31993)))))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.left false 281250000000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31590 t31996)
(.stop 127 t31589 t31996))
(.left true 318750000000000000000000000
(.stop 127 t31590 t31997)
(.right true 380957031250000000000000000
(.stop 127 t31589 t32012)
(.stop 127 t31589 t32013))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31590 t31994)
(.stop 159 t31589 t31994))
(.left true 318750000000000000000000000
(.stop 127 t31590 t31995)
(.right true 380957031250000000000000000
(.stop 159 t31589 t31998)
(.stop 159 t31589 t31999)))))
(.left true 318750000000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t31588 t31960)
(.stop 127 t31588 t31961))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t31587 t31996)
(.stop 191 t31587 t31997))
(.right true 358203125000000000000000000
(.stop 159 t31587 t31994)
(.stop 191 t31587 t31995)))))
(.left false 281250000000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31590 t31969)
(.stop 159 t31589 t31969))
(.left true 318750000000000000000000000
(.stop 127 t31590 t31970)
(.right true 380957031250000000000000000
(.stop 159 t31589 t32000)
(.stop 159 t31589 t32001))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31590 t31967)
(.stop 159 t31589 t31967))
(.left true 318750000000000000000000000
(.stop 127 t31590 t31968)
(.right true 380957031250000000000000000
(.stop 159 t31589 t31971)
(.stop 159 t31589 t31972)))))
(.left true 318750000000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t31588 t31963)
(.stop 127 t31588 t31965))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t31587 t31969)
(.stop 191 t31587 t31970))
(.right true 358203125000000000000000000
(.stop 127 t31587 t31967)
(.stop 191 t31587 t31968))))))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.left false 343750000000000000000000000
(.stop 191 t31591 t31962)
(.stop 127 t31592 t31962))
(.left false 343750000000000000000000000
(.right false 906250000000000000000000000
(.stop 255 t31535 t31960)
(.stop 255 t31535 t31961))
(.right true 358203125000000000000000000
(.stop 159 t31536 t32036)
(.stop 159 t31536 t32037))))
(.left true 318750000000000000000000000
(.left false 343750000000000000000000000
(.stop 191 t31591 t32038)
(.stop 127 t31592 t32038))
(.left false 343750000000000000000000000
(.right false 968750000000000000000000000
(.stop 191 t31535 t31963)
(.stop 191 t31535 t31965))
(.stop 359 t31536 t32038)))))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.right true 453769531250000000000000000
(.left false 281250000000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t31529 t31977)
(.stop 159 t31529 t31978))
(.right false 906250000000000000000000000
(.stop 127 t31531 t31977)
(.stop 127 t31531 t31978)))
(.left false 281250000000000000000000000
(.stop 159 t31529 t31976)
(.stop 127 t31531 t31976)))
(.right true 562988281250000000000000000
(.stop 127 t31492 t31981)
(.stop 95 t31492 t31982)))
(.right true 503828125000000000000000000
(.right true 453769531250000000000000000
(.left false 281250000000000000000000000
(.right false 968750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31590 t31985)
(.stop 127 t31589 t31985))
(.left true 318750000000000000000000000
(.stop 127 t31590 t31986)
(.stop 127 t31589 t31986)))
(.right false 968750000000000000000000000
(.stop 159 t31531 t31985)
(.stop 159 t31531 t31986)))
(.right false 968750000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t31529 t31987)
(.stop 127 t31531 t31987))
(.left false 281250000000000000000000000
(.stop 127 t31529 t31988)
(.stop 127 t31531 t31988))))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31492 t31991)
(.stop 127 t31492 t31992))
(.stop 95 t31492 t31993))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.right true 453769531250000000000000000
(.stop 159 t31534 t31975)
(.stop 127 t31534 t31976))
(.right true 453769531250000000000000000
(.left false 343750000000000000000000000
(.stop 127 t31535 t31975)
(.stop 127 t31536 t31975))
(.stop 127 t31533 t31976)))
(.left true 318750000000000000000000000
(.right true 453769531250000000000000000
(.stop 159 t31534 t32029)
(.stop 127 t31534 t32039))
(.right true 453769531250000000000000000
(.left false 343750000000000000000000000
(.stop 127 t31535 t32029)
(.stop 127 t31536 t32029))
(.stop 159 t31533 t32039))))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t31493 t31981)
(.stop 95 t31493 t31982))
(.right true 562988281250000000000000000
(.stop 127 t31493 t32030)
(.stop 95 t31493 t31993))))))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31503 t31935)
(.stop 127 t31503 t31936))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t31545 t31935)
(.stop 95 t31546 t31935))
(.left false 437500000000000000000000000
(.stop 95 t31545 t31936)
(.stop 95 t31546 t31936))))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31503 t31937)
(.stop 159 t31503 t31938))
(.right false 812500000000000000000000000
(.stop 95 t31503 t31941)
(.stop 95 t31503 t31942)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t31545 t31937)
(.stop 95 t31546 t31937))
(.left false 437500000000000000000000000
(.stop 95 t31545 t31938)
(.stop 95 t31546 t31938)))
(.right false 812500000000000000000000000
(.stop 95 t31502 t31941)
(.left false 437500000000000000000000000
(.stop 95 t31545 t31942)
(.stop 95 t31546 t31942))))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t31544 t31935)
(.left false 406250000000000000000000000
(.stop 159 t31595 t31935)
(.stop 159 t31596 t31935)))
(.left true 318750000000000000000000000
(.stop 191 t31544 t31936)
(.left false 406250000000000000000000000
(.stop 191 t31595 t31936)
(.stop 159 t31596 t31936))))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31542 t31935)
(.stop 191 t31541 t31935))
(.left true 318750000000000000000000000
(.stop 127 t31542 t31936)
(.stop 159 t31541 t31936))))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31544 t31937)
(.stop 159 t31543 t31937))
(.left true 318750000000000000000000000
(.stop 127 t31544 t31938)
(.stop 159 t31543 t31938)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31542 t31937)
(.stop 127 t31541 t31937))
(.left true 318750000000000000000000000
(.stop 127 t31542 t31938)
(.stop 127 t31541 t31938))))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t31497 t31941)
(.stop 95 t31499 t31941))
(.left false 437500000000000000000000000
(.stop 127 t31497 t31942)
(.stop 127 t31499 t31942))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31598 t31962)
(.stop 95 t31597 t31962))
(.left true 79687500000000000000000000
(.stop 127 t31598 t32038)
(.stop 127 t31597 t32038)))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t31545 t31962)
(.stop 95 t31546 t31962))
(.left false 437500000000000000000000000
(.stop 127 t31545 t32038)
(.stop 127 t31546 t32038))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31598 t32020)
(.stop 95 t31597 t32020))
(.right true 562988281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31598 t31981)
(.stop 95 t31597 t31981))
(.stop 95 t31503 t31982)))
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31598 t32029)
(.right false 968750000000000000000000000
(.stop 95 t31598 t31987)
(.stop 95 t31598 t31988)))
(.left false 437500000000000000000000000
(.stop 95 t32047 t32045)
(.stop 95 t32048 t32045)))
(.right true 562988281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31598 t31991)
(.stop 95 t31598 t31992))
(.stop 95 t31597 t32030))
(.left true 79687500000000000000000000
(.stop 95 t31598 t31993)
(.stop 95 t31597 t31993)))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t31545 t32020)
(.stop 95 t31546 t32020))
(.left false 437500000000000000000000000
(.stop 127 t31545 t32045)
(.stop 127 t31546 t32045)))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t31545 t32044)
(.stop 95 t31546 t32044))
(.left false 437500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31545 t32030)
(.stop 95 t31545 t31993))
(.stop 127 t31546 t32046))))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t31544 t31962)
(.left false 406250000000000000000000000
(.stop 159 t31595 t31962)
(.stop 159 t31596 t31962)))
(.left true 318750000000000000000000000
(.stop 159 t31544 t32038)
(.left false 406250000000000000000000000
(.stop 159 t31595 t32038)
(.stop 127 t31596 t32038))))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31542 t31962)
(.stop 127 t31542 t32038))
(.right false 937500000000000000000000000
(.stop 159 t31541 t31962)
(.stop 159 t31541 t32038))))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31544 t32020)
(.stop 191 t31543 t32020))
(.left true 318750000000000000000000000
(.stop 127 t31544 t32045)
(.stop 191 t31543 t32045)))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31542 t32020)
(.stop 127 t31541 t32020))
(.left true 318750000000000000000000000
(.stop 127 t31542 t32045)
(.stop 127 t31541 t32045))))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 191 t31497 t32044)
(.stop 159 t31499 t32044))
(.left false 437500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t31497 t32030)
(.stop 95 t31497 t31993))
(.left true 318750000000000000000000000
(.stop 127 t31542 t32046)
(.stop 127 t31541 t32046))))))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t31471 t32049)
(.stop 63 t31471 t32050))
(.right false 812500000000000000000000000
(.stop 63 t31473 t32049)
(.stop 95 t31473 t32050)))
(.left false 125000000000000000000000000
(.stop 63 t31471 t32051)
(.stop 63 t31473 t32051)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31491 t32049)
(.stop 63 t31488 t32049))
(.left true 255000000000000000000000000
(.stop 95 t31491 t32050)
(.stop 95 t31488 t32050)))
(.stop 95 t31474 t32051))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31481 t32049)
(.left true 148750000000000000000000000
(.stop 63 t31503 t32050)
(.stop 95 t31502 t32050)))
(.right false 812500000000000000000000000
(.stop 95 t31478 t32049)
(.stop 95 t31478 t32050)))
(.right false 812500000000000000000000000
(.stop 47 t31477 t32052)
(.stop 63 t31477 t32053)))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t31742 t32054)
(.stop 31 t31742 t32055))
(.right true 1231953125000000000000000000
(.stop 47 t31753 t32054)
(.stop 31 t31753 t32055))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31471 t32056)
(.right true 708613281250000000000000000
(.stop 95 t31471 t32057)
(.stop 63 t31471 t32058)))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t31484 t32056)
(.stop 95 t31486 t32056))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t31484 t32057)
(.stop 63 t31484 t32058))
(.right true 708613281250000000000000000
(.stop 127 t31486 t32057)
(.stop 63 t31486 t32058)))))
(.right false 937500000000000000000000000
(.stop 95 t31742 t32059)
(.left false 125000000000000000000000000
(.stop 63 t31471 t32060)
(.stop 63 t31473 t32060))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31524 t32056)
(.stop 95 t31908 t32056))
(.left false 312500000000000000000000000
(.stop 95 t31492 t32056)
(.stop 95 t31493 t32056)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t31524 t32057)
(.stop 63 t31524 t32058))
(.right true 708613281250000000000000000
(.stop 95 t31908 t32057)
(.stop 63 t31908 t32058)))
(.left false 312500000000000000000000000
(.stop 95 t31492 t32061)
(.stop 95 t31493 t32061))))
(.right false 937500000000000000000000000
(.stop 63 t31474 t32059)
(.left true 255000000000000000000000000
(.stop 63 t31491 t32060)
(.stop 63 t31488 t32060))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31503 t32056)
(.stop 95 t31502 t32056))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t31503 t32057)
(.stop 63 t31503 t32058))
(.stop 127 t31502 t32061)))
(.right false 937500000000000000000000000
(.stop 127 t31478 t32056)
(.left false 437500000000000000000000000
(.stop 95 t31497 t32061)
(.stop 95 t31499 t32061))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t31481 t32059)
(.stop 63 t31478 t32059))
(.left true 255000000000000000000000000
(.stop 95 t31481 t32060)
(.stop 63 t31478 t32060))))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t31742 t32062)
(.stop 47 t31742 t32063))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t31474 t32062)
(.stop 63 t31477 t32062))
(.stop 47 t31753 t32063))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31621 t31935)
(.left true 79687500000000000000000000
(.stop 95 t31710 t31936)
(.stop 95 t31709 t31936)))
(.right false 812500000000000000000000000
(.stop 127 t31620 t31935)
(.left false 562500000000000000000000000
(.stop 95 t31705 t31936)
(.stop 95 t31706 t31936))))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31621 t31937)
(.left true 79687500000000000000000000
(.stop 95 t31710 t31938)
(.stop 95 t31709 t31938)))
(.right false 812500000000000000000000000
(.stop 95 t31621 t31941)
(.right true 562988281250000000000000000
(.stop 95 t31621 t31943)
(.stop 95 t31621 t31944))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31620 t31937)
(.left false 562500000000000000000000000
(.stop 95 t31705 t31938)
(.stop 95 t31706 t31938)))
(.right false 812500000000000000000000000
(.stop 95 t31620 t31941)
(.stop 127 t31620 t31942)))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31633 t31935)
(.left true 79687500000000000000000000
(.stop 95 t31704 t31936)
(.stop 95 t31702 t31936)))
(.right false 812500000000000000000000000
(.stop 127 t31632 t31935)
(.stop 127 t31632 t31936)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31633 t31937)
(.left true 79687500000000000000000000
(.stop 95 t31704 t31938)
(.stop 95 t31702 t31938)))
(.right false 812500000000000000000000000
(.stop 95 t31633 t31941)
(.left true 79687500000000000000000000
(.stop 95 t31704 t31942)
(.stop 95 t31702 t31942))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31632 t31937)
(.stop 127 t31632 t31938))
(.right false 812500000000000000000000000
(.stop 95 t31632 t31941)
(.stop 127 t31632 t31942))))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31710 t31962)
(.stop 95 t31709 t31962))
(.left true 79687500000000000000000000
(.stop 127 t31710 t32038)
(.stop 95 t31709 t32038)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31704 t31962)
(.stop 95 t31702 t31962))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31704 t31963)
(.stop 95 t31704 t31965))
(.stop 95 t31702 t32038))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31710 t32020)
(.stop 95 t31709 t32020))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31710 t31981)
(.stop 95 t31710 t31982))
(.stop 95 t31709 t32044)))
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t31710 t32029)
(.right false 968750000000000000000000000
(.stop 95 t31710 t31987)
(.stop 95 t31710 t31988)))
(.stop 95 t31709 t32045))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31710 t31991)
(.stop 95 t31710 t31992))
(.stop 95 t31710 t31993))
(.right true 562988281250000000000000000
(.stop 95 t31709 t32030)
(.stop 95 t31709 t31993)))))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31704 t32020)
(.stop 95 t31702 t32020))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31704 t31981)
(.stop 95 t31704 t31982))
(.stop 95 t31702 t32044)))
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31704 t31985)
(.stop 95 t31704 t31986))
(.right false 968750000000000000000000000
(.stop 95 t31704 t31987)
(.stop 95 t31704 t31988)))
(.stop 95 t31702 t32045))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31704 t31991)
(.stop 95 t31704 t31992))
(.stop 95 t31704 t31993))
(.stop 127 t31702 t32046))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31705 t31962)
(.stop 95 t31706 t31962))
(.left true 207187500000000000000000000
(.stop 95 t31708 t32038)
(.stop 127 t31707 t32038)))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31705 t32020)
(.stop 95 t31706 t32020))
(.left false 562500000000000000000000000
(.stop 127 t31705 t32045)
(.stop 95 t31706 t32045)))
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31705 t32044)
(.stop 95 t31706 t32044))
(.left false 562500000000000000000000000
(.stop 127 t31705 t32046)
(.stop 127 t31706 t32046)))))
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31632 t31962)
(.stop 127 t31632 t32038))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31632 t32020)
(.stop 127 t31632 t32045))
(.right false 937500000000000000000000000
(.stop 127 t31632 t32044)
(.left true 207187500000000000000000000
(.stop 95 t32069 t32046)
(.stop 95 t32068 t32046))))))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t31935)
(.stop 127 t31616 t31935))
(.left false 562500000000000000000000000
(.stop 127 t31635 t31936)
(.stop 127 t31616 t31936)))
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31634 t31935)
(.stop 127 t31634 t31936))
(.stop 191 t31615 t32064)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t31937)
(.stop 127 t31616 t31937))
(.left false 562500000000000000000000000
(.stop 127 t31635 t31938)
(.stop 127 t31616 t31938)))
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31634 t31937)
(.stop 127 t31615 t31937))
(.left false 562500000000000000000000000
(.stop 127 t31634 t31938)
(.stop 127 t31615 t31938))))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t32066 t31941)
(.stop 127 t32065 t31941))
(.left true 318750000000000000000000000
(.stop 159 t32066 t31942)
(.stop 159 t32065 t31942)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t31697 t31935)
(.stop 159 t31697 t31936))
(.right false 812500000000000000000000000
(.stop 159 t31695 t31935)
(.stop 159 t31695 t31936)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t31697 t31937)
(.stop 159 t31697 t31938))
(.right false 812500000000000000000000000
(.stop 159 t31695 t31937)
(.stop 127 t31695 t31938)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t31697 t31941)
(.stop 127 t31695 t31941))
(.left true 318750000000000000000000000
(.stop 127 t31697 t31942)
(.stop 127 t31695 t31942))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t31962)
(.stop 127 t31616 t31962))
(.left false 562500000000000000000000000
(.stop 127 t31635 t32038)
(.stop 127 t31616 t32038)))
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31634 t31962)
(.stop 127 t31634 t32038))
(.stop 159 t31615 t32067)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31635 t32020)
(.stop 127 t31616 t32020))
(.left false 562500000000000000000000000
(.stop 127 t31635 t32045)
(.stop 127 t31616 t32045)))
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31634 t32020)
(.stop 127 t31615 t32020))
(.stop 191 t32065 t32045)))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 191 t32066 t32044)
(.stop 159 t32065 t32044))
(.left true 318750000000000000000000000
(.stop 191 t32066 t32046)
(.stop 159 t32065 t32046)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t31697 t31962)
(.stop 127 t31697 t32038))
(.right false 937500000000000000000000000
(.stop 159 t31695 t31962)
(.stop 127 t31695 t32038)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31697 t32020)
(.stop 127 t31697 t32045))
(.right false 937500000000000000000000000
(.stop 127 t31695 t32020)
(.stop 127 t31695 t32045)))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31697 t32044)
(.stop 127 t31697 t32046))
(.right false 937500000000000000000000000
(.stop 127 t31695 t32044)
(.stop 127 t31695 t32046))))))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31658 t31935)
(.left true 79687500000000000000000000
(.stop 95 t31738 t31936)
(.stop 95 t31737 t31936)))
(.left true 79687500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31740 t31935)
(.stop 95 t31740 t31936))
(.stop 95 t31739 t32064)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31658 t31937)
(.left true 79687500000000000000000000
(.stop 95 t31738 t31938)
(.stop 95 t31737 t31938)))
(.right false 812500000000000000000000000
(.stop 95 t31658 t31941)
(.left true 79687500000000000000000000
(.stop 95 t31738 t31942)
(.stop 95 t31737 t31942))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31679 t31937)
(.left true 79687500000000000000000000
(.stop 95 t31740 t31938)
(.stop 95 t31739 t31938)))
(.right false 812500000000000000000000000
(.stop 95 t31679 t31941)
(.left true 79687500000000000000000000
(.stop 95 t31740 t31942)
(.stop 95 t31739 t31942))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31657 t31935)
(.stop 127 t31657 t31936))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31657 t31937)
(.stop 127 t31657 t31938))
(.right false 812500000000000000000000000
(.stop 95 t31657 t31941)
(.stop 127 t31657 t31942))))
(.right true 412812500000000000000000000
(.left true 207187500000000000000000000
(.stop 95 t31736 t32064)
(.stop 127 t31735 t32064))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31678 t31937)
(.stop 127 t31678 t31938))
(.right false 812500000000000000000000000
(.stop 95 t31678 t31941)
(.stop 95 t31678 t31942))))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31738 t31962)
(.stop 95 t31737 t31962))
(.left true 79687500000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t32075 t32038)
(.stop 95 t32074 t32038))
(.stop 95 t31737 t32038)))
(.left true 79687500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31740 t31962)
(.left true 41171875000000000000000000
(.stop 95 t32077 t32038)
(.stop 95 t32076 t32038)))
(.stop 127 t31739 t32067)))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31738 t32020)
(.stop 95 t31737 t32020))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31738 t31981)
(.stop 95 t31738 t31982))
(.stop 95 t31737 t32044)))
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31738 t31985)
(.stop 95 t31738 t31986))
(.right false 968750000000000000000000000
(.stop 95 t31738 t31987)
(.stop 95 t31738 t31988)))
(.stop 95 t31737 t32045))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31738 t31991)
(.stop 95 t31738 t31992))
(.stop 95 t31738 t31993))
(.stop 95 t31737 t32046))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31740 t32020)
(.stop 95 t31739 t32020))
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.left true 41171875000000000000000000
(.stop 95 t32077 t32029)
(.stop 95 t32076 t32029))
(.right false 968750000000000000000000000
(.stop 95 t31740 t31987)
(.stop 95 t31740 t31988)))
(.stop 95 t31739 t32045)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t31740 t31981)
(.stop 95 t31740 t31982))
(.stop 95 t31739 t32044))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t31740 t31991)
(.stop 95 t31740 t31992))
(.stop 95 t31740 t31993))
(.stop 95 t31739 t32046))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31657 t31962)
(.stop 127 t31657 t32038))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31657 t32020)
(.stop 127 t31657 t32045))
(.right false 937500000000000000000000000
(.stop 127 t31657 t32044)
(.stop 127 t31657 t32046))))
(.right true 412812500000000000000000000
(.left true 207187500000000000000000000
(.stop 95 t31736 t32067)
(.stop 95 t31735 t32067))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31678 t32020)
(.stop 127 t31678 t32045))
(.right false 937500000000000000000000000
(.stop 127 t31678 t32044)
(.stop 127 t31678 t32046)))))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t31712 t31935)
(.stop 127 t31712 t31936))
(.right false 812500000000000000000000000
(.stop 159 t31711 t31935)
(.stop 127 t31711 t31936)))
(.left true 318750000000000000000000000
(.left true 292187500000000000000000000
(.stop 127 t32071 t32064)
(.stop 127 t32070 t32064))
(.right false 812500000000000000000000000
(.stop 127 t31713 t31935)
(.stop 127 t31713 t31936))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31712 t31937)
(.stop 127 t31712 t31938))
(.right false 812500000000000000000000000
(.stop 127 t31711 t31937)
(.stop 127 t31711 t31938)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31712 t31941)
(.stop 127 t31712 t31942))
(.right false 812500000000000000000000000
(.stop 127 t31711 t31941)
(.stop 127 t31711 t31942))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31714 t31937)
(.stop 127 t31714 t31938))
(.right false 812500000000000000000000000
(.stop 127 t31713 t31937)
(.stop 127 t31713 t31938)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t31714 t31941)
(.stop 127 t31714 t31942))
(.right false 812500000000000000000000000
(.stop 127 t31713 t31941)
(.stop 127 t31713 t31942))))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 255 t31712 t32067)
(.stop 159 t31711 t32067))
(.left true 318750000000000000000000000
(.stop 159 t31714 t32067)
(.stop 127 t31713 t32067)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31712 t32020)
(.stop 127 t31712 t32045))
(.stop 159 t31711 t32072))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31712 t32044)
(.stop 127 t31712 t32046))
(.right false 937500000000000000000000000
(.stop 127 t31711 t32044)
(.stop 95 t31711 t32046))))
(.left true 318750000000000000000000000
(.right true 503828125000000000000000000
(.stop 191 t31714 t32072)
(.right false 937500000000000000000000000
(.stop 127 t31714 t32044)
(.stop 127 t31714 t32046)))
(.right true 503828125000000000000000000
(.stop 159 t31713 t32072)
(.stop 159 t31713 t32073))))))))
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31600 t32049)
(.left true 148750000000000000000000000
(.stop 63 t31621 t32050)
(.stop 95 t31620 t32050)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t31633 t32049)
(.stop 95 t31633 t32050))
(.right false 812500000000000000000000000
(.stop 63 t31632 t32049)
(.stop 95 t31632 t32050))))
(.left false 625000000000000000000000000
(.stop 95 t31600 t32051)
(.stop 95 t31610 t32051)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31599 t32049)
(.stop 95 t31599 t32050))
(.stop 63 t31599 t32051))
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31605 t32049)
(.stop 95 t31605 t32050))
(.stop 63 t31605 t32051))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t31790 t32054)
(.stop 47 t31797 t32054))
(.stop 31 t31800 t32055)))
(.right true 995312500000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t31621 t32056)
(.stop 95 t31620 t32056))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t31621 t32057)
(.stop 63 t31621 t32058))
(.stop 95 t31620 t32061)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31633 t32056)
(.right true 708613281250000000000000000
(.stop 95 t31633 t32057)
(.stop 95 t31633 t32058)))
(.right false 937500000000000000000000000
(.stop 95 t31632 t32056)
(.stop 95 t31632 t32061))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t31600 t32059)
(.stop 95 t31600 t32060))
(.right false 937500000000000000000000000
(.stop 95 t31610 t32059)
(.left true 148750000000000000000000000
(.stop 63 t31633 t32060)
(.stop 63 t31632 t32060)))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31599 t32056)
(.stop 127 t31599 t32061))
(.stop 95 t31599 t32078))
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31605 t32056)
(.stop 127 t31605 t32061))
(.stop 95 t31605 t32078))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t31790 t32079)
(.stop 47 t31790 t32080))
(.right false 937500000000000000000000000
(.stop 47 t31797 t32079)
(.stop 63 t31797 t32080)))
(.stop 47 t31800 t32063))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t31658 t32049)
(.stop 95 t31658 t32050))
(.right false 812500000000000000000000000
(.stop 63 t31657 t32049)
(.stop 95 t31657 t32050)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t31679 t32049)
(.stop 95 t31679 t32050))
(.stop 127 t31678 t32081)))
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t31646 t32052)
(.stop 63 t31646 t32053))
(.right false 812500000000000000000000000
(.stop 63 t31667 t32052)
(.stop 95 t31667 t32053))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t31715 t32049)
(.stop 95 t31715 t32050))
(.right false 812500000000000000000000000
(.stop 95 t31732 t32049)
(.stop 95 t31732 t32050)))
(.left false 875000000000000000000000000
(.stop 63 t31715 t32051)
(.stop 63 t31732 t32051))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t31658 t32082)
(.stop 63 t31658 t32083))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31738 t32057)
(.stop 63 t31737 t32057))
(.stop 95 t31658 t32058)))
(.right false 937500000000000000000000000
(.stop 95 t31657 t32056)
(.stop 95 t31657 t32061)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t31679 t32082)
(.stop 63 t31679 t32083))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t31740 t32057)
(.stop 63 t31739 t32057))
(.stop 95 t31679 t32058)))
(.right false 937500000000000000000000000
(.stop 95 t31678 t32056)
(.stop 95 t31678 t32061))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t31646 t32059)
(.left true 148750000000000000000000000
(.stop 63 t31658 t32060)
(.stop 63 t31657 t32060)))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t31679 t32059)
(.stop 63 t31678 t32059))
(.left true 148750000000000000000000000
(.stop 63 t31679 t32060)
(.stop 63 t31678 t32060)))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t31715 t32056)
(.left true 318750000000000000000000000
(.stop 95 t31712 t32061)
(.stop 95 t31711 t32061)))
(.right false 937500000000000000000000000
(.stop 127 t31732 t32056)
(.left true 318750000000000000000000000
(.stop 95 t31714 t32061)
(.stop 95 t31713 t32061))))
(.left false 875000000000000000000000000
(.stop 95 t31715 t32078)
(.stop 95 t31732 t32078)))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t31829 t32054)
(.stop 63 t31830 t32054))
(.stop 47 t31833 t32055))
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t31646 t32062)
(.stop 47 t31715 t32062))
(.left true 255000000000000000000000000
(.stop 95 t31667 t32062)
(.stop 47 t31732 t32062)))
(.left false 875000000000000000000000000
(.stop 47 t31829 t32063)
(.stop 47 t31830 t32063)))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t31781 t32084)
(.stop 31 t31781 t32085))
(.right false 625000000000000000000000000
(.stop 23 t31781 t32086)
(.stop 23 t31781 t32087)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t31800 t32084)
(.stop 23 t31800 t32085))
(.right false 625000000000000000000000000
(.stop 23 t31833 t32084)
(.stop 31 t31833 t32085)))
(.left false 750000000000000000000000000
(.stop 31 t31800 t32088)
(.right false 625000000000000000000000000
(.stop 23 t31833 t32086)
(.stop 23 t31833 t32087)))))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t31781 t32089)
(.stop 23 t31781 t32090))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t31890 t32091)
(.stop 23 t31890 t32092))
(.right false 625000000000000000000000000
(.stop 15 t31890 t32093)
(.stop 15 t31890 t32094)))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t31781 t32095)
(.stop 23 t31781 t32096))
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t31781 t32097)
(.stop 23 t31781 t32098))
(.stop 23 t31781 t32099)))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 31 t31800 t32095)
(.stop 47 t31833 t32095))
(.left false 750000000000000000000000000
(.stop 23 t31800 t32096)
(.stop 23 t31833 t32096)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t31800 t32097)
(.stop 23 t31800 t32098))
(.right true 1814453125000000000000000000
(.stop 31 t31833 t32097)
(.stop 23 t31833 t32098)))
(.left false 750000000000000000000000000
(.stop 23 t31800 t32099)
(.stop 23 t31833 t32099)))))
(.right false 875000000000000000000000000
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t31781 t32100)
(.stop 15 t31781 t32101))
(.right true 3907812500000000000000000000
(.stop 31 t31890 t32100)
(.stop 23 t31890 t32101)))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t31781 t32102)
(.stop 15 t31781 t32103))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t31800 t32102)
(.stop 23 t31833 t32102))
(.right true 4435703125000000000000000000
(.stop 15 t31890 t32104)
(.stop 15 t31890 t32105)))))))))

theorem tree10_ok : Route.test 92 359 62070428353716 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t32106 t31472)
(.left true 412812500000000000000000000
(.stop 63 t32107 t31472)
(.stop 47 t32108 t31472)))
(.left false 125000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32109 t31482)
(.stop 47 t32110 t31482))
(.left true 412812500000000000000000000
(.stop 63 t32109 t31483)
(.stop 63 t32110 t31483)))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32107 t31482)
(.stop 63 t32108 t31482))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32107 t31487)
(.left false 187500000000000000000000000
(.stop 63 t32111 t31485)
(.stop 63 t32112 t31485)))
(.left true 503828125000000000000000000
(.stop 95 t32113 t31483)
(.stop 47 t32114 t31483))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t32115 t31472)
(.left false 125000000000000000000000000
(.stop 47 t32116 t32117)
(.stop 47 t32118 t32117)))
(.right false 250000000000000000000000000
(.stop 31 t32119 t31472)
(.stop 31 t32119 t32117))))
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32120 t31475)
(.stop 63 t32120 t31476))
(.right false 125000000000000000000000000
(.stop 47 t32121 t31475)
(.stop 63 t32121 t31476)))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32122 t31475)
(.stop 63 t32123 t31475))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t32124 t31476)
(.stop 95 t32125 t31476))
(.left true 503828125000000000000000000
(.stop 95 t32126 t31476)
(.stop 63 t32127 t31476)))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32120 t31490)
(.left false 312500000000000000000000000
(.stop 63 t32128 t31489)
(.stop 95 t32129 t31489)))
(.left true 503828125000000000000000000
(.stop 95 t32130 t31482)
(.stop 47 t32131 t31482)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32120 t31487)
(.left false 312500000000000000000000000
(.stop 95 t32128 t31485)
(.right false 437500000000000000000000000
(.stop 95 t32129 t31494)
(.stop 95 t32129 t31495))))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32132 t31483)
(.stop 47 t32133 t31483))
(.left true 503828125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32134 t31487)
(.stop 95 t32134 t31485))
(.stop 63 t32135 t31483)))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t32124 t31490)
(.stop 95 t32125 t31490))
(.right false 312500000000000000000000000
(.stop 95 t32122 t31496)
(.left false 437500000000000000000000000
(.stop 95 t32124 t31498)
(.stop 95 t32125 t31498))))
(.left true 503828125000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32126 t31490)
(.left false 437500000000000000000000000
(.stop 63 t32136 t31489)
(.stop 95 t32137 t31489)))
(.stop 95 t32127 t31482)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32122 t31501)
(.stop 127 t32122 t31500))
(.left false 437500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32124 t31494)
(.stop 127 t32124 t31495))
(.right false 437500000000000000000000000
(.stop 127 t32125 t31494)
(.stop 159 t32125 t31495))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t32136 t31487)
(.stop 95 t32137 t31487))
(.stop 63 t32127 t31487))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t32136 t31485)
(.right false 437500000000000000000000000
(.stop 95 t32137 t31494)
(.stop 95 t32137 t31495)))
(.stop 95 t32127 t31485)))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32138 t31472)
(.stop 95 t32139 t31472))
(.left false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32140 t32117)
(.stop 31 t32141 t32117))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32142 t31482)
(.stop 47 t32143 t31482))
(.left true 795078125000000000000000000
(.stop 47 t32142 t31483)
(.stop 47 t32143 t31483)))))
(.left false 375000000000000000000000000
(.stop 31 t32144 t32145)
(.stop 47 t32146 t32145)))))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32109 t31505)
(.stop 95 t32109 t31504))
(.right true 255000000000000000000000000
(.stop 47 t32110 t31505)
(.stop 63 t32110 t31504)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32109 t31515)
(.left false 62500000000000000000000000
(.stop 95 t32147 t31511)
(.right false 687500000000000000000000000
(.stop 63 t32148 t31513)
(.stop 95 t32148 t31514))))
(.right true 255000000000000000000000000
(.stop 63 t32110 t31515)
(.left true 503828125000000000000000000
(.stop 63 t32149 t31511)
(.stop 47 t32150 t31511)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32107 t31505)
(.left false 187500000000000000000000000
(.stop 95 t32111 t31504)
(.right false 562500000000000000000000000
(.stop 95 t32112 t31507)
(.stop 95 t32112 t31508))))
(.left true 503828125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t32113 t31505)
(.left false 187500000000000000000000000
(.stop 63 t32151 t31504)
(.stop 63 t32152 t31504)))
(.stop 63 t32114 t32153)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32107 t31515)
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32111 t31513)
(.left false 156250000000000000000000000
(.stop 95 t32154 t31514)
(.stop 95 t32155 t31514)))
(.right false 687500000000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t32156 t31513)
(.stop 95 t32157 t31513))
(.left false 218750000000000000000000000
(.stop 127 t32156 t31514)
(.left true 358203125000000000000000000
(.stop 127 t32158 t31514)
(.stop 95 t32159 t31514))))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32113 t31515)
(.stop 47 t32114 t31515))
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t32151 t31511)
(.stop 95 t32152 t31511))
(.stop 63 t32114 t31511))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32116 t32153)
(.stop 47 t32116 t32160))
(.right false 625000000000000000000000000
(.stop 47 t32118 t32153)
(.left true 795078125000000000000000000
(.stop 47 t32161 t32160)
(.stop 31 t32162 t32160))))
(.stop 47 t32119 t32163)))
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32109 t31551)
(.left false 62500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32147 t31547)
(.stop 95 t32147 t31548))
(.right false 812500000000000000000000000
(.stop 95 t32148 t31547)
(.left false 93750000000000000000000000
(.stop 95 t32164 t31548)
(.stop 127 t32165 t31548)))))
(.right true 255000000000000000000000000
(.stop 63 t32110 t31551)
(.left true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t32166 t31703)
(.stop 95 t32167 t31703))
(.stop 63 t32150 t31703))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32109 t31572)
(.left false 62500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32147 t31564)
(.left false 31250000000000000000000000
(.stop 95 t32168 t31565)
(.stop 95 t32169 t31565)))
(.right false 937500000000000000000000000
(.left false 93750000000000000000000000
(.stop 127 t32164 t31564)
(.left true 358203125000000000000000000
(.stop 95 t32170 t31564)
(.stop 95 t32171 t31564)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32172 t31565)
(.stop 95 t32173 t31565))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 63 t32170 t31571)
(.stop 95 t32170 t31569))
(.right true 318750000000000000000000000
(.stop 63 t32171 t31571)
(.stop 95 t32171 t31569)))))))
(.right true 255000000000000000000000000
(.stop 63 t32110 t31572)
(.left true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t32166 t31741)
(.right false 937500000000000000000000000
(.stop 63 t32167 t31564)
(.stop 95 t32167 t31565)))
(.stop 63 t32150 t31741)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t32107 t31563)
(.stop 63 t32107 t31562))
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t32154 t31547)
(.left true 358203125000000000000000000
(.stop 95 t32174 t31547)
(.stop 95 t32175 t31547)))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32176 t31548)
(.stop 95 t32177 t31548))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32174 t31555)
(.stop 95 t32174 t31554))
(.right true 318750000000000000000000000
(.stop 63 t32175 t31555)
(.stop 95 t32175 t31554)))))
(.right false 812500000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32178 t31557)
(.stop 95 t32178 t31556))
(.stop 127 t32179 t31547))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32158 t31557)
(.stop 127 t32158 t31556))
(.right true 318750000000000000000000000
(.stop 95 t32159 t31557)
(.stop 95 t32159 t31556))))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32178 t31555)
(.stop 159 t32178 t31554))
(.right true 318750000000000000000000000
(.stop 95 t32179 t31555)
(.stop 127 t32179 t31554)))
(.right true 318750000000000000000000000
(.stop 95 t32157 t31555)
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32158 t31558)
(.stop 127 t32158 t31559))
(.right false 843750000000000000000000000
(.stop 95 t32159 t31558)
(.stop 127 t32159 t31559))))))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32113 t31551)
(.stop 47 t32114 t31551))
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t32151 t31547)
(.stop 95 t32151 t31548))
(.right false 812500000000000000000000000
(.stop 95 t32152 t31547)
(.left true 453769531250000000000000000
(.stop 95 t32180 t31548)
(.stop 63 t32181 t31548))))
(.left false 187500000000000000000000000
(.stop 63 t32182 t31703)
(.stop 63 t32183 t31703)))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t32107 t31584)
(.stop 63 t32107 t31583))
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 63 t32176 t31567)
(.stop 95 t32176 t31566))
(.right true 318750000000000000000000000
(.stop 63 t32177 t31567)
(.stop 95 t32177 t31566)))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32174 t31567)
(.right false 906250000000000000000000000
(.stop 95 t32174 t31573)
(.stop 95 t32174 t31574)))
(.right true 318750000000000000000000000
(.stop 95 t32175 t31567)
(.right false 906250000000000000000000000
(.stop 95 t32175 t31573)
(.stop 95 t32175 t31574)))))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32176 t31571)
(.stop 127 t32176 t31569))
(.right true 318750000000000000000000000
(.stop 63 t32177 t31571)
(.stop 127 t32177 t31569)))
(.right true 318750000000000000000000000
(.stop 95 t32155 t31571)
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t32174 t31577)
(.stop 127 t32174 t31578))
(.right false 968750000000000000000000000
(.stop 95 t32175 t31577)
(.stop 127 t32175 t31578))))))
(.right false 937500000000000000000000000
(.left false 218750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32156 t31567)
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t32178 t31573)
(.stop 127 t32178 t31574))
(.right false 906250000000000000000000000
(.stop 127 t32179 t31573)
(.stop 127 t32179 t31574))))
(.right true 318750000000000000000000000
(.stop 95 t32157 t31567)
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t32158 t31573)
(.stop 127 t32158 t31574))
(.right false 906250000000000000000000000
(.stop 159 t32159 t31573)
(.left true 380957031250000000000000000
(.stop 127 t32184 t31574)
(.stop 95 t32185 t31574))))))
(.left false 218750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32156 t31571)
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t32178 t31577)
(.stop 127 t32178 t31578))
(.right false 968750000000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32186 t31577)
(.stop 95 t32187 t31577))
(.left true 380957031250000000000000000
(.stop 127 t32186 t31578)
(.stop 95 t32187 t31578)))))
(.right true 318750000000000000000000000
(.stop 95 t32157 t31571)
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 159 t32158 t31577)
(.stop 159 t32158 t31578))
(.right false 968750000000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32184 t31577)
(.stop 95 t32185 t31577))
(.left true 380957031250000000000000000
(.stop 127 t32184 t31578)
(.stop 95 t32185 t31578)))))))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32113 t31572)
(.stop 63 t32114 t31572))
(.left false 187500000000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32151 t31564)
(.left true 453769531250000000000000000
(.stop 95 t32188 t31565)
(.stop 63 t32189 t31565)))
(.stop 63 t32182 t31741))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32180 t31564)
(.stop 95 t32181 t31564))
(.left true 453769531250000000000000000
(.left false 218750000000000000000000000
(.stop 95 t32190 t31565)
(.stop 95 t32191 t31565))
(.stop 95 t32181 t31565)))
(.stop 95 t32183 t31741)))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t32116 t32192)
(.left true 795078125000000000000000000
(.stop 47 t32193 t32194)
(.stop 47 t32195 t32194)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32161 t32192)
(.stop 47 t32162 t32192))
(.left true 795078125000000000000000000
(.stop 63 t32161 t32194)
(.stop 47 t32162 t32194))))
(.left false 125000000000000000000000000
(.stop 31 t32196 t32197)
(.stop 47 t32198 t32197)))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t32128 t31505)
(.stop 95 t32129 t31505))
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32128 t31507)
(.left false 281250000000000000000000000
(.stop 95 t32199 t31508)
(.stop 95 t32200 t31508)))
(.right false 562500000000000000000000000
(.stop 127 t32129 t31507)
(.right true 318750000000000000000000000
(.stop 95 t32129 t31521)
(.stop 127 t32129 t31520)))))
(.left false 312500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32201 t31505)
(.left true 503828125000000000000000000
(.stop 95 t32132 t31504)
(.stop 63 t32133 t31504)))
(.right true 255000000000000000000000000
(.stop 95 t32202 t31505)
(.left true 503828125000000000000000000
(.stop 127 t32134 t31504)
(.stop 63 t32135 t31504)))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32120 t31538)
(.stop 95 t32120 t31537))
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t32199 t31513)
(.right true 318750000000000000000000000
(.stop 95 t32200 t31528)
(.stop 127 t32200 t31527)))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.stop 255 t32203 t31514)
(.stop 127 t32204 t31514))
(.right true 318750000000000000000000000
(.stop 95 t32200 t31532)
(.left true 358203125000000000000000000
(.stop 127 t32205 t31530)
(.stop 127 t32206 t31530)))))
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32129 t31528)
(.left false 343750000000000000000000000
(.stop 127 t32207 t31527)
(.stop 127 t32208 t31527)))
(.right true 318750000000000000000000000
(.stop 127 t32129 t31532)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32209 t31530)
(.stop 127 t32210 t31530))
(.left true 358203125000000000000000000
(.stop 127 t32211 t31530)
(.stop 127 t32212 t31530)))))))
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t32201 t31515)
(.left true 503828125000000000000000000
(.stop 63 t32134 t31515)
(.stop 63 t32135 t31515)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32132 t31513)
(.stop 95 t32132 t31514))
(.stop 63 t32133 t31511))
(.left true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32134 t31513)
(.left true 453769531250000000000000000
(.stop 95 t32213 t31514)
(.stop 95 t32214 t31514)))
(.stop 63 t32135 t31511))))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32122 t31526)
(.left false 437500000000000000000000000
(.stop 95 t32124 t31525)
(.stop 95 t32125 t31525)))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32126 t31526)
(.stop 95 t32126 t31525))
(.stop 95 t32127 t31505)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32122 t31538)
(.left false 437500000000000000000000000
(.stop 95 t32124 t31537)
(.stop 95 t32125 t31537)))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32126 t31538)
(.left false 437500000000000000000000000
(.stop 63 t32136 t31537)
(.stop 95 t32137 t31537)))
(.left false 437500000000000000000000000
(.stop 63 t32215 t31515)
(.stop 63 t32216 t31515)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32124 t31540)
(.stop 127 t32124 t31539))
(.right true 318750000000000000000000000
(.stop 95 t32124 t31521)
(.stop 191 t32124 t31520)))
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32125 t31540)
(.stop 127 t32125 t31539))
(.right true 318750000000000000000000000
(.stop 127 t32125 t31521)
(.stop 159 t32125 t31520))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32136 t31507)
(.stop 95 t32136 t31508))
(.right false 562500000000000000000000000
(.stop 95 t32137 t31507)
(.stop 127 t32137 t31508)))
(.left false 437500000000000000000000000
(.stop 63 t32215 t31504)
(.stop 95 t32216 t31504))))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32124 t31528)
(.left true 358203125000000000000000000
(.stop 159 t32217 t31527)
(.stop 159 t32218 t31527)))
(.right true 318750000000000000000000000
(.stop 127 t32124 t31532)
(.left true 358203125000000000000000000
(.stop 159 t32217 t31530)
(.left false 406250000000000000000000000
(.stop 127 t32219 t31530)
(.stop 127 t32220 t31530)))))
(.right true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32125 t31528)
(.stop 127 t32125 t31532))
(.right false 687500000000000000000000000
(.stop 191 t32125 t31527)
(.left true 358203125000000000000000000
(.stop 159 t32221 t31530)
(.stop 159 t32222 t31530)))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32136 t31513)
(.left true 453769531250000000000000000
(.stop 127 t32223 t31514)
(.stop 95 t32224 t31514)))
(.right false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32137 t31528)
(.stop 127 t32137 t31527))
(.right true 318750000000000000000000000
(.stop 95 t32137 t31532)
(.stop 159 t32137 t31530))))
(.left false 437500000000000000000000000
(.stop 95 t32215 t31511)
(.stop 95 t32216 t31511)))))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32120 t31563)
(.left false 312500000000000000000000000
(.stop 63 t32128 t31562)
(.stop 95 t32129 t31562)))
(.right true 148750000000000000000000000
(.stop 63 t32120 t31584)
(.left false 312500000000000000000000000
(.stop 63 t32128 t31583)
(.stop 95 t32129 t31583))))
(.right false 875000000000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32132 t31551)
(.stop 47 t32133 t31551))
(.left true 503828125000000000000000000
(.stop 95 t32134 t31551)
(.stop 63 t32135 t31551)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32132 t31572)
(.stop 63 t32133 t31572))
(.right true 148750000000000000000000000
(.stop 63 t32202 t31584)
(.left true 503828125000000000000000000
(.stop 63 t32134 t31583)
(.stop 63 t32135 t31583))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.left false 281250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32199 t31557)
(.left true 358203125000000000000000000
(.stop 127 t32203 t31556)
(.stop 127 t32204 t31556)))
(.right true 318750000000000000000000000
(.stop 95 t32200 t31557)
(.left true 358203125000000000000000000
(.stop 159 t32205 t31556)
(.stop 159 t32206 t31556))))
(.left false 281250000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32199 t31555)
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32203 t31558)
(.stop 127 t32203 t31559))
(.right false 843750000000000000000000000
(.stop 127 t32204 t31558)
(.stop 127 t32204 t31559))))
(.right true 318750000000000000000000000
(.stop 95 t32200 t31555)
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32205 t31558)
(.stop 127 t32205 t31559))
(.left true 380957031250000000000000000
(.stop 159 t32225 t31554)
(.stop 127 t32226 t31554))))))
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32129 t31557)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32209 t31556)
(.stop 159 t32210 t31556))
(.left true 358203125000000000000000000
(.stop 127 t32211 t31556)
(.stop 159 t32212 t31556))))
(.right true 318750000000000000000000000
(.stop 127 t32129 t31555)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32209 t31554)
(.left true 380957031250000000000000000
(.stop 159 t32227 t31554)
(.stop 127 t32228 t31554)))
(.left true 358203125000000000000000000
(.stop 159 t32211 t31554)
(.stop 255 t32212 t31554))))))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32229 t31547)
(.stop 95 t32230 t31547))
(.left true 453769531250000000000000000
(.stop 191 t32229 t31548)
(.stop 95 t32230 t31548)))
(.stop 95 t32133 t31703))
(.left true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32213 t31547)
(.stop 95 t32214 t31547))
(.left true 453769531250000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32213 t31555)
(.stop 127 t32213 t31554))
(.stop 95 t32214 t31548)))
(.stop 95 t32135 t31703))))
(.left true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32128 t31567)
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 159 t32203 t31573)
(.stop 159 t32203 t31574))
(.right false 906250000000000000000000000
(.stop 191 t32204 t31573)
(.left true 380957031250000000000000000
(.stop 127 t32231 t31574)
(.stop 95 t32232 t31574))))
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 159 t32205 t31573)
(.stop 159 t32205 t31574))
(.right false 906250000000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32225 t31573)
(.stop 127 t32226 t31573))
(.left true 380957031250000000000000000
(.stop 127 t32225 t31574)
(.stop 127 t32226 t31574))))))
(.right true 318750000000000000000000000
(.stop 127 t32128 t31571)
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 159 t32203 t31577)
(.stop 159 t32203 t31578))
(.right false 968750000000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32231 t31577)
(.stop 127 t32232 t31577))
(.left true 380957031250000000000000000
(.stop 127 t32231 t31578)
(.stop 127 t32232 t31578))))
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 159 t32205 t31577)
(.stop 159 t32205 t31578))
(.right false 968750000000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32225 t31577)
(.stop 127 t32226 t31577))
(.left true 380957031250000000000000000
(.stop 159 t32225 t31578)
(.stop 127 t32226 t31578)))))))
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t32129 t31567)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32209 t31566)
(.left true 380957031250000000000000000
(.stop 191 t32227 t31566)
(.stop 159 t32228 t31566)))
(.left true 358203125000000000000000000
(.stop 159 t32211 t31566)
(.left true 380957031250000000000000000
(.stop 159 t32233 t31566)
(.stop 127 t32234 t31566)))))
(.right true 318750000000000000000000000
(.stop 191 t32129 t31571)
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 255 t32209 t31569)
(.right false 968750000000000000000000000
(.stop 191 t32210 t31577)
(.stop 191 t32210 t31578)))
(.left true 358203125000000000000000000
(.stop 159 t32211 t31569)
(.left true 380957031250000000000000000
(.stop 159 t32233 t31569)
(.stop 159 t32234 t31569)))))))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.left false 281250000000000000000000000
(.stop 95 t32235 t31564)
(.stop 127 t32236 t31564))
(.stop 95 t32230 t31564))
(.left true 453769531250000000000000000
(.left false 281250000000000000000000000
(.stop 159 t32235 t31565)
(.right true 318750000000000000000000000
(.stop 95 t32236 t31571)
(.stop 95 t32236 t31569)))
(.stop 95 t32230 t31565)))
(.right false 937500000000000000000000000
(.stop 63 t32133 t31564)
(.stop 95 t32133 t31565)))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32213 t31567)
(.stop 159 t32213 t31566))
(.stop 95 t32214 t31564))
(.left true 453769531250000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32213 t31571)
(.left false 343750000000000000000000000
(.stop 127 t32237 t31569)
(.stop 127 t32238 t31569)))
(.stop 127 t32214 t31565)))
(.right false 937500000000000000000000000
(.stop 95 t32135 t31564)
(.stop 95 t32135 t31565)))))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32122 t31563)
(.left false 437500000000000000000000000
(.stop 95 t32124 t31562)
(.stop 95 t32125 t31562)))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32126 t31563)
(.left false 437500000000000000000000000
(.stop 95 t32136 t31562)
(.stop 95 t32137 t31562)))
(.left false 437500000000000000000000000
(.stop 63 t32215 t31551)
(.stop 95 t32216 t31551))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32122 t31584)
(.left false 437500000000000000000000000
(.stop 95 t32124 t31583)
(.stop 95 t32125 t31583)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32126 t31584)
(.stop 63 t32127 t31584))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t32136 t31583)
(.stop 95 t32137 t31583))
(.stop 95 t32127 t31583)))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32124 t31557)
(.stop 159 t32124 t31555))
(.right false 812500000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32217 t31556)
(.left false 406250000000000000000000000
(.stop 159 t32219 t31556)
(.stop 127 t32220 t31556)))
(.left true 358203125000000000000000000
(.stop 255 t32217 t31554)
(.left false 406250000000000000000000000
(.stop 159 t32219 t31554)
(.stop 127 t32220 t31554)))))
(.right true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32125 t31557)
(.stop 127 t32125 t31555))
(.right false 812500000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32221 t31556)
(.stop 159 t32222 t31556))
(.left true 358203125000000000000000000
(.stop 159 t32221 t31554)
(.stop 159 t32222 t31554)))))
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t32124 t31567)
(.stop 159 t32124 t31571))
(.right false 937500000000000000000000000
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t32239 t31566)
(.stop 127 t32240 t31566))
(.left false 406250000000000000000000000
(.stop 159 t32219 t31566)
(.stop 127 t32220 t31566)))
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t32239 t31569)
(.stop 127 t32240 t31569))
(.left false 406250000000000000000000000
(.stop 159 t32219 t31569)
(.stop 159 t32220 t31569)))))
(.right true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32125 t31567)
(.stop 159 t32125 t31571))
(.right false 937500000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32221 t31566)
(.stop 191 t32222 t31566))
(.left true 358203125000000000000000000
(.stop 159 t32221 t31569)
(.stop 255 t32222 t31569))))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32136 t31557)
(.left true 453769531250000000000000000
(.stop 127 t32223 t31556)
(.stop 95 t32224 t31556)))
(.right true 318750000000000000000000000
(.stop 95 t32136 t31555)
(.left true 453769531250000000000000000
(.stop 127 t32223 t31554)
(.stop 95 t32224 t31554))))
(.right false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32137 t31557)
(.stop 191 t32137 t31556))
(.right true 318750000000000000000000000
(.stop 127 t32137 t31555)
(.left true 453769531250000000000000000
(.stop 127 t32241 t31554)
(.stop 95 t32242 t31554)))))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32215 t31547)
(.stop 95 t32215 t31548))
(.right false 812500000000000000000000000
(.stop 95 t32216 t31547)
(.stop 95 t32216 t31548))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32136 t31567)
(.left true 453769531250000000000000000
(.stop 159 t32223 t31566)
(.stop 95 t32224 t31566)))
(.right true 318750000000000000000000000
(.stop 127 t32136 t31571)
(.left true 453769531250000000000000000
(.stop 191 t32223 t31569)
(.stop 127 t32224 t31569))))
(.right true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32137 t31567)
(.stop 127 t32137 t31571))
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32241 t31566)
(.stop 127 t32242 t31566))
(.left true 453769531250000000000000000
(.stop 159 t32241 t31569)
(.stop 127 t32242 t31569)))))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32215 t31564)
(.stop 127 t32215 t31565))
(.right false 937500000000000000000000000
(.stop 127 t32216 t31564)
(.left true 562988281250000000000000000
(.stop 95 t32243 t31565)
(.stop 63 t32244 t31565))))))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32140 t32153)
(.stop 31 t32141 t32153))
(.left true 795078125000000000000000000
(.stop 63 t32140 t32160)
(.stop 47 t32141 t32160)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32142 t32153)
(.stop 47 t32143 t32153))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t32142 t31515)
(.stop 63 t32142 t31511))
(.stop 47 t32143 t32160))))
(.left false 375000000000000000000000000
(.stop 31 t32144 t32163)
(.stop 47 t32146 t32163)))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t32245 t32192)
(.stop 63 t32246 t32192))
(.stop 47 t32141 t32192))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t32140 t31572)
(.stop 63 t32140 t31741))
(.stop 47 t32141 t32194)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32142 t31551)
(.stop 63 t32142 t31703))
(.stop 47 t32143 t32192))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32142 t31572)
(.stop 95 t32142 t31741))
(.stop 47 t32143 t32194))))
(.left false 375000000000000000000000000
(.stop 47 t32144 t32197)
(.stop 47 t32146 t32197)))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t32247 t32145)
(.stop 23 t32248 t32145))
(.left true 2160312500000000000000000000
(.stop 31 t32249 t32145)
(.stop 23 t32250 t32145)))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t32247 t32163)
(.stop 23 t32248 t32163))
(.left true 2160312500000000000000000000
(.stop 23 t32247 t32197)
(.stop 23 t32248 t32197)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t32249 t32163)
(.stop 31 t32249 t32197))
(.right false 750000000000000000000000000
(.stop 23 t32250 t32163)
(.stop 23 t32250 t32197)))))
(.left false 250000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t32251 t32145)
(.stop 15 t32252 t32145))
(.left true 3907812500000000000000000000
(.stop 23 t32251 t32253)
(.stop 15 t32252 t32253)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t32254 t32145)
(.stop 15 t32255 t32145))
(.left true 3907812500000000000000000000
(.stop 23 t32254 t32253)
(.stop 23 t32255 t32253))))))
(.left true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32256 t31475)
(.left true 503828125000000000000000000
(.stop 63 t32257 t31475)
(.stop 63 t32258 t31475)))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t32259 t31479)
(.stop 95 t32260 t31479))
(.left false 562500000000000000000000000
(.stop 95 t32259 t31480)
(.right true 255000000000000000000000000
(.stop 63 t32260 t31604)
(.stop 95 t32260 t31602))))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31476)
(.right false 187500000000000000000000000
(.stop 63 t32262 t31479)
(.stop 95 t32262 t31480)))
(.left false 562500000000000000000000000
(.stop 63 t32263 t31476)
(.stop 63 t32264 t31476)))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31475)
(.right false 62500000000000000000000000
(.stop 63 t32266 t31606)
(.stop 95 t32266 t31608)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t32267 t31475)
(.stop 95 t32268 t31475))
(.left false 687500000000000000000000000
(.stop 63 t32269 t31475)
(.stop 63 t32270 t31475))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31479)
(.right true 255000000000000000000000000
(.stop 95 t32266 t31612)
(.stop 95 t32266 t31611)))
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31604)
(.stop 95 t32266 t31604))
(.left false 687500000000000000000000000
(.stop 95 t32265 t31602)
(.right false 218750000000000000000000000
(.stop 95 t32266 t31613)
(.stop 127 t32266 t31614)))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31479)
(.right true 255000000000000000000000000
(.stop 95 t32268 t31612)
(.stop 95 t32268 t31611)))
(.left false 687500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32267 t31604)
(.stop 95 t32267 t31602))
(.right true 255000000000000000000000000
(.stop 95 t32268 t31604)
(.stop 95 t32268 t31602))))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31476)
(.right false 187500000000000000000000000
(.stop 63 t32270 t31479)
(.stop 95 t32270 t31480)))))))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32256 t31619)
(.left false 562500000000000000000000000
(.stop 95 t32259 t32271)
(.stop 95 t32260 t32271)))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32259 t31496)
(.stop 127 t32260 t31496))
(.left false 562500000000000000000000000
(.stop 127 t32259 t31498)
(.right true 318750000000000000000000000
(.stop 95 t32260 t31629)
(.stop 127 t32260 t31628)))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31490)
(.stop 95 t32262 t31490))
(.stop 95 t32258 t31490))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t32261 t31496)
(.stop 95 t32262 t31496))
(.left false 562500000000000000000000000
(.stop 95 t32261 t31498)
(.stop 95 t32262 t31498)))
(.left false 562500000000000000000000000
(.stop 63 t32263 t31489)
(.stop 95 t32264 t31489)))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32256 t31501)
(.left false 562500000000000000000000000
(.stop 95 t32259 t31500)
(.stop 95 t32260 t31500)))
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t32259 t31494)
(.right true 318750000000000000000000000
(.stop 127 t32260 t31639)
(.stop 159 t32260 t31638)))
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32259 t31637)
(.stop 127 t32259 t31636))
(.right true 318750000000000000000000000
(.stop 127 t32260 t31637)
(.stop 159 t32260 t31636)))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32257 t31501)
(.left false 562500000000000000000000000
(.stop 95 t32261 t31500)
(.stop 95 t32262 t31500)))
(.left false 562500000000000000000000000
(.stop 63 t32263 t31487)
(.stop 95 t32264 t31487)))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32261 t31494)
(.stop 95 t32261 t31495))
(.right false 437500000000000000000000000
(.stop 95 t32262 t31494)
(.stop 127 t32262 t31495)))
(.left false 562500000000000000000000000
(.stop 95 t32263 t31485)
(.stop 95 t32264 t31485))))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t32265 t31619)
(.stop 95 t32266 t31619))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31617)
(.stop 95 t32266 t31617))
(.left false 687500000000000000000000000
(.stop 95 t32265 t31618)
(.stop 95 t32266 t31618))))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.right false 281250000000000000000000000
(.stop 95 t32265 t31625)
(.stop 127 t32265 t31626))
(.right false 281250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32272 t31625)
(.stop 127 t32273 t31625))
(.left true 358203125000000000000000000
(.stop 127 t32272 t31626)
(.stop 127 t32273 t31626))))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32265 t31629)
(.right false 343750000000000000000000000
(.stop 127 t32265 t31630)
(.stop 127 t32265 t31631)))
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t32266 t31686)
(.stop 127 t32266 t31687))
(.right false 343750000000000000000000000
(.stop 255 t32266 t31630)
(.stop 191 t32266 t31631))))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32267 t31619)
(.stop 95 t32267 t32271))
(.right true 148750000000000000000000000
(.stop 95 t32268 t31619)
(.right false 312500000000000000000000000
(.stop 95 t32268 t31617)
(.stop 95 t32268 t31618))))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31490)
(.right true 148750000000000000000000000
(.stop 63 t32270 t31619)
(.stop 95 t32270 t32271))))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31496)
(.stop 127 t32268 t31496))
(.left false 687500000000000000000000000
(.stop 127 t32267 t31498)
(.left true 453769531250000000000000000
(.stop 127 t32274 t31498)
(.stop 95 t32275 t31498))))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31489)
(.right false 312500000000000000000000000
(.stop 95 t32270 t31496)
(.stop 95 t32270 t31498))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31501)
(.stop 95 t32266 t31501))
(.left false 687500000000000000000000000
(.stop 127 t32265 t31500)
(.right false 437500000000000000000000000
(.stop 95 t32266 t31640)
(.stop 95 t32266 t31641))))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t32267 t31501)
(.stop 95 t32268 t31501))
(.left false 687500000000000000000000000
(.stop 95 t32267 t31500)
(.stop 159 t32268 t31500)))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31487)
(.right true 148750000000000000000000000
(.stop 63 t32270 t31501)
(.stop 95 t32270 t31500)))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32265 t31639)
(.left true 358203125000000000000000000
(.stop 159 t32276 t31638)
(.stop 159 t32277 t31638)))
(.right true 318750000000000000000000000
(.stop 159 t32266 t31639)
(.right false 406250000000000000000000000
(.stop 159 t32266 t31690)
(.stop 159 t32266 t31691))))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32265 t31637)
(.stop 159 t32265 t31636))
(.right true 318750000000000000000000000
(.stop 127 t32266 t31637)
(.stop 191 t32266 t31636))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32267 t31494)
(.right true 318750000000000000000000000
(.stop 127 t32268 t31639)
(.stop 127 t32268 t31638)))
(.left false 687500000000000000000000000
(.stop 159 t32267 t31495)
(.right true 318750000000000000000000000
(.stop 127 t32268 t31637)
(.stop 127 t32268 t31636))))
(.left false 687500000000000000000000000
(.stop 127 t32269 t31485)
(.right false 437500000000000000000000000
(.stop 95 t32270 t31494)
(.stop 95 t32270 t31495)))))))))
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32278 t31472)
(.stop 47 t32279 t31472))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32278 t31482)
(.stop 47 t32279 t31482))
(.left true 795078125000000000000000000
(.stop 95 t32278 t31483)
(.stop 47 t32279 t31483))))
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t32280 t31475)
(.stop 95 t32280 t31476))
(.stop 47 t32281 t31472))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t32282 t31482)
(.stop 63 t32283 t31482))
(.stop 47 t32281 t31482))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32280 t31487)
(.stop 95 t32280 t31485))
(.stop 47 t32281 t31483)))))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t32284 t31472)
(.stop 47 t32284 t32117))
(.right false 250000000000000000000000000
(.stop 47 t32285 t31472)
(.left true 1231953125000000000000000000
(.stop 47 t32286 t32117)
(.stop 31 t32287 t32117))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32256 t31526)
(.left false 562500000000000000000000000
(.stop 95 t32259 t31525)
(.stop 95 t32260 t31525)))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32257 t31526)
(.left false 562500000000000000000000000
(.stop 95 t32261 t31525)
(.stop 95 t32262 t31525)))
(.left false 562500000000000000000000000
(.stop 95 t32263 t31505)
(.stop 95 t32264 t31505))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32256 t31538)
(.left false 562500000000000000000000000
(.stop 95 t32259 t31537)
(.stop 95 t32260 t31537)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32257 t31538)
(.stop 63 t32258 t31538))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31537)
(.stop 95 t32262 t31537))
(.stop 95 t32258 t31537)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32259 t31540)
(.stop 159 t32259 t31539))
(.right true 318750000000000000000000000
(.stop 127 t32259 t31521)
(.stop 159 t32259 t31520)))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32260 t31540)
(.stop 127 t32260 t31521))
(.right false 562500000000000000000000000
(.stop 159 t32260 t31539)
(.stop 159 t32260 t31520))))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32261 t31507)
(.stop 127 t32261 t31508))
(.right false 562500000000000000000000000
(.stop 127 t32262 t31507)
(.stop 191 t32262 t31508)))
(.left false 562500000000000000000000000
(.stop 95 t32263 t31504)
(.stop 127 t32264 t31504))))
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32259 t31528)
(.stop 127 t32259 t31532))
(.right false 687500000000000000000000000
(.stop 159 t32259 t31527)
(.stop 159 t32259 t31530)))
(.right true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32260 t31528)
(.stop 127 t32260 t31532))
(.right false 687500000000000000000000000
(.stop 127 t32260 t31527)
(.stop 127 t32260 t31530))))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t32261 t31696)
(.right false 687500000000000000000000000
(.stop 127 t32261 t31527)
(.stop 127 t32261 t31530)))
(.right true 318750000000000000000000000
(.stop 159 t32262 t31696)
(.right false 687500000000000000000000000
(.stop 127 t32262 t31527)
(.stop 127 t32262 t31530))))
(.left false 562500000000000000000000000
(.stop 127 t32263 t31511)
(.left true 562988281250000000000000000
(.stop 95 t32288 t31511)
(.stop 95 t32289 t31511)))))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31526)
(.stop 95 t32266 t31526))
(.left false 687500000000000000000000000
(.stop 127 t32265 t31525)
(.stop 127 t32266 t31525)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31526)
(.stop 95 t32268 t31526))
(.stop 127 t32290 t31526))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31525)
(.stop 95 t32268 t31525))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31525)
(.stop 95 t32270 t31525)))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32291 t31538)
(.left false 687500000000000000000000000
(.stop 95 t32265 t31537)
(.stop 95 t32266 t31537)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31538)
(.stop 95 t32268 t31538))
(.stop 127 t32290 t31538))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31537)
(.stop 95 t32268 t31537))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31537)
(.stop 95 t32270 t31537))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32265 t31540)
(.stop 127 t32265 t31521))
(.right false 562500000000000000000000000
(.stop 127 t32266 t31540)
(.stop 127 t32266 t31521)))
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t32265 t31539)
(.stop 159 t32266 t31539))
(.left false 687500000000000000000000000
(.stop 127 t32265 t31520)
(.stop 127 t32266 t31520))))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t32267 t31507)
(.stop 191 t32267 t31508))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32268 t31540)
(.stop 127 t32268 t31521))
(.right false 562500000000000000000000000
(.stop 127 t32268 t31539)
(.stop 127 t32268 t31520))))
(.left false 687500000000000000000000000
(.stop 159 t32269 t31504)
(.right false 562500000000000000000000000
(.stop 95 t32270 t31507)
(.stop 95 t32270 t31508)))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t32265 t31696)
(.stop 159 t32266 t31696))
(.left false 687500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32265 t31527)
(.stop 127 t32265 t31530))
(.stop 191 t32266 t31694)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t32267 t31696)
(.stop 127 t32268 t31696))
(.left false 687500000000000000000000000
(.stop 191 t32267 t31694)
(.stop 159 t32268 t31694)))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32269 t31696)
(.stop 127 t32269 t31694))
(.right true 318750000000000000000000000
(.stop 127 t32270 t31696)
(.stop 127 t32270 t31694))))))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32256 t31563)
(.left false 562500000000000000000000000
(.stop 95 t32259 t31562)
(.stop 95 t32260 t31562)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32257 t31563)
(.stop 63 t32258 t31563))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31562)
(.stop 95 t32262 t31562))
(.stop 127 t32258 t31562))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32256 t31584)
(.left false 562500000000000000000000000
(.stop 95 t32259 t31583)
(.stop 95 t32260 t31583)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32257 t31584)
(.stop 63 t32258 t31584))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31583)
(.stop 95 t32262 t31583))
(.left false 562500000000000000000000000
(.stop 95 t32263 t31583)
(.stop 95 t32264 t31583))))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32259 t31557)
(.stop 127 t32259 t31555))
(.stop 255 t32260 t31699))
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t32259 t31556)
(.stop 191 t32259 t31554))
(.right false 812500000000000000000000000
(.stop 159 t32260 t31556)
(.stop 159 t32260 t31554))))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32259 t31567)
(.stop 127 t32259 t31571))
(.stop 255 t32260 t31701))
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 191 t32259 t31566)
(.stop 191 t32259 t31569))
(.right false 937500000000000000000000000
(.stop 159 t32260 t31566)
(.stop 159 t32260 t31569)))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32261 t31557)
(.stop 127 t32261 t31555))
(.right false 812500000000000000000000000
(.stop 159 t32261 t31556)
(.stop 159 t32261 t31554)))
(.right true 318750000000000000000000000
(.stop 159 t32262 t31699)
(.right false 812500000000000000000000000
(.stop 127 t32262 t31556)
(.stop 127 t32262 t31554))))
(.left false 562500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t32292 t31703)
(.stop 95 t32293 t31703))
(.right true 318750000000000000000000000
(.stop 95 t32264 t31699)
(.stop 127 t32264 t31698))))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32261 t31567)
(.stop 127 t32261 t31571))
(.right false 937500000000000000000000000
(.stop 159 t32261 t31566)
(.stop 159 t32261 t31569)))
(.right true 318750000000000000000000000
(.stop 159 t32262 t31701)
(.right false 937500000000000000000000000
(.stop 127 t32262 t31566)
(.stop 127 t32262 t31569))))
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32292 t31564)
(.stop 95 t32293 t31564))
(.left true 562988281250000000000000000
(.stop 95 t32292 t31565)
(.stop 95 t32293 t31565)))
(.right true 318750000000000000000000000
(.stop 127 t32264 t31701)
(.left true 562988281250000000000000000
(.stop 127 t32288 t31700)
(.stop 95 t32289 t31700))))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t32291 t31563)
(.left false 687500000000000000000000000
(.stop 95 t32265 t31584)
(.stop 95 t32266 t31584)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31563)
(.stop 95 t32268 t31563))
(.stop 95 t32290 t31563))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31584)
(.stop 95 t32268 t31584))
(.left false 687500000000000000000000000
(.stop 63 t32269 t31584)
(.stop 95 t32270 t31584)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31562)
(.stop 95 t32266 t31562))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31562)
(.stop 95 t32268 t31562))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31562)
(.stop 95 t32270 t31562))))
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31583)
(.stop 95 t32266 t31583))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31583)
(.stop 95 t32268 t31583))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31583)
(.stop 95 t32270 t31583))))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t32265 t31699)
(.stop 159 t32266 t31699))
(.left false 687500000000000000000000000
(.stop 191 t32265 t31698)
(.stop 159 t32266 t31698)))
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t32265 t31701)
(.stop 159 t32266 t31701))
(.left false 687500000000000000000000000
(.stop 191 t32265 t31700)
(.stop 159 t32266 t31700))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32267 t31699)
(.stop 127 t32268 t31699))
(.left false 687500000000000000000000000
(.stop 159 t32267 t31698)
(.stop 159 t32268 t31698)))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32269 t31699)
(.stop 127 t32269 t31698))
(.right true 318750000000000000000000000
(.stop 127 t32270 t31699)
(.stop 127 t32270 t31698))))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32267 t31701)
(.stop 127 t32268 t31701))
(.left false 687500000000000000000000000
(.stop 159 t32267 t31700)
(.stop 159 t32268 t31700)))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32269 t31701)
(.stop 127 t32269 t31700))
(.right true 318750000000000000000000000
(.stop 127 t32270 t31701)
(.stop 127 t32270 t31700)))))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32278 t31505)
(.stop 63 t32278 t31504))
(.stop 47 t32279 t32153))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32278 t31515)
(.stop 95 t32278 t31511))
(.stop 47 t32279 t32160)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t32282 t31505)
(.stop 63 t32283 t31505))
(.stop 95 t32280 t31504))
(.stop 63 t32281 t32153))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t32282 t31515)
(.stop 63 t32283 t31515))
(.left false 687500000000000000000000000
(.stop 63 t32282 t31511)
(.stop 95 t32283 t31511)))
(.stop 63 t32281 t32160))))
(.left false 625000000000000000000000000
(.stop 47 t32284 t32163)
(.left true 1231953125000000000000000000
(.stop 47 t32286 t32163)
(.stop 31 t32287 t32163))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32278 t31551)
(.stop 95 t32278 t31703))
(.stop 47 t32279 t32192))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32278 t31572)
(.left false 562500000000000000000000000
(.stop 63 t32294 t31741)
(.stop 95 t32295 t31741)))
(.stop 47 t32279 t32194)))
(.left true 1231953125000000000000000000
(.stop 47 t32296 t32197)
(.stop 31 t32297 t32197)))
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32280 t31563)
(.stop 95 t32280 t31562))
(.right true 148750000000000000000000000
(.stop 63 t32280 t31584)
(.stop 95 t32280 t31583)))
(.right false 875000000000000000000000000
(.stop 47 t32281 t31551)
(.stop 63 t32281 t31572)))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32282 t31703)
(.stop 95 t32283 t31703))
(.left false 687500000000000000000000000
(.stop 95 t32282 t31741)
(.stop 95 t32283 t31741)))
(.right false 875000000000000000000000000
(.stop 47 t32281 t31703)
(.stop 63 t32281 t31741))))
(.left true 1231953125000000000000000000
(.stop 63 t32286 t32197)
(.stop 31 t32287 t32197)))))))
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t32298 t31606)
(.stop 95 t32298 t31608))
(.right false 62500000000000000000000000
(.stop 95 t32299 t31606)
(.right true 255000000000000000000000000
(.stop 95 t32299 t31645)
(.right false 93750000000000000000000000
(.stop 95 t32299 t31664)
(.stop 95 t32299 t31665)))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t32300 t31606)
(.stop 95 t32300 t31608))
(.right false 62500000000000000000000000
(.stop 95 t32301 t31606)
(.left true 453769531250000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32302 t31645)
(.stop 95 t32302 t31644))
(.stop 95 t32303 t31608))))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31475)
(.right false 62500000000000000000000000
(.stop 95 t32305 t31606)
(.left true 562988281250000000000000000
(.stop 95 t32306 t31608)
(.stop 63 t32307 t31608))))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32298 t31612)
(.right false 156250000000000000000000000
(.stop 95 t32298 t31647)
(.stop 95 t32298 t31648)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32299 t31671)
(.stop 95 t32299 t31670))
(.right false 156250000000000000000000000
(.stop 127 t32299 t31647)
(.left false 843750000000000000000000000
(.stop 95 t32308 t31648)
(.stop 127 t32309 t31648)))))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32298 t31656)
(.stop 95 t32298 t31655))
(.right true 148750000000000000000000000
(.stop 95 t32299 t31656)
(.stop 95 t32299 t31655)))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32310 t31613)
(.stop 127 t32311 t31613))
(.left true 358203125000000000000000000
(.stop 127 t32310 t31614)
(.left false 781250000000000000000000000
(.stop 95 t32312 t31614)
(.stop 127 t32313 t31614))))
(.right false 218750000000000000000000000
(.left false 843750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32314 t31613)
(.stop 127 t32315 t31613))
(.left true 358203125000000000000000000
(.stop 127 t32316 t31613)
(.left true 380957031250000000000000000
(.stop 127 t32317 t31613)
(.stop 127 t32318 t31613))))
(.left false 843750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32314 t31614)
(.stop 159 t32315 t31614))
(.left true 358203125000000000000000000
(.stop 127 t32316 t31614)
(.left true 380957031250000000000000000
(.stop 127 t32317 t31614)
(.stop 127 t32318 t31614))))))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32300 t31612)
(.left true 453769531250000000000000000
(.stop 95 t32319 t31611)
(.stop 95 t32320 t31611)))
(.right true 255000000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32302 t31612)
(.stop 95 t32303 t31612))
(.left true 453769531250000000000000000
(.right false 156250000000000000000000000
(.stop 95 t32302 t31647)
(.stop 95 t32302 t31648))
(.stop 95 t32303 t31611))))
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32300 t31656)
(.stop 95 t32300 t31655))
(.left true 453769531250000000000000000
(.stop 127 t32319 t31602)
(.stop 95 t32320 t31602)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32301 t31656)
(.stop 127 t32301 t31655))
(.left true 453769531250000000000000000
(.right false 218750000000000000000000000
(.stop 127 t32302 t31613)
(.left false 843750000000000000000000000
(.stop 95 t32321 t31614)
(.stop 95 t32322 t31614)))
(.stop 159 t32303 t31602)))))
(.left false 812500000000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t32304 t31479)
(.right true 255000000000000000000000000
(.stop 95 t32304 t31604)
(.stop 95 t32304 t31602)))
(.right false 187500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32306 t31479)
(.stop 63 t32307 t31479))
(.right true 255000000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32306 t31604)
(.stop 63 t32307 t31604))
(.left true 562988281250000000000000000
(.stop 95 t32306 t31602)
(.stop 63 t32307 t31602))))))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32323 t31606)
(.stop 95 t32324 t31606))
(.right true 255000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32323 t31645)
(.stop 95 t32324 t31645))
(.right false 93750000000000000000000000
(.stop 127 t32325 t31664)
(.left false 906250000000000000000000000
(.stop 95 t32323 t31665)
(.stop 95 t32324 t31665)))))
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t32326 t31606)
(.right false 31250000000000000000000000
(.stop 95 t32327 t32328)
(.stop 95 t32327 t32329)))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32332 t31645)
(.stop 95 t32333 t31645))
(.left true 358203125000000000000000000
(.stop 95 t32330 t31645)
(.right false 93750000000000000000000000
(.stop 95 t32331 t32336)
(.stop 95 t32331 t32337))))
(.right false 93750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32326 t31664)
(.left true 358203125000000000000000000
(.stop 95 t32330 t31664)
(.stop 95 t32331 t31664)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32332 t31665)
(.stop 127 t32333 t31665))
(.left true 358203125000000000000000000
(.stop 95 t32330 t31665)
(.left true 380957031250000000000000000
(.stop 95 t32334 t31665)
(.stop 127 t32335 t31665))))))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 62500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32338 t31606)
(.stop 95 t32339 t31606))
(.left true 453769531250000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32338 t31645)
(.left false 906250000000000000000000000
(.stop 95 t32340 t31644)
(.stop 127 t32341 t31644)))
(.left false 906250000000000000000000000
(.stop 95 t32342 t31608)
(.right true 255000000000000000000000000
(.stop 95 t32343 t31645)
(.stop 95 t32343 t31644)))))
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32344 t31606)
(.stop 63 t32345 t31606))
(.left true 562988281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32346 t31608)
(.stop 95 t32347 t31608))
(.stop 95 t32345 t31608))))
(.left true 503828125000000000000000000
(.right false 62500000000000000000000000
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32348 t31606)
(.stop 127 t32349 t31606))
(.left false 968750000000000000000000000
(.stop 95 t32350 t31606)
(.right false 31250000000000000000000000
(.stop 95 t32351 t32328)
(.stop 95 t32351 t32329))))
(.left true 453769531250000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32348 t31645)
(.right false 93750000000000000000000000
(.stop 95 t32349 t32336)
(.stop 95 t32349 t32337)))
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t32348 t31664)
(.stop 95 t32348 t31665))
(.right false 93750000000000000000000000
(.stop 95 t32349 t31664)
(.left true 432153320312500000000000000
(.stop 95 t32352 t31665)
(.stop 95 t32353 t31665)))))
(.left false 968750000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32350 t31645)
(.right false 93750000000000000000000000
(.stop 95 t32350 t31664)
(.stop 95 t32350 t31665)))
(.right true 255000000000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t32351 t32336)
(.stop 95 t32351 t32337))
(.right false 93750000000000000000000000
(.stop 95 t32351 t31664)
(.stop 127 t32351 t31665))))))
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31606)
(.stop 95 t32355 t31606))
(.stop 95 t32356 t31606))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32354 t31645)
(.stop 95 t32354 t31644))
(.right true 255000000000000000000000000
(.stop 95 t32355 t31645)
(.stop 95 t32355 t31644)))
(.stop 127 t32356 t31608))))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32325 t31671)
(.left false 906250000000000000000000000
(.stop 95 t32323 t31670)
(.stop 95 t32324 t31670)))
(.right false 156250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32323 t31647)
(.left true 358203125000000000000000000
(.stop 95 t32357 t31647)
(.stop 127 t32358 t31647)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32359 t31648)
(.stop 127 t32360 t31648))
(.left true 358203125000000000000000000
(.stop 127 t32357 t31648)
(.left true 380957031250000000000000000
(.stop 127 t32361 t31648)
(.stop 127 t32362 t31648))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32326 t31671)
(.stop 95 t32327 t31671))
(.left false 968750000000000000000000000
(.stop 127 t32326 t31670)
(.left true 358203125000000000000000000
(.stop 95 t32330 t31670)
(.stop 127 t32331 t31670))))
(.right false 156250000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32332 t31647)
(.left true 380957031250000000000000000
(.stop 127 t32363 t31647)
(.stop 127 t32364 t31647)))
(.left true 358203125000000000000000000
(.stop 95 t32330 t31647)
(.left true 380957031250000000000000000
(.right false 140625000000000000000000000
(.stop 95 t32334 t32365)
(.stop 127 t32334 t32366))
(.right false 140625000000000000000000000
(.stop 127 t32335 t32365)
(.left false 984375000000000000000000000
(.stop 95 t32367 t32366)
(.stop 127 t32368 t32366))))))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32332 t31648)
(.left true 380957031250000000000000000
(.right false 171875000000000000000000000
(.stop 127 t32363 t32369)
(.stop 127 t32363 t32370))
(.right false 171875000000000000000000000
(.stop 127 t32364 t32369)
(.left false 953125000000000000000000000
(.stop 127 t32371 t32370)
(.stop 127 t32372 t32370)))))
(.left true 358203125000000000000000000
(.right false 171875000000000000000000000
(.stop 127 t32330 t32369)
(.stop 127 t32330 t32370))
(.left true 380957031250000000000000000
(.right false 171875000000000000000000000
(.stop 127 t32334 t32369)
(.left false 984375000000000000000000000
(.stop 127 t32373 t32370)
(.stop 127 t32374 t32370)))
(.right false 171875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t32367 t32369)
(.stop 127 t32368 t32369))
(.left false 984375000000000000000000000
(.stop 127 t32367 t32370)
(.stop 159 t32368 t32370)))))))))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32325 t31656)
(.left false 906250000000000000000000000
(.stop 95 t32323 t31655)
(.stop 127 t32324 t31655)))
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32326 t31656)
(.stop 95 t32327 t31656))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32332 t31655)
(.stop 127 t32333 t31655))
(.left true 358203125000000000000000000
(.stop 95 t32330 t31655)
(.right false 218750000000000000000000000
(.stop 95 t32331 t32381)
(.stop 95 t32331 t32382))))))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32359 t31613)
(.left true 380957031250000000000000000
(.stop 127 t32375 t31613)
(.stop 127 t32376 t31613)))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32357 t31677)
(.stop 127 t32357 t31676))
(.left true 380957031250000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32361 t31677)
(.stop 127 t32361 t31676))
(.right true 318750000000000000000000000
(.stop 95 t32362 t31677)
(.stop 127 t32362 t31676)))))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32359 t31675)
(.stop 127 t32359 t31674))
(.left true 380957031250000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32375 t31675)
(.stop 127 t32375 t31674))
(.right true 318750000000000000000000000
(.stop 95 t32376 t31675)
(.stop 127 t32376 t31674))))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32357 t31675)
(.stop 127 t32357 t31674))
(.left true 380957031250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32361 t31675)
(.stop 159 t32361 t31674))
(.right true 318750000000000000000000000
(.stop 127 t32362 t31675)
(.stop 159 t32362 t31674))))))
(.right false 218750000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32332 t31677)
(.stop 127 t32332 t31676))
(.left true 380957031250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32363 t31677)
(.stop 159 t32363 t31676))
(.right true 318750000000000000000000000
(.stop 127 t32364 t31677)
(.right false 203125000000000000000000000
(.stop 127 t32364 t32377)
(.stop 127 t32364 t32378)))))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32330 t31677)
(.stop 159 t32330 t31676))
(.left true 380957031250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32334 t31677)
(.right false 203125000000000000000000000
(.stop 127 t32334 t32377)
(.stop 127 t32334 t32378)))
(.right true 318750000000000000000000000
(.stop 127 t32335 t31677)
(.right false 203125000000000000000000000
(.stop 191 t32335 t32377)
(.stop 191 t32335 t32378))))))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32332 t31675)
(.stop 159 t32332 t31674))
(.left true 380957031250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32363 t31675)
(.stop 191 t32363 t31674))
(.right true 318750000000000000000000000
(.stop 127 t32364 t31675)
(.right false 234375000000000000000000000
(.stop 127 t32364 t32379)
(.stop 127 t32364 t32380)))))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32330 t31675)
(.stop 159 t32330 t31674))
(.left true 380957031250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32334 t31675)
(.right false 234375000000000000000000000
(.stop 127 t32334 t32379)
(.stop 127 t32334 t32380)))
(.right true 318750000000000000000000000
(.stop 127 t32335 t31675)
(.right false 234375000000000000000000000
(.stop 159 t32335 t32379)
(.stop 127 t32335 t32380))))))))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32383 t31671)
(.left true 453769531250000000000000000
(.stop 95 t32338 t31670)
(.stop 95 t32339 t31670)))
(.left true 453769531250000000000000000
(.right false 156250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32340 t31647)
(.stop 95 t32341 t31647))
(.left false 906250000000000000000000000
(.stop 95 t32340 t31648)
(.stop 127 t32341 t31648)))
(.left false 906250000000000000000000000
(.stop 95 t32342 t31611)
(.right false 156250000000000000000000000
(.stop 95 t32343 t31647)
(.stop 95 t32343 t31648)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32383 t31656)
(.left true 453769531250000000000000000
(.stop 127 t32338 t31655)
(.stop 127 t32339 t31655)))
(.left true 453769531250000000000000000
(.right false 218750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t32340 t31613)
(.stop 159 t32341 t31613))
(.left false 906250000000000000000000000
(.stop 127 t32340 t31614)
(.right true 318750000000000000000000000
(.stop 95 t32341 t31675)
(.stop 127 t32341 t31674))))
(.right false 218750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32342 t31613)
(.stop 95 t32343 t31613))
(.left false 906250000000000000000000000
(.stop 95 t32342 t31614)
(.stop 95 t32343 t31614))))))
(.right false 187500000000000000000000000
(.left true 562988281250000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32344 t31612)
(.stop 95 t32344 t31611))
(.stop 95 t32345 t31479))
(.right true 255000000000000000000000000
(.left true 562988281250000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32344 t31656)
(.stop 95 t32344 t31655))
(.stop 95 t32345 t31604))
(.left true 562988281250000000000000000
(.stop 127 t32344 t31602)
(.stop 95 t32345 t31602)))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32392 t31671)
(.left false 968750000000000000000000000
(.stop 95 t32350 t31671)
(.stop 95 t32351 t31671)))
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32348 t31670)
(.stop 95 t32349 t31670))
(.left false 968750000000000000000000000
(.stop 95 t32350 t31670)
(.stop 127 t32351 t31670))))
(.left true 453769531250000000000000000
(.right false 156250000000000000000000000
(.left false 968750000000000000000000000
(.left true 432153320312500000000000000
(.stop 127 t32384 t31647)
(.stop 95 t32385 t31647))
(.left true 432153320312500000000000000
(.left false 984375000000000000000000000
(.stop 127 t32386 t31647)
(.stop 127 t32387 t31647))
(.left false 984375000000000000000000000
(.stop 95 t32388 t31647)
(.stop 127 t32389 t31647))))
(.left false 968750000000000000000000000
(.left true 432153320312500000000000000
(.stop 159 t32384 t31648)
(.stop 127 t32385 t31648))
(.left true 432153320312500000000000000
(.right false 171875000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t32386 t32369)
(.stop 127 t32387 t32369))
(.left false 984375000000000000000000000
(.stop 127 t32386 t32370)
(.stop 127 t32387 t32370)))
(.left false 984375000000000000000000000
(.stop 127 t32388 t31648)
(.stop 127 t32389 t31648)))))
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t32350 t31647)
(.stop 127 t32350 t31648))
(.right false 156250000000000000000000000
(.left true 477661132812500000000000000
(.stop 95 t32390 t31647)
(.stop 95 t32391 t31647))
(.left true 477661132812500000000000000
(.stop 127 t32390 t31648)
(.stop 95 t32391 t31648))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32392 t31656)
(.left false 968750000000000000000000000
(.stop 95 t32350 t31656)
(.stop 95 t32351 t31656)))
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32348 t31655)
(.stop 127 t32349 t31655))
(.left false 968750000000000000000000000
(.stop 95 t32350 t31655)
(.stop 127 t32351 t31655))))
(.left true 453769531250000000000000000
(.right false 218750000000000000000000000
(.left false 968750000000000000000000000
(.left true 432153320312500000000000000
(.right true 318750000000000000000000000
(.stop 95 t32384 t31677)
(.stop 127 t32384 t31676))
(.stop 127 t32385 t31613))
(.right true 318750000000000000000000000
(.stop 127 t32349 t31677)
(.left true 432153320312500000000000000
(.right false 203125000000000000000000000
(.stop 127 t32352 t32377)
(.stop 127 t32352 t32378))
(.stop 127 t32353 t31676))))
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32348 t31675)
(.stop 159 t32348 t31674))
(.right true 318750000000000000000000000
(.stop 127 t32349 t31675)
(.left true 432153320312500000000000000
(.stop 159 t32352 t31674)
(.stop 127 t32353 t31674)))))
(.left false 968750000000000000000000000
(.right false 218750000000000000000000000
(.stop 127 t32350 t31613)
(.stop 127 t32350 t31614))
(.right false 218750000000000000000000000
(.left true 477661132812500000000000000
(.stop 127 t32390 t31613)
(.stop 95 t32391 t31613))
(.stop 127 t32351 t31614))))))
(.right false 187500000000000000000000000
(.left true 562988281250000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31612)
(.right true 148750000000000000000000000
(.stop 95 t32355 t31671)
(.stop 95 t32355 t31670)))
(.left false 968750000000000000000000000
(.stop 95 t32354 t31611)
(.right false 156250000000000000000000000
(.stop 95 t32355 t31647)
(.stop 95 t32355 t31648))))
(.right true 255000000000000000000000000
(.stop 95 t32356 t31612)
(.stop 95 t32356 t31611)))
(.right true 255000000000000000000000000
(.left true 562988281250000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32393 t31656)
(.left false 968750000000000000000000000
(.stop 95 t32354 t31655)
(.stop 95 t32355 t31655)))
(.right true 148750000000000000000000000
(.stop 95 t32356 t31656)
(.stop 95 t32356 t31655)))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 127 t32354 t31602)
(.stop 159 t32355 t31602))
(.stop 95 t32356 t31602)))))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31619)
(.right false 312500000000000000000000000
(.stop 95 t32299 t31688)
(.stop 95 t32299 t31689)))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31617)
(.stop 127 t32299 t31617))
(.left false 812500000000000000000000000
(.stop 95 t32298 t31618)
(.stop 95 t32299 t31618))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.left true 358203125000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t32394 t31625)
(.stop 127 t32395 t31625))
(.left false 781250000000000000000000000
(.stop 127 t32312 t31625)
(.stop 127 t32313 t31625)))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32310 t31683)
(.stop 159 t32310 t31682))
(.left false 781250000000000000000000000
(.stop 127 t32312 t31626)
(.right true 318750000000000000000000000
(.stop 95 t32313 t31683)
(.stop 127 t32313 t31682)))))
(.right false 281250000000000000000000000
(.left true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t32314 t31625)
(.right true 318750000000000000000000000
(.stop 95 t32316 t31685)
(.stop 127 t32316 t31684)))
(.left false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t32315 t31685)
(.stop 127 t32315 t31684))
(.right true 318750000000000000000000000
(.stop 127 t32396 t31685)
(.stop 159 t32396 t31684))))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32397 t31683)
(.left false 843750000000000000000000000
(.stop 127 t32314 t31682)
(.stop 127 t32316 t31682)))
(.left false 843750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32315 t31683)
(.stop 127 t32315 t31682))
(.right true 318750000000000000000000000
(.stop 127 t32396 t31683)
(.stop 159 t32396 t31682))))))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t32298 t31686)
(.stop 127 t32298 t31687))
(.right false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32310 t31630)
(.stop 159 t32311 t31630))
(.left true 358203125000000000000000000
(.stop 127 t32310 t31631)
(.stop 159 t32311 t31631))))
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 159 t32299 t31686)
(.stop 127 t32299 t31687))
(.right false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32397 t31630)
(.left false 843750000000000000000000000
(.stop 127 t32315 t31630)
(.stop 127 t32396 t31630)))
(.left true 358203125000000000000000000
(.stop 159 t32397 t31631)
(.stop 159 t32398 t31631)))))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31619)
(.right false 312500000000000000000000000
(.stop 95 t32301 t31688)
(.stop 95 t32301 t31689)))
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t32300 t31617)
(.stop 95 t32300 t31618))
(.right false 312500000000000000000000000
(.stop 127 t32301 t31617)
(.stop 127 t32301 t31618))))
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32304 t31619)
(.right false 312500000000000000000000000
(.stop 95 t32304 t31617)
(.stop 95 t32304 t31618)))
(.right true 148750000000000000000000000
(.stop 159 t32305 t31619)
(.right false 312500000000000000000000000
(.stop 95 t32305 t31617)
(.stop 95 t32305 t31618)))))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.left true 453769531250000000000000000
(.right false 281250000000000000000000000
(.stop 95 t32319 t31625)
(.stop 127 t32319 t31626))
(.stop 95 t32320 t31496))
(.left true 453769531250000000000000000
(.right false 281250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t32321 t31625)
(.stop 127 t32322 t31625))
(.stop 255 t32302 t31626))
(.right false 281250000000000000000000000
(.stop 95 t32303 t31625)
(.stop 127 t32303 t31626))))
(.left false 812500000000000000000000000
(.left true 453769531250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32319 t31629)
(.stop 127 t32319 t31628))
(.stop 127 t32320 t31498))
(.right true 318750000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32302 t31629)
(.stop 127 t32303 t31629))
(.left true 453769531250000000000000000
(.stop 191 t32302 t31628)
(.stop 127 t32303 t31628)))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32304 t31496)
(.left true 562988281250000000000000000
(.stop 95 t32306 t31496)
(.stop 95 t32307 t31496)))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31498)
(.stop 127 t32305 t31498))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t32325 t31688)
(.stop 95 t32325 t31689))
(.right false 312500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32401 t32404)
(.stop 95 t32401 t32403))
(.right true 79687500000000000000000000
(.stop 95 t32401 t32406)
(.stop 95 t32401 t32405))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32323 t31617)
(.stop 127 t32324 t31617))
(.left false 968750000000000000000000000
(.stop 127 t32326 t31617)
(.stop 127 t32327 t31617)))
(.left false 937500000000000000000000000
(.stop 127 t32325 t31618)
(.stop 127 t32401 t31618))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t32383 t31688)
(.stop 95 t32383 t31689))
(.right false 312500000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32338 t31617)
(.stop 95 t32339 t31617))
(.stop 127 t32383 t31618)))
(.right true 148750000000000000000000000
(.left true 562988281250000000000000000
(.right false 312500000000000000000000000
(.stop 95 t32344 t31688)
(.stop 95 t32344 t31689))
(.stop 95 t32345 t31619))
(.right false 312500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32344 t31617)
(.stop 95 t32345 t31617))
(.stop 127 t32407 t31618))))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.right false 312500000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32392 t31688)
(.left false 968750000000000000000000000
(.stop 95 t32350 t31688)
(.stop 95 t32351 t31688)))
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32392 t32406)
(.stop 95 t32402 t32406))
(.stop 95 t32408 t32405)))
(.right false 312500000000000000000000000
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32348 t31617)
(.stop 95 t32349 t31617))
(.stop 159 t32402 t31617))
(.left true 453769531250000000000000000
(.stop 127 t32392 t31618)
(.stop 127 t32402 t31618))))
(.right true 148750000000000000000000000
(.left true 562988281250000000000000000
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31688)
(.stop 95 t32355 t31688))
(.left false 968750000000000000000000000
(.stop 95 t32354 t31689)
(.stop 95 t32355 t31689)))
(.right false 312500000000000000000000000
(.stop 95 t32356 t31688)
(.stop 95 t32356 t31689)))
(.right false 312500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32393 t31617)
(.stop 95 t32356 t31617))
(.left true 562988281250000000000000000
(.stop 95 t32393 t31618)
(.stop 95 t32356 t31618)))))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.right false 281250000000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32359 t31685)
(.stop 127 t32359 t31684))
(.right true 318750000000000000000000000
(.stop 127 t32360 t31685)
(.left true 380957031250000000000000000
(.stop 127 t32375 t31684)
(.stop 127 t32376 t31684))))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32357 t31685)
(.stop 159 t32357 t31684))
(.right true 318750000000000000000000000
(.stop 127 t32358 t31685)
(.left true 380957031250000000000000000
(.stop 159 t32361 t31684)
(.stop 159 t32362 t31684)))))
(.right true 318750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t32323 t31683)
(.stop 127 t32324 t31683))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32359 t31682)
(.stop 191 t32360 t31682))
(.left true 358203125000000000000000000
(.stop 159 t32357 t31682)
(.stop 191 t32358 t31682)))))
(.right false 281250000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32332 t31685)
(.stop 159 t32332 t31684))
(.right true 318750000000000000000000000
(.stop 127 t32333 t31685)
(.left true 380957031250000000000000000
(.stop 159 t32363 t31684)
(.stop 159 t32364 t31684))))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32330 t31685)
(.stop 159 t32330 t31684))
(.right true 318750000000000000000000000
(.stop 127 t32331 t31685)
(.left true 380957031250000000000000000
(.stop 159 t32334 t31684)
(.stop 159 t32335 t31684)))))
(.right true 318750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t32326 t31683)
(.stop 127 t32327 t31683))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32332 t31682)
(.stop 191 t32333 t31682))
(.left true 358203125000000000000000000
(.stop 127 t32330 t31682)
(.stop 191 t32331 t31682))))))
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 191 t32325 t31686)
(.stop 127 t32325 t31687))
(.right false 343750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t32323 t31630)
(.stop 255 t32324 t31630))
(.left true 358203125000000000000000000
(.stop 159 t32399 t31631)
(.stop 159 t32400 t31631))))
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 191 t32401 t31686)
(.stop 127 t32401 t31687))
(.right false 343750000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t32326 t31630)
(.stop 191 t32327 t31630))
(.stop 359 t32401 t31631)))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.left true 453769531250000000000000000
(.right false 281250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t32340 t31625)
(.stop 159 t32341 t31625))
(.left false 906250000000000000000000000
(.stop 127 t32340 t31626)
(.stop 127 t32341 t31626)))
(.right false 281250000000000000000000000
(.stop 159 t32339 t31625)
(.stop 127 t32339 t31626)))
(.left true 562988281250000000000000000
(.stop 127 t32344 t31496)
(.stop 95 t32345 t31496)))
(.left true 503828125000000000000000000
(.left true 453769531250000000000000000
(.right false 281250000000000000000000000
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32348 t31685)
(.stop 127 t32348 t31684))
(.right true 318750000000000000000000000
(.stop 127 t32349 t31685)
(.stop 127 t32349 t31684)))
(.left false 968750000000000000000000000
(.stop 159 t32348 t31626)
(.stop 159 t32349 t31626)))
(.left false 968750000000000000000000000
(.right false 281250000000000000000000000
(.stop 127 t32350 t31625)
(.stop 127 t32350 t31626))
(.right false 281250000000000000000000000
(.stop 127 t32351 t31625)
(.stop 127 t32351 t31626))))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31496)
(.stop 127 t32355 t31496))
(.stop 95 t32356 t31496))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.left true 453769531250000000000000000
(.stop 159 t32338 t31629)
(.stop 127 t32339 t31629))
(.left true 453769531250000000000000000
(.right false 343750000000000000000000000
(.stop 127 t32338 t31630)
(.stop 127 t32338 t31631))
(.stop 127 t32339 t31628)))
(.right true 318750000000000000000000000
(.left true 453769531250000000000000000
(.stop 159 t32392 t31629)
(.stop 127 t32402 t31629))
(.left true 453769531250000000000000000
(.right false 343750000000000000000000000
(.stop 127 t32392 t31630)
(.stop 127 t32392 t31631))
(.stop 159 t32402 t31628))))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t32344 t31498)
(.stop 95 t32345 t31498))
(.left true 562988281250000000000000000
(.stop 127 t32393 t31498)
(.stop 95 t32356 t31498))))))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31501)
(.stop 127 t32299 t31501))
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32298 t31640)
(.stop 95 t32298 t31641))
(.right false 437500000000000000000000000
(.stop 95 t32299 t31640)
(.stop 95 t32299 t31641))))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31501)
(.stop 159 t32301 t31501))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31501)
(.stop 95 t32305 t31501)))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32300 t31640)
(.stop 95 t32300 t31641))
(.right false 437500000000000000000000000
(.stop 95 t32301 t31640)
(.stop 95 t32301 t31641)))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31500)
(.right false 437500000000000000000000000
(.stop 95 t32305 t31640)
(.stop 95 t32305 t31641))))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t32298 t31639)
(.right false 406250000000000000000000000
(.stop 159 t32298 t31690)
(.stop 159 t32298 t31691)))
(.right true 318750000000000000000000000
(.stop 191 t32299 t31639)
(.right false 406250000000000000000000000
(.stop 191 t32299 t31690)
(.stop 159 t32299 t31691))))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32298 t31637)
(.stop 191 t32298 t31636))
(.right true 318750000000000000000000000
(.stop 127 t32299 t31637)
(.stop 159 t32299 t31636))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32300 t31639)
(.stop 159 t32300 t31638))
(.right true 318750000000000000000000000
(.stop 127 t32301 t31639)
(.stop 159 t32301 t31638)))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32300 t31637)
(.stop 127 t32300 t31636))
(.right true 318750000000000000000000000
(.stop 127 t32301 t31637)
(.stop 127 t32301 t31636))))
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32304 t31494)
(.stop 95 t32304 t31495))
(.right false 437500000000000000000000000
(.stop 127 t32305 t31494)
(.stop 127 t32305 t31495))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32325 t31693)
(.stop 95 t32325 t31692))
(.right true 79687500000000000000000000
(.stop 127 t32401 t31693)
(.stop 127 t32401 t31692)))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32325 t31640)
(.stop 95 t32325 t31641))
(.right false 437500000000000000000000000
(.stop 127 t32401 t31640)
(.stop 127 t32401 t31641))))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32383 t31693)
(.stop 95 t32383 t31692))
(.left true 562988281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32344 t31693)
(.stop 95 t32344 t31692))
(.stop 95 t32345 t31501)))
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32392 t31693)
(.left false 968750000000000000000000000
(.stop 95 t32350 t31693)
(.stop 95 t32351 t31693)))
(.right false 437500000000000000000000000
(.stop 95 t32408 t32410)
(.stop 95 t32408 t32411)))
(.left true 562988281250000000000000000
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31693)
(.stop 95 t32355 t31693))
(.stop 95 t32393 t31692))
(.right true 79687500000000000000000000
(.stop 95 t32356 t31693)
(.stop 95 t32356 t31692)))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t32383 t31640)
(.stop 95 t32383 t31641))
(.right false 437500000000000000000000000
(.stop 127 t32408 t31640)
(.stop 127 t32408 t31641)))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t32407 t31640)
(.stop 95 t32407 t31641))
(.right false 437500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32393 t31640)
(.stop 95 t32356 t31640))
(.stop 127 t32409 t31641))))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t32325 t31639)
(.right false 406250000000000000000000000
(.stop 159 t32325 t31690)
(.stop 159 t32325 t31691)))
(.right true 318750000000000000000000000
(.stop 159 t32401 t31639)
(.right false 406250000000000000000000000
(.stop 159 t32401 t31690)
(.stop 127 t32401 t31691))))
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32325 t31637)
(.stop 127 t32401 t31637))
(.left false 937500000000000000000000000
(.stop 159 t32325 t31636)
(.stop 159 t32401 t31636))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32383 t31639)
(.stop 191 t32383 t31638))
(.right true 318750000000000000000000000
(.stop 127 t32408 t31639)
(.stop 191 t32408 t31638)))
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32383 t31637)
(.stop 127 t32383 t31636))
(.right true 318750000000000000000000000
(.stop 127 t32408 t31637)
(.stop 127 t32408 t31636))))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 191 t32407 t31494)
(.stop 159 t32407 t31495))
(.right false 437500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t32393 t31494)
(.stop 95 t32356 t31494))
(.right true 318750000000000000000000000
(.stop 127 t32409 t31637)
(.stop 127 t32409 t31636))))))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32412 t31475)
(.stop 63 t32413 t31475))
(.left false 812500000000000000000000000
(.stop 63 t32412 t31476)
(.stop 95 t32413 t31476)))
(.right false 125000000000000000000000000
(.stop 63 t32414 t31475)
(.stop 63 t32414 t31476)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32412 t31490)
(.stop 63 t32412 t31489))
(.right true 255000000000000000000000000
(.stop 95 t32413 t31490)
(.stop 95 t32413 t31489)))
(.stop 95 t32414 t31482))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31487)
(.right true 148750000000000000000000000
(.stop 63 t32413 t31501)
(.stop 95 t32413 t31500)))
(.left false 812500000000000000000000000
(.stop 95 t32412 t31485)
(.stop 95 t32413 t31485)))
(.left false 812500000000000000000000000
(.stop 47 t32415 t31483)
(.stop 63 t32416 t31483)))))
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32417 t31472)
(.stop 31 t32418 t31472))
(.left true 1231953125000000000000000000
(.stop 47 t32417 t32117)
(.stop 31 t32418 t32117))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32419 t31475)
(.left true 708613281250000000000000000
(.stop 95 t32420 t31475)
(.stop 63 t32421 t31475)))
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t32419 t31479)
(.stop 95 t32419 t31480))
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t32420 t31479)
(.stop 63 t32421 t31479))
(.left true 708613281250000000000000000
(.stop 127 t32420 t31480)
(.stop 63 t32421 t31480)))))
(.left false 937500000000000000000000000
(.stop 95 t32422 t31472)
(.right false 125000000000000000000000000
(.stop 63 t32423 t31475)
(.stop 63 t32423 t31476))))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32419 t31619)
(.stop 95 t32419 t32271))
(.right false 312500000000000000000000000
(.stop 95 t32419 t31496)
(.stop 95 t32419 t31498)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t32420 t31619)
(.stop 63 t32421 t31619))
(.left true 708613281250000000000000000
(.stop 95 t32420 t32271)
(.stop 63 t32421 t32271)))
(.right false 312500000000000000000000000
(.stop 95 t32424 t31496)
(.stop 95 t32424 t31498))))
(.left false 937500000000000000000000000
(.stop 63 t32422 t31482)
(.right true 255000000000000000000000000
(.stop 63 t32423 t31490)
(.stop 63 t32423 t31489))))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32419 t31501)
(.stop 95 t32419 t31500))
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t32420 t31501)
(.stop 63 t32421 t31501))
(.stop 127 t32424 t31500)))
(.left false 937500000000000000000000000
(.stop 127 t32419 t31485)
(.right false 437500000000000000000000000
(.stop 95 t32424 t31494)
(.stop 95 t32424 t31495))))
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32422 t31487)
(.stop 63 t32422 t31485))
(.right true 255000000000000000000000000
(.stop 95 t32423 t31487)
(.stop 63 t32423 t31485))))))
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 63 t32425 t31472)
(.stop 47 t32426 t31472))
(.left true 1231953125000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32425 t31482)
(.stop 63 t32425 t31483))
(.stop 47 t32426 t32117))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31526)
(.right true 79687500000000000000000000
(.stop 95 t32299 t31723)
(.stop 95 t32299 t31722)))
(.left false 812500000000000000000000000
(.stop 127 t32298 t31525)
(.right false 562500000000000000000000000
(.stop 95 t32299 t31718)
(.stop 95 t32299 t31719))))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31526)
(.right true 79687500000000000000000000
(.stop 95 t32301 t31723)
(.stop 95 t32301 t31722)))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31526)
(.left true 562988281250000000000000000
(.stop 95 t32306 t31526)
(.stop 95 t32307 t31526))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32300 t31525)
(.right false 562500000000000000000000000
(.stop 95 t32301 t31718)
(.stop 95 t32301 t31719)))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31525)
(.stop 127 t32305 t31525)))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31538)
(.right true 79687500000000000000000000
(.stop 95 t32299 t31717)
(.stop 95 t32299 t31716)))
(.left false 812500000000000000000000000
(.stop 127 t32298 t31537)
(.stop 127 t32299 t31537)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31538)
(.right true 79687500000000000000000000
(.stop 95 t32301 t31717)
(.stop 95 t32301 t31716)))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31538)
(.right true 79687500000000000000000000
(.stop 95 t32305 t31717)
(.stop 95 t32305 t31716))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32300 t31537)
(.stop 127 t32301 t31537))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31537)
(.stop 127 t32305 t31537))))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32325 t31723)
(.stop 95 t32325 t31722))
(.right true 79687500000000000000000000
(.stop 127 t32401 t31723)
(.stop 95 t32401 t31722)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32325 t31717)
(.stop 95 t32325 t31716))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32326 t31717)
(.stop 95 t32327 t31717))
(.stop 95 t32401 t31716))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32383 t31723)
(.stop 95 t32383 t31722))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32344 t31723)
(.stop 95 t32345 t31723))
(.stop 95 t32407 t31722)))
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32392 t31723)
(.left false 968750000000000000000000000
(.stop 95 t32350 t31723)
(.stop 95 t32351 t31723)))
(.stop 95 t32408 t31722))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31723)
(.stop 95 t32355 t31723))
(.stop 95 t32356 t31723))
(.left true 562988281250000000000000000
(.stop 95 t32393 t31722)
(.stop 95 t32356 t31722)))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32383 t31717)
(.stop 95 t32383 t31716))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32344 t31717)
(.stop 95 t32345 t31717))
(.stop 95 t32407 t31716)))
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32348 t31717)
(.stop 95 t32349 t31717))
(.left false 968750000000000000000000000
(.stop 95 t32350 t31717)
(.stop 95 t32351 t31717)))
(.stop 95 t32408 t31716))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31717)
(.stop 95 t32355 t31717))
(.stop 95 t32356 t31717))
(.stop 127 t32409 t31716))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32325 t31718)
(.stop 95 t32325 t31719))
(.right true 207187500000000000000000000
(.stop 95 t32401 t31721)
(.stop 127 t32401 t31720)))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32383 t31718)
(.stop 95 t32383 t31719))
(.right false 562500000000000000000000000
(.stop 127 t32408 t31718)
(.stop 95 t32408 t31719)))
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32407 t31718)
(.stop 95 t32407 t31719))
(.right false 562500000000000000000000000
(.stop 127 t32409 t31718)
(.stop 127 t32409 t31719)))))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32325 t31537)
(.stop 127 t32401 t31537))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32383 t31537)
(.stop 127 t32408 t31537))
(.left false 937500000000000000000000000
(.stop 127 t32407 t31537)
(.right true 207187500000000000000000000
(.stop 95 t32409 t32432)
(.stop 95 t32409 t32431))))))))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32298 t31540)
(.stop 127 t32298 t31521))
(.right false 562500000000000000000000000
(.stop 127 t32299 t31540)
(.stop 127 t32299 t31521)))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32298 t31539)
(.stop 127 t32299 t31539))
(.stop 191 t32427 t31520)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32300 t31540)
(.stop 127 t32300 t31521))
(.right false 562500000000000000000000000
(.stop 127 t32301 t31540)
(.stop 127 t32301 t31521)))
(.left false 812500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32300 t31539)
(.stop 127 t32300 t31520))
(.right false 562500000000000000000000000
(.stop 127 t32301 t31539)
(.stop 127 t32301 t31520))))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32304 t32429)
(.stop 127 t32304 t32428))
(.right true 318750000000000000000000000
(.stop 159 t32305 t32429)
(.stop 159 t32305 t32428)))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t32298 t31696)
(.stop 159 t32299 t31696))
(.left false 812500000000000000000000000
(.stop 159 t32298 t31694)
(.stop 159 t32299 t31694)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t32300 t31696)
(.stop 159 t32301 t31696))
(.left false 812500000000000000000000000
(.stop 159 t32300 t31694)
(.stop 127 t32301 t31694)))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t32304 t31696)
(.stop 127 t32304 t31694))
(.right true 318750000000000000000000000
(.stop 127 t32305 t31696)
(.stop 127 t32305 t31694))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32325 t31540)
(.stop 127 t32325 t31521))
(.right false 562500000000000000000000000
(.stop 127 t32401 t31540)
(.stop 127 t32401 t31521)))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32325 t31539)
(.stop 127 t32401 t31539))
(.stop 159 t32430 t31520)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32383 t31540)
(.stop 127 t32383 t31521))
(.right false 562500000000000000000000000
(.stop 127 t32408 t31540)
(.stop 127 t32408 t31521)))
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32383 t31539)
(.stop 127 t32383 t31520))
(.stop 191 t32408 t32428)))
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 191 t32407 t32429)
(.stop 159 t32407 t32428))
(.right true 318750000000000000000000000
(.stop 191 t32409 t32429)
(.stop 159 t32409 t32428)))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t32325 t31696)
(.stop 127 t32401 t31696))
(.left false 937500000000000000000000000
(.stop 159 t32325 t31694)
(.stop 127 t32401 t31694)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32383 t31696)
(.stop 127 t32408 t31696))
(.left false 937500000000000000000000000
(.stop 127 t32383 t31694)
(.stop 127 t32408 t31694)))
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32407 t31696)
(.stop 127 t32409 t31696))
(.left false 937500000000000000000000000
(.stop 127 t32407 t31694)
(.stop 127 t32409 t31694))))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31563)
(.right true 79687500000000000000000000
(.stop 95 t32299 t31729)
(.stop 95 t32299 t31728)))
(.right true 79687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31731)
(.stop 95 t32299 t31731))
(.stop 95 t32427 t31730)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31563)
(.right true 79687500000000000000000000
(.stop 95 t32301 t31729)
(.stop 95 t32301 t31728)))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31563)
(.right true 79687500000000000000000000
(.stop 95 t32305 t31729)
(.stop 95 t32305 t31728))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31584)
(.right true 79687500000000000000000000
(.stop 95 t32301 t31731)
(.stop 95 t32301 t31730)))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31584)
(.right true 79687500000000000000000000
(.stop 95 t32305 t31731)
(.stop 95 t32305 t31730))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32298 t31562)
(.stop 127 t32299 t31562))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31562)
(.stop 127 t32301 t31562))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31562)
(.stop 127 t32305 t31562))))
(.left true 412812500000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t32427 t31727)
(.stop 127 t32427 t31726))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32300 t31583)
(.stop 127 t32301 t31583))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31583)
(.stop 95 t32305 t31583))))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32325 t31729)
(.stop 95 t32325 t31728))
(.right true 79687500000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t32401 t32438)
(.stop 95 t32401 t32437))
(.stop 95 t32401 t31728)))
(.right true 79687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32325 t31731)
(.right true 41171875000000000000000000
(.stop 95 t32401 t32440)
(.stop 95 t32401 t32439)))
(.stop 127 t32430 t31730)))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32383 t31729)
(.stop 95 t32383 t31728))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32344 t31729)
(.stop 95 t32345 t31729))
(.stop 95 t32407 t31728)))
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32348 t31729)
(.stop 95 t32349 t31729))
(.left false 968750000000000000000000000
(.stop 95 t32350 t31729)
(.stop 95 t32351 t31729)))
(.stop 95 t32408 t31728))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31729)
(.stop 95 t32355 t31729))
(.stop 95 t32356 t31729))
(.stop 95 t32409 t31728))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32383 t31731)
(.stop 95 t32383 t31730))
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.right true 41171875000000000000000000
(.stop 95 t32392 t32440)
(.stop 95 t32392 t32439))
(.left false 968750000000000000000000000
(.stop 95 t32350 t31731)
(.stop 95 t32351 t31731)))
(.stop 95 t32408 t31730)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32344 t31731)
(.stop 95 t32345 t31731))
(.stop 95 t32407 t31730))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31731)
(.stop 95 t32355 t31731))
(.stop 95 t32356 t31731))
(.stop 95 t32409 t31730))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32325 t31562)
(.stop 127 t32401 t31562))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32383 t31562)
(.stop 127 t32408 t31562))
(.left false 937500000000000000000000000
(.stop 127 t32407 t31562)
(.stop 127 t32409 t31562))))
(.left true 412812500000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t32430 t31727)
(.stop 95 t32430 t31726))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32383 t31583)
(.stop 127 t32408 t31583))
(.left false 937500000000000000000000000
(.stop 127 t32407 t31583)
(.stop 127 t32409 t31583)))))))
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t32298 t31699)
(.stop 127 t32299 t31699))
(.left false 812500000000000000000000000
(.stop 159 t32298 t31698)
(.stop 127 t32299 t31698)))
(.right true 318750000000000000000000000
(.right true 292187500000000000000000000
(.stop 127 t32427 t32434)
(.stop 127 t32427 t32433))
(.left false 812500000000000000000000000
(.stop 127 t32298 t31700)
(.stop 127 t32299 t31700))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32300 t31699)
(.stop 127 t32301 t31699))
(.left false 812500000000000000000000000
(.stop 127 t32300 t31698)
(.stop 127 t32301 t31698)))
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32304 t31699)
(.stop 127 t32305 t31699))
(.left false 812500000000000000000000000
(.stop 127 t32304 t31698)
(.stop 127 t32305 t31698))))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32300 t31701)
(.stop 127 t32301 t31701))
(.left false 812500000000000000000000000
(.stop 127 t32300 t31700)
(.stop 127 t32301 t31700)))
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32304 t31701)
(.stop 127 t32305 t31701))
(.left false 812500000000000000000000000
(.stop 127 t32304 t31700)
(.stop 127 t32305 t31700))))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 255 t32430 t31699)
(.stop 159 t32430 t31698))
(.right true 318750000000000000000000000
(.stop 159 t32430 t31701)
(.stop 127 t32430 t31700)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32383 t31699)
(.stop 127 t32408 t31699))
(.stop 159 t32435 t31698))
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32407 t31699)
(.stop 127 t32409 t31699))
(.left false 937500000000000000000000000
(.stop 127 t32407 t31698)
(.stop 95 t32409 t31698))))
(.right true 318750000000000000000000000
(.left true 503828125000000000000000000
(.stop 191 t32435 t31701)
(.left false 937500000000000000000000000
(.stop 127 t32407 t31701)
(.stop 127 t32409 t31701)))
(.left true 503828125000000000000000000
(.stop 159 t32435 t31700)
(.stop 159 t32436 t31700))))))))
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31505)
(.right true 148750000000000000000000000
(.stop 63 t32413 t31526)
(.stop 95 t32413 t31525)))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32412 t31538)
(.stop 95 t32413 t31538))
(.left false 812500000000000000000000000
(.stop 63 t32412 t31537)
(.stop 95 t32413 t31537))))
(.right false 625000000000000000000000000
(.stop 95 t32414 t31505)
(.stop 95 t32414 t31515)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31504)
(.stop 95 t32413 t31504))
(.stop 63 t32414 t31504))
(.left true 795078125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31511)
(.stop 95 t32413 t31511))
(.stop 63 t32414 t31511))))
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32417 t32153)
(.stop 47 t32417 t32160))
(.stop 31 t32418 t32163)))
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t32419 t31526)
(.stop 95 t32419 t31525))
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t32420 t31526)
(.stop 63 t32421 t31526))
(.stop 95 t32424 t31525)))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32419 t31538)
(.left true 708613281250000000000000000
(.stop 95 t32420 t31538)
(.stop 95 t32421 t31538)))
(.left false 937500000000000000000000000
(.stop 95 t32419 t31537)
(.stop 95 t32424 t31537))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t32422 t31505)
(.stop 95 t32423 t31505))
(.left false 937500000000000000000000000
(.stop 95 t32422 t31515)
(.right true 148750000000000000000000000
(.stop 63 t32423 t31538)
(.stop 63 t32423 t31537)))))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32419 t31504)
(.stop 127 t32424 t31504))
(.stop 95 t32441 t31504))
(.left true 795078125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32419 t31511)
(.stop 127 t32424 t31511))
(.stop 95 t32441 t31511))))
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t32442 t32153)
(.stop 47 t32443 t32153))
(.left false 937500000000000000000000000
(.stop 47 t32442 t32160)
(.stop 63 t32443 t32160)))
(.stop 47 t32426 t32163))))
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32412 t31563)
(.stop 95 t32413 t31563))
(.left false 812500000000000000000000000
(.stop 63 t32412 t31562)
(.stop 95 t32413 t31562)))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32412 t31584)
(.stop 95 t32413 t31584))
(.stop 127 t32444 t31583)))
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32415 t31551)
(.stop 63 t32416 t31551))
(.left false 812500000000000000000000000
(.stop 63 t32415 t31572)
(.stop 95 t32416 t31572))))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31703)
(.stop 95 t32413 t31703))
(.left false 812500000000000000000000000
(.stop 95 t32412 t31741)
(.stop 95 t32413 t31741)))
(.right false 875000000000000000000000000
(.stop 63 t32414 t31703)
(.stop 63 t32414 t31741))))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t32445 t31563)
(.stop 63 t32446 t31563))
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32420 t31729)
(.stop 63 t32420 t31728))
(.stop 95 t32421 t31563)))
(.left false 937500000000000000000000000
(.stop 95 t32419 t31562)
(.stop 95 t32424 t31562)))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t32445 t31584)
(.stop 63 t32446 t31584))
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t32420 t31731)
(.stop 63 t32420 t31730))
(.stop 95 t32421 t31584)))
(.left false 937500000000000000000000000
(.stop 95 t32419 t31583)
(.stop 95 t32424 t31583))))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32422 t31551)
(.right true 148750000000000000000000000
(.stop 63 t32423 t31563)
(.stop 63 t32423 t31562)))
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t32422 t31584)
(.stop 63 t32422 t31583))
(.right true 148750000000000000000000000
(.stop 63 t32423 t31584)
(.stop 63 t32423 t31583)))))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32419 t31703)
(.right true 318750000000000000000000000
(.stop 95 t32424 t31699)
(.stop 95 t32424 t31698)))
(.left false 937500000000000000000000000
(.stop 127 t32419 t31741)
(.right true 318750000000000000000000000
(.stop 95 t32424 t31701)
(.stop 95 t32424 t31700))))
(.right false 875000000000000000000000000
(.stop 95 t32441 t31703)
(.stop 95 t32441 t31741)))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32417 t32192)
(.stop 63 t32417 t32194))
(.stop 47 t32418 t32197))
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32425 t31551)
(.stop 47 t32425 t31703))
(.right true 255000000000000000000000000
(.stop 95 t32425 t31572)
(.stop 47 t32425 t31741)))
(.right false 875000000000000000000000000
(.stop 47 t32426 t32192)
(.stop 47 t32426 t32194)))))))))
(.left false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32447 t32145)
(.stop 31 t32448 t32145))
(.left false 625000000000000000000000000
(.stop 23 t32449 t32145)
(.stop 23 t32450 t32145)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32447 t32163)
(.stop 23 t32448 t32163))
(.left false 625000000000000000000000000
(.stop 23 t32447 t32197)
(.stop 31 t32448 t32197)))
(.right false 750000000000000000000000000
(.stop 31 t32451 t32163)
(.left false 625000000000000000000000000
(.stop 23 t32449 t32197)
(.stop 23 t32450 t32197)))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t32452 t32145)
(.stop 23 t32453 t32145))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32454 t32253)
(.stop 23 t32455 t32253))
(.left false 625000000000000000000000000
(.stop 15 t32456 t32253)
(.stop 15 t32457 t32253)))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t32458 t32145)
(.stop 23 t32459 t32145))
(.left true 2160312500000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t32460 t32145)
(.stop 23 t32461 t32145))
(.stop 23 t32462 t32145)))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 31 t32458 t32163)
(.stop 47 t32458 t32197))
(.right false 750000000000000000000000000
(.stop 23 t32459 t32163)
(.stop 23 t32459 t32197)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t32460 t32163)
(.stop 23 t32461 t32163))
(.left true 1814453125000000000000000000
(.stop 31 t32460 t32197)
(.stop 23 t32461 t32197)))
(.right false 750000000000000000000000000
(.stop 23 t32462 t32163)
(.stop 23 t32462 t32197)))))
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t32463 t32145)
(.stop 15 t32464 t32145))
(.left true 3907812500000000000000000000
(.stop 31 t32463 t32253)
(.stop 23 t32464 t32253)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t32465 t32145)
(.stop 15 t32466 t32145))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t32465 t32163)
(.stop 23 t32465 t32197))
(.left true 4435703125000000000000000000
(.stop 15 t32467 t32253)
(.stop 15 t32468 t32253)))))))))

theorem tree01_ok : Route.test 92 359 62070428353716 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32106 t31743)
(.stop 63 t32106 t32469))
(.right false 125000000000000000000000000
(.stop 63 t32470 t31743)
(.left true 412812500000000000000000000
(.stop 63 t32107 t32469)
(.stop 63 t32108 t32469))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32471 t31754)
(.stop 47 t32471 t31755))
(.stop 31 t32471 t31756)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t32116 t32472)
(.stop 47 t32118 t32472))
(.stop 31 t32119 t32472))
(.left true 995312500000000000000000000
(.stop 47 t32115 t32473)
(.stop 23 t32119 t32473))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32106 t31757)
(.stop 63 t32106 t31758))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32107 t31757)
(.stop 63 t32107 t31758))
(.right true 412812500000000000000000000
(.stop 63 t32108 t31757)
(.stop 47 t32108 t31758))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32109 t31759)
(.stop 63 t32110 t31759))
(.left true 412812500000000000000000000
(.stop 63 t32109 t31760)
(.stop 47 t32110 t31760)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t32111 t31759)
(.stop 95 t32112 t31759))
(.right true 503828125000000000000000000
(.stop 63 t32107 t31763)
(.stop 47 t32107 t31764)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32113 t31759)
(.stop 47 t32114 t31759))
(.stop 95 t32108 t31760)))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t32116 t32474)
(.stop 47 t32118 t32474))
(.left false 125000000000000000000000000
(.stop 47 t32116 t32475)
(.stop 47 t32118 t32475)))
(.stop 47 t32119 t32476)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t32106 t31775)
(.stop 47 t32470 t31775))
(.left false 125000000000000000000000000
(.stop 63 t32106 t31776)
(.right true 795078125000000000000000000
(.stop 47 t32470 t31779)
(.stop 47 t32470 t31780))))
(.right false 375000000000000000000000000
(.stop 31 t32471 t31782)
(.stop 31 t32471 t31783)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t32115 t32477)
(.stop 23 t32119 t32477))
(.stop 23 t32478 t32479)))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32120 t31743)
(.stop 63 t32121 t31743))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32120 t31744)
(.stop 63 t32121 t31744))
(.left true 412812500000000000000000000
(.stop 63 t32120 t31745)
(.stop 47 t32121 t31745))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32122 t31746)
(.stop 63 t32122 t31747))
(.right true 412812500000000000000000000
(.stop 63 t32123 t31746)
(.stop 47 t32123 t31747)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t32122 t31748)
(.stop 95 t32122 t31749))
(.left true 503828125000000000000000000
(.stop 63 t32126 t31744)
(.stop 47 t32127 t31744)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32122 t31750)
(.stop 47 t32122 t31751))
(.stop 95 t32123 t31745)))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32480 t31754)
(.stop 47 t32480 t31755))
(.right false 125000000000000000000000000
(.stop 47 t32481 t31754)
(.stop 47 t32481 t31755)))
(.stop 47 t32482 t31756)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32138 t31743)
(.stop 47 t32138 t32469))
(.right false 125000000000000000000000000
(.stop 63 t32139 t31743)
(.left true 795078125000000000000000000
(.stop 47 t32142 t32469)
(.stop 47 t32143 t32469))))
(.left false 375000000000000000000000000
(.stop 31 t32144 t32472)
(.stop 31 t32146 t32472)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t32483 t31752)
(.stop 23 t32483 t31756))
(.stop 23 t32484 t32473))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t32128 t31757)
(.stop 95 t32129 t31757))
(.right true 503828125000000000000000000
(.stop 63 t32120 t31767)
(.stop 47 t32120 t31768)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32130 t31757)
(.stop 47 t32131 t31757))
(.stop 95 t32121 t31758)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t32128 t31761)
(.stop 95 t32128 t31762))
(.right false 437500000000000000000000000
(.stop 95 t32129 t31761)
(.stop 95 t32129 t31762)))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t32128 t31763)
(.stop 95 t32129 t31763))
(.stop 63 t32120 t31764)))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32132 t31759)
(.stop 47 t32133 t31759))
(.left true 503828125000000000000000000
(.stop 95 t32134 t31759)
(.stop 63 t32135 t31759)))
(.left false 312500000000000000000000000
(.stop 63 t32201 t31760)
(.right true 503828125000000000000000000
(.stop 63 t32202 t31763)
(.stop 47 t32202 t31764))))))
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t32124 t31765)
(.stop 95 t32125 t31765))
(.left false 437500000000000000000000000
(.stop 95 t32124 t31766)
(.stop 95 t32125 t31766)))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t32126 t31765)
(.stop 95 t32126 t31766))
(.stop 63 t32127 t31757)))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32122 t31769)
(.stop 47 t32122 t31770))
(.right true 503828125000000000000000000
(.stop 95 t32122 t31771)
(.stop 63 t32122 t31772)))
(.right false 312500000000000000000000000
(.stop 63 t32123 t31838)
(.left true 503828125000000000000000000
(.stop 63 t32126 t31839)
(.stop 47 t32127 t31839)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32124 t31761)
(.stop 127 t32124 t31762))
(.right false 437500000000000000000000000
(.stop 127 t32125 t31761)
(.stop 159 t32125 t31762)))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t32122 t31773)
(.left false 437500000000000000000000000
(.stop 95 t32124 t31774)
(.stop 95 t32125 t31774)))
(.right false 437500000000000000000000000
(.stop 63 t32122 t31852)
(.stop 63 t32122 t31853))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t32136 t31759)
(.right false 437500000000000000000000000
(.stop 95 t32137 t31761)
(.stop 95 t32137 t31762)))
(.left false 437500000000000000000000000
(.stop 63 t32215 t31759)
(.stop 63 t32216 t31759)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32126 t31763)
(.stop 47 t32126 t31764))
(.stop 63 t32127 t31760))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t32480 t31775)
(.right true 795078125000000000000000000
(.stop 47 t32481 t31777)
(.stop 31 t32481 t31778)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32480 t31779)
(.stop 47 t32480 t31780))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32122 t31779)
(.stop 47 t32123 t31779))
(.stop 47 t32481 t31780))))
(.right false 375000000000000000000000000
(.stop 31 t32482 t31782)
(.stop 31 t32482 t31783))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t32138 t32474)
(.left true 795078125000000000000000000
(.stop 47 t32140 t32475)
(.stop 31 t32141 t32475)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32142 t32474)
(.stop 47 t32143 t32474))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32142 t31759)
(.stop 47 t32142 t31760))
(.stop 47 t32143 t32475))))
(.left false 375000000000000000000000000
(.stop 31 t32144 t32476)
(.stop 31 t32146 t32476)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32483 t32477)
(.stop 23 t32483 t32479))
(.stop 31 t32484 t32485))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32471 t31884)
(.stop 23 t32478 t31884))
(.stop 23 t32486 t31885))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32482 t31884)
(.stop 23 t32487 t31884))
(.stop 23 t32488 t31885)))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32471 t31886)
(.stop 23 t32478 t31886))
(.left true 631250000000000000000000000
(.stop 23 t32482 t31886)
(.stop 23 t32487 t31886)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32471 t31887)
(.stop 15 t32478 t31887))
(.left true 631250000000000000000000000
(.stop 23 t32482 t31887)
(.stop 15 t32487 t31887)))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t32486 t31888)
(.stop 23 t32488 t31888))
(.left false 250000000000000000000000000
(.stop 15 t32486 t31889)
(.stop 15 t32488 t31889)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t32486 t31891)
(.stop 23 t32488 t31891))
(.right false 375000000000000000000000000
(.stop 23 t32489 t32490)
(.stop 23 t32489 t32491))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32247 t32472)
(.stop 23 t32247 t32473))
(.stop 23 t32248 t32492))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32247 t32476)
(.stop 23 t32247 t32485))
(.stop 23 t32248 t32493)))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32249 t32472)
(.stop 23 t32249 t32473))
(.right true 631250000000000000000000000
(.stop 23 t32249 t32476)
(.stop 23 t32249 t32485)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32250 t32472)
(.stop 15 t32250 t32473))
(.right true 631250000000000000000000000
(.stop 23 t32250 t32476)
(.stop 15 t32250 t32485)))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t32251 t32492)
(.stop 23 t32251 t32493))
(.right false 250000000000000000000000000
(.stop 15 t32252 t32492)
(.stop 15 t32252 t32493)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t32254 t32492)
(.stop 23 t32254 t32493))
(.left false 375000000000000000000000000
(.stop 23 t32494 t32495)
(.stop 23 t32496 t32495)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t32497 t32498)
(.stop 15 t32497 t32499))
(.right false 250000000000000000000000000
(.stop 15 t32500 t32498)
(.stop 15 t32500 t32499)))
(.right false 250000000000000000000000000
(.stop 23 t32501 t32502)
(.right true 3907812500000000000000000000
(.stop 11 t32501 t31891)
(.stop 11 t32501 t31892))))
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t32503 t32504)
(.left true 3907812500000000000000000000
(.stop 11 t32254 t32504)
(.stop 11 t32255 t32504)))
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t32503 t32502)
(.stop 11 t32503 t32505))
(.right false 250000000000000000000000000
(.stop 11 t32506 t32502)
(.stop 11 t32506 t32505)))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t32109 t31893)
(.right true 503828125000000000000000000
(.stop 95 t32109 t31894)
(.stop 63 t32109 t31895)))
(.right true 412812500000000000000000000
(.stop 95 t32110 t31893)
(.stop 95 t32110 t32507)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t32111 t31893)
(.right false 562500000000000000000000000
(.stop 95 t32112 t31896)
(.stop 95 t32112 t31897)))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t32111 t31894)
(.right false 562500000000000000000000000
(.stop 63 t32112 t31898)
(.stop 95 t32112 t31899)))
(.stop 95 t32107 t31895)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t32151 t31893)
(.stop 63 t32152 t31893))
(.stop 63 t32114 t31893))
(.left true 503828125000000000000000000
(.stop 95 t32113 t32507)
(.stop 47 t32114 t32507)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t32147 t31928)
(.right false 687500000000000000000000000
(.stop 63 t32148 t31902)
(.stop 95 t32148 t31903)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t32109 t31904)
(.left false 62500000000000000000000000
(.stop 63 t32147 t31905)
(.stop 95 t32148 t31905)))
(.right false 687500000000000000000000000
(.stop 63 t32109 t31906)
(.stop 63 t32109 t31907))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32149 t31928)
(.stop 47 t32150 t31928))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32149 t32508)
(.stop 47 t32149 t31927))
(.stop 47 t32150 t32509))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32111 t31902)
(.left false 156250000000000000000000000
(.stop 95 t32154 t31903)
(.stop 95 t32155 t31903)))
(.right false 687500000000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t32156 t31902)
(.stop 95 t32157 t31902))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32178 t31903)
(.stop 95 t32179 t31903))
(.left true 358203125000000000000000000
(.stop 127 t32158 t31903)
(.stop 95 t32159 t31903)))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32111 t31904)
(.stop 95 t32111 t31905))
(.right false 687500000000000000000000000
(.stop 95 t32112 t31904)
(.left false 218750000000000000000000000
(.stop 95 t32156 t31905)
(.stop 95 t32157 t31905))))
(.right false 687500000000000000000000000
(.stop 95 t32107 t31906)
(.left false 187500000000000000000000000
(.stop 63 t32111 t31907)
(.stop 95 t32112 t31907)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t32151 t31928)
(.right false 687500000000000000000000000
(.stop 63 t32152 t31902)
(.stop 95 t32152 t31903)))
(.stop 63 t32114 t31928))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32113 t32508)
(.stop 63 t32113 t31927))
(.stop 47 t32114 t32509))))))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t32116 t32510)
(.stop 63 t32118 t32510))
(.left false 125000000000000000000000000
(.stop 63 t32116 t32511)
(.left true 795078125000000000000000000
(.stop 47 t32161 t32511)
(.stop 47 t32162 t32511))))
(.left false 125000000000000000000000000
(.stop 31 t32196 t32512)
(.stop 31 t32198 t32512))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32106 t31915)
(.stop 47 t32106 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32107 t31915)
(.stop 47 t32108 t31915))
(.stop 47 t32470 t31916)))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32109 t31917)
(.stop 47 t32110 t31917))
(.stop 47 t32106 t31918))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32107 t31917)
(.stop 47 t32108 t31917))
(.stop 47 t32470 t31918))))
(.right false 625000000000000000000000000
(.stop 47 t32471 t31921)
(.right true 1231953125000000000000000000
(.stop 47 t32471 t31923)
(.stop 31 t32471 t31924))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t32115 t32513)
(.stop 31 t32115 t32514))
(.stop 23 t32119 t32515))
(.right false 625000000000000000000000000
(.stop 23 t32478 t31921)
(.stop 23 t32478 t31922)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32128 t31896)
(.left false 281250000000000000000000000
(.stop 95 t32199 t31897)
(.stop 127 t32200 t31897)))
(.right false 562500000000000000000000000
(.stop 127 t32129 t31896)
(.left false 343750000000000000000000000
(.stop 127 t32207 t31897)
(.stop 127 t32208 t31897))))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32128 t31898)
(.stop 95 t32128 t31899))
(.right false 562500000000000000000000000
(.stop 95 t32129 t31898)
(.stop 95 t32129 t31899)))
(.right false 562500000000000000000000000
(.stop 63 t32120 t31900)
(.stop 95 t32120 t31901))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32132 t31893)
(.stop 63 t32133 t31893))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32134 t31896)
(.stop 95 t32134 t31897))
(.stop 63 t32135 t31893)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32132 t32507)
(.stop 47 t32133 t32507))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32134 t31894)
(.stop 47 t32134 t31895))
(.stop 47 t32135 t32507)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.left false 281250000000000000000000000
(.stop 159 t32199 t31902)
(.left true 358203125000000000000000000
(.stop 127 t32205 t31902)
(.stop 95 t32206 t31902)))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32203 t31903)
(.stop 127 t32204 t31903))
(.left true 358203125000000000000000000
(.stop 191 t32205 t31903)
(.stop 191 t32206 t31903))))
(.right false 687500000000000000000000000
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32209 t31902)
(.stop 127 t32210 t31902))
(.left true 358203125000000000000000000
(.stop 127 t32211 t31902)
(.stop 127 t32212 t31902)))
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.stop 319 t32209 t31903)
(.right true 358203125000000000000000000
(.stop 127 t32210 t31909)
(.stop 127 t32210 t31910)))
(.left true 358203125000000000000000000
(.stop 191 t32211 t31903)
(.right true 358203125000000000000000000
(.stop 127 t32212 t31909)
(.stop 127 t32212 t31910))))))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32128 t31904)
(.left false 281250000000000000000000000
(.stop 127 t32199 t31905)
(.stop 127 t32200 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t32128 t31906)
(.stop 95 t32128 t31907)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32129 t31904)
(.right true 453769531250000000000000000
(.stop 159 t32129 t31911)
(.stop 95 t32129 t31912)))
(.right false 687500000000000000000000000
(.stop 95 t32129 t31906)
(.stop 95 t32129 t31907)))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32132 t31902)
(.stop 95 t32132 t31903))
(.stop 63 t32133 t31928))
(.left true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32134 t31902)
(.stop 159 t32134 t31903))
(.stop 95 t32135 t31928)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32132 t32508)
(.stop 63 t32132 t31927))
(.stop 63 t32133 t32509))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32134 t32508)
(.stop 63 t32134 t31927))
(.stop 63 t32135 t32509))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t32124 t31896)
(.left true 358203125000000000000000000
(.stop 159 t32217 t31897)
(.stop 159 t32218 t31897)))
(.right false 562500000000000000000000000
(.stop 255 t32125 t31896)
(.left true 358203125000000000000000000
(.stop 159 t32221 t31897)
(.stop 159 t32222 t31897))))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32124 t31898)
(.stop 127 t32124 t31899))
(.right false 562500000000000000000000000
(.stop 95 t32125 t31898)
(.stop 127 t32125 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t32122 t31900)
(.stop 95 t32122 t31901))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32136 t31896)
(.stop 95 t32136 t31897))
(.right false 562500000000000000000000000
(.stop 95 t32137 t31896)
(.stop 127 t32137 t31897)))
(.left false 437500000000000000000000000
(.stop 95 t32215 t31893)
(.stop 95 t32216 t31893)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 159 t32126 t31894)
(.stop 63 t32126 t31895))
(.stop 63 t32127 t32507))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 127 t32239 t31902)
(.stop 127 t32240 t31902))
(.left false 406250000000000000000000000
(.stop 127 t32219 t31902)
(.stop 127 t32220 t31902)))
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t32239 t31903)
(.stop 159 t32240 t31903))
(.left false 406250000000000000000000000
(.stop 191 t32219 t31903)
(.stop 159 t32220 t31903))))
(.right false 687500000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32221 t31902)
(.stop 255 t32222 t31902))
(.left true 358203125000000000000000000
(.stop 191 t32221 t31903)
(.left false 468750000000000000000000000
(.stop 159 t32516 t31903)
(.stop 127 t32517 t31903)))))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t32124 t31904)
(.right true 453769531250000000000000000
(.stop 127 t32124 t31911)
(.stop 95 t32124 t31912)))
(.right false 687500000000000000000000000
(.stop 127 t32125 t31904)
(.stop 159 t32125 t31905)))
(.right false 687500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t32124 t31906)
(.stop 95 t32125 t31906))
(.left false 437500000000000000000000000
(.stop 95 t32124 t31907)
(.stop 95 t32125 t31907)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32136 t31902)
(.left true 453769531250000000000000000
(.stop 127 t32223 t31903)
(.stop 95 t32224 t31903)))
(.right false 687500000000000000000000000
(.stop 159 t32137 t31902)
(.left true 453769531250000000000000000
(.stop 127 t32241 t31903)
(.stop 95 t32242 t31903))))
(.left false 437500000000000000000000000
(.stop 95 t32215 t31928)
(.stop 127 t32216 t31928)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t32136 t32508)
(.stop 95 t32137 t32508))
(.stop 63 t32126 t31927))
(.stop 95 t32127 t32509))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32140 t32510)
(.stop 47 t32141 t32510))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32140 t31928)
(.stop 47 t32140 t32509))
(.stop 47 t32141 t32511)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32142 t31893)
(.stop 47 t32142 t32507))
(.stop 47 t32143 t32510))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32142 t31928)
(.stop 47 t32142 t32509))
(.stop 47 t32143 t32511))))
(.left false 375000000000000000000000000
(.stop 47 t32144 t32512)
(.stop 47 t32146 t32512))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32120 t31915)
(.stop 47 t32121 t31915))
(.stop 47 t32480 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32122 t31915)
(.stop 47 t32123 t31915))
(.stop 47 t32481 t31916)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32120 t31917)
(.stop 47 t32121 t31917))
(.stop 63 t32480 t31918))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t32122 t31917)
(.stop 47 t32123 t31917))
(.stop 63 t32481 t31918))))
(.right false 625000000000000000000000000
(.stop 63 t32482 t31921)
(.right true 1231953125000000000000000000
(.stop 47 t32482 t31923)
(.stop 31 t32482 t31924))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t32483 t32513)
(.stop 47 t32483 t32514))
(.stop 23 t32484 t32515))
(.right false 625000000000000000000000000
(.stop 23 t32487 t31921)
(.stop 31 t32487 t31922))))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32147 t31935)
(.stop 95 t32147 t31936))
(.right false 812500000000000000000000000
(.stop 95 t32148 t31935)
(.left false 93750000000000000000000000
(.stop 95 t32164 t31936)
(.left true 358203125000000000000000000
(.stop 95 t32170 t31936)
(.stop 95 t32171 t31936)))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t32147 t31937)
(.stop 95 t32148 t31937))
(.left false 62500000000000000000000000
(.stop 95 t32147 t31938)
(.right true 453769531250000000000000000
(.left false 93750000000000000000000000
(.stop 95 t32164 t31939)
(.stop 95 t32165 t31939))
(.stop 127 t32148 t31940))))
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t32147 t31941)
(.stop 95 t32148 t31941))
(.left false 62500000000000000000000000
(.stop 95 t32147 t31942)
(.right true 562988281250000000000000000
(.stop 95 t32148 t31943)
(.stop 63 t32148 t31944))))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t32166 t32064)
(.stop 95 t32167 t32064))
(.stop 63 t32150 t32064))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32149 t32518)
(.stop 63 t32149 t32519))
(.stop 63 t32150 t32520))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t32154 t31935)
(.left true 358203125000000000000000000
(.stop 95 t32174 t31935)
(.stop 95 t32175 t31935)))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32176 t31936)
(.stop 95 t32177 t31936))
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 95 t32174 t31945)
(.stop 127 t32174 t31946))
(.right false 843750000000000000000000000
(.stop 95 t32175 t31945)
(.stop 95 t32175 t31946)))))
(.right false 812500000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32178 t31947)
(.stop 127 t32178 t31948))
(.stop 127 t32179 t31935))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32158 t31947)
(.stop 159 t32158 t31948))
(.right true 358203125000000000000000000
(.stop 127 t32159 t31947)
(.stop 95 t32159 t31948))))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32178 t31945)
(.right true 358203125000000000000000000
(.stop 95 t32178 t31953)
(.stop 127 t32178 t32033)))
(.right false 843750000000000000000000000
(.stop 127 t32179 t31945)
(.right true 358203125000000000000000000
(.stop 95 t32179 t31953)
(.stop 95 t32179 t32033))))
(.left true 358203125000000000000000000
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32158 t31951)
(.stop 127 t32158 t31952))
(.right true 358203125000000000000000000
(.stop 127 t32158 t31953)
(.stop 159 t32158 t32033)))
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32159 t31951)
(.stop 95 t32159 t31952))
(.right true 358203125000000000000000000
(.stop 127 t32159 t31953)
(.stop 127 t32159 t32033)))))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.right true 453769531250000000000000000
(.left false 156250000000000000000000000
(.stop 95 t32154 t31956)
(.stop 95 t32155 t31956))
(.stop 95 t32111 t31957))
(.left false 156250000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32176 t31939)
(.stop 95 t32177 t31939))
(.stop 95 t32154 t31940))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32174 t31939)
(.stop 95 t32175 t31939))
(.stop 127 t32155 t31940))))
(.right false 812500000000000000000000000
(.left false 218750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t32156 t31956)
(.stop 95 t32156 t31957))
(.right true 453769531250000000000000000
(.stop 127 t32157 t31956)
(.stop 95 t32157 t31957)))
(.left false 218750000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32178 t31939)
(.stop 95 t32179 t31939))
(.stop 127 t32156 t31940))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32158 t31939)
(.stop 95 t32159 t31939))
(.stop 127 t32157 t31940)))))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t32111 t31941)
(.stop 95 t32112 t31941))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t32111 t31943)
(.stop 63 t32111 t31944))
(.right true 562988281250000000000000000
(.stop 95 t32112 t31943)
(.stop 95 t32112 t31944))))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t32151 t31935)
(.stop 95 t32151 t31936))
(.right false 812500000000000000000000000
(.stop 95 t32152 t31935)
(.left true 453769531250000000000000000
(.stop 95 t32180 t31936)
(.stop 63 t32181 t31936))))
(.left false 187500000000000000000000000
(.stop 63 t32182 t32064)
(.stop 63 t32183 t32064)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t32151 t32518)
(.stop 95 t32152 t32518))
(.stop 63 t32113 t32519))
(.stop 63 t32114 t32520)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.right false 937500000000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t32168 t31962)
(.left true 358203125000000000000000000
(.stop 95 t32521 t31962)
(.stop 95 t32522 t31962)))
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32523 t32038)
(.stop 95 t32524 t32038))
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t32521 t31963)
(.stop 95 t32521 t31965))
(.stop 95 t32522 t32038))))
(.right false 937500000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32172 t31962)
(.stop 95 t32173 t31962))
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32170 t31960)
(.stop 95 t32170 t31961))
(.stop 95 t32171 t31962)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t32172 t31963)
(.right true 358203125000000000000000000
(.stop 95 t32172 t31967)
(.stop 95 t32172 t31968)))
(.stop 95 t32173 t32038))
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32170 t31969)
(.stop 127 t32170 t31970))
(.right true 358203125000000000000000000
(.stop 95 t32170 t31967)
(.right true 380957031250000000000000000
(.stop 95 t32170 t31971)
(.stop 127 t32170 t31972))))
(.right false 968750000000000000000000000
(.stop 95 t32171 t31963)
(.stop 95 t32171 t31965))))))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.right true 453769531250000000000000000
(.left false 31250000000000000000000000
(.stop 95 t32168 t31975)
(.stop 95 t32169 t31975))
(.right false 906250000000000000000000000
(.stop 95 t32147 t31979)
(.stop 95 t32147 t31980)))
(.right true 453769531250000000000000000
(.left false 93750000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32164 t31977)
(.stop 95 t32164 t31978))
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32170 t31977)
(.stop 95 t32170 t31978))
(.stop 95 t32171 t31975)))
(.right false 906250000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t32164 t31979)
(.stop 95 t32165 t31979))
(.left false 93750000000000000000000000
(.stop 95 t32164 t31980)
(.stop 95 t32165 t31980)))))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t32147 t31981)
(.stop 95 t32147 t31982))
(.right true 562988281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32148 t31983)
(.stop 95 t32148 t31984))
(.stop 95 t32148 t31982))))
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t32168 t31985)
(.stop 95 t32169 t31985))
(.left false 31250000000000000000000000
(.stop 95 t32168 t31986)
(.left true 358203125000000000000000000
(.stop 95 t32521 t31986)
(.stop 95 t32522 t31986))))
(.right false 968750000000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t32168 t31987)
(.stop 95 t32169 t31987))
(.left false 31250000000000000000000000
(.stop 95 t32168 t31988)
(.left true 358203125000000000000000000
(.stop 95 t32521 t31988)
(.stop 63 t32522 t31988)))))
(.right true 453769531250000000000000000
(.left false 93750000000000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32172 t31985)
(.stop 95 t32173 t31985))
(.left true 358203125000000000000000000
(.stop 95 t32172 t31986)
(.stop 95 t32173 t31986)))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32170 t31985)
(.stop 95 t32171 t31985))
(.left true 358203125000000000000000000
(.right true 432153320312500000000000000
(.stop 95 t32170 t31989)
(.stop 95 t32170 t31990))
(.stop 95 t32171 t31986))))
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32172 t31987)
(.stop 63 t32173 t31987))
(.left true 358203125000000000000000000
(.stop 95 t32170 t31987)
(.stop 95 t32171 t31987)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32172 t31988)
(.stop 95 t32173 t31988))
(.left true 358203125000000000000000000
(.right true 477661132812500000000000000
(.stop 95 t32170 t32027)
(.stop 95 t32170 t32028))
(.stop 95 t32171 t31988))))))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t32147 t31991)
(.left false 31250000000000000000000000
(.stop 95 t32168 t31992)
(.stop 95 t32169 t31992)))
(.right false 968750000000000000000000000
(.stop 95 t32147 t32525)
(.stop 95 t32147 t32526)))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t32164 t31991)
(.stop 95 t32165 t31991))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32172 t31992)
(.stop 63 t32173 t31992))
(.left true 358203125000000000000000000
(.stop 95 t32170 t31992)
(.stop 63 t32171 t31992))))
(.right false 968750000000000000000000000
(.stop 95 t32148 t32525)
(.stop 95 t32148 t32526)))))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 62500000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32166 t31962)
(.stop 63 t32166 t32038))
(.right false 937500000000000000000000000
(.stop 63 t32167 t31962)
(.stop 95 t32167 t32038)))
(.stop 63 t32150 t32067))
(.right false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32149 t32020)
(.stop 63 t32149 t32044))
(.stop 47 t32150 t32527))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32149 t32045)
(.stop 63 t32149 t32046))
(.stop 63 t32150 t32528)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32176 t31960)
(.right true 358203125000000000000000000
(.stop 95 t32176 t31994)
(.stop 127 t32176 t31995)))
(.right false 906250000000000000000000000
(.stop 95 t32177 t31960)
(.stop 95 t32177 t31961)))
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32174 t31996)
(.stop 127 t32174 t31997))
(.right true 358203125000000000000000000
(.stop 127 t32174 t31994)
(.right true 380957031250000000000000000
(.stop 127 t32174 t31998)
(.stop 127 t32174 t31999))))
(.right false 906250000000000000000000000
(.stop 127 t32175 t31960)
(.right true 358203125000000000000000000
(.stop 95 t32175 t31994)
(.stop 95 t32175 t31995)))))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32176 t31969)
(.right true 380957031250000000000000000
(.stop 127 t32176 t32000)
(.stop 127 t32176 t32001)))
(.right true 358203125000000000000000000
(.stop 95 t32176 t31967)
(.right true 380957031250000000000000000
(.stop 159 t32176 t31971)
(.left false 140625000000000000000000000
(.stop 127 t32529 t31972)
(.stop 159 t32530 t31972)))))
(.right false 968750000000000000000000000
(.stop 127 t32177 t31963)
(.right true 358203125000000000000000000
(.stop 95 t32177 t31967)
(.stop 95 t32177 t31968))))
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32174 t31969)
(.right true 380957031250000000000000000
(.left false 171875000000000000000000000
(.stop 127 t32531 t32000)
(.stop 127 t32532 t32000))
(.left false 171875000000000000000000000
(.stop 127 t32531 t32001)
(.stop 127 t32532 t32001))))
(.right true 358203125000000000000000000
(.stop 127 t32174 t31967)
(.right true 380957031250000000000000000
(.left false 171875000000000000000000000
(.stop 127 t32531 t31971)
(.stop 127 t32532 t31971))
(.left false 171875000000000000000000000
(.right false 984375000000000000000000000
(.stop 127 t32531 t32004)
(.stop 127 t32531 t32005))
(.right false 984375000000000000000000000
(.stop 127 t32532 t32004)
(.stop 127 t32532 t32005))))))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32175 t31969)
(.stop 127 t32175 t31970))
(.right true 358203125000000000000000000
(.stop 127 t32175 t31967)
(.left true 380957031250000000000000000
(.stop 95 t32533 t31968)
(.stop 95 t32534 t31968)))))))
(.right false 937500000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32178 t31996)
(.right true 380957031250000000000000000
(.stop 127 t32178 t32012)
(.stop 127 t32178 t32013)))
(.right true 358203125000000000000000000
(.stop 127 t32178 t31994)
(.right true 380957031250000000000000000
(.stop 127 t32178 t31998)
(.stop 159 t32178 t31999))))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32179 t31996)
(.stop 127 t32179 t31997))
(.right true 358203125000000000000000000
(.stop 127 t32179 t31994)
(.left true 380957031250000000000000000
(.stop 95 t32186 t31995)
(.stop 95 t32187 t31995)))))
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32158 t31996)
(.right true 380957031250000000000000000
(.stop 127 t32158 t32012)
(.stop 127 t32158 t32013)))
(.right true 358203125000000000000000000
(.stop 159 t32158 t31994)
(.right true 380957031250000000000000000
(.stop 159 t32158 t31998)
(.stop 191 t32158 t31999))))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32159 t31996)
(.stop 159 t32159 t31997))
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32184 t31994)
(.stop 95 t32185 t31994))
(.left true 380957031250000000000000000
(.stop 127 t32184 t31995)
(.stop 95 t32185 t31995))))))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32178 t31969)
(.right true 380957031250000000000000000
(.left false 203125000000000000000000000
(.stop 127 t32535 t32000)
(.stop 127 t32536 t32000))
(.left false 203125000000000000000000000
(.stop 127 t32535 t32001)
(.stop 159 t32536 t32001))))
(.right true 358203125000000000000000000
(.left false 203125000000000000000000000
(.stop 127 t32535 t31967)
(.stop 127 t32536 t31967))
(.right true 380957031250000000000000000
(.left false 203125000000000000000000000
(.stop 159 t32535 t31971)
(.stop 159 t32536 t31971))
(.left false 203125000000000000000000000
(.right false 984375000000000000000000000
(.stop 127 t32535 t32004)
(.stop 127 t32535 t32005))
(.right false 984375000000000000000000000
(.stop 127 t32536 t32004)
(.stop 127 t32536 t32005))))))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32186 t31969)
(.stop 95 t32187 t31969))
(.left true 380957031250000000000000000
(.stop 127 t32186 t31970)
(.stop 95 t32187 t31970)))
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32186 t31967)
(.stop 95 t32187 t31967))
(.left true 380957031250000000000000000
(.stop 127 t32186 t31968)
(.stop 95 t32187 t31968)))))
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 255 t32158 t31969)
(.right true 380957031250000000000000000
(.left false 234375000000000000000000000
(.stop 127 t32537 t32000)
(.stop 127 t32538 t32000))
(.left false 234375000000000000000000000
(.stop 159 t32537 t32001)
(.stop 127 t32538 t32001))))
(.right true 358203125000000000000000000
(.left false 234375000000000000000000000
(.stop 127 t32537 t31967)
(.stop 127 t32538 t31967))
(.right true 380957031250000000000000000
(.left false 234375000000000000000000000
(.stop 159 t32537 t31971)
(.stop 127 t32538 t31971))
(.left false 234375000000000000000000000
(.stop 191 t32537 t31972)
(.stop 159 t32538 t31972)))))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32184 t31969)
(.stop 95 t32185 t31969))
(.left true 380957031250000000000000000
(.stop 127 t32184 t31970)
(.stop 95 t32185 t31970)))
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32184 t31967)
(.stop 95 t32185 t31967))
(.left true 380957031250000000000000000
(.stop 127 t32184 t31968)
(.stop 95 t32185 t31968))))))))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 156250000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32176 t31977)
(.stop 95 t32176 t31978))
(.stop 95 t32177 t31975))
(.right false 906250000000000000000000000
(.stop 95 t32154 t31979)
(.left true 358203125000000000000000000
(.stop 95 t32176 t31980)
(.stop 95 t32177 t31980))))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32174 t31977)
(.stop 127 t32174 t31978))
(.stop 95 t32175 t31975))
(.right false 906250000000000000000000000
(.stop 95 t32155 t31979)
(.left true 358203125000000000000000000
(.stop 95 t32174 t31980)
(.stop 95 t32175 t31980)))))
(.right true 562988281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32111 t31983)
(.stop 95 t32111 t31984))
(.stop 95 t32111 t31982)))
(.right true 503828125000000000000000000
(.left false 218750000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t32178 t31977)
(.stop 127 t32178 t31978))
(.stop 95 t32179 t31975))
(.right false 906250000000000000000000000
(.stop 127 t32156 t31979)
(.left true 358203125000000000000000000
(.stop 95 t32178 t31980)
(.stop 95 t32179 t31980))))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t32158 t31977)
(.stop 127 t32158 t31978))
(.stop 95 t32159 t31975))
(.right false 906250000000000000000000000
(.stop 127 t32157 t31979)
(.left true 358203125000000000000000000
(.stop 95 t32158 t31980)
(.stop 95 t32159 t31980)))))
(.right true 562988281250000000000000000
(.left false 218750000000000000000000000
(.stop 127 t32156 t31981)
(.stop 127 t32157 t31981))
(.stop 95 t32112 t31982))))
(.left false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 156250000000000000000000000
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 432153320312500000000000000
(.stop 95 t32176 t32021)
(.stop 95 t32176 t32022))
(.stop 95 t32177 t31985))
(.left true 358203125000000000000000000
(.right true 432153320312500000000000000
(.left false 140625000000000000000000000
(.stop 95 t32529 t31989)
(.stop 127 t32530 t31989))
(.right false 984375000000000000000000000
(.stop 95 t32176 t32025)
(.stop 127 t32176 t32026)))
(.stop 95 t32177 t31986)))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32176 t31987)
(.stop 95 t32177 t31987))
(.left true 358203125000000000000000000
(.right true 477661132812500000000000000
(.stop 95 t32176 t32027)
(.stop 95 t32176 t32028))
(.stop 95 t32177 t31988))))
(.right true 453769531250000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 432153320312500000000000000
(.stop 127 t32174 t32021)
(.stop 127 t32174 t32022))
(.stop 95 t32175 t31985))
(.left true 358203125000000000000000000
(.right true 432153320312500000000000000
(.left false 171875000000000000000000000
(.stop 127 t32531 t31989)
(.stop 127 t32532 t31989))
(.right false 984375000000000000000000000
(.stop 127 t32174 t32025)
(.stop 127 t32174 t32026)))
(.stop 95 t32175 t31986)))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32174 t31987)
(.stop 95 t32175 t31987))
(.left true 358203125000000000000000000
(.right true 477661132812500000000000000
(.stop 127 t32174 t32027)
(.stop 95 t32174 t32028))
(.stop 95 t32175 t31988)))))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t32154 t31991)
(.stop 95 t32155 t31991))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32176 t31992)
(.stop 63 t32177 t31992))
(.left true 358203125000000000000000000
(.stop 95 t32174 t31992)
(.stop 95 t32175 t31992))))
(.right false 968750000000000000000000000
(.stop 95 t32111 t32525)
(.stop 95 t32111 t32526))))
(.right true 503828125000000000000000000
(.left false 218750000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 432153320312500000000000000
(.stop 127 t32178 t32021)
(.stop 127 t32178 t32022))
(.right true 432153320312500000000000000
(.left false 203125000000000000000000000
(.stop 127 t32535 t31989)
(.stop 127 t32536 t31989))
(.stop 159 t32178 t31990)))
(.stop 127 t32179 t32029))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32178 t31987)
(.stop 95 t32179 t31987))
(.left true 358203125000000000000000000
(.stop 159 t32178 t31988)
(.stop 95 t32179 t31988))))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 191 t32158 t31985)
(.left false 234375000000000000000000000
(.stop 159 t32537 t31986)
(.stop 127 t32538 t31986)))
(.stop 127 t32159 t32029))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32158 t31987)
(.stop 95 t32159 t31987))
(.left true 358203125000000000000000000
(.stop 127 t32158 t31988)
(.stop 95 t32159 t31988)))))
(.right true 562988281250000000000000000
(.left false 218750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t32156 t31991)
(.stop 127 t32156 t31992))
(.right false 968750000000000000000000000
(.stop 95 t32157 t31991)
(.stop 127 t32157 t31992)))
(.stop 127 t32112 t31993))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32151 t31962)
(.left true 453769531250000000000000000
(.stop 95 t32188 t32038)
(.stop 63 t32189 t32038)))
(.stop 63 t32182 t32067))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32180 t31962)
(.stop 95 t32181 t31962))
(.left true 453769531250000000000000000
(.left false 218750000000000000000000000
(.stop 95 t32190 t32038)
(.stop 95 t32191 t32038))
(.stop 95 t32181 t32038)))
(.stop 95 t32183 t32067)))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32151 t32020)
(.stop 63 t32151 t32044))
(.right true 503828125000000000000000000
(.stop 63 t32152 t32020)
(.stop 63 t32152 t32044)))
(.left false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32151 t32045)
(.stop 63 t32151 t32046))
(.right true 503828125000000000000000000
(.stop 95 t32152 t32045)
(.stop 63 t32152 t32046))))
(.right false 937500000000000000000000000
(.stop 63 t32114 t32527)
(.stop 63 t32114 t32528)))))))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32193 t32539)
(.stop 47 t32195 t32539))
(.left true 795078125000000000000000000
(.stop 63 t32161 t32539)
(.stop 47 t32162 t32539)))
(.left false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32193 t32540)
(.stop 47 t32195 t32540))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32161 t32067)
(.stop 47 t32161 t32541))
(.stop 47 t32162 t32540))))
(.right false 875000000000000000000000000
(.stop 47 t32119 t32539)
(.stop 47 t32119 t32540))))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t32109 t32049)
(.stop 63 t32109 t32050))
(.stop 47 t32110 t32081))
(.right false 812500000000000000000000000
(.stop 47 t32106 t32052)
(.stop 63 t32106 t32053)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t32107 t32049)
(.stop 95 t32107 t32050))
(.stop 47 t32108 t32081))
(.left true 412812500000000000000000000
(.stop 63 t32107 t32051)
(.stop 47 t32108 t32051))))
(.right true 1231953125000000000000000000
(.stop 63 t32471 t32054)
(.stop 31 t32471 t32055)))
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 63 t32109 t32082)
(.stop 63 t32109 t32083))
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.stop 63 t32147 t32057)
(.stop 63 t32148 t32057))
(.stop 63 t32109 t32058)))
(.stop 63 t32110 t32542))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32109 t32059)
(.stop 47 t32110 t32059))
(.left true 412812500000000000000000000
(.stop 63 t32109 t32060)
(.stop 47 t32110 t32060))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t32111 t32056)
(.stop 95 t32112 t32056))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t32111 t32057)
(.stop 63 t32111 t32058))
(.stop 95 t32112 t32061)))
(.stop 95 t32108 t32542))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t32107 t32059)
(.stop 63 t32107 t32060))
(.stop 47 t32108 t32078))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t32106 t32062)
(.stop 63 t32470 t32062))
(.stop 47 t32471 t32063))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t32115 t32543)
(.stop 23 t32119 t32543))
(.stop 31 t32478 t32544))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t32115 t32545)
(.stop 23 t32119 t32545))
(.stop 31 t32478 t32546)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32203 t31947)
(.stop 191 t32203 t31948))
(.right true 358203125000000000000000000
(.stop 127 t32204 t31947)
(.stop 127 t32204 t31948)))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32205 t31947)
(.stop 319 t32205 t31948))
(.right true 358203125000000000000000000
(.stop 159 t32206 t31947)
(.stop 127 t32206 t31948))))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32203 t31951)
(.stop 127 t32203 t31953))
(.right false 843750000000000000000000000
(.stop 127 t32203 t31952)
(.stop 191 t32203 t32033)))
(.right false 843750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32204 t31951)
(.stop 127 t32204 t31952))
(.right true 358203125000000000000000000
(.stop 127 t32204 t31953)
(.stop 127 t32204 t32033))))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32205 t31951)
(.stop 127 t32205 t31953))
(.right false 843750000000000000000000000
(.stop 159 t32205 t31952)
(.stop 159 t32205 t32033)))
(.right true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32206 t31951)
(.stop 159 t32206 t31953))
(.right false 843750000000000000000000000
(.stop 127 t32206 t31952)
(.stop 159 t32206 t32033))))))
(.right false 812500000000000000000000000
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32209 t31947)
(.stop 191 t32209 t31948))
(.right true 358203125000000000000000000
(.stop 159 t32210 t31947)
(.stop 159 t32210 t31948)))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32211 t31947)
(.stop 159 t32211 t31948))
(.right true 358203125000000000000000000
(.stop 159 t32212 t31947)
(.stop 159 t32212 t31948))))
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32209 t32034)
(.right false 843750000000000000000000000
(.stop 127 t32209 t31952)
(.stop 159 t32209 t32033)))
(.right true 358203125000000000000000000
(.right false 843750000000000000000000000
(.stop 127 t32210 t31951)
(.stop 159 t32210 t31953))
(.right false 843750000000000000000000000
(.stop 127 t32210 t31952)
(.stop 127 t32210 t32033))))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32211 t32034)
(.stop 159 t32211 t32035))
(.right true 358203125000000000000000000
(.stop 191 t32212 t32034)
(.stop 191 t32212 t32035))))))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left false 281250000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t32199 t31956)
(.stop 95 t32199 t31957))
(.right true 453769531250000000000000000
(.stop 127 t32200 t31956)
(.stop 95 t32200 t31957)))
(.left false 281250000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32203 t31939)
(.stop 95 t32204 t31939))
(.stop 127 t32199 t31940))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32205 t31939)
(.stop 95 t32206 t31939))
(.stop 127 t32200 t31940))))
(.right false 812500000000000000000000000
(.stop 127 t32128 t31941)
(.right true 562988281250000000000000000
(.stop 95 t32128 t31943)
(.stop 95 t32128 t31944))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left false 343750000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t32207 t31956)
(.stop 95 t32207 t31957))
(.right true 453769531250000000000000000
(.stop 127 t32208 t31956)
(.stop 95 t32208 t31957)))
(.left false 343750000000000000000000000
(.right true 453769531250000000000000000
(.stop 255 t32207 t31939)
(.stop 127 t32207 t31940))
(.right true 453769531250000000000000000
(.stop 127 t32208 t31939)
(.stop 127 t32208 t31940))))
(.right false 812500000000000000000000000
(.stop 127 t32129 t31941)
(.right true 562988281250000000000000000
(.stop 95 t32129 t31943)
(.stop 95 t32129 t31944))))))
(.left false 312500000000000000000000000
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32229 t31935)
(.stop 95 t32230 t31935))
(.left true 453769531250000000000000000
(.stop 127 t32229 t31936)
(.stop 95 t32230 t31936)))
(.stop 95 t32133 t32064))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32132 t32518)
(.stop 63 t32132 t32519))
(.stop 63 t32133 t32520)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 812500000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32213 t31935)
(.stop 95 t32214 t31935))
(.left true 453769531250000000000000000
(.stop 191 t32213 t31936)
(.stop 95 t32214 t31936)))
(.stop 127 t32135 t32064))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t32134 t32518)
(.stop 63 t32134 t32519))
(.stop 63 t32135 t32520)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32203 t31996)
(.right true 380957031250000000000000000
(.stop 159 t32203 t32012)
(.stop 127 t32203 t32013)))
(.right true 358203125000000000000000000
(.stop 159 t32203 t31994)
(.right true 380957031250000000000000000
(.stop 159 t32203 t31998)
(.stop 159 t32203 t31999))))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t32204 t31996)
(.stop 191 t32204 t31997))
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32231 t31994)
(.stop 95 t32232 t31994))
(.left true 380957031250000000000000000
(.stop 127 t32231 t31995)
(.stop 95 t32232 t31995)))))
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32205 t31996)
(.stop 191 t32205 t31997))
(.right true 358203125000000000000000000
(.stop 159 t32205 t31994)
(.stop 191 t32205 t31995)))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 255 t32206 t31996)
(.stop 191 t32206 t31997))
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32225 t31994)
(.stop 127 t32226 t31994))
(.left true 380957031250000000000000000
(.stop 127 t32225 t31995)
(.stop 95 t32226 t31995))))))
(.left false 281250000000000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32203 t31969)
(.right true 380957031250000000000000000
(.stop 159 t32203 t32000)
(.stop 159 t32203 t32001)))
(.right true 358203125000000000000000000
(.stop 159 t32203 t31967)
(.right true 380957031250000000000000000
(.stop 159 t32203 t31971)
(.stop 159 t32203 t31972))))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32231 t31969)
(.stop 127 t32232 t31969))
(.left true 380957031250000000000000000
(.stop 127 t32231 t31970)
(.stop 95 t32232 t31970)))
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32231 t31967)
(.stop 127 t32232 t31967))
(.left true 380957031250000000000000000
(.stop 159 t32231 t31968)
(.stop 95 t32232 t31968)))))
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32205 t31969)
(.stop 191 t32205 t31970))
(.right true 358203125000000000000000000
(.stop 159 t32205 t31967)
(.stop 191 t32205 t31968)))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32225 t31969)
(.stop 127 t32226 t31969))
(.left true 380957031250000000000000000
(.stop 127 t32225 t31970)
(.stop 127 t32226 t31970)))
(.right true 358203125000000000000000000
(.left true 380957031250000000000000000
(.stop 127 t32225 t31967)
(.stop 127 t32226 t31967))
(.left true 380957031250000000000000000
(.stop 127 t32225 t31968)
(.stop 127 t32226 t31968)))))))
(.right false 937500000000000000000000000
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 255 t32209 t31960)
(.stop 255 t32209 t31961))
(.right false 906250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32210 t31996)
(.stop 159 t32210 t31997))
(.right true 358203125000000000000000000
(.stop 191 t32210 t31994)
(.stop 159 t32210 t31995))))
(.left true 358203125000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32211 t32036)
(.stop 159 t32211 t32037))
(.right true 358203125000000000000000000
(.stop 255 t32212 t32036)
(.stop 191 t32212 t32037))))
(.left false 343750000000000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 255 t32209 t31963)
(.stop 255 t32209 t31965))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t32210 t31969)
(.stop 159 t32210 t31970))
(.right true 358203125000000000000000000
(.stop 191 t32210 t31967)
(.stop 159 t32210 t31968))))
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 159 t32211 t31963)
(.stop 159 t32211 t31965))
(.right false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32212 t31969)
(.stop 127 t32212 t31970))
(.right true 358203125000000000000000000
(.stop 159 t32212 t31967)
(.stop 127 t32212 t31968)))))))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 281250000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 906250000000000000000000000
(.stop 127 t32203 t31977)
(.stop 127 t32203 t31978))
(.stop 127 t32204 t31975))
(.right false 906250000000000000000000000
(.stop 127 t32199 t31979)
(.stop 127 t32199 t31980)))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32205 t31975)
(.stop 127 t32206 t31975))
(.left true 358203125000000000000000000
(.stop 127 t32205 t31976)
(.stop 95 t32206 t31976))))
(.right true 562988281250000000000000000
(.left false 281250000000000000000000000
(.stop 95 t32199 t31981)
(.stop 95 t32200 t31981))
(.stop 95 t32128 t31982)))
(.right true 503828125000000000000000000
(.left false 281250000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t32203 t31985)
(.stop 127 t32203 t31986))
(.stop 127 t32204 t32029))
(.right false 968750000000000000000000000
(.stop 191 t32199 t31987)
(.left true 358203125000000000000000000
(.stop 127 t32203 t31988)
(.stop 95 t32204 t31988))))
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32205 t32029)
(.stop 127 t32206 t32029))
(.right false 968750000000000000000000000
(.stop 127 t32200 t31987)
(.stop 127 t32200 t31988))))
(.right true 562988281250000000000000000
(.left false 281250000000000000000000000
(.stop 127 t32199 t32030)
(.stop 127 t32200 t32030))
(.stop 95 t32128 t31993))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 343750000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32209 t31975)
(.stop 127 t32210 t31975))
(.stop 127 t32207 t31976))
(.right true 453769531250000000000000000
(.stop 159 t32208 t31975)
(.stop 127 t32208 t31976)))
(.left false 343750000000000000000000000
(.right true 453769531250000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32209 t32029)
(.stop 127 t32210 t32029))
(.stop 127 t32207 t32039))
(.left true 358203125000000000000000000
(.stop 159 t32211 t32045)
(.stop 127 t32212 t32045))))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t32129 t31981)
(.stop 95 t32129 t31982))
(.right true 562988281250000000000000000
(.stop 127 t32129 t32030)
(.stop 95 t32129 t31993))))))
(.left false 312500000000000000000000000
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.left false 281250000000000000000000000
(.stop 95 t32235 t31962)
(.stop 127 t32236 t31962))
(.stop 95 t32230 t31962))
(.left true 453769531250000000000000000
(.left false 281250000000000000000000000
(.stop 127 t32235 t32038)
(.stop 159 t32236 t32038))
(.stop 95 t32230 t32038)))
(.right false 937500000000000000000000000
(.stop 63 t32133 t31962)
(.stop 95 t32133 t32038)))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32132 t32020)
(.stop 63 t32132 t32044))
(.right true 503828125000000000000000000
(.stop 95 t32132 t32045)
(.stop 63 t32132 t32046)))
(.stop 95 t32133 t32541)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.left false 343750000000000000000000000
(.stop 127 t32237 t31962)
(.stop 127 t32238 t31962))
(.stop 95 t32214 t31962))
(.left true 453769531250000000000000000
(.left false 343750000000000000000000000
(.stop 191 t32237 t32038)
(.stop 159 t32238 t32038))
(.stop 127 t32214 t32038)))
(.right false 937500000000000000000000000
(.stop 95 t32135 t31962)
(.stop 95 t32135 t32038)))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32134 t32020)
(.stop 63 t32134 t32044))
(.right true 503828125000000000000000000
(.stop 95 t32134 t32045)
(.stop 63 t32134 t32046)))
(.stop 95 t32135 t32541))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t32239 t31935)
(.stop 159 t32240 t31935))
(.left false 406250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32219 t31947)
(.stop 127 t32219 t31948))
(.stop 159 t32220 t31935)))
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t32239 t31936)
(.stop 159 t32240 t31936))
(.left false 406250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32219 t32034)
(.stop 159 t32219 t32035))
(.stop 191 t32220 t31936))))
(.right false 812500000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32221 t31935)
(.left false 468750000000000000000000000
(.stop 159 t32516 t31935)
(.stop 127 t32517 t31935)))
(.left true 358203125000000000000000000
(.stop 191 t32221 t31936)
(.left false 468750000000000000000000000
(.stop 159 t32516 t31936)
(.stop 159 t32517 t31936)))))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 159 t32124 t31956)
(.stop 127 t32124 t31957))
(.left true 358203125000000000000000000
(.stop 159 t32217 t31938)
(.stop 127 t32218 t31938)))
(.right false 812500000000000000000000000
(.stop 159 t32125 t31937)
(.stop 159 t32125 t31938)))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32124 t31941)
(.stop 127 t32124 t31942))
(.right false 812500000000000000000000000
(.stop 95 t32125 t31941)
(.stop 127 t32125 t31942)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.left true 453769531250000000000000000
(.stop 159 t32223 t31935)
(.stop 95 t32224 t31935))
(.left true 453769531250000000000000000
(.stop 319 t32223 t31936)
(.stop 95 t32224 t31936)))
(.right false 812500000000000000000000000
(.left true 453769531250000000000000000
(.stop 159 t32241 t31935)
(.stop 95 t32242 t31935))
(.left true 453769531250000000000000000
(.stop 159 t32241 t31936)
(.stop 127 t32242 t31936))))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32215 t31935)
(.stop 95 t32215 t31936))
(.right false 812500000000000000000000000
(.stop 95 t32216 t31935)
(.stop 95 t32216 t31936))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t32136 t32518)
(.stop 63 t32136 t32519))
(.right true 503828125000000000000000000
(.stop 127 t32137 t32518)
(.stop 95 t32137 t32519)))
(.left false 437500000000000000000000000
(.stop 95 t32215 t32520)
(.stop 95 t32216 t32520)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t32239 t31962)
(.stop 159 t32240 t31962))
(.left false 406250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32219 t32036)
(.stop 159 t32219 t32037))
(.stop 191 t32220 t31962)))
(.left true 358203125000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t32239 t32038)
(.stop 159 t32240 t32038))
(.left false 406250000000000000000000000
(.right false 968750000000000000000000000
(.stop 159 t32219 t31963)
(.stop 159 t32219 t31965))
(.stop 191 t32220 t32038))))
(.right false 937500000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32221 t31962)
(.left false 468750000000000000000000000
(.stop 159 t32516 t31962)
(.stop 159 t32517 t31962)))
(.left true 358203125000000000000000000
(.stop 159 t32221 t32038)
(.left false 468750000000000000000000000
(.stop 159 t32516 t32038)
(.stop 159 t32517 t32038)))))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32217 t32020)
(.stop 159 t32218 t32020))
(.left true 358203125000000000000000000
(.stop 191 t32217 t32045)
(.stop 159 t32218 t32045)))
(.right false 937500000000000000000000000
(.stop 159 t32125 t32020)
(.stop 159 t32125 t32045)))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32124 t32044)
(.stop 159 t32124 t32046))
(.right false 937500000000000000000000000
(.stop 127 t32125 t32044)
(.stop 127 t32125 t32046)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.left false 406250000000000000000000000
(.stop 127 t32547 t31962)
(.stop 127 t32548 t31962))
(.stop 127 t32224 t31962))
(.left true 453769531250000000000000000
(.left false 406250000000000000000000000
(.stop 159 t32547 t32038)
(.stop 127 t32548 t32038))
(.stop 127 t32224 t32038)))
(.right false 937500000000000000000000000
(.left true 453769531250000000000000000
(.stop 159 t32241 t31962)
(.stop 127 t32242 t31962))
(.left true 453769531250000000000000000
(.stop 191 t32241 t32038)
(.stop 127 t32242 t32038))))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32215 t31962)
(.stop 95 t32215 t32038))
(.right false 937500000000000000000000000
(.stop 127 t32216 t31962)
(.stop 127 t32216 t32038))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32136 t32020)
(.stop 63 t32136 t32044))
(.right true 503828125000000000000000000
(.stop 95 t32136 t32045)
(.stop 63 t32136 t32046)))
(.right true 503828125000000000000000000
(.stop 159 t32137 t32072)
(.stop 95 t32137 t32073)))
(.left false 437500000000000000000000000
(.stop 95 t32215 t32541)
(.stop 127 t32216 t32541)))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32140 t32064)
(.stop 47 t32140 t32520))
(.stop 47 t32141 t32539))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32140 t32067)
(.stop 47 t32140 t32541))
(.stop 47 t32141 t32540)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t32142 t32064)
(.stop 47 t32142 t32520))
(.stop 47 t32143 t32539))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 191 t32142 t32067)
(.stop 63 t32142 t32541))
(.stop 47 t32143 t32540))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.stop 31 t32144 t32539)
(.stop 31 t32144 t32540))
(.right false 875000000000000000000000000
(.stop 47 t32146 t32539)
(.stop 47 t32146 t32540)))))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32120 t32049)
(.left false 312500000000000000000000000
(.stop 63 t32128 t32050)
(.stop 95 t32129 t32050)))
(.stop 63 t32121 t32081))
(.left true 412812500000000000000000000
(.stop 63 t32120 t32051)
(.stop 47 t32121 t32051)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32122 t32049)
(.stop 95 t32122 t32050))
(.stop 63 t32123 t32081))
(.left true 412812500000000000000000000
(.stop 63 t32122 t32051)
(.stop 47 t32123 t32051))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32480 t32054)
(.stop 31 t32480 t32055))
(.right true 1231953125000000000000000000
(.stop 47 t32481 t32054)
(.stop 31 t32481 t32055))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t32128 t32056)
(.stop 95 t32129 t32056))
(.left false 312500000000000000000000000
(.stop 95 t32128 t32061)
(.stop 95 t32129 t32061)))
(.right false 937500000000000000000000000
(.stop 63 t32121 t32056)
(.stop 63 t32121 t32061)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32120 t32059)
(.stop 63 t32120 t32060))
(.stop 47 t32121 t32078)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32122 t32056)
(.stop 127 t32122 t32061))
(.stop 95 t32123 t32542))
(.left true 412812500000000000000000000
(.stop 95 t32122 t32078)
(.stop 47 t32123 t32078))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t32480 t32062)
(.stop 31 t32480 t32063))
(.right true 1231953125000000000000000000
(.stop 63 t32481 t32062)
(.stop 31 t32481 t32063)))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32483 t32543)
(.stop 23 t32483 t32544))
(.stop 31 t32484 t32549))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t32138 t32545)
(.stop 47 t32139 t32545))
(.stop 23 t32484 t32545))
(.left true 995312500000000000000000000
(.stop 23 t32483 t32546)
(.stop 23 t32484 t32546))))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32247 t32512)
(.stop 23 t32247 t32550))
(.right true 631250000000000000000000000
(.stop 23 t32248 t32512)
(.stop 15 t32248 t32550)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32249 t32512)
(.stop 23 t32249 t32550))
(.right true 631250000000000000000000000
(.stop 23 t32250 t32512)
(.stop 15 t32250 t32550))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t32247 t32551)
(.stop 23 t32248 t32551))
(.left true 2160312500000000000000000000
(.stop 31 t32247 t32552)
(.stop 23 t32248 t32552)))
(.right true 631250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t32249 t32551)
(.stop 23 t32250 t32551))
(.left true 2160312500000000000000000000
(.stop 31 t32249 t32552)
(.stop 23 t32250 t32552)))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t32251 t32553)
(.stop 15 t32252 t32553))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32254 t32512)
(.stop 15 t32254 t32550))
(.stop 23 t32255 t32553)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32251 t32551)
(.stop 15 t32251 t32552))
(.right true 631250000000000000000000000
(.stop 15 t32252 t32551)
(.stop 11 t32252 t32552)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32254 t32551)
(.stop 15 t32254 t32552))
(.right true 631250000000000000000000000
(.stop 15 t32255 t32551)
(.stop 11 t32255 t32552)))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32471 t32084)
(.stop 23 t32478 t32084))
(.left true 631250000000000000000000000
(.stop 23 t32471 t32085)
(.stop 23 t32478 t32085)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t32482 t32084)
(.stop 23 t32482 t32085))
(.stop 23 t32487 t32554)))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t32486 t32086)
(.stop 23 t32488 t32086))
(.left false 250000000000000000000000000
(.stop 23 t32486 t32087)
(.left true 631250000000000000000000000
(.stop 23 t32482 t32087)
(.stop 15 t32487 t32087)))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t32486 t32091)
(.stop 15 t32488 t32091))
(.left false 250000000000000000000000000
(.stop 23 t32486 t32092)
(.stop 23 t32488 t32092)))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t32486 t32093)
(.stop 15 t32488 t32093))
(.left false 250000000000000000000000000
(.stop 15 t32486 t32094)
(.stop 15 t32488 t32094)))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t32497 t32555)
(.stop 23 t32500 t32555))
(.left false 250000000000000000000000000
(.stop 15 t32503 t32555)
(.stop 15 t32506 t32555)))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t32501 t32089)
(.stop 15 t32501 t32090))
(.left false 250000000000000000000000000
(.stop 15 t32503 t32556)
(.right true 3907812500000000000000000000
(.stop 11 t32506 t32089)
(.stop 11 t32506 t32090))))))
(.right true 2961250000000000000000000000
(.left true 1505000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t32471 t32095)
(.stop 23 t32478 t32095))
(.left true 631250000000000000000000000
(.stop 31 t32482 t32095)
(.stop 23 t32487 t32095)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32471 t32096)
(.stop 15 t32478 t32096))
(.left true 631250000000000000000000000
(.stop 23 t32482 t32096)
(.stop 15 t32487 t32096))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t32471 t32097)
(.stop 23 t32471 t32098))
(.stop 23 t32478 t32557))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t32482 t32097)
(.stop 23 t32482 t32098))
(.stop 23 t32487 t32557)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32471 t32099)
(.stop 15 t32478 t32099))
(.left true 631250000000000000000000000
(.stop 23 t32482 t32099)
(.stop 15 t32487 t32099)))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t32497 t32558)
(.stop 15 t32500 t32558))
(.left false 250000000000000000000000000
(.stop 23 t32497 t32559)
(.stop 31 t32500 t32559)))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t32503 t32558)
(.stop 15 t32503 t32559))
(.right false 875000000000000000000000000
(.stop 15 t32506 t32558)
(.stop 15 t32506 t32559)))))
(.left true 1505000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t32486 t32100)
(.left true 631250000000000000000000000
(.stop 15 t32482 t32100)
(.stop 11 t32487 t32100)))
(.right true 4435703125000000000000000000
(.stop 23 t32489 t32560)
(.stop 23 t32489 t32561)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 15 t32486 t32562)
(.stop 15 t32486 t32563))
(.right true 3416328125000000000000000000
(.stop 23 t32488 t32562)
(.stop 15 t32488 t32563)))
(.right true 4435703125000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t32486 t32104)
(.stop 15 t32488 t32104))
(.left false 250000000000000000000000000
(.stop 15 t32486 t32105)
(.stop 15 t32488 t32105)))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t32501 t32100)
(.stop 11 t32501 t32101))
(.right true 3907812500000000000000000000
(.stop 15 t32501 t32102)
(.left false 250000000000000000000000000
(.stop 11 t32497 t32103)
(.stop 11 t32500 t32103))))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t32503 t32564)
(.right true 3907812500000000000000000000
(.stop 11 t32506 t32100)
(.stop 7 t32506 t32101)))
(.left false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t32503 t32102)
(.stop 7 t32503 t32103))
(.right true 3907812500000000000000000000
(.stop 11 t32506 t32102)
(.stop 11 t32506 t32103))))))))))
(.right false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32256 t31746)
(.left true 503828125000000000000000000
(.stop 95 t32257 t31746)
(.stop 63 t32258 t31746)))
(.left true 412812500000000000000000000
(.stop 95 t32256 t31747)
(.stop 95 t32565 t31747)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t32256 t31748)
(.left false 562500000000000000000000000
(.stop 95 t32259 t31749)
(.stop 95 t32260 t31749)))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t32257 t31748)
(.left false 562500000000000000000000000
(.stop 63 t32261 t31749)
(.stop 95 t32262 t31749)))
(.stop 95 t32258 t31744)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t32256 t31788)
(.stop 63 t32256 t31789))
(.stop 63 t32256 t31751))
(.right true 503828125000000000000000000
(.stop 95 t32565 t31750)
(.stop 47 t32565 t31751)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t32291 t31784)
(.left false 687500000000000000000000000
(.stop 63 t32265 t31785)
(.stop 95 t32266 t31785)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t32267 t31746)
(.right false 62500000000000000000000000
(.stop 63 t32268 t31784)
(.stop 95 t32268 t31785)))
(.left false 687500000000000000000000000
(.stop 63 t32269 t31746)
(.stop 63 t32270 t31746))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32291 t31786)
(.stop 47 t32291 t31787))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32566 t31786)
(.stop 47 t32290 t31786))
(.stop 47 t32567 t31787))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31748)
(.right false 156250000000000000000000000
(.stop 95 t32266 t31791)
(.stop 95 t32266 t31792)))
(.left false 687500000000000000000000000
(.right false 218750000000000000000000000
(.stop 95 t32265 t31793)
(.stop 95 t32265 t31794))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32266 t31815)
(.stop 95 t32266 t31816))
(.right true 358203125000000000000000000
(.stop 127 t32266 t31795)
(.stop 95 t32266 t31796)))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32267 t31748)
(.stop 95 t32268 t31748))
(.left false 687500000000000000000000000
(.stop 95 t32267 t31749)
(.right false 218750000000000000000000000
(.stop 95 t32268 t31793)
(.stop 95 t32268 t31794))))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31744)
(.right false 187500000000000000000000000
(.stop 63 t32270 t31748)
(.stop 95 t32270 t31749)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t32291 t31788)
(.left false 687500000000000000000000000
(.stop 63 t32265 t31789)
(.stop 95 t32266 t31789)))
(.stop 63 t32291 t31751))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32566 t31750)
(.stop 63 t32290 t31750))
(.stop 47 t32567 t31751))))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32568 t31754)
(.stop 63 t32568 t31755))
(.right false 125000000000000000000000000
(.stop 63 t32569 t31754)
(.right true 795078125000000000000000000
(.stop 47 t32569 t31798)
(.stop 47 t32569 t31799))))
(.right false 125000000000000000000000000
(.stop 31 t32570 t31834)
(.stop 31 t32570 t31835))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32278 t31743)
(.stop 47 t32279 t31743))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32278 t31744)
(.stop 47 t32278 t31745))
(.stop 47 t32279 t32469)))
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32280 t31746)
(.stop 47 t32280 t31747))
(.stop 47 t32281 t31743))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32280 t31744)
(.stop 47 t32280 t31745))
(.stop 47 t32281 t32469))))
(.left false 625000000000000000000000000
(.stop 47 t32284 t32472)
(.left true 1231953125000000000000000000
(.stop 47 t32286 t32472)
(.stop 31 t32287 t32472))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t32571 t31752)
(.stop 31 t32572 t31752))
(.stop 23 t32573 t31756))
(.left false 625000000000000000000000000
(.stop 23 t32284 t32473)
(.stop 23 t32285 t32473)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32259 t31765)
(.right false 281250000000000000000000000
(.stop 95 t32260 t31836)
(.stop 127 t32260 t31837)))
(.left false 562500000000000000000000000
(.stop 127 t32259 t31766)
(.right false 343750000000000000000000000
(.stop 127 t32260 t31844)
(.stop 127 t32260 t31845))))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31765)
(.stop 95 t32262 t31765))
(.left false 562500000000000000000000000
(.stop 95 t32261 t31766)
(.stop 95 t32262 t31766)))
(.left false 562500000000000000000000000
(.stop 63 t32263 t31757)
(.stop 95 t32264 t31757))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32256 t31769)
(.stop 63 t32256 t31770))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32259 t31771)
(.stop 95 t32260 t31771))
(.stop 63 t32256 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t32565 t31769)
(.stop 47 t32565 t31770))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32257 t31771)
(.stop 47 t32258 t31771))
(.stop 47 t32565 t31772)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.right false 281250000000000000000000000
(.stop 159 t32265 t31836)
(.right true 358203125000000000000000000
(.stop 127 t32265 t31842)
(.stop 95 t32265 t31843)))
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32266 t31840)
(.stop 127 t32266 t31841))
(.right true 358203125000000000000000000
(.stop 191 t32266 t31842)
(.stop 191 t32266 t31843))))
(.left false 687500000000000000000000000
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32265 t31846)
(.stop 127 t32265 t31847))
(.right true 358203125000000000000000000
(.stop 127 t32265 t31848)
(.stop 127 t32265 t31849)))
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 319 t32266 t31846)
(.left true 358203125000000000000000000
(.stop 127 t32272 t31847)
(.stop 127 t32273 t31847)))
(.right true 358203125000000000000000000
(.stop 191 t32266 t31848)
(.left true 358203125000000000000000000
(.stop 127 t32272 t31849)
(.stop 127 t32273 t31849))))))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32267 t31765)
(.right false 281250000000000000000000000
(.stop 127 t32268 t31836)
(.stop 127 t32268 t31837)))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31765)
(.stop 95 t32270 t31765)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32267 t31766)
(.left true 453769531250000000000000000
(.stop 159 t32274 t31766)
(.stop 95 t32275 t31766)))
(.left false 687500000000000000000000000
(.stop 95 t32269 t31766)
(.stop 95 t32270 t31766)))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31769)
(.stop 95 t32266 t31769))
(.stop 63 t32291 t31770))
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32265 t31771)
(.stop 159 t32266 t31771))
(.stop 95 t32291 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32566 t31769)
(.stop 63 t32290 t31769))
(.stop 63 t32567 t31770))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32566 t31771)
(.stop 63 t32290 t31771))
(.stop 63 t32567 t31772))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t32259 t31761)
(.right true 358203125000000000000000000
(.stop 159 t32260 t31854)
(.stop 159 t32260 t31855)))
(.left false 562500000000000000000000000
(.stop 255 t32259 t31762)
(.right true 358203125000000000000000000
(.stop 159 t32260 t31858)
(.stop 159 t32260 t31859))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31761)
(.stop 127 t32262 t31761))
(.left false 562500000000000000000000000
(.stop 95 t32261 t31762)
(.stop 127 t32262 t31762)))
(.left false 562500000000000000000000000
(.stop 95 t32263 t31759)
(.stop 95 t32264 t31759))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32259 t31773)
(.stop 95 t32260 t31773))
(.left false 562500000000000000000000000
(.stop 95 t32259 t31774)
(.stop 127 t32260 t31774)))
(.right false 437500000000000000000000000
(.stop 95 t32256 t31852)
(.stop 95 t32256 t31853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 159 t32257 t31763)
(.stop 63 t32258 t31763))
(.stop 63 t32565 t31764))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 127 t32265 t31876)
(.stop 127 t32265 t31877))
(.right false 406250000000000000000000000
(.stop 127 t32265 t31856)
(.stop 127 t32265 t31857)))
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 159 t32266 t31876)
(.stop 159 t32266 t31877))
(.right false 406250000000000000000000000
(.stop 191 t32266 t31856)
(.stop 159 t32266 t31857))))
(.left false 687500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32265 t31858)
(.stop 255 t32265 t31859))
(.right true 358203125000000000000000000
(.stop 191 t32266 t31858)
(.right false 468750000000000000000000000
(.stop 159 t32266 t32574)
(.stop 127 t32266 t32575)))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t32267 t31761)
(.left true 453769531250000000000000000
(.stop 127 t32274 t31761)
(.stop 95 t32275 t31761)))
(.left false 687500000000000000000000000
(.stop 127 t32267 t31762)
(.stop 159 t32268 t31762)))
(.left false 687500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32269 t31761)
(.stop 95 t32269 t31762))
(.right false 437500000000000000000000000
(.stop 95 t32270 t31761)
(.stop 95 t32270 t31762)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32265 t31773)
(.right true 453769531250000000000000000
(.stop 127 t32266 t31860)
(.stop 95 t32266 t31861)))
(.left false 687500000000000000000000000
(.stop 159 t32265 t31774)
(.right true 453769531250000000000000000
(.stop 127 t32266 t31878)
(.stop 95 t32266 t31879))))
(.right false 437500000000000000000000000
(.stop 95 t32291 t31852)
(.stop 127 t32291 t31853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t32566 t31773)
(.stop 95 t32566 t31774))
(.stop 63 t32290 t31763))
(.stop 95 t32567 t31764))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32568 t31777)
(.stop 47 t32568 t31778))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32291 t31777)
(.stop 47 t32567 t31777))
(.stop 47 t32569 t31778)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32256 t31779)
(.stop 47 t32565 t31779))
(.stop 47 t32568 t31780))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32291 t31779)
(.stop 47 t32567 t31779))
(.stop 47 t32569 t31780))))
(.right false 375000000000000000000000000
(.stop 47 t32570 t31782)
(.stop 47 t32570 t31783))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32278 t31757)
(.stop 47 t32278 t31758))
(.stop 47 t32279 t32474))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32278 t31759)
(.stop 47 t32278 t31760))
(.stop 47 t32279 t32475)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t32280 t31757)
(.stop 47 t32280 t31758))
(.stop 63 t32281 t32474))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t32280 t31759)
(.stop 47 t32280 t31760))
(.stop 63 t32281 t32475))))
(.left false 625000000000000000000000000
(.stop 63 t32284 t32476)
(.left true 1231953125000000000000000000
(.stop 47 t32286 t32476)
(.stop 31 t32287 t32476))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t32571 t32477)
(.stop 47 t32572 t32477))
(.stop 23 t32573 t32479))
(.left false 625000000000000000000000000
(.stop 23 t32284 t32485)
(.stop 31 t32285 t32485))))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31784)
(.stop 95 t32299 t31784))
(.left false 812500000000000000000000000
(.stop 95 t32298 t31785)
(.right false 93750000000000000000000000
(.stop 95 t32299 t31801)
(.right true 358203125000000000000000000
(.stop 95 t32299 t31807)
(.stop 95 t32299 t31808)))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t32300 t31784)
(.stop 95 t32300 t31785))
(.right false 62500000000000000000000000
(.stop 95 t32301 t31784)
(.left true 453769531250000000000000000
(.right false 93750000000000000000000000
(.stop 95 t32302 t31801)
(.stop 95 t32302 t31802))
(.stop 127 t32303 t31785))))
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t32304 t31784)
(.stop 95 t32304 t31785))
(.right false 62500000000000000000000000
(.stop 95 t32305 t31784)
(.left true 562988281250000000000000000
(.stop 95 t32306 t31785)
(.stop 63 t32307 t31785))))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t32427 t31803)
(.stop 95 t32427 t31804))
(.stop 63 t32427 t31787))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32576 t31786)
(.stop 63 t32577 t31786))
(.stop 63 t32578 t31787))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t32298 t31791)
(.right true 358203125000000000000000000
(.stop 95 t32298 t31811)
(.stop 95 t32298 t31812)))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32299 t31813)
(.stop 95 t32299 t31814))
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t32308 t31811)
(.stop 127 t32309 t31811))
(.left false 843750000000000000000000000
(.stop 95 t32308 t31812)
(.stop 95 t32309 t31812)))))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32310 t31815)
(.stop 127 t32311 t31815))
(.stop 127 t32298 t31816))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32310 t31795)
(.stop 159 t32311 t31795))
(.left true 358203125000000000000000000
(.stop 127 t32310 t31796)
(.stop 95 t32311 t31796))))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t32308 t31815)
(.left true 358203125000000000000000000
(.stop 95 t32316 t31815)
(.stop 127 t32396 t31815)))
(.left false 843750000000000000000000000
(.stop 127 t32308 t31816)
(.left true 358203125000000000000000000
(.stop 95 t32316 t31816)
(.stop 95 t32396 t31816))))
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32314 t31795)
(.stop 127 t32315 t31795))
(.left true 358203125000000000000000000
(.stop 127 t32316 t31795)
(.stop 159 t32396 t31795)))
(.left false 843750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32314 t31796)
(.stop 95 t32315 t31796))
(.left true 358203125000000000000000000
(.stop 127 t32316 t31796)
(.stop 127 t32396 t31796)))))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.left true 453769531250000000000000000
(.right false 156250000000000000000000000
(.stop 95 t32319 t31791)
(.stop 95 t32319 t31792))
(.stop 95 t32320 t31748))
(.right false 156250000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32302 t31813)
(.stop 95 t32302 t31814))
(.stop 95 t32303 t31791))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32302 t31811)
(.stop 95 t32302 t31812))
(.stop 127 t32303 t31792))))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t32319 t31793)
(.stop 95 t32320 t31793))
(.left true 453769531250000000000000000
(.stop 127 t32319 t31794)
(.stop 95 t32320 t31794)))
(.right false 218750000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32302 t31815)
(.stop 95 t32302 t31816))
(.stop 127 t32303 t31793))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32302 t31795)
(.stop 95 t32302 t31796))
(.stop 127 t32303 t31794)))))
(.left false 812500000000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t32304 t31748)
(.stop 95 t32304 t31749))
(.right false 187500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32306 t31748)
(.stop 63 t32307 t31748))
(.left true 562988281250000000000000000
(.stop 95 t32306 t31749)
(.stop 95 t32307 t31749))))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32298 t31788)
(.stop 95 t32299 t31788))
(.left false 812500000000000000000000000
(.stop 95 t32298 t31789)
(.right true 453769531250000000000000000
(.stop 95 t32299 t31817)
(.stop 63 t32299 t31818))))
(.right false 187500000000000000000000000
(.stop 63 t32427 t31819)
(.stop 63 t32427 t31820)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t32576 t31788)
(.stop 95 t32576 t31789))
(.stop 63 t32577 t31750))
(.stop 63 t32578 t31751)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.left false 937500000000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t32325 t31805)
(.right true 358203125000000000000000000
(.stop 95 t32325 t32579)
(.stop 95 t32325 t32580)))
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32401 t32581)
(.stop 95 t32401 t32582))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32326 t32579)
(.stop 95 t32327 t32579))
(.stop 95 t32401 t32580))))
(.left false 937500000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32325 t31809)
(.stop 95 t32325 t31810))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32323 t31807)
(.stop 95 t32324 t31807))
(.stop 95 t32325 t31808)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32326 t31809)
(.left true 358203125000000000000000000
(.stop 95 t32330 t31809)
(.stop 95 t32331 t31809)))
(.stop 95 t32401 t31810))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32332 t31807)
(.stop 127 t32333 t31807))
(.left true 358203125000000000000000000
(.stop 95 t32330 t31807)
(.left true 380957031250000000000000000
(.stop 95 t32334 t31807)
(.stop 127 t32335 t31807))))
(.left false 968750000000000000000000000
(.stop 95 t32326 t31808)
(.stop 95 t32327 t31808))))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 62500000000000000000000000
(.left true 453769531250000000000000000
(.right false 31250000000000000000000000
(.stop 95 t32338 t31805)
(.stop 95 t32338 t31806))
(.left false 906250000000000000000000000
(.stop 95 t32342 t31784)
(.stop 95 t32343 t31784)))
(.left true 453769531250000000000000000
(.right false 93750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32340 t31801)
(.stop 95 t32341 t31801))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32340 t31807)
(.stop 95 t32341 t31807))
(.stop 95 t32338 t31808)))
(.left false 906250000000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t32342 t31801)
(.stop 95 t32342 t31802))
(.right false 93750000000000000000000000
(.stop 95 t32343 t31801)
(.stop 95 t32343 t31802)))))
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t32344 t31784)
(.stop 95 t32345 t31784))
(.left true 562988281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32346 t31785)
(.stop 95 t32347 t31785))
(.stop 95 t32345 t31785))))
(.left true 503828125000000000000000000
(.right false 62500000000000000000000000
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t32348 t31805)
(.stop 95 t32348 t31806))
(.right false 31250000000000000000000000
(.stop 95 t32349 t31805)
(.right true 358203125000000000000000000
(.stop 95 t32349 t32579)
(.stop 95 t32349 t32580))))
(.left false 968750000000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t32350 t31805)
(.stop 95 t32350 t31806))
(.right false 31250000000000000000000000
(.stop 95 t32351 t31805)
(.right true 358203125000000000000000000
(.stop 95 t32351 t32579)
(.stop 63 t32351 t32580)))))
(.left true 453769531250000000000000000
(.right false 93750000000000000000000000
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32348 t31809)
(.stop 95 t32348 t31810))
(.right true 358203125000000000000000000
(.stop 95 t32349 t31809)
(.stop 95 t32349 t31810)))
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32348 t31807)
(.stop 95 t32348 t31808))
(.right true 358203125000000000000000000
(.left true 432153320312500000000000000
(.stop 95 t32352 t31807)
(.stop 95 t32353 t31807))
(.stop 95 t32349 t31808))))
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32350 t31809)
(.stop 63 t32350 t31810))
(.right true 358203125000000000000000000
(.stop 95 t32350 t31807)
(.stop 95 t32350 t31808)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32351 t31809)
(.stop 95 t32351 t31810))
(.right true 358203125000000000000000000
(.left true 477661132812500000000000000
(.stop 95 t32390 t31807)
(.stop 95 t32391 t31807))
(.stop 95 t32351 t31808))))))
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31784)
(.right false 31250000000000000000000000
(.stop 95 t32355 t31805)
(.stop 95 t32355 t31806)))
(.left false 968750000000000000000000000
(.stop 95 t32583 t31784)
(.stop 95 t32584 t31784)))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t32354 t31801)
(.stop 95 t32354 t31802))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32355 t31809)
(.stop 63 t32355 t31810))
(.right true 358203125000000000000000000
(.stop 95 t32355 t31807)
(.stop 63 t32355 t31808))))
(.left false 968750000000000000000000000
(.stop 95 t32583 t31785)
(.stop 95 t32584 t31785)))))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t32325 t31803)
(.stop 63 t32401 t31803))
(.left false 937500000000000000000000000
(.stop 63 t32325 t31804)
(.stop 95 t32401 t31804)))
(.stop 63 t32430 t31787))
(.left false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32383 t31786)
(.stop 63 t32407 t31786))
(.stop 47 t32585 t31787))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32408 t31786)
(.stop 63 t32409 t31786))
(.stop 63 t32586 t31787)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32323 t31813)
(.left true 358203125000000000000000000
(.stop 95 t32357 t31813)
(.stop 127 t32358 t31813)))
(.left false 906250000000000000000000000
(.stop 95 t32323 t31814)
(.stop 95 t32324 t31814)))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32359 t31811)
(.stop 127 t32360 t31811))
(.left true 358203125000000000000000000
(.stop 127 t32357 t31811)
(.left true 380957031250000000000000000
(.stop 127 t32361 t31811)
(.stop 127 t32362 t31811))))
(.left false 906250000000000000000000000
(.stop 127 t32323 t31812)
(.left true 358203125000000000000000000
(.stop 95 t32357 t31812)
(.stop 95 t32358 t31812)))))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32332 t31813)
(.left true 380957031250000000000000000
(.stop 127 t32363 t31813)
(.stop 127 t32364 t31813)))
(.left true 358203125000000000000000000
(.stop 95 t32330 t31813)
(.left true 380957031250000000000000000
(.stop 159 t32334 t31813)
(.right false 140625000000000000000000000
(.stop 127 t32335 t32587)
(.stop 159 t32335 t32588)))))
(.left false 968750000000000000000000000
(.stop 127 t32326 t31814)
(.left true 358203125000000000000000000
(.stop 95 t32330 t31814)
(.stop 95 t32331 t31814))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32332 t31811)
(.left true 380957031250000000000000000
(.right false 171875000000000000000000000
(.stop 127 t32363 t32589)
(.stop 127 t32363 t32590))
(.right false 171875000000000000000000000
(.stop 127 t32364 t32589)
(.stop 127 t32364 t32590))))
(.left true 358203125000000000000000000
(.stop 127 t32330 t31811)
(.left true 380957031250000000000000000
(.right false 171875000000000000000000000
(.stop 127 t32334 t32589)
(.stop 127 t32334 t32590))
(.right false 171875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t32367 t32589)
(.stop 127 t32368 t32589))
(.left false 984375000000000000000000000
(.stop 127 t32367 t32590)
(.stop 127 t32368 t32590))))))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t32332 t31812)
(.stop 127 t32333 t31812))
(.left true 358203125000000000000000000
(.stop 127 t32330 t31812)
(.right true 380957031250000000000000000
(.stop 95 t32331 t32591)
(.stop 95 t32331 t32592)))))))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32359 t31815)
(.left true 380957031250000000000000000
(.stop 127 t32375 t31815)
(.stop 127 t32376 t31815)))
(.left true 358203125000000000000000000
(.stop 127 t32357 t31815)
(.left true 380957031250000000000000000
(.stop 127 t32361 t31815)
(.stop 159 t32362 t31815))))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32359 t31816)
(.stop 127 t32360 t31816))
(.left true 358203125000000000000000000
(.stop 127 t32357 t31816)
(.right true 380957031250000000000000000
(.stop 95 t32358 t31823)
(.stop 95 t32358 t31824)))))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32359 t31795)
(.left true 380957031250000000000000000
(.stop 127 t32375 t31795)
(.stop 127 t32376 t31795)))
(.left true 358203125000000000000000000
(.stop 159 t32357 t31795)
(.left true 380957031250000000000000000
(.stop 159 t32361 t31795)
(.stop 191 t32362 t31795))))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32359 t31796)
(.stop 159 t32360 t31796))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32357 t31821)
(.stop 95 t32357 t31822))
(.right true 380957031250000000000000000
(.stop 127 t32358 t31821)
(.stop 95 t32358 t31822))))))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32332 t31815)
(.left true 380957031250000000000000000
(.right false 203125000000000000000000000
(.stop 127 t32363 t32593)
(.stop 127 t32363 t32594))
(.right false 203125000000000000000000000
(.stop 127 t32364 t32593)
(.stop 159 t32364 t32594))))
(.left true 358203125000000000000000000
(.right false 203125000000000000000000000
(.stop 127 t32330 t32593)
(.stop 127 t32330 t32594))
(.left true 380957031250000000000000000
(.right false 203125000000000000000000000
(.stop 159 t32334 t32593)
(.stop 159 t32334 t32594))
(.right false 203125000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t32367 t32593)
(.stop 127 t32368 t32593))
(.left false 984375000000000000000000000
(.stop 127 t32367 t32594)
(.stop 127 t32368 t32594))))))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32332 t31823)
(.stop 95 t32332 t31824))
(.right true 380957031250000000000000000
(.stop 127 t32333 t31823)
(.stop 95 t32333 t31824)))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32330 t31823)
(.stop 95 t32330 t31824))
(.right true 380957031250000000000000000
(.stop 127 t32331 t31823)
(.stop 95 t32331 t31824)))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 255 t32332 t31795)
(.left true 380957031250000000000000000
(.right false 234375000000000000000000000
(.stop 127 t32363 t32595)
(.stop 127 t32363 t32596))
(.right false 234375000000000000000000000
(.stop 159 t32364 t32595)
(.stop 127 t32364 t32596))))
(.left true 358203125000000000000000000
(.right false 234375000000000000000000000
(.stop 127 t32330 t32595)
(.stop 127 t32330 t32596))
(.left true 380957031250000000000000000
(.right false 234375000000000000000000000
(.stop 159 t32334 t32595)
(.stop 127 t32334 t32596))
(.right false 234375000000000000000000000
(.stop 191 t32335 t32595)
(.stop 159 t32335 t32596)))))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32332 t31821)
(.stop 95 t32332 t31822))
(.right true 380957031250000000000000000
(.stop 127 t32333 t31821)
(.stop 95 t32333 t31822)))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32330 t31821)
(.stop 95 t32330 t31822))
(.right true 380957031250000000000000000
(.stop 127 t32331 t31821)
(.stop 95 t32331 t31822))))))))
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.left true 503828125000000000000000000
(.right false 156250000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32340 t31813)
(.stop 95 t32341 t31813))
(.stop 95 t32338 t31814))
(.left false 906250000000000000000000000
(.stop 95 t32342 t31791)
(.right true 358203125000000000000000000
(.stop 95 t32343 t31813)
(.stop 95 t32343 t31814))))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32340 t31811)
(.stop 127 t32341 t31811))
(.stop 95 t32338 t31812))
(.left false 906250000000000000000000000
(.stop 95 t32342 t31792)
(.right true 358203125000000000000000000
(.stop 95 t32343 t31811)
(.stop 95 t32343 t31812)))))
(.left true 562988281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32346 t31748)
(.stop 95 t32347 t31748))
(.stop 95 t32345 t31748)))
(.left true 503828125000000000000000000
(.right false 218750000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t32340 t31815)
(.stop 127 t32341 t31815))
(.stop 95 t32338 t31816))
(.left false 906250000000000000000000000
(.stop 127 t32342 t31793)
(.right true 358203125000000000000000000
(.stop 95 t32343 t31815)
(.stop 95 t32343 t31816))))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t32340 t31795)
(.stop 127 t32341 t31795))
(.stop 95 t32338 t31796))
(.left false 906250000000000000000000000
(.stop 127 t32342 t31794)
(.right true 358203125000000000000000000
(.stop 95 t32343 t31795)
(.stop 95 t32343 t31796)))))
(.left true 562988281250000000000000000
(.right false 218750000000000000000000000
(.stop 127 t32344 t31793)
(.stop 127 t32344 t31794))
(.stop 95 t32345 t31749))))
(.right false 187500000000000000000000000
(.left true 503828125000000000000000000
(.right false 156250000000000000000000000
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 432153320312500000000000000
(.stop 95 t32384 t31813)
(.stop 95 t32385 t31813))
(.stop 95 t32348 t31814))
(.right true 358203125000000000000000000
(.left true 432153320312500000000000000
(.right false 140625000000000000000000000
(.stop 95 t32352 t32587)
(.stop 127 t32352 t32588))
(.left false 984375000000000000000000000
(.stop 95 t32388 t31813)
(.stop 127 t32389 t31813)))
(.stop 95 t32349 t31814)))
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32350 t31813)
(.stop 95 t32350 t31814))
(.right true 358203125000000000000000000
(.left true 477661132812500000000000000
(.stop 95 t32390 t31813)
(.stop 95 t32391 t31813))
(.stop 95 t32351 t31814))))
(.left true 453769531250000000000000000
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.left true 432153320312500000000000000
(.stop 127 t32384 t31811)
(.stop 127 t32385 t31811))
(.stop 95 t32348 t31812))
(.right true 358203125000000000000000000
(.left true 432153320312500000000000000
(.right false 171875000000000000000000000
(.stop 127 t32352 t32589)
(.stop 127 t32352 t32590))
(.left false 984375000000000000000000000
(.stop 127 t32388 t31811)
(.stop 127 t32389 t31811)))
(.stop 95 t32349 t31812)))
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32350 t31811)
(.stop 95 t32350 t31812))
(.right true 358203125000000000000000000
(.left true 477661132812500000000000000
(.stop 127 t32390 t31811)
(.stop 95 t32391 t31811))
(.stop 95 t32351 t31812)))))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t32354 t31791)
(.stop 95 t32354 t31792))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t32355 t31813)
(.stop 63 t32355 t31814))
(.right true 358203125000000000000000000
(.stop 95 t32355 t31811)
(.stop 95 t32355 t31812))))
(.left false 968750000000000000000000000
(.stop 95 t32583 t31748)
(.stop 95 t32584 t31748))))
(.left true 503828125000000000000000000
(.right false 218750000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 432153320312500000000000000
(.stop 127 t32384 t31815)
(.stop 127 t32385 t31815))
(.left true 432153320312500000000000000
(.right false 203125000000000000000000000
(.stop 127 t32352 t32593)
(.stop 127 t32352 t32594))
(.stop 159 t32353 t31815)))
(.stop 127 t32392 t31816))
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32350 t31815)
(.stop 95 t32350 t31816))
(.right true 358203125000000000000000000
(.stop 159 t32351 t31815)
(.stop 95 t32351 t31816))))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t32348 t31795)
(.right false 234375000000000000000000000
(.stop 159 t32349 t32595)
(.stop 127 t32349 t32596)))
(.stop 127 t32392 t31796))
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32350 t31795)
(.stop 95 t32350 t31796))
(.right true 358203125000000000000000000
(.stop 127 t32351 t31795)
(.stop 95 t32351 t31796)))))
(.left true 562988281250000000000000000
(.right false 218750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t32354 t31793)
(.stop 127 t32355 t31793))
(.left false 968750000000000000000000000
(.stop 95 t32354 t31794)
(.stop 127 t32355 t31794)))
(.stop 127 t32356 t31749))))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32325 t31788)
(.right true 453769531250000000000000000
(.stop 95 t32401 t31825)
(.stop 63 t32401 t31826)))
(.stop 63 t32430 t31819))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t32325 t31817)
(.stop 95 t32325 t31818))
(.right true 453769531250000000000000000
(.right false 218750000000000000000000000
(.stop 95 t32401 t31827)
(.stop 95 t32401 t31828))
(.stop 95 t32401 t31818)))
(.stop 95 t32430 t31820)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32383 t31788)
(.stop 63 t32407 t31788))
(.left true 503828125000000000000000000
(.stop 63 t32383 t31789)
(.stop 63 t32407 t31789)))
(.right false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t32408 t31788)
(.stop 63 t32409 t31788))
(.left true 503828125000000000000000000
(.stop 95 t32408 t31789)
(.stop 63 t32409 t31789))))
(.left false 937500000000000000000000000
(.stop 63 t32585 t31751)
(.stop 63 t32586 t31751)))))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t32597 t31831)
(.stop 47 t32597 t31832))
(.right true 795078125000000000000000000
(.stop 63 t32597 t31798)
(.stop 47 t32597 t31799)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32598 t31831)
(.stop 47 t32598 t31832))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32430 t31798)
(.stop 47 t32599 t31798))
(.stop 47 t32598 t31799))))
(.left false 875000000000000000000000000
(.stop 47 t32597 t31756)
(.stop 47 t32598 t31756))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32412 t31746)
(.stop 63 t32413 t31746))
(.stop 47 t32444 t31747))
(.left false 812500000000000000000000000
(.stop 47 t32415 t31743)
(.stop 63 t32416 t31743)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t32412 t31744)
(.stop 95 t32413 t31744))
(.stop 47 t32444 t31745))
(.right true 412812500000000000000000000
(.stop 63 t32414 t31744)
(.stop 47 t32414 t31745))))
(.left true 1231953125000000000000000000
(.stop 63 t32417 t32472)
(.stop 31 t32418 t32472)))
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.stop 63 t32445 t31746)
(.stop 63 t32446 t31746))
(.left true 708613281250000000000000000
(.right false 62500000000000000000000000
(.stop 63 t32420 t31784)
(.stop 63 t32420 t31785))
(.stop 63 t32421 t31746)))
(.stop 63 t32600 t31747))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32422 t31746)
(.stop 47 t32422 t31747))
(.right true 412812500000000000000000000
(.stop 63 t32423 t31746)
(.stop 47 t32423 t31747))))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t32419 t31748)
(.stop 95 t32419 t31749))
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t32420 t31748)
(.stop 63 t32421 t31748))
(.stop 95 t32424 t31749)))
(.stop 95 t32600 t31745))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t32422 t31744)
(.stop 63 t32423 t31744))
(.stop 47 t32441 t31745))))
(.left true 1231953125000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t32425 t31743)
(.stop 63 t32425 t32469))
(.stop 47 t32426 t32472))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32601 t31752)
(.stop 23 t32601 t31756))
(.stop 31 t32602 t32473))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32603 t31752)
(.stop 23 t32603 t31756))
(.stop 31 t32604 t32473)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32310 t31840)
(.stop 191 t32311 t31840))
(.left true 358203125000000000000000000
(.stop 127 t32310 t31841)
(.stop 127 t32311 t31841)))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32310 t31842)
(.stop 319 t32311 t31842))
(.left true 358203125000000000000000000
(.stop 159 t32310 t31843)
(.stop 127 t32311 t31843))))
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t32314 t31840)
(.stop 127 t32316 t31840))
(.left false 843750000000000000000000000
(.stop 127 t32315 t31840)
(.stop 191 t32396 t31840)))
(.left false 843750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32314 t31841)
(.stop 127 t32315 t31841))
(.left true 358203125000000000000000000
(.stop 127 t32316 t31841)
(.stop 127 t32396 t31841))))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t32314 t31842)
(.stop 127 t32316 t31842))
(.left false 843750000000000000000000000
(.stop 159 t32315 t31842)
(.stop 159 t32396 t31842)))
(.left true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t32314 t31843)
(.stop 159 t32316 t31843))
(.left false 843750000000000000000000000
(.stop 127 t32315 t31843)
(.stop 159 t32396 t31843))))))
(.left false 812500000000000000000000000
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32310 t31846)
(.stop 191 t32311 t31846))
(.left true 358203125000000000000000000
(.stop 159 t32310 t31847)
(.stop 159 t32311 t31847)))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t32310 t31848)
(.stop 159 t32311 t31848))
(.left true 358203125000000000000000000
(.stop 159 t32310 t31849)
(.stop 159 t32311 t31849))))
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32397 t31846)
(.left false 843750000000000000000000000
(.stop 127 t32315 t31846)
(.stop 159 t32396 t31846)))
(.left true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t32314 t31847)
(.stop 159 t32316 t31847))
(.left false 843750000000000000000000000
(.stop 127 t32315 t31847)
(.stop 127 t32396 t31847))))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32397 t31848)
(.stop 159 t32398 t31848))
(.left true 358203125000000000000000000
(.stop 191 t32397 t31849)
(.stop 191 t32398 t31849))))))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32319 t31836)
(.stop 95 t32320 t31836))
(.left true 453769531250000000000000000
(.stop 127 t32319 t31837)
(.stop 95 t32320 t31837)))
(.right false 281250000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32302 t31840)
(.stop 95 t32302 t31841))
(.stop 127 t32303 t31836))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32302 t31842)
(.stop 95 t32302 t31843))
(.stop 127 t32303 t31837))))
(.left false 812500000000000000000000000
(.stop 127 t32304 t31765)
(.left true 562988281250000000000000000
(.stop 95 t32306 t31765)
(.stop 95 t32307 t31765))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right false 343750000000000000000000000
(.left true 453769531250000000000000000
(.stop 127 t32319 t31844)
(.stop 95 t32320 t31844))
(.left true 453769531250000000000000000
(.stop 127 t32319 t31845)
(.stop 95 t32320 t31845)))
(.right false 343750000000000000000000000
(.left true 453769531250000000000000000
(.stop 255 t32302 t31844)
(.stop 127 t32303 t31844))
(.left true 453769531250000000000000000
(.stop 127 t32302 t31845)
(.stop 127 t32303 t31845))))
(.left false 812500000000000000000000000
(.stop 127 t32304 t31766)
(.left true 562988281250000000000000000
(.stop 95 t32306 t31766)
(.stop 95 t32307 t31766))))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t32298 t31866)
(.stop 95 t32298 t31867))
(.right true 453769531250000000000000000
(.stop 127 t32299 t31866)
(.stop 95 t32299 t31867)))
(.stop 95 t32427 t31770))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32576 t31769)
(.stop 63 t32577 t31769))
(.stop 63 t32578 t31770)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t32298 t31850)
(.stop 95 t32298 t31851))
(.right true 453769531250000000000000000
(.stop 191 t32299 t31850)
(.stop 95 t32299 t31851)))
(.stop 127 t32427 t31772))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t32576 t31771)
(.stop 63 t32577 t31771))
(.stop 63 t32578 t31772)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32359 t31840)
(.left true 380957031250000000000000000
(.stop 159 t32375 t31840)
(.stop 127 t32376 t31840)))
(.left true 358203125000000000000000000
(.stop 159 t32357 t31840)
(.left true 380957031250000000000000000
(.stop 159 t32361 t31840)
(.stop 159 t32362 t31840))))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32359 t31841)
(.stop 191 t32360 t31841))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32357 t31868)
(.stop 95 t32357 t31869))
(.right true 380957031250000000000000000
(.stop 127 t32358 t31868)
(.stop 95 t32358 t31869)))))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32359 t31842)
(.stop 191 t32360 t31842))
(.left true 358203125000000000000000000
(.stop 159 t32357 t31842)
(.stop 191 t32358 t31842)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 255 t32359 t31843)
(.stop 191 t32360 t31843))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32357 t31862)
(.stop 127 t32357 t31863))
(.right true 380957031250000000000000000
(.stop 127 t32358 t31862)
(.stop 95 t32358 t31863))))))
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32332 t31840)
(.left true 380957031250000000000000000
(.stop 159 t32363 t31840)
(.stop 159 t32364 t31840)))
(.left true 358203125000000000000000000
(.stop 159 t32330 t31840)
(.left true 380957031250000000000000000
(.stop 159 t32334 t31840)
(.stop 159 t32335 t31840))))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32332 t31868)
(.stop 127 t32332 t31869))
(.right true 380957031250000000000000000
(.stop 127 t32333 t31868)
(.stop 95 t32333 t31869)))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32330 t31868)
(.stop 127 t32330 t31869))
(.right true 380957031250000000000000000
(.stop 159 t32331 t31868)
(.stop 95 t32331 t31869)))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32332 t31842)
(.stop 191 t32333 t31842))
(.left true 358203125000000000000000000
(.stop 159 t32330 t31842)
(.stop 191 t32331 t31842)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32332 t31862)
(.stop 127 t32332 t31863))
(.right true 380957031250000000000000000
(.stop 127 t32333 t31862)
(.stop 127 t32333 t31863)))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t32330 t31862)
(.stop 127 t32330 t31863))
(.right true 380957031250000000000000000
(.stop 127 t32331 t31862)
(.stop 127 t32331 t31863)))))))
(.left false 937500000000000000000000000
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t32323 t31846)
(.stop 255 t32324 t31846))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32359 t31847)
(.stop 159 t32360 t31847))
(.left true 358203125000000000000000000
(.stop 191 t32357 t31847)
(.stop 159 t32358 t31847))))
(.right true 358203125000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32399 t31848)
(.stop 159 t32400 t31848))
(.left true 358203125000000000000000000
(.stop 255 t32399 t31849)
(.stop 191 t32400 t31849))))
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t32326 t31846)
(.stop 255 t32327 t31846))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 191 t32332 t31847)
(.stop 159 t32333 t31847))
(.left true 358203125000000000000000000
(.stop 191 t32330 t31847)
(.stop 159 t32331 t31847))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t32326 t31848)
(.stop 159 t32327 t31848))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32332 t31849)
(.stop 127 t32333 t31849))
(.left true 358203125000000000000000000
(.stop 159 t32330 t31849)
(.stop 127 t32331 t31849)))))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 281250000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t32340 t31840)
(.stop 127 t32341 t31840))
(.stop 127 t32338 t31841))
(.left false 906250000000000000000000000
(.stop 127 t32342 t31836)
(.stop 127 t32343 t31836)))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 159 t32338 t31842)
(.stop 127 t32338 t31843))
(.right true 358203125000000000000000000
(.stop 127 t32339 t31842)
(.stop 95 t32339 t31843))))
(.left true 562988281250000000000000000
(.right false 281250000000000000000000000
(.stop 95 t32344 t31836)
(.stop 95 t32344 t31837))
(.stop 95 t32345 t31765)))
(.left true 503828125000000000000000000
(.right false 281250000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t32348 t31840)
(.stop 127 t32349 t31840))
(.stop 127 t32392 t31841))
(.left false 968750000000000000000000000
(.stop 191 t32350 t31836)
(.right true 358203125000000000000000000
(.stop 127 t32351 t31840)
(.stop 95 t32351 t31841))))
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 191 t32392 t31842)
(.stop 127 t32392 t31843))
(.left false 968750000000000000000000000
(.stop 127 t32350 t31837)
(.stop 127 t32351 t31837))))
(.left true 562988281250000000000000000
(.right false 281250000000000000000000000
(.stop 127 t32393 t31836)
(.stop 127 t32393 t31837))
(.stop 95 t32356 t31765))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 343750000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32338 t31846)
(.stop 127 t32338 t31847))
(.stop 127 t32339 t31844))
(.left true 453769531250000000000000000
(.stop 159 t32338 t31845)
(.stop 127 t32339 t31845)))
(.right false 343750000000000000000000000
(.left true 453769531250000000000000000
(.right true 358203125000000000000000000
(.stop 127 t32392 t31846)
(.stop 127 t32392 t31847))
(.stop 127 t32402 t31844))
(.right true 358203125000000000000000000
(.stop 159 t32408 t31848)
(.stop 127 t32408 t31849))))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t32344 t31766)
(.stop 95 t32345 t31766))
(.left true 562988281250000000000000000
(.stop 127 t32393 t31766)
(.stop 95 t32356 t31766))))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.stop 95 t32325 t31872)
(.stop 127 t32325 t31873))
(.stop 95 t32325 t31867))
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.stop 127 t32401 t31872)
(.stop 159 t32401 t31873))
(.stop 95 t32401 t31867)))
(.left false 937500000000000000000000000
(.stop 63 t32325 t31770)
(.stop 95 t32401 t31770)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32383 t31769)
(.stop 63 t32407 t31769))
(.left true 503828125000000000000000000
(.stop 95 t32408 t31769)
(.stop 63 t32409 t31769)))
(.stop 95 t32599 t31770)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 343750000000000000000000000
(.stop 127 t32325 t31874)
(.stop 127 t32325 t31875))
(.stop 95 t32325 t31851))
(.right true 453769531250000000000000000
(.right false 343750000000000000000000000
(.stop 191 t32401 t31874)
(.stop 159 t32401 t31875))
(.stop 127 t32401 t31851)))
(.left false 937500000000000000000000000
(.stop 95 t32325 t31772)
(.stop 95 t32401 t31772)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32383 t31771)
(.stop 63 t32407 t31771))
(.left true 503828125000000000000000000
(.stop 95 t32408 t31771)
(.stop 63 t32409 t31771)))
(.stop 95 t32599 t31772))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 191 t32298 t31876)
(.stop 159 t32298 t31877))
(.right false 406250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32310 t31856)
(.stop 127 t32311 t31856))
(.stop 159 t32298 t31857)))
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 191 t32299 t31876)
(.stop 159 t32299 t31877))
(.right false 406250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32397 t31856)
(.stop 159 t32398 t31856))
(.stop 191 t32299 t31857))))
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t32298 t31858)
(.right false 468750000000000000000000000
(.stop 159 t32298 t32574)
(.stop 127 t32298 t32575)))
(.right true 358203125000000000000000000
(.stop 191 t32299 t31858)
(.right false 468750000000000000000000000
(.stop 159 t32299 t32574)
(.stop 159 t32299 t32575)))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.left true 453769531250000000000000000
(.stop 159 t32319 t31761)
(.stop 127 t32320 t31761))
(.right true 358203125000000000000000000
(.stop 159 t32301 t31854)
(.stop 127 t32301 t31855)))
(.left false 812500000000000000000000000
(.stop 159 t32300 t31762)
(.stop 159 t32301 t31762)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32304 t31761)
(.stop 127 t32305 t31761))
(.left false 812500000000000000000000000
(.stop 95 t32304 t31762)
(.stop 127 t32305 t31762)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 159 t32298 t31860)
(.stop 95 t32298 t31861))
(.right true 453769531250000000000000000
(.stop 319 t32299 t31860)
(.stop 95 t32299 t31861)))
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 159 t32298 t31878)
(.stop 95 t32298 t31879))
(.right true 453769531250000000000000000
(.stop 159 t32299 t31878)
(.stop 127 t32299 t31879))))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31852)
(.stop 95 t32299 t31852))
(.left false 812500000000000000000000000
(.stop 95 t32298 t31853)
(.stop 95 t32299 t31853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t32576 t31773)
(.stop 63 t32577 t31773))
(.left true 503828125000000000000000000
(.stop 127 t32576 t31774)
(.stop 95 t32577 t31774)))
(.right false 437500000000000000000000000
(.stop 95 t32578 t31852)
(.stop 95 t32578 t31853)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 191 t32325 t31876)
(.stop 159 t32325 t31877))
(.right false 406250000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t32399 t31856)
(.stop 159 t32400 t31856))
(.stop 191 t32325 t31857)))
(.right true 358203125000000000000000000
(.right false 406250000000000000000000000
(.stop 191 t32401 t31876)
(.stop 159 t32401 t31877))
(.right false 406250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t32326 t31856)
(.stop 159 t32327 t31856))
(.stop 191 t32401 t31857))))
(.left false 937500000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t32325 t31858)
(.right false 468750000000000000000000000
(.stop 159 t32325 t32574)
(.stop 159 t32325 t32575)))
(.right true 358203125000000000000000000
(.stop 159 t32401 t31858)
(.right false 468750000000000000000000000
(.stop 159 t32401 t32574)
(.stop 159 t32401 t32575)))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t32383 t31854)
(.stop 159 t32383 t31855))
(.right true 358203125000000000000000000
(.stop 191 t32408 t31854)
(.stop 159 t32408 t31855)))
(.left false 937500000000000000000000000
(.stop 159 t32383 t31762)
(.stop 159 t32408 t31762)))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32407 t31761)
(.stop 159 t32409 t31761))
(.left false 937500000000000000000000000
(.stop 127 t32407 t31762)
(.stop 127 t32409 t31762)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 406250000000000000000000000
(.stop 127 t32325 t32605)
(.stop 127 t32325 t32606))
(.stop 127 t32325 t31861))
(.right true 453769531250000000000000000
(.right false 406250000000000000000000000
(.stop 159 t32401 t32605)
(.stop 127 t32401 t32606))
(.stop 127 t32401 t31861)))
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 159 t32325 t31878)
(.stop 127 t32325 t31879))
(.right true 453769531250000000000000000
(.stop 191 t32401 t31878)
(.stop 127 t32401 t31879))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32325 t31852)
(.stop 95 t32401 t31852))
(.left false 937500000000000000000000000
(.stop 127 t32325 t31853)
(.stop 127 t32401 t31853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t32383 t31773)
(.stop 63 t32407 t31773))
(.left true 503828125000000000000000000
(.stop 95 t32408 t31773)
(.stop 63 t32409 t31773)))
(.left true 503828125000000000000000000
(.stop 159 t32435 t31774)
(.stop 95 t32436 t31774)))
(.right false 437500000000000000000000000
(.stop 95 t32599 t31852)
(.stop 127 t32599 t31853)))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32427 t31777)
(.stop 47 t32578 t31777))
(.stop 47 t32597 t31778))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32430 t31777)
(.stop 47 t32599 t31777))
(.stop 47 t32598 t31778)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32427 t31779)
(.stop 47 t32578 t31779))
(.stop 47 t32597 t31780))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 191 t32430 t31779)
(.stop 63 t32599 t31779))
(.stop 47 t32598 t31780))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t32597 t31782)
(.stop 31 t32598 t31782))
(.left false 875000000000000000000000000
(.stop 47 t32597 t31783)
(.stop 47 t32598 t31783)))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31757)
(.right false 312500000000000000000000000
(.stop 63 t32413 t31765)
(.stop 95 t32413 t31766)))
(.stop 63 t32444 t31758))
(.right true 412812500000000000000000000
(.stop 63 t32414 t31757)
(.stop 47 t32414 t31758)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31759)
(.stop 95 t32413 t31759))
(.stop 63 t32444 t31760))
(.right true 412812500000000000000000000
(.stop 63 t32414 t31759)
(.stop 47 t32414 t31760))))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32417 t32474)
(.stop 31 t32418 t32474))
(.left true 1231953125000000000000000000
(.stop 47 t32417 t32475)
(.stop 31 t32418 t32475))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t32419 t31765)
(.stop 95 t32419 t31766))
(.right false 312500000000000000000000000
(.stop 95 t32424 t31765)
(.stop 95 t32424 t31766)))
(.left false 937500000000000000000000000
(.stop 63 t32419 t31758)
(.stop 63 t32424 t31758)))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t32422 t31757)
(.stop 63 t32423 t31757))
(.stop 47 t32441 t31758)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32419 t31759)
(.stop 127 t32424 t31759))
(.stop 95 t32600 t31760))
(.right true 412812500000000000000000000
(.stop 95 t32441 t31759)
(.stop 47 t32441 t31760))))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 63 t32425 t32474)
(.stop 31 t32426 t32474))
(.left true 1231953125000000000000000000
(.stop 63 t32425 t32475)
(.stop 31 t32426 t32475)))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t32601 t32477)
(.stop 23 t32602 t32477))
(.stop 31 t32607 t32479))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t32603 t31775)
(.stop 47 t32603 t31776))
(.stop 23 t32603 t32479))
(.right true 995312500000000000000000000
(.stop 23 t32604 t32477)
(.stop 23 t32604 t32479))))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32570 t31884)
(.stop 23 t32608 t31884))
(.left true 631250000000000000000000000
(.stop 23 t32570 t31885)
(.stop 15 t32608 t31885)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32570 t31886)
(.stop 23 t32608 t31886))
(.left true 631250000000000000000000000
(.stop 23 t32570 t31887)
(.stop 15 t32608 t31887))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t32609 t31884)
(.stop 23 t32609 t31885))
(.right true 2160312500000000000000000000
(.stop 31 t32610 t31884)
(.stop 23 t32610 t31885)))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t32609 t31886)
(.stop 23 t32609 t31887))
(.right true 2160312500000000000000000000
(.stop 31 t32610 t31886)
(.stop 23 t32610 t31887)))))
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t32611 t31888)
(.stop 15 t32611 t31889))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32570 t31891)
(.stop 15 t32608 t31891))
(.stop 23 t32611 t31892)))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32609 t31888)
(.stop 15 t32610 t31888))
(.left true 631250000000000000000000000
(.stop 15 t32609 t31889)
(.stop 11 t32610 t31889)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32609 t31891)
(.stop 15 t32610 t31891))
(.left true 631250000000000000000000000
(.stop 15 t32609 t31892)
(.stop 11 t32610 t31892)))))))
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32447 t32472)
(.stop 23 t32447 t32473))
(.right true 631250000000000000000000000
(.stop 23 t32448 t32472)
(.stop 23 t32448 t32473)))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32447 t32476)
(.stop 23 t32448 t32476))
(.stop 23 t32612 t32485)))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t32449 t32492)
(.stop 23 t32449 t32493))
(.right false 250000000000000000000000000
(.stop 23 t32450 t32492)
(.right true 631250000000000000000000000
(.stop 23 t32450 t32476)
(.stop 15 t32450 t32485)))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t32454 t32492)
(.stop 15 t32454 t32493))
(.right false 250000000000000000000000000
(.stop 23 t32455 t32492)
(.stop 23 t32455 t32493)))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t32456 t32492)
(.stop 15 t32456 t32493))
(.right false 250000000000000000000000000
(.stop 15 t32457 t32492)
(.stop 15 t32457 t32493)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t32613 t32498)
(.stop 23 t32613 t32499))
(.right false 250000000000000000000000000
(.stop 15 t32613 t32502)
(.stop 15 t32613 t32505)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t32452 t32504)
(.stop 15 t32453 t32504))
(.right false 250000000000000000000000000
(.stop 15 t32614 t32502)
(.left true 3907812500000000000000000000
(.stop 11 t32452 t32505)
(.stop 11 t32453 t32505))))))
(.left true 2961250000000000000000000000
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t32458 t32472)
(.stop 23 t32458 t32473))
(.right true 631250000000000000000000000
(.stop 31 t32458 t32476)
(.stop 23 t32458 t32485)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32459 t32472)
(.stop 15 t32459 t32473))
(.right true 631250000000000000000000000
(.stop 23 t32459 t32476)
(.stop 15 t32459 t32485))))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t32460 t32472)
(.stop 23 t32461 t32472))
(.stop 23 t32615 t32473))
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t32460 t32476)
(.stop 23 t32461 t32476))
(.stop 23 t32615 t32485)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32462 t32472)
(.stop 15 t32462 t32473))
(.right true 631250000000000000000000000
(.stop 23 t32462 t32476)
(.stop 15 t32462 t32485)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t32616 t32498)
(.stop 15 t32616 t32499))
(.right false 250000000000000000000000000
(.stop 23 t32617 t32498)
(.stop 31 t32617 t32499)))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t32616 t32502)
(.stop 15 t32617 t32502))
(.left false 875000000000000000000000000
(.stop 15 t32616 t32505)
(.stop 15 t32617 t32505)))))
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t32463 t32492)
(.right true 631250000000000000000000000
(.stop 15 t32463 t32476)
(.stop 11 t32463 t32485)))
(.left true 4435703125000000000000000000
(.stop 23 t32618 t32495)
(.stop 23 t32619 t32495)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 15 t32620 t32492)
(.stop 15 t32621 t32492))
(.left true 3416328125000000000000000000
(.stop 23 t32620 t32493)
(.stop 15 t32621 t32493)))
(.left true 4435703125000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t32467 t32492)
(.stop 15 t32467 t32493))
(.right false 250000000000000000000000000
(.stop 15 t32468 t32492)
(.stop 15 t32468 t32493)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t32463 t32504)
(.stop 11 t32464 t32504))
(.left true 3907812500000000000000000000
(.stop 15 t32465 t32504)
(.right false 250000000000000000000000000
(.stop 11 t32466 t32498)
(.stop 11 t32466 t32499))))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t32622 t32502)
(.left true 3907812500000000000000000000
(.stop 11 t32463 t32505)
(.stop 7 t32464 t32505)))
(.right false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t32465 t32502)
(.stop 7 t32466 t32502))
(.left true 3907812500000000000000000000
(.stop 11 t32465 t32505)
(.stop 11 t32466 t32505)))))))))
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.stop 255 t32259 t31896)
(.stop 255 t32259 t31897))
(.right false 562500000000000000000000000
(.stop 255 t32260 t31896)
(.stop 191 t32260 t31897)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t32259 t31898)
(.stop 127 t32260 t31898))
(.left false 562500000000000000000000000
(.stop 127 t32259 t31899)
(.stop 127 t32260 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t32256 t31900)
(.stop 127 t32256 t31901))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32261 t31896)
(.stop 127 t32261 t31897))
(.right false 562500000000000000000000000
(.stop 127 t32262 t31896)
(.stop 127 t32262 t31897)))
(.left false 562500000000000000000000000
(.stop 95 t32263 t31893)
(.stop 127 t32264 t31893)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t31894)
(.stop 95 t32262 t31894))
(.stop 63 t32257 t31895))
(.stop 95 t32258 t32507))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.stop 191 t32259 t31902)
(.stop 191 t32259 t31903))
(.right false 687500000000000000000000000
(.stop 159 t32260 t31902)
(.stop 159 t32260 t31903)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t32259 t31904)
(.stop 127 t32260 t31904))
(.left false 562500000000000000000000000
(.stop 127 t32259 t31905)
(.stop 127 t32260 t31905)))
(.right false 687500000000000000000000000
(.stop 159 t32256 t31906)
(.left false 562500000000000000000000000
(.stop 95 t32259 t31907)
(.stop 95 t32260 t31907)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t32261 t31902)
(.stop 159 t32261 t31903))
(.right false 687500000000000000000000000
(.stop 127 t32262 t31902)
(.stop 127 t32262 t31903)))
(.left false 562500000000000000000000000
(.stop 127 t32263 t31928)
(.stop 159 t32264 t31928)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32261 t32508)
(.stop 95 t32262 t32508))
(.stop 95 t32257 t31927))
(.right true 503828125000000000000000000
(.stop 95 t32258 t32508)
(.stop 47 t32258 t31927))))))
(.right false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t32265 t31896)
(.stop 191 t32266 t31896))
(.left false 687500000000000000000000000
(.stop 159 t32265 t31897)
(.stop 159 t32266 t31897)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32267 t31896)
(.stop 127 t32267 t31897))
(.right false 562500000000000000000000000
(.stop 127 t32268 t31896)
(.stop 127 t32268 t31897)))
(.left false 687500000000000000000000000
(.stop 159 t32269 t31893)
(.right false 562500000000000000000000000
(.stop 95 t32270 t31896)
(.stop 95 t32270 t31897)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t32265 t31898)
(.stop 159 t32266 t31898))
(.left false 687500000000000000000000000
(.stop 127 t32265 t31899)
(.stop 127 t32266 t31899)))
(.right false 562500000000000000000000000
(.stop 127 t32291 t31900)
(.stop 159 t32291 t31901)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32566 t31898)
(.stop 95 t32566 t31899))
(.stop 95 t32290 t31894))
(.left true 503828125000000000000000000
(.stop 95 t32566 t31895)
(.stop 47 t32290 t31895)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t32265 t31902)
(.stop 127 t32265 t31903))
(.right false 687500000000000000000000000
(.stop 127 t32266 t31902)
(.stop 127 t32266 t31903)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32265 t31904)
(.stop 127 t32266 t31904))
(.stop 255 t32291 t31905))
(.right false 687500000000000000000000000
(.stop 159 t32291 t31906)
(.stop 159 t32291 t31907))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t32267 t31902)
(.stop 127 t32267 t31903))
(.stop 255 t32268 t31928))
(.left false 687500000000000000000000000
(.stop 159 t32269 t31928)
(.stop 159 t32270 t31928)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t32267 t32508)
(.stop 127 t32268 t32508))
(.stop 95 t32566 t31927))
(.right true 503828125000000000000000000
(.stop 95 t32290 t32508)
(.stop 63 t32290 t31927)))))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32256 t31915)
(.stop 47 t32565 t31915))
(.stop 47 t32568 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32291 t31915)
(.stop 47 t32567 t31915))
(.stop 47 t32569 t31916)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t32256 t31917)
(.stop 63 t32565 t31917))
(.stop 63 t32568 t31918))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32291 t31917)
(.stop 63 t32567 t31917))
(.stop 63 t32569 t31918))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32568 t31921)
(.stop 47 t32569 t31921))
(.left false 625000000000000000000000000
(.stop 47 t32568 t31922)
(.stop 47 t32569 t31922)))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t32278 t31893)
(.stop 47 t32278 t32507))
(.stop 47 t32279 t32510))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t32278 t31928)
(.stop 47 t32278 t32509))
(.stop 47 t32279 t32511)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t32280 t31893)
(.stop 63 t32280 t32507))
(.stop 63 t32281 t32510))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t32280 t31928)
(.stop 63 t32280 t32509))
(.stop 63 t32281 t32511))))
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32284 t32510)
(.stop 47 t32284 t32511))
(.right false 625000000000000000000000000
(.stop 47 t32285 t32510)
(.stop 47 t32285 t32511))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32571 t32515)
(.right false 625000000000000000000000000
(.stop 31 t32572 t32513)
(.stop 31 t32572 t32514)))
(.stop 31 t32573 t32623))
(.right true 995312500000000000000000000
(.stop 31 t32624 t32515)
(.stop 23 t32624 t32623)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 255 t32259 t31935)
(.stop 255 t32259 t31936))
(.right false 812500000000000000000000000
(.stop 159 t32260 t31935)
(.stop 159 t32260 t31936)))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32259 t31937)
(.stop 127 t32259 t31938))
(.right false 812500000000000000000000000
(.stop 127 t32260 t31937)
(.stop 127 t32260 t31938)))
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32259 t31941)
(.stop 95 t32260 t31941))
(.left false 562500000000000000000000000
(.stop 127 t32259 t31942)
(.stop 95 t32260 t31942)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 191 t32261 t31935)
(.stop 191 t32261 t31936))
(.right false 812500000000000000000000000
(.stop 127 t32262 t31935)
(.stop 127 t32262 t31936)))
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32263 t31935)
(.stop 95 t32263 t31936))
(.right false 812500000000000000000000000
(.stop 95 t32264 t31935)
(.stop 127 t32264 t31936))))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t32261 t32518)
(.stop 127 t32262 t32518))
(.stop 95 t32257 t32519))
(.right true 503828125000000000000000000
(.stop 95 t32258 t32518)
(.stop 63 t32258 t32519)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 255 t32259 t31962)
(.stop 255 t32259 t32038))
(.right false 937500000000000000000000000
(.stop 159 t32260 t31962)
(.stop 159 t32260 t32038)))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32259 t32020)
(.stop 127 t32259 t32045))
(.stop 159 t32260 t32072))
(.right false 937500000000000000000000000
(.stop 191 t32256 t32044)
(.stop 191 t32256 t32046))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 255 t32261 t31962)
(.stop 191 t32261 t32038))
(.right false 937500000000000000000000000
(.stop 127 t32262 t31962)
(.stop 127 t32262 t32038)))
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t32263 t31962)
(.stop 127 t32263 t32038))
(.right false 937500000000000000000000000
(.stop 127 t32264 t31962)
(.stop 127 t32264 t32038))))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t32261 t32072)
(.stop 127 t32262 t32072))
(.stop 127 t32257 t32073))
(.left false 562500000000000000000000000
(.stop 95 t32263 t32541)
(.stop 95 t32264 t32541))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32265 t31935)
(.stop 127 t32265 t31936))
(.stop 159 t32266 t32064))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t32291 t31937)
(.stop 159 t32291 t31938))
(.right false 812500000000000000000000000
(.stop 127 t32291 t31941)
(.stop 127 t32291 t31942))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t32267 t32064)
(.stop 159 t32268 t32064))
(.left false 687500000000000000000000000
(.stop 159 t32269 t32064)
(.stop 127 t32270 t32064)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 191 t32566 t32518)
(.stop 95 t32566 t32519))
(.right true 503828125000000000000000000
(.stop 95 t32290 t32518)
(.stop 63 t32290 t32519)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t32265 t32067)
(.stop 159 t32266 t32067))
(.right true 503828125000000000000000000
(.stop 255 t32291 t32072)
(.right false 937500000000000000000000000
(.stop 127 t32291 t32044)
(.stop 127 t32291 t32046))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t32267 t32067)
(.stop 159 t32268 t32067))
(.left false 687500000000000000000000000
(.stop 255 t32269 t32067)
(.stop 127 t32270 t32067)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 159 t32566 t32072)
(.stop 95 t32566 t32073))
(.right true 503828125000000000000000000
(.stop 95 t32290 t32072)
(.stop 63 t32290 t32073)))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32256 t32049)
(.stop 95 t32256 t32050))
(.stop 63 t32565 t32081))
(.left true 412812500000000000000000000
(.stop 63 t32256 t32051)
(.stop 47 t32565 t32051)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32291 t32049)
(.stop 95 t32291 t32050))
(.stop 63 t32567 t32081))
(.left true 412812500000000000000000000
(.stop 63 t32291 t32051)
(.stop 47 t32567 t32051))))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32568 t32054)
(.stop 31 t32568 t32055))
(.right true 1231953125000000000000000000
(.stop 47 t32569 t32054)
(.stop 31 t32569 t32055))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32256 t32056)
(.stop 95 t32256 t32061))
(.stop 95 t32565 t32542))
(.left true 412812500000000000000000000
(.stop 95 t32256 t32078)
(.stop 47 t32565 t32078)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32291 t32056)
(.stop 95 t32291 t32061))
(.stop 95 t32567 t32542))
(.left true 412812500000000000000000000
(.stop 95 t32291 t32078)
(.stop 47 t32567 t32078))))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32568 t32062)
(.stop 31 t32568 t32063))
(.right true 1231953125000000000000000000
(.stop 47 t32569 t32062)
(.stop 31 t32569 t32063))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t32278 t32064)
(.stop 63 t32278 t32520))
(.stop 63 t32279 t32539))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t32294 t32067)
(.stop 95 t32295 t32067))
(.stop 63 t32278 t32541))
(.stop 63 t32279 t32540)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t32280 t32064)
(.stop 63 t32280 t32520))
(.stop 95 t32281 t32539))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t32282 t32067)
(.stop 95 t32283 t32067))
(.stop 63 t32280 t32541))
(.stop 95 t32281 t32540))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32284 t32539)
(.stop 47 t32284 t32540))
(.right false 875000000000000000000000000
(.stop 63 t32285 t32539)
(.stop 63 t32285 t32540))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t32571 t32543)
(.stop 47 t32572 t32543))
(.stop 23 t32573 t32544))
(.right true 995312500000000000000000000
(.stop 23 t32624 t32543)
(.stop 15 t32624 t32544)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32571 t32545)
(.stop 47 t32572 t32545))
(.stop 31 t32573 t32546))
(.right true 995312500000000000000000000
(.stop 23 t32624 t32545)
(.stop 23 t32624 t32546)))))))
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t32298 t31896)
(.stop 255 t32299 t31896))
(.left false 812500000000000000000000000
(.stop 159 t32298 t31897)
(.stop 159 t32299 t31897)))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32300 t31896)
(.stop 127 t32301 t31896))
(.left false 812500000000000000000000000
(.stop 127 t32300 t31897)
(.stop 127 t32301 t31897)))
(.left false 812500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t32304 t31896)
(.stop 95 t32304 t31897))
(.right false 562500000000000000000000000
(.stop 127 t32305 t31896)
(.stop 95 t32305 t31897)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t32298 t31898)
(.stop 191 t32299 t31898))
(.left false 812500000000000000000000000
(.stop 127 t32298 t31899)
(.stop 127 t32299 t31899)))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32298 t31900)
(.stop 95 t32299 t31900))
(.left false 812500000000000000000000000
(.stop 95 t32298 t31901)
(.stop 127 t32299 t31901))))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32576 t31898)
(.stop 127 t32576 t31899))
(.stop 95 t32577 t31894))
(.left true 503828125000000000000000000
(.stop 95 t32576 t31895)
(.stop 63 t32577 t31895)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t32325 t31896)
(.stop 255 t32401 t31896))
(.left false 937500000000000000000000000
(.stop 159 t32325 t31897)
(.stop 159 t32401 t31897)))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32383 t31896)
(.stop 127 t32408 t31896))
(.stop 159 t32435 t31897))
(.left false 937500000000000000000000000
(.stop 191 t32407 t31893)
(.stop 191 t32409 t31893))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t32325 t31898)
(.stop 191 t32401 t31898))
(.left false 937500000000000000000000000
(.stop 127 t32325 t31899)
(.stop 127 t32401 t31899)))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t32325 t31900)
(.stop 127 t32401 t31900))
(.left false 937500000000000000000000000
(.stop 127 t32325 t31901)
(.stop 127 t32401 t31901))))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t32435 t31898)
(.stop 127 t32435 t31899))
(.stop 127 t32436 t31894))
(.right false 562500000000000000000000000
(.stop 95 t32599 t31900)
(.stop 95 t32599 t31901))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32298 t31902)
(.stop 127 t32299 t31902))
(.stop 159 t32427 t31903))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t32300 t31928)
(.stop 159 t32301 t31928))
(.left false 812500000000000000000000000
(.stop 127 t32304 t31928)
(.stop 127 t32305 t31928))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 191 t32427 t31904)
(.stop 159 t32427 t31905))
(.right false 687500000000000000000000000
(.stop 159 t32427 t31906)
(.stop 127 t32427 t31907)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 191 t32576 t32508)
(.stop 95 t32577 t32508))
(.left true 503828125000000000000000000
(.stop 95 t32576 t31927)
(.stop 63 t32577 t31927)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 255 t32430 t31902)
(.stop 159 t32430 t31903))
(.left true 503828125000000000000000000
(.stop 255 t32435 t31928)
(.left false 937500000000000000000000000
(.stop 127 t32407 t31928)
(.stop 127 t32409 t31928))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 255 t32430 t31904)
(.stop 159 t32430 t31905))
(.right false 687500000000000000000000000
(.stop 255 t32430 t31906)
(.stop 127 t32430 t31907)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 159 t32435 t32508)
(.stop 95 t32436 t32508))
(.left true 503828125000000000000000000
(.stop 95 t32435 t31927)
(.stop 63 t32436 t31927)))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31893)
(.stop 95 t32413 t31893))
(.stop 63 t32444 t32507))
(.right true 412812500000000000000000000
(.stop 63 t32414 t31893)
(.stop 47 t32414 t32507)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t31928)
(.stop 95 t32413 t31928))
(.stop 63 t32444 t32509))
(.right true 412812500000000000000000000
(.stop 63 t32414 t31928)
(.stop 47 t32414 t32509))))
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32417 t32510)
(.stop 31 t32418 t32510))
(.left true 1231953125000000000000000000
(.stop 47 t32417 t32511)
(.stop 31 t32418 t32511))))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32419 t31893)
(.stop 95 t32424 t31893))
(.stop 95 t32600 t32507))
(.right true 412812500000000000000000000
(.stop 95 t32441 t31893)
(.stop 47 t32441 t32507)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t32419 t31928)
(.stop 95 t32424 t31928))
(.stop 95 t32600 t32509))
(.right true 412812500000000000000000000
(.stop 95 t32441 t31928)
(.stop 47 t32441 t32509))))
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32425 t32510)
(.stop 31 t32426 t32510))
(.left true 1231953125000000000000000000
(.stop 47 t32425 t32511)
(.stop 31 t32426 t32511))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32427 t31915)
(.stop 63 t32578 t31915))
(.stop 63 t32597 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t32430 t31931)
(.stop 95 t32430 t31932))
(.stop 63 t32599 t31915))
(.stop 63 t32598 t31916)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t32427 t31917)
(.stop 63 t32578 t31917))
(.stop 95 t32597 t31918))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t32430 t31919)
(.stop 95 t32430 t31920))
(.stop 63 t32599 t31917))
(.stop 95 t32598 t31918))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t32597 t31921)
(.stop 47 t32598 t31921))
(.left false 875000000000000000000000000
(.stop 63 t32597 t31922)
(.stop 63 t32598 t31922))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t32601 t32513)
(.stop 47 t32601 t32514))
(.stop 23 t32602 t32515))
(.left true 995312500000000000000000000
(.stop 23 t32601 t32623)
(.stop 15 t32602 t32623)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32603 t32513)
(.stop 47 t32603 t32514))
(.stop 31 t32604 t32515))
(.left true 995312500000000000000000000
(.stop 23 t32603 t32623)
(.stop 23 t32604 t32623))))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 255 t32427 t32064)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32427 t31937)
(.stop 127 t32427 t31938))
(.right false 812500000000000000000000000
(.stop 127 t32427 t31941)
(.stop 127 t32427 t31942))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32300 t32064)
(.stop 127 t32301 t32064))
(.left false 812500000000000000000000000
(.stop 127 t32304 t32064)
(.stop 127 t32305 t32064)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t32576 t32518)
(.stop 95 t32576 t32519))
(.right true 503828125000000000000000000
(.stop 95 t32577 t32518)
(.stop 63 t32577 t32519)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t32427 t32067)
(.right true 503828125000000000000000000
(.stop 159 t32427 t32072)
(.stop 159 t32427 t32073)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t32300 t32067)
(.stop 127 t32301 t32067))
(.left false 812500000000000000000000000
(.stop 127 t32304 t32067)
(.stop 127 t32305 t32067)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t32576 t32072)
(.stop 95 t32576 t32073))
(.right true 503828125000000000000000000
(.stop 95 t32577 t32072)
(.stop 63 t32577 t32073))))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t32430 t32064)
(.left true 503828125000000000000000000
(.stop 159 t32435 t32064)
(.stop 159 t32436 t32064)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t32430 t31937)
(.stop 127 t32430 t31938))
(.right false 812500000000000000000000000
(.stop 127 t32430 t31941)
(.stop 127 t32430 t31942)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t32435 t32518)
(.stop 95 t32436 t32518))
(.left true 503828125000000000000000000
(.stop 95 t32435 t32519)
(.stop 63 t32436 t32519)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t32430 t32067)
(.right true 503828125000000000000000000
(.stop 127 t32430 t32072)
(.stop 127 t32430 t32073)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t32435 t32067)
(.stop 127 t32436 t32067))
(.left true 503828125000000000000000000
(.stop 159 t32435 t32541)
(.stop 127 t32436 t32541))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32427 t32049)
(.stop 95 t32427 t32050))
(.stop 63 t32578 t32081))
(.left true 412812500000000000000000000
(.stop 63 t32427 t32051)
(.stop 47 t32578 t32051)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t32430 t32049)
(.stop 95 t32430 t32050))
(.stop 95 t32599 t32081))
(.left true 412812500000000000000000000
(.stop 63 t32430 t32051)
(.stop 47 t32599 t32051))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t32427 t32542)
(.stop 95 t32578 t32542))
(.left true 412812500000000000000000000
(.stop 95 t32427 t32078)
(.stop 47 t32578 t32078)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t32430 t32542)
(.stop 95 t32599 t32542))
(.left true 412812500000000000000000000
(.stop 63 t32430 t32078)
(.stop 47 t32599 t32078)))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32597 t32054)
(.stop 31 t32597 t32055))
(.right true 1231953125000000000000000000
(.stop 47 t32598 t32054)
(.stop 31 t32598 t32055)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32597 t32062)
(.stop 31 t32597 t32063))
(.right true 1231953125000000000000000000
(.stop 47 t32598 t32062)
(.stop 31 t32598 t32063))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t32064)
(.stop 95 t32413 t32064))
(.stop 63 t32444 t32520))
(.right true 412812500000000000000000000
(.stop 63 t32414 t32064)
(.stop 47 t32414 t32520)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t32412 t32067)
(.stop 95 t32413 t32067))
(.stop 95 t32444 t32541))
(.right true 412812500000000000000000000
(.stop 63 t32414 t32067)
(.stop 47 t32414 t32541))))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t32600 t32064)
(.stop 95 t32600 t32520))
(.right true 412812500000000000000000000
(.stop 95 t32441 t32064)
(.stop 47 t32441 t32520)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t32600 t32067)
(.stop 95 t32600 t32541))
(.right true 412812500000000000000000000
(.stop 63 t32441 t32067)
(.stop 47 t32441 t32541)))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32417 t32539)
(.stop 31 t32418 t32539))
(.left true 1231953125000000000000000000
(.stop 47 t32417 t32540)
(.stop 31 t32418 t32540)))
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32425 t32539)
(.stop 31 t32426 t32539))
(.left true 1231953125000000000000000000
(.stop 47 t32425 t32540)
(.stop 31 t32426 t32540)))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32601 t32543)
(.stop 23 t32601 t32544))
(.stop 31 t32602 t32549))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t32601 t32545)
(.stop 23 t32602 t32545))
(.stop 31 t32607 t32546)))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32603 t32543)
(.stop 23 t32603 t32544))
(.stop 31 t32604 t32549))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32603 t32545)
(.stop 23 t32603 t32546))
(.stop 47 t32604 t32625))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t32570 t32084)
(.stop 23 t32570 t32085))
(.stop 23 t32608 t32554))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32570 t32086)
(.stop 15 t32608 t32086))
(.left true 631250000000000000000000000
(.stop 15 t32570 t32087)
(.stop 15 t32608 t32087))))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t32609 t32084)
(.stop 31 t32609 t32085))
(.left false 875000000000000000000000000
(.stop 23 t32607 t32554)
(.stop 23 t32626 t32554)))
(.left true 631250000000000000000000000
(.stop 23 t32609 t32088)
(.stop 23 t32610 t32088))))
(.left false 750000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t32611 t32091)
(.stop 23 t32611 t32092))
(.right false 625000000000000000000000000
(.stop 15 t32611 t32093)
(.stop 23 t32611 t32094)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32609 t32089)
(.stop 15 t32610 t32089))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t32609 t32093)
(.stop 11 t32610 t32093))
(.left true 631250000000000000000000000
(.stop 11 t32609 t32094)
(.stop 11 t32610 t32094))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t32570 t32095)
(.stop 23 t32608 t32095))
(.left true 631250000000000000000000000
(.stop 23 t32570 t32096)
(.stop 15 t32608 t32096)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 47 t32570 t32557)
(.stop 23 t32608 t32557))
(.left true 631250000000000000000000000
(.stop 23 t32570 t32099)
(.stop 15 t32608 t32099))))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t32609 t32095)
(.stop 31 t32610 t32095))
(.left true 631250000000000000000000000
(.stop 23 t32609 t32096)
(.stop 15 t32610 t32096)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t32609 t32097)
(.stop 23 t32609 t32098))
(.left false 875000000000000000000000000
(.stop 23 t32607 t32557)
(.stop 23 t32626 t32557)))
(.left true 631250000000000000000000000
(.stop 23 t32609 t32099)
(.stop 23 t32610 t32099)))))
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32570 t32100)
(.stop 11 t32608 t32100))
(.left true 631250000000000000000000000
(.stop 11 t32570 t32101)
(.stop 11 t32608 t32101)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32570 t32102)
(.stop 15 t32608 t32102))
(.right true 4435703125000000000000000000
(.stop 23 t32611 t32104)
(.left true 631250000000000000000000000
(.stop 11 t32570 t32105)
(.stop 11 t32608 t32105)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32609 t32100)
(.stop 15 t32610 t32100))
(.left true 631250000000000000000000000
(.stop 11 t32609 t32101)
(.stop 11 t32610 t32101)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32609 t32102)
(.stop 15 t32610 t32102))
(.left true 631250000000000000000000000
(.stop 15 t32609 t32103)
(.right true 4435703125000000000000000000
(.stop 11 t32610 t32104)
(.stop 11 t32610 t32105)))))))))
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32447 t32512)
(.stop 23 t32448 t32512))
(.stop 23 t32612 t32550))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32449 t32512)
(.stop 15 t32449 t32550))
(.right true 631250000000000000000000000
(.stop 15 t32450 t32512)
(.stop 15 t32450 t32550))))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32447 t32551)
(.stop 31 t32448 t32551))
(.right false 875000000000000000000000000
(.stop 23 t32612 t32549)
(.stop 23 t32612 t32625)))
(.right true 631250000000000000000000000
(.stop 23 t32451 t32551)
(.stop 23 t32451 t32552))))
(.right false 750000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32454 t32553)
(.stop 23 t32455 t32553))
(.left false 625000000000000000000000000
(.stop 15 t32456 t32553)
(.stop 23 t32457 t32553)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32452 t32551)
(.stop 15 t32452 t32552))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t32456 t32551)
(.stop 11 t32456 t32552))
(.right true 631250000000000000000000000
(.stop 11 t32457 t32551)
(.stop 11 t32457 t32552))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t32458 t32512)
(.stop 23 t32458 t32550))
(.right true 631250000000000000000000000
(.stop 23 t32459 t32512)
(.stop 15 t32459 t32550)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 47 t32615 t32512)
(.stop 23 t32615 t32550))
(.right true 631250000000000000000000000
(.stop 23 t32462 t32512)
(.stop 15 t32462 t32550))))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t32458 t32551)
(.stop 31 t32458 t32552))
(.right true 631250000000000000000000000
(.stop 23 t32459 t32551)
(.stop 15 t32459 t32552)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t32460 t32551)
(.stop 23 t32461 t32551))
(.right false 875000000000000000000000000
(.stop 23 t32615 t32549)
(.stop 23 t32615 t32625)))
(.right true 631250000000000000000000000
(.stop 23 t32462 t32551)
(.stop 23 t32462 t32552)))))
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32463 t32512)
(.stop 11 t32463 t32550))
(.right true 631250000000000000000000000
(.stop 11 t32464 t32512)
(.stop 11 t32464 t32550)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32465 t32512)
(.stop 15 t32465 t32550))
(.left true 4435703125000000000000000000
(.stop 23 t32467 t32553)
(.right true 631250000000000000000000000
(.stop 11 t32468 t32512)
(.stop 11 t32468 t32550)))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32463 t32551)
(.stop 15 t32463 t32552))
(.right true 631250000000000000000000000
(.stop 11 t32464 t32551)
(.stop 11 t32464 t32552)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t32465 t32551)
(.stop 15 t32465 t32552))
(.right true 631250000000000000000000000
(.stop 15 t32466 t32551)
(.left true 4435703125000000000000000000
(.stop 11 t32467 t32552)
(.stop 11 t32468 t32552))))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t32612 t32555)
(.stop 11 t32451 t32555))
(.right true 3907812500000000000000000000
(.stop 11 t32613 t32089)
(.stop 11 t32613 t32090)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t32452 t32555)
(.stop 11 t32453 t32555))
(.left true 3907812500000000000000000000
(.stop 11 t32452 t32556)
(.stop 11 t32453 t32556))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 15 t32613 t32095)
(.stop 11 t32613 t32096))
(.right true 2160312500000000000000000000
(.stop 15 t32613 t32557)
(.stop 11 t32613 t32099)))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t32452 t32558)
(.stop 11 t32452 t32559))
(.right false 875000000000000000000000000
(.stop 11 t32453 t32558)
(.stop 11 t32453 t32559))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t32613 t32100)
(.stop 11 t32613 t32101))
(.right true 3907812500000000000000000000
(.stop 11 t32613 t32102)
(.stop 11 t32613 t32103)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t32614 t32100)
(.stop 11 t32614 t32101))
(.right true 3907812500000000000000000000
(.stop 11 t32614 t32102)
(.stop 11 t32614 t32103))))))
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t32458 t32555)
(.stop 11 t32459 t32555))
(.left true 2160312500000000000000000000
(.stop 15 t32615 t32555)
(.stop 11 t32462 t32555)))
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t32616 t32089)
(.stop 11 t32617 t32089))
(.left false 875000000000000000000000000
(.stop 11 t32616 t32090)
(.stop 11 t32617 t32090))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t32463 t32555)
(.stop 11 t32464 t32555))
(.left true 3907812500000000000000000000
(.stop 11 t32465 t32555)
(.stop 11 t32466 t32555)))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t32463 t32556)
(.stop 11 t32464 t32556))
(.left true 3907812500000000000000000000
(.stop 11 t32465 t32556)
(.stop 11 t32466 t32556)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 23 t32616 t32558)
(.right true 2160312500000000000000000000
(.stop 11 t32616 t32557)
(.stop 11 t32616 t32099)))
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t32615 t32558)
(.stop 11 t32462 t32558))
(.left true 2160312500000000000000000000
(.stop 11 t32615 t32559)
(.stop 11 t32462 t32559))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t32627 t32100)
(.stop 15 t32627 t32101))
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t32616 t32102)
(.stop 11 t32617 t32102))
(.left false 875000000000000000000000000
(.stop 11 t32616 t32103)
(.stop 11 t32617 t32103)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t32463 t32628)
(.stop 15 t32464 t32628))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t32465 t32558)
(.stop 11 t32465 t32559))
(.right false 875000000000000000000000000
(.stop 11 t32466 t32558)
(.stop 11 t32466 t32559))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t32463 t32564)
(.stop 7 t32464 t32564))
(.right true 3907812500000000000000000000
(.stop 7 t32622 t32102)
(.stop 7 t32622 t32103)))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t32465 t32564)
(.stop 7 t32466 t32564))
(.left true 3907812500000000000000000000
(.stop 11 t32465 t32629)
(.right true 3907812500000000000000000000
(.stop 7 t32466 t32102)
(.stop 7 t32466 t32103)))))))))))))

theorem tree00_ok : Route.test 92 359 62070428353716 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R062
