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
import Subthree.Sides.Part415
import Subthree.Sides.Part416
import Subthree.Sides.Part417

/-! All 4866 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R067
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b5,13,12,3,88607616,62352073599888⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,30,0⟩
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

def t35713 : Card gx false := ⟨Group415.side35713,Group415.side35713_sound⟩
def t31475 : Card gy true := ⟨Group380.side31475,Group380.side31475_sound⟩
def t31476 : Card gy true := ⟨Group380.side31476,Group380.side31476_sound⟩
def t35714 : Card gx false := ⟨Group415.side35714,Group415.side35714_sound⟩
def t35715 : Card gx false := ⟨Group415.side35715,Group415.side35715_sound⟩
def t35716 : Card gx false := ⟨Group415.side35716,Group415.side35716_sound⟩
def t35717 : Card gx false := ⟨Group415.side35717,Group415.side35717_sound⟩
def t35718 : Card gx false := ⟨Group415.side35718,Group415.side35718_sound⟩
def t31482 : Card gy true := ⟨Group380.side31482,Group380.side31482_sound⟩
def t35719 : Card gx false := ⟨Group415.side35719,Group415.side35719_sound⟩
def t31483 : Card gy true := ⟨Group380.side31483,Group380.side31483_sound⟩
def t31485 : Card gy true := ⟨Group380.side31485,Group380.side31485_sound⟩
def t31487 : Card gy true := ⟨Group380.side31487,Group380.side31487_sound⟩
def t35720 : Card gx false := ⟨Group415.side35720,Group415.side35720_sound⟩
def t31489 : Card gy true := ⟨Group380.side31489,Group380.side31489_sound⟩
def t35721 : Card gx false := ⟨Group415.side35721,Group415.side35721_sound⟩
def t31490 : Card gy true := ⟨Group380.side31490,Group380.side31490_sound⟩
def t31496 : Card gy true := ⟨Group380.side31496,Group380.side31496_sound⟩
def t31498 : Card gy true := ⟨Group380.side31498,Group380.side31498_sound⟩
def t35722 : Card gx false := ⟨Group415.side35722,Group415.side35722_sound⟩
def t35723 : Card gx false := ⟨Group415.side35723,Group415.side35723_sound⟩
def t31494 : Card gy true := ⟨Group380.side31494,Group380.side31494_sound⟩
def t35724 : Card gx false := ⟨Group415.side35724,Group415.side35724_sound⟩
def t31495 : Card gy true := ⟨Group380.side31495,Group380.side31495_sound⟩
def t35725 : Card gx false := ⟨Group415.side35725,Group415.side35725_sound⟩
def t31500 : Card gy true := ⟨Group380.side31500,Group380.side31500_sound⟩
def t31501 : Card gy true := ⟨Group380.side31501,Group380.side31501_sound⟩
def t31504 : Card gy true := ⟨Group380.side31504,Group380.side31504_sound⟩
def t31505 : Card gy true := ⟨Group380.side31505,Group380.side31505_sound⟩
def t35726 : Card gx false := ⟨Group415.side35726,Group415.side35726_sound⟩
def t35727 : Card gx false := ⟨Group415.side35727,Group415.side35727_sound⟩
def t31511 : Card gy true := ⟨Group381.side31511,Group381.side31511_sound⟩
def t31515 : Card gy true := ⟨Group381.side31515,Group381.side31515_sound⟩
def t35728 : Card gx false := ⟨Group415.side35728,Group415.side35728_sound⟩
def t35729 : Card gx false := ⟨Group415.side35729,Group415.side35729_sound⟩
def t31513 : Card gy true := ⟨Group381.side31513,Group381.side31513_sound⟩
def t31514 : Card gy true := ⟨Group381.side31514,Group381.side31514_sound⟩
def t35730 : Card gx false := ⟨Group415.side35730,Group415.side35730_sound⟩
def t35731 : Card gx false := ⟨Group415.side35731,Group415.side35731_sound⟩
def t31537 : Card gy true := ⟨Group381.side31537,Group381.side31537_sound⟩
def t31538 : Card gy true := ⟨Group381.side31538,Group381.side31538_sound⟩
def t31507 : Card gy true := ⟨Group380.side31507,Group380.side31507_sound⟩
def t31508 : Card gy true := ⟨Group380.side31508,Group380.side31508_sound⟩
def t35732 : Card gx false := ⟨Group415.side35732,Group415.side35732_sound⟩
def t35733 : Card gx false := ⟨Group415.side35733,Group415.side35733_sound⟩
def t31527 : Card gy true := ⟨Group381.side31527,Group381.side31527_sound⟩
def t31530 : Card gy true := ⟨Group381.side31530,Group381.side31530_sound⟩
def t31696 : Card gy true := ⟨Group383.side31696,Group383.side31696_sound⟩
def t31525 : Card gy true := ⟨Group381.side31525,Group381.side31525_sound⟩
def t31526 : Card gy true := ⟨Group381.side31526,Group381.side31526_sound⟩
def t31703 : Card gy true := ⟨Group383.side31703,Group383.side31703_sound⟩
def t31551 : Card gy true := ⟨Group381.side31551,Group381.side31551_sound⟩
def t31564 : Card gy true := ⟨Group381.side31564,Group381.side31564_sound⟩
def t31565 : Card gy true := ⟨Group381.side31565,Group381.side31565_sound⟩
def t31572 : Card gy true := ⟨Group381.side31572,Group381.side31572_sound⟩
def t31741 : Card gy true := ⟨Group383.side31741,Group383.side31741_sound⟩
def t31547 : Card gy true := ⟨Group381.side31547,Group381.side31547_sound⟩
def t31548 : Card gy true := ⟨Group381.side31548,Group381.side31548_sound⟩
def t35734 : Card gx false := ⟨Group415.side35734,Group415.side35734_sound⟩
def t35735 : Card gx false := ⟨Group415.side35735,Group415.side35735_sound⟩
def t31562 : Card gy true := ⟨Group381.side31562,Group381.side31562_sound⟩
def t31563 : Card gy true := ⟨Group381.side31563,Group381.side31563_sound⟩
def t31583 : Card gy true := ⟨Group381.side31583,Group381.side31583_sound⟩
def t31584 : Card gy true := ⟨Group381.side31584,Group381.side31584_sound⟩
def t31556 : Card gy true := ⟨Group381.side31556,Group381.side31556_sound⟩
def t31554 : Card gy true := ⟨Group381.side31554,Group381.side31554_sound⟩
def t31699 : Card gy true := ⟨Group383.side31699,Group383.side31699_sound⟩
def t35736 : Card gx false := ⟨Group415.side35736,Group415.side35736_sound⟩
def t31698 : Card gy true := ⟨Group383.side31698,Group383.side31698_sound⟩
def t35737 : Card gx false := ⟨Group415.side35737,Group415.side35737_sound⟩
def t31566 : Card gy true := ⟨Group381.side31566,Group381.side31566_sound⟩
def t31569 : Card gy true := ⟨Group381.side31569,Group381.side31569_sound⟩
def t31701 : Card gy true := ⟨Group383.side31701,Group383.side31701_sound⟩
def t31700 : Card gy true := ⟨Group383.side31700,Group383.side31700_sound⟩
def t35738 : Card gx false := ⟨Group415.side35738,Group415.side35738_sound⟩
def t35739 : Card gx false := ⟨Group415.side35739,Group415.side35739_sound⟩
def t31479 : Card gy true := ⟨Group380.side31479,Group380.side31479_sound⟩
def t31602 : Card gy true := ⟨Group382.side31602,Group382.side31602_sound⟩
def t31604 : Card gy true := ⟨Group382.side31604,Group382.side31604_sound⟩
def t35740 : Card gx false := ⟨Group415.side35740,Group415.side35740_sound⟩
def t31606 : Card gy true := ⟨Group382.side31606,Group382.side31606_sound⟩
def t35741 : Card gx false := ⟨Group415.side35741,Group415.side35741_sound⟩
def t31608 : Card gy true := ⟨Group382.side31608,Group382.side31608_sound⟩
def t35742 : Card gx false := ⟨Group415.side35742,Group415.side35742_sound⟩
def t35743 : Card gx false := ⟨Group415.side35743,Group415.side35743_sound⟩
def t31611 : Card gy true := ⟨Group382.side31611,Group382.side31611_sound⟩
def t31612 : Card gy true := ⟨Group382.side31612,Group382.side31612_sound⟩
def t35744 : Card gx false := ⟨Group415.side35744,Group415.side35744_sound⟩
def t35745 : Card gx false := ⟨Group415.side35745,Group415.side35745_sound⟩
def t32271 : Card gy true := ⟨Group389.side32271,Group389.side32271_sound⟩
def t31619 : Card gy true := ⟨Group382.side31619,Group382.side31619_sound⟩
def t35746 : Card gx false := ⟨Group415.side35746,Group415.side35746_sound⟩
def t35747 : Card gx false := ⟨Group415.side35747,Group415.side35747_sound⟩
def t31617 : Card gy true := ⟨Group382.side31617,Group382.side31617_sound⟩
def t31618 : Card gy true := ⟨Group382.side31618,Group382.side31618_sound⟩
def t35748 : Card gx false := ⟨Group415.side35748,Group415.side35748_sound⟩
def t35749 : Card gx false := ⟨Group415.side35749,Group415.side35749_sound⟩
def t35750 : Card gx false := ⟨Group415.side35750,Group415.side35750_sound⟩
def t35751 : Card gx false := ⟨Group415.side35751,Group415.side35751_sound⟩
def t35752 : Card gx false := ⟨Group415.side35752,Group415.side35752_sound⟩
def t35753 : Card gx false := ⟨Group415.side35753,Group415.side35753_sound⟩
def t35754 : Card gx false := ⟨Group415.side35754,Group415.side35754_sound⟩
def t35755 : Card gx false := ⟨Group415.side35755,Group415.side35755_sound⟩
def t35756 : Card gx false := ⟨Group415.side35756,Group415.side35756_sound⟩
def t31664 : Card gy true := ⟨Group382.side31664,Group382.side31664_sound⟩
def t31665 : Card gy true := ⟨Group382.side31665,Group382.side31665_sound⟩
def t31645 : Card gy true := ⟨Group382.side31645,Group382.side31645_sound⟩
def t35757 : Card gx false := ⟨Group415.side35757,Group415.side35757_sound⟩
def t31647 : Card gy true := ⟨Group382.side31647,Group382.side31647_sound⟩
def t31648 : Card gy true := ⟨Group382.side31648,Group382.side31648_sound⟩
def t35758 : Card gx false := ⟨Group415.side35758,Group415.side35758_sound⟩
def t35759 : Card gx false := ⟨Group415.side35759,Group415.side35759_sound⟩
def t31670 : Card gy true := ⟨Group383.side31670,Group383.side31670_sound⟩
def t31671 : Card gy true := ⟨Group383.side31671,Group383.side31671_sound⟩
def t31613 : Card gy true := ⟨Group382.side31613,Group382.side31613_sound⟩
def t31614 : Card gy true := ⟨Group382.side31614,Group382.side31614_sound⟩
def t31655 : Card gy true := ⟨Group382.side31655,Group382.side31655_sound⟩
def t31656 : Card gy true := ⟨Group382.side31656,Group382.side31656_sound⟩
def t35760 : Card gx false := ⟨Group415.side35760,Group415.side35760_sound⟩
def t35761 : Card gx false := ⟨Group415.side35761,Group415.side35761_sound⟩
def t35762 : Card gx false := ⟨Group415.side35762,Group415.side35762_sound⟩
def t35763 : Card gx false := ⟨Group415.side35763,Group415.side35763_sound⟩
def t35764 : Card gx false := ⟨Group415.side35764,Group415.side35764_sound⟩
def t32328 : Card gy true := ⟨Group389.side32328,Group389.side32328_sound⟩
def t32329 : Card gy true := ⟨Group389.side32329,Group389.side32329_sound⟩
def t35765 : Card gx false := ⟨Group415.side35765,Group415.side35765_sound⟩
def t35766 : Card gx false := ⟨Group415.side35766,Group415.side35766_sound⟩
def t35767 : Card gx false := ⟨Group415.side35767,Group415.side35767_sound⟩
def t35768 : Card gx false := ⟨Group415.side35768,Group415.side35768_sound⟩
def t35769 : Card gx false := ⟨Group415.side35769,Group415.side35769_sound⟩
def t35770 : Card gx false := ⟨Group415.side35770,Group415.side35770_sound⟩
def t35771 : Card gx false := ⟨Group415.side35771,Group415.side35771_sound⟩
def t32365 : Card gy true := ⟨Group390.side32365,Group390.side32365_sound⟩
def t35772 : Card gx false := ⟨Group415.side35772,Group415.side35772_sound⟩
def t32366 : Card gy true := ⟨Group390.side32366,Group390.side32366_sound⟩
def t35773 : Card gx false := ⟨Group415.side35773,Group415.side35773_sound⟩
def t32369 : Card gy true := ⟨Group390.side32369,Group390.side32369_sound⟩
def t32370 : Card gy true := ⟨Group390.side32370,Group390.side32370_sound⟩
def t35774 : Card gx false := ⟨Group415.side35774,Group415.side35774_sound⟩
def t31674 : Card gy true := ⟨Group383.side31674,Group383.side31674_sound⟩
def t31675 : Card gy true := ⟨Group383.side31675,Group383.side31675_sound⟩
def t31676 : Card gy true := ⟨Group383.side31676,Group383.side31676_sound⟩
def t31677 : Card gy true := ⟨Group383.side31677,Group383.side31677_sound⟩
def t32377 : Card gy true := ⟨Group390.side32377,Group390.side32377_sound⟩
def t32378 : Card gy true := ⟨Group390.side32378,Group390.side32378_sound⟩
def t35775 : Card gx false := ⟨Group415.side35775,Group415.side35775_sound⟩
def t35776 : Card gx false := ⟨Group415.side35776,Group415.side35776_sound⟩
def t35777 : Card gx false := ⟨Group415.side35777,Group415.side35777_sound⟩
def t31625 : Card gy true := ⟨Group382.side31625,Group382.side31625_sound⟩
def t31626 : Card gy true := ⟨Group382.side31626,Group382.side31626_sound⟩
def t35778 : Card gx false := ⟨Group415.side35778,Group415.side35778_sound⟩
def t35779 : Card gx false := ⟨Group415.side35779,Group415.side35779_sound⟩
def t35780 : Card gx false := ⟨Group415.side35780,Group415.side35780_sound⟩
def t31628 : Card gy true := ⟨Group382.side31628,Group382.side31628_sound⟩
def t31629 : Card gy true := ⟨Group382.side31629,Group382.side31629_sound⟩
def t31688 : Card gy true := ⟨Group383.side31688,Group383.side31688_sound⟩
def t31689 : Card gy true := ⟨Group383.side31689,Group383.side31689_sound⟩
def t31682 : Card gy true := ⟨Group383.side31682,Group383.side31682_sound⟩
def t31683 : Card gy true := ⟨Group383.side31683,Group383.side31683_sound⟩
def t31684 : Card gy true := ⟨Group383.side31684,Group383.side31684_sound⟩
def t31685 : Card gy true := ⟨Group383.side31685,Group383.side31685_sound⟩
def t31630 : Card gy true := ⟨Group382.side31630,Group382.side31630_sound⟩
def t31631 : Card gy true := ⟨Group382.side31631,Group382.side31631_sound⟩
def t32405 : Card gy true := ⟨Group390.side32405,Group390.side32405_sound⟩
def t32406 : Card gy true := ⟨Group390.side32406,Group390.side32406_sound⟩
def t31638 : Card gy true := ⟨Group382.side31638,Group382.side31638_sound⟩
def t31639 : Card gy true := ⟨Group382.side31639,Group382.side31639_sound⟩
def t35781 : Card gx false := ⟨Group415.side35781,Group415.side35781_sound⟩
def t31636 : Card gy true := ⟨Group382.side31636,Group382.side31636_sound⟩
def t31637 : Card gy true := ⟨Group382.side31637,Group382.side31637_sound⟩
def t35782 : Card gx false := ⟨Group415.side35782,Group415.side35782_sound⟩
def t31640 : Card gy true := ⟨Group382.side31640,Group382.side31640_sound⟩
def t31641 : Card gy true := ⟨Group382.side31641,Group382.side31641_sound⟩
def t35783 : Card gx false := ⟨Group415.side35783,Group415.side35783_sound⟩
def t31692 : Card gy true := ⟨Group383.side31692,Group383.side31692_sound⟩
def t31693 : Card gy true := ⟨Group383.side31693,Group383.side31693_sound⟩
def t31539 : Card gy true := ⟨Group381.side31539,Group381.side31539_sound⟩
def t31520 : Card gy true := ⟨Group381.side31520,Group381.side31520_sound⟩
def t32429 : Card gy true := ⟨Group391.side32429,Group391.side32429_sound⟩
def t35784 : Card gx false := ⟨Group415.side35784,Group415.side35784_sound⟩
def t31540 : Card gy true := ⟨Group381.side31540,Group381.side31540_sound⟩
def t31521 : Card gy true := ⟨Group381.side31521,Group381.side31521_sound⟩
def t35785 : Card gx false := ⟨Group415.side35785,Group415.side35785_sound⟩
def t31694 : Card gy true := ⟨Group383.side31694,Group383.side31694_sound⟩
def t35786 : Card gx false := ⟨Group416.side35786,Group416.side35786_sound⟩
def t35787 : Card gx false := ⟨Group416.side35787,Group416.side35787_sound⟩
def t31730 : Card gy true := ⟨Group383.side31730,Group383.side31730_sound⟩
def t31731 : Card gy true := ⟨Group383.side31731,Group383.side31731_sound⟩
def t35788 : Card gx false := ⟨Group416.side35788,Group416.side35788_sound⟩
def t31722 : Card gy true := ⟨Group383.side31722,Group383.side31722_sound⟩
def t31723 : Card gy true := ⟨Group383.side31723,Group383.side31723_sound⟩
def t31716 : Card gy true := ⟨Group383.side31716,Group383.side31716_sound⟩
def t31717 : Card gy true := ⟨Group383.side31717,Group383.side31717_sound⟩
def t31718 : Card gy true := ⟨Group383.side31718,Group383.side31718_sound⟩
def t31719 : Card gy true := ⟨Group383.side31719,Group383.side31719_sound⟩
def t31720 : Card gy true := ⟨Group383.side31720,Group383.side31720_sound⟩
def t31721 : Card gy true := ⟨Group383.side31721,Group383.side31721_sound⟩
def t35789 : Card gx false := ⟨Group416.side35789,Group416.side35789_sound⟩
def t31724 : Card gy true := ⟨Group383.side31724,Group383.side31724_sound⟩
def t31725 : Card gy true := ⟨Group383.side31725,Group383.side31725_sound⟩
def t31726 : Card gy true := ⟨Group383.side31726,Group383.side31726_sound⟩
def t31727 : Card gy true := ⟨Group383.side31727,Group383.side31727_sound⟩
def t31728 : Card gy true := ⟨Group383.side31728,Group383.side31728_sound⟩
def t31729 : Card gy true := ⟨Group383.side31729,Group383.side31729_sound⟩
def t35790 : Card gx false := ⟨Group416.side35790,Group416.side35790_sound⟩
def t31743 : Card gy true := ⟨Group383.side31743,Group383.side31743_sound⟩
def t31744 : Card gy true := ⟨Group383.side31744,Group383.side31744_sound⟩
def t31745 : Card gy true := ⟨Group383.side31745,Group383.side31745_sound⟩
def t31746 : Card gy true := ⟨Group383.side31746,Group383.side31746_sound⟩
def t31747 : Card gy true := ⟨Group383.side31747,Group383.side31747_sound⟩
def t31750 : Card gy true := ⟨Group383.side31750,Group383.side31750_sound⟩
def t31751 : Card gy true := ⟨Group383.side31751,Group383.side31751_sound⟩
def t31752 : Card gy true := ⟨Group383.side31752,Group383.side31752_sound⟩
def t35791 : Card gx false := ⟨Group416.side35791,Group416.side35791_sound⟩
def t31754 : Card gy true := ⟨Group383.side31754,Group383.side31754_sound⟩
def t31755 : Card gy true := ⟨Group383.side31755,Group383.side31755_sound⟩
def t31756 : Card gy true := ⟨Group383.side31756,Group383.side31756_sound⟩
def t31757 : Card gy true := ⟨Group383.side31757,Group383.side31757_sound⟩
def t31758 : Card gy true := ⟨Group383.side31758,Group383.side31758_sound⟩
def t31759 : Card gy true := ⟨Group383.side31759,Group383.side31759_sound⟩
def t31760 : Card gy true := ⟨Group383.side31760,Group383.side31760_sound⟩
def t31763 : Card gy true := ⟨Group384.side31763,Group384.side31763_sound⟩
def t31764 : Card gy true := ⟨Group384.side31764,Group384.side31764_sound⟩
def t31765 : Card gy true := ⟨Group384.side31765,Group384.side31765_sound⟩
def t31766 : Card gy true := ⟨Group384.side31766,Group384.side31766_sound⟩
def t31838 : Card gy true := ⟨Group384.side31838,Group384.side31838_sound⟩
def t31839 : Card gy true := ⟨Group384.side31839,Group384.side31839_sound⟩
def t31769 : Card gy true := ⟨Group384.side31769,Group384.side31769_sound⟩
def t31770 : Card gy true := ⟨Group384.side31770,Group384.side31770_sound⟩
def t31771 : Card gy true := ⟨Group384.side31771,Group384.side31771_sound⟩
def t31772 : Card gy true := ⟨Group384.side31772,Group384.side31772_sound⟩
def t31773 : Card gy true := ⟨Group384.side31773,Group384.side31773_sound⟩
def t31774 : Card gy true := ⟨Group384.side31774,Group384.side31774_sound⟩
def t31761 : Card gy true := ⟨Group384.side31761,Group384.side31761_sound⟩
def t31762 : Card gy true := ⟨Group384.side31762,Group384.side31762_sound⟩
def t31775 : Card gy true := ⟨Group384.side31775,Group384.side31775_sound⟩
def t31779 : Card gy true := ⟨Group384.side31779,Group384.side31779_sound⟩
def t31780 : Card gy true := ⟨Group384.side31780,Group384.side31780_sound⟩
def t31777 : Card gy true := ⟨Group384.side31777,Group384.side31777_sound⟩
def t31778 : Card gy true := ⟨Group384.side31778,Group384.side31778_sound⟩
def t35792 : Card gx false := ⟨Group416.side35792,Group416.side35792_sound⟩
def t31782 : Card gy true := ⟨Group384.side31782,Group384.side31782_sound⟩
def t31783 : Card gy true := ⟨Group384.side31783,Group384.side31783_sound⟩
def t35793 : Card gx false := ⟨Group416.side35793,Group416.side35793_sound⟩
def t31786 : Card gy true := ⟨Group384.side31786,Group384.side31786_sound⟩
def t31787 : Card gy true := ⟨Group384.side31787,Group384.side31787_sound⟩
def t31784 : Card gy true := ⟨Group384.side31784,Group384.side31784_sound⟩
def t31785 : Card gy true := ⟨Group384.side31785,Group384.side31785_sound⟩
def t31748 : Card gy true := ⟨Group383.side31748,Group383.side31748_sound⟩
def t31749 : Card gy true := ⟨Group383.side31749,Group383.side31749_sound⟩
def t31793 : Card gy true := ⟨Group384.side31793,Group384.side31793_sound⟩
def t31794 : Card gy true := ⟨Group384.side31794,Group384.side31794_sound⟩
def t31788 : Card gy true := ⟨Group384.side31788,Group384.side31788_sound⟩
def t31789 : Card gy true := ⟨Group384.side31789,Group384.side31789_sound⟩
def t35794 : Card gx false := ⟨Group416.side35794,Group416.side35794_sound⟩
def t31798 : Card gy true := ⟨Group384.side31798,Group384.side31798_sound⟩
def t31799 : Card gy true := ⟨Group384.side31799,Group384.side31799_sound⟩
def t35795 : Card gx false := ⟨Group416.side35795,Group416.side35795_sound⟩
def t31801 : Card gy true := ⟨Group384.side31801,Group384.side31801_sound⟩
def t31807 : Card gy true := ⟨Group384.side31807,Group384.side31807_sound⟩
def t31808 : Card gy true := ⟨Group384.side31808,Group384.side31808_sound⟩
def t31803 : Card gy true := ⟨Group384.side31803,Group384.side31803_sound⟩
def t31804 : Card gy true := ⟨Group384.side31804,Group384.side31804_sound⟩
def t31805 : Card gy true := ⟨Group384.side31805,Group384.side31805_sound⟩
def t32579 : Card gy true := ⟨Group391.side32579,Group391.side32579_sound⟩
def t32580 : Card gy true := ⟨Group391.side32580,Group391.side32580_sound⟩
def t32581 : Card gy true := ⟨Group392.side32581,Group392.side32581_sound⟩
def t32582 : Card gy true := ⟨Group392.side32582,Group392.side32582_sound⟩
def t31809 : Card gy true := ⟨Group384.side31809,Group384.side31809_sound⟩
def t31810 : Card gy true := ⟨Group384.side31810,Group384.side31810_sound⟩
def t35796 : Card gy true := ⟨Group416.side35796,Group416.side35796_sound⟩
def t35797 : Card gy true := ⟨Group416.side35797,Group416.side35797_sound⟩
def t35798 : Card gy true := ⟨Group416.side35798,Group416.side35798_sound⟩
def t35799 : Card gy true := ⟨Group416.side35799,Group416.side35799_sound⟩
def t31791 : Card gy true := ⟨Group384.side31791,Group384.side31791_sound⟩
def t31811 : Card gy true := ⟨Group384.side31811,Group384.side31811_sound⟩
def t31812 : Card gy true := ⟨Group384.side31812,Group384.side31812_sound⟩
def t31813 : Card gy true := ⟨Group384.side31813,Group384.side31813_sound⟩
def t31814 : Card gy true := ⟨Group384.side31814,Group384.side31814_sound⟩
def t31815 : Card gy true := ⟨Group384.side31815,Group384.side31815_sound⟩
def t31816 : Card gy true := ⟨Group384.side31816,Group384.side31816_sound⟩
def t31795 : Card gy true := ⟨Group384.side31795,Group384.side31795_sound⟩
def t31796 : Card gy true := ⟨Group384.side31796,Group384.side31796_sound⟩
def t31817 : Card gy true := ⟨Group384.side31817,Group384.side31817_sound⟩
def t31818 : Card gy true := ⟨Group384.side31818,Group384.side31818_sound⟩
def t31819 : Card gy true := ⟨Group384.side31819,Group384.side31819_sound⟩
def t31820 : Card gy true := ⟨Group384.side31820,Group384.side31820_sound⟩
def t32587 : Card gy true := ⟨Group392.side32587,Group392.side32587_sound⟩
def t32588 : Card gy true := ⟨Group392.side32588,Group392.side32588_sound⟩
def t35800 : Card gy true := ⟨Group416.side35800,Group416.side35800_sound⟩
def t35801 : Card gy true := ⟨Group416.side35801,Group416.side35801_sound⟩
def t32589 : Card gy true := ⟨Group392.side32589,Group392.side32589_sound⟩
def t32590 : Card gy true := ⟨Group392.side32590,Group392.side32590_sound⟩
def t32591 : Card gy true := ⟨Group392.side32591,Group392.side32591_sound⟩
def t32592 : Card gy true := ⟨Group392.side32592,Group392.side32592_sound⟩
def t31823 : Card gy true := ⟨Group384.side31823,Group384.side31823_sound⟩
def t31824 : Card gy true := ⟨Group384.side31824,Group384.side31824_sound⟩
def t31821 : Card gy true := ⟨Group384.side31821,Group384.side31821_sound⟩
def t31822 : Card gy true := ⟨Group384.side31822,Group384.side31822_sound⟩
def t32593 : Card gy true := ⟨Group392.side32593,Group392.side32593_sound⟩
def t32594 : Card gy true := ⟨Group392.side32594,Group392.side32594_sound⟩
def t32595 : Card gy true := ⟨Group392.side32595,Group392.side32595_sound⟩
def t32596 : Card gy true := ⟨Group392.side32596,Group392.side32596_sound⟩
def t31825 : Card gy true := ⟨Group384.side31825,Group384.side31825_sound⟩
def t31826 : Card gy true := ⟨Group384.side31826,Group384.side31826_sound⟩
def t35802 : Card gy true := ⟨Group416.side35802,Group416.side35802_sound⟩
def t35803 : Card gy true := ⟨Group416.side35803,Group416.side35803_sound⟩
def t31827 : Card gy true := ⟨Group384.side31827,Group384.side31827_sound⟩
def t31828 : Card gy true := ⟨Group384.side31828,Group384.side31828_sound⟩
def t35804 : Card gx false := ⟨Group416.side35804,Group416.side35804_sound⟩
def t31831 : Card gy true := ⟨Group384.side31831,Group384.side31831_sound⟩
def t31832 : Card gy true := ⟨Group384.side31832,Group384.side31832_sound⟩
def t35805 : Card gx false := ⟨Group416.side35805,Group416.side35805_sound⟩
def t35806 : Card gx false := ⟨Group416.side35806,Group416.side35806_sound⟩
def t31834 : Card gy true := ⟨Group384.side31834,Group384.side31834_sound⟩
def t31835 : Card gy true := ⟨Group384.side31835,Group384.side31835_sound⟩
def t31836 : Card gy true := ⟨Group384.side31836,Group384.side31836_sound⟩
def t31837 : Card gy true := ⟨Group384.side31837,Group384.side31837_sound⟩
def t31844 : Card gy true := ⟨Group384.side31844,Group384.side31844_sound⟩
def t31845 : Card gy true := ⟨Group384.side31845,Group384.side31845_sound⟩
def t31852 : Card gy true := ⟨Group384.side31852,Group384.side31852_sound⟩
def t31853 : Card gy true := ⟨Group384.side31853,Group384.side31853_sound⟩
def t31840 : Card gy true := ⟨Group384.side31840,Group384.side31840_sound⟩
def t31841 : Card gy true := ⟨Group384.side31841,Group384.side31841_sound⟩
def t31842 : Card gy true := ⟨Group384.side31842,Group384.side31842_sound⟩
def t31843 : Card gy true := ⟨Group384.side31843,Group384.side31843_sound⟩
def t31866 : Card gy true := ⟨Group385.side31866,Group385.side31866_sound⟩
def t31867 : Card gy true := ⟨Group385.side31867,Group385.side31867_sound⟩
def t31850 : Card gy true := ⟨Group384.side31850,Group384.side31850_sound⟩
def t31851 : Card gy true := ⟨Group384.side31851,Group384.side31851_sound⟩
def t31868 : Card gy true := ⟨Group385.side31868,Group385.side31868_sound⟩
def t31869 : Card gy true := ⟨Group385.side31869,Group385.side31869_sound⟩
def t31846 : Card gy true := ⟨Group384.side31846,Group384.side31846_sound⟩
def t31847 : Card gy true := ⟨Group384.side31847,Group384.side31847_sound⟩
def t31872 : Card gy true := ⟨Group385.side31872,Group385.side31872_sound⟩
def t31873 : Card gy true := ⟨Group385.side31873,Group385.side31873_sound⟩
def t31874 : Card gy true := ⟨Group385.side31874,Group385.side31874_sound⟩
def t31875 : Card gy true := ⟨Group385.side31875,Group385.side31875_sound⟩
def t31854 : Card gy true := ⟨Group384.side31854,Group384.side31854_sound⟩
def t31855 : Card gy true := ⟨Group384.side31855,Group384.side31855_sound⟩
def t31860 : Card gy true := ⟨Group385.side31860,Group385.side31860_sound⟩
def t31861 : Card gy true := ⟨Group385.side31861,Group385.side31861_sound⟩
def t31882 : Card gy true := ⟨Group385.side31882,Group385.side31882_sound⟩
def t31883 : Card gy true := ⟨Group385.side31883,Group385.side31883_sound⟩
def t35807 : Card gy true := ⟨Group416.side35807,Group416.side35807_sound⟩
def t35808 : Card gy true := ⟨Group416.side35808,Group416.side35808_sound⟩
def t31884 : Card gy true := ⟨Group385.side31884,Group385.side31884_sound⟩
def t31885 : Card gy true := ⟨Group385.side31885,Group385.side31885_sound⟩
def t31886 : Card gy true := ⟨Group385.side31886,Group385.side31886_sound⟩
def t31887 : Card gy true := ⟨Group385.side31887,Group385.side31887_sound⟩
def t31888 : Card gy true := ⟨Group385.side31888,Group385.side31888_sound⟩
def t31889 : Card gy true := ⟨Group385.side31889,Group385.side31889_sound⟩
def t31891 : Card gy true := ⟨Group385.side31891,Group385.side31891_sound⟩
def t31892 : Card gy true := ⟨Group385.side31892,Group385.side31892_sound⟩
def t35809 : Card gx false := ⟨Group416.side35809,Group416.side35809_sound⟩
def t31893 : Card gy true := ⟨Group385.side31893,Group385.side31893_sound⟩
def t31894 : Card gy true := ⟨Group385.side31894,Group385.side31894_sound⟩
def t31895 : Card gy true := ⟨Group385.side31895,Group385.side31895_sound⟩
def t31898 : Card gy true := ⟨Group385.side31898,Group385.side31898_sound⟩
def t31899 : Card gy true := ⟨Group385.side31899,Group385.side31899_sound⟩
def t31900 : Card gy true := ⟨Group385.side31900,Group385.side31900_sound⟩
def t31901 : Card gy true := ⟨Group385.side31901,Group385.side31901_sound⟩
def t31928 : Card gy true := ⟨Group385.side31928,Group385.side31928_sound⟩
def t32508 : Card gy true := ⟨Group391.side32508,Group391.side32508_sound⟩
def t31906 : Card gy true := ⟨Group385.side31906,Group385.side31906_sound⟩
def t31907 : Card gy true := ⟨Group385.side31907,Group385.side31907_sound⟩
def t31904 : Card gy true := ⟨Group385.side31904,Group385.side31904_sound⟩
def t31905 : Card gy true := ⟨Group385.side31905,Group385.side31905_sound⟩
def t31896 : Card gy true := ⟨Group385.side31896,Group385.side31896_sound⟩
def t31897 : Card gy true := ⟨Group385.side31897,Group385.side31897_sound⟩
def t31902 : Card gy true := ⟨Group385.side31902,Group385.side31902_sound⟩
def t31903 : Card gy true := ⟨Group385.side31903,Group385.side31903_sound⟩
def t31915 : Card gy true := ⟨Group385.side31915,Group385.side31915_sound⟩
def t31916 : Card gy true := ⟨Group385.side31916,Group385.side31916_sound⟩
def t31931 : Card gy true := ⟨Group385.side31931,Group385.side31931_sound⟩
def t31932 : Card gy true := ⟨Group385.side31932,Group385.side31932_sound⟩
def t31917 : Card gy true := ⟨Group385.side31917,Group385.side31917_sound⟩
def t31919 : Card gy true := ⟨Group385.side31919,Group385.side31919_sound⟩
def t31920 : Card gy true := ⟨Group385.side31920,Group385.side31920_sound⟩
def t31918 : Card gy true := ⟨Group385.side31918,Group385.side31918_sound⟩
def t31921 : Card gy true := ⟨Group385.side31921,Group385.side31921_sound⟩
def t31923 : Card gy true := ⟨Group385.side31923,Group385.side31923_sound⟩
def t31924 : Card gy true := ⟨Group385.side31924,Group385.side31924_sound⟩
def t35810 : Card gx false := ⟨Group416.side35810,Group416.side35810_sound⟩
def t31927 : Card gy true := ⟨Group385.side31927,Group385.side31927_sound⟩
def t31933 : Card gy true := ⟨Group385.side31933,Group385.side31933_sound⟩
def t31934 : Card gy true := ⟨Group385.side31934,Group385.side31934_sound⟩
def t31935 : Card gy true := ⟨Group385.side31935,Group385.side31935_sound⟩
def t31936 : Card gy true := ⟨Group385.side31936,Group385.side31936_sound⟩
def t31937 : Card gy true := ⟨Group385.side31937,Group385.side31937_sound⟩
def t31938 : Card gy true := ⟨Group385.side31938,Group385.side31938_sound⟩
def t31941 : Card gy true := ⟨Group385.side31941,Group385.side31941_sound⟩
def t35811 : Card gx false := ⟨Group416.side35811,Group416.side35811_sound⟩
def t31942 : Card gy true := ⟨Group385.side31942,Group385.side31942_sound⟩
def t35812 : Card gx false := ⟨Group416.side35812,Group416.side35812_sound⟩
def t31962 : Card gy true := ⟨Group386.side31962,Group386.side31962_sound⟩
def t32038 : Card gy true := ⟨Group387.side32038,Group387.side32038_sound⟩
def t32020 : Card gy true := ⟨Group386.side32020,Group386.side32020_sound⟩
def t32044 : Card gy true := ⟨Group387.side32044,Group387.side32044_sound⟩
def t32045 : Card gy true := ⟨Group387.side32045,Group387.side32045_sound⟩
def t32046 : Card gy true := ⟨Group387.side32046,Group387.side32046_sound⟩
def t32030 : Card gy true := ⟨Group387.side32030,Group387.side32030_sound⟩
def t31993 : Card gy true := ⟨Group386.side31993,Group386.side31993_sound⟩
def t31981 : Card gy true := ⟨Group386.side31981,Group386.side31981_sound⟩
def t31982 : Card gy true := ⟨Group386.side31982,Group386.side31982_sound⟩
def t35813 : Card gx false := ⟨Group416.side35813,Group416.side35813_sound⟩
def t35814 : Card gx false := ⟨Group416.side35814,Group416.side35814_sound⟩
def t32064 : Card gy true := ⟨Group387.side32064,Group387.side32064_sound⟩
def t32067 : Card gy true := ⟨Group387.side32067,Group387.side32067_sound⟩
def t35815 : Card gx false := ⟨Group416.side35815,Group416.side35815_sound⟩
def t35816 : Card gx false := ⟨Group416.side35816,Group416.side35816_sound⟩
def t32049 : Card gy true := ⟨Group387.side32049,Group387.side32049_sound⟩
def t32050 : Card gy true := ⟨Group387.side32050,Group387.side32050_sound⟩
def t32051 : Card gy true := ⟨Group387.side32051,Group387.side32051_sound⟩
def t32052 : Card gy true := ⟨Group387.side32052,Group387.side32052_sound⟩
def t32053 : Card gy true := ⟨Group387.side32053,Group387.side32053_sound⟩
def t35817 : Card gy true := ⟨Group416.side35817,Group416.side35817_sound⟩
def t35818 : Card gy true := ⟨Group416.side35818,Group416.side35818_sound⟩
def t32054 : Card gy true := ⟨Group387.side32054,Group387.side32054_sound⟩
def t32055 : Card gy true := ⟨Group387.side32055,Group387.side32055_sound⟩
def t32082 : Card gy true := ⟨Group387.side32082,Group387.side32082_sound⟩
def t32083 : Card gy true := ⟨Group387.side32083,Group387.side32083_sound⟩
def t32057 : Card gy true := ⟨Group387.side32057,Group387.side32057_sound⟩
def t32058 : Card gy true := ⟨Group387.side32058,Group387.side32058_sound⟩
def t32056 : Card gy true := ⟨Group387.side32056,Group387.side32056_sound⟩
def t32059 : Card gy true := ⟨Group387.side32059,Group387.side32059_sound⟩
def t32060 : Card gy true := ⟨Group387.side32060,Group387.side32060_sound⟩
def t35819 : Card gy true := ⟨Group416.side35819,Group416.side35819_sound⟩
def t35820 : Card gy true := ⟨Group416.side35820,Group416.side35820_sound⟩
def t32061 : Card gy true := ⟨Group387.side32061,Group387.side32061_sound⟩
def t32079 : Card gy true := ⟨Group387.side32079,Group387.side32079_sound⟩
def t32080 : Card gy true := ⟨Group387.side32080,Group387.side32080_sound⟩
def t32063 : Card gy true := ⟨Group387.side32063,Group387.side32063_sound⟩
def t32518 : Card gy true := ⟨Group391.side32518,Group391.side32518_sound⟩
def t32072 : Card gy true := ⟨Group387.side32072,Group387.side32072_sound⟩
def t35821 : Card gx false := ⟨Group416.side35821,Group416.side35821_sound⟩
def t35822 : Card gx false := ⟨Group416.side35822,Group416.side35822_sound⟩
def t35823 : Card gx false := ⟨Group416.side35823,Group416.side35823_sound⟩
def t35824 : Card gx false := ⟨Group416.side35824,Group416.side35824_sound⟩
def t32073 : Card gy true := ⟨Group387.side32073,Group387.side32073_sound⟩
def t35825 : Card gx false := ⟨Group416.side35825,Group416.side35825_sound⟩
def t35826 : Card gx false := ⟨Group416.side35826,Group416.side35826_sound⟩
def t35827 : Card gx false := ⟨Group416.side35827,Group416.side35827_sound⟩
def t35828 : Card gx false := ⟨Group416.side35828,Group416.side35828_sound⟩
def t32078 : Card gy true := ⟨Group387.side32078,Group387.side32078_sound⟩
def t35829 : Card gy true := ⟨Group416.side35829,Group416.side35829_sound⟩
def t35830 : Card gy true := ⟨Group416.side35830,Group416.side35830_sound⟩
def t32081 : Card gy true := ⟨Group387.side32081,Group387.side32081_sound⟩
def t32062 : Card gy true := ⟨Group387.side32062,Group387.side32062_sound⟩
def t32084 : Card gy true := ⟨Group387.side32084,Group387.side32084_sound⟩
def t32085 : Card gy true := ⟨Group387.side32085,Group387.side32085_sound⟩
def t32086 : Card gy true := ⟨Group387.side32086,Group387.side32086_sound⟩
def t32087 : Card gy true := ⟨Group387.side32087,Group387.side32087_sound⟩
def t32091 : Card gy true := ⟨Group387.side32091,Group387.side32091_sound⟩
def t32092 : Card gy true := ⟨Group387.side32092,Group387.side32092_sound⟩
def t32093 : Card gy true := ⟨Group387.side32093,Group387.side32093_sound⟩
def t32094 : Card gy true := ⟨Group387.side32094,Group387.side32094_sound⟩
def t35831 : Card gy true := ⟨Group416.side35831,Group416.side35831_sound⟩
def t35832 : Card gy true := ⟨Group416.side35832,Group416.side35832_sound⟩
def t32096 : Card gy true := ⟨Group387.side32096,Group387.side32096_sound⟩
def t32097 : Card gy true := ⟨Group387.side32097,Group387.side32097_sound⟩
def t32098 : Card gy true := ⟨Group387.side32098,Group387.side32098_sound⟩
def t32099 : Card gy true := ⟨Group387.side32099,Group387.side32099_sound⟩
def t32095 : Card gy true := ⟨Group387.side32095,Group387.side32095_sound⟩
def t32100 : Card gy true := ⟨Group387.side32100,Group387.side32100_sound⟩
def t32101 : Card gy true := ⟨Group387.side32101,Group387.side32101_sound⟩
def t32102 : Card gy true := ⟨Group387.side32102,Group387.side32102_sound⟩
def t32103 : Card gy true := ⟨Group387.side32103,Group387.side32103_sound⟩
def t32104 : Card gy true := ⟨Group387.side32104,Group387.side32104_sound⟩
def t32105 : Card gy true := ⟨Group387.side32105,Group387.side32105_sound⟩
def t35833 : Card gx false := ⟨Group416.side35833,Group416.side35833_sound⟩
def t31472 : Card gy true := ⟨Group380.side31472,Group380.side31472_sound⟩
def t35834 : Card gx false := ⟨Group416.side35834,Group416.side35834_sound⟩
def t35835 : Card gx false := ⟨Group416.side35835,Group416.side35835_sound⟩
def t35836 : Card gx false := ⟨Group416.side35836,Group416.side35836_sound⟩
def t35837 : Card gx false := ⟨Group416.side35837,Group416.side35837_sound⟩
def t35838 : Card gx false := ⟨Group416.side35838,Group416.side35838_sound⟩
def t35839 : Card gx false := ⟨Group416.side35839,Group416.side35839_sound⟩
def t32117 : Card gy true := ⟨Group387.side32117,Group387.side32117_sound⟩
def t35840 : Card gx false := ⟨Group416.side35840,Group416.side35840_sound⟩
def t35841 : Card gx false := ⟨Group416.side35841,Group416.side35841_sound⟩
def t32145 : Card gy true := ⟨Group387.side32145,Group387.side32145_sound⟩
def t35842 : Card gx false := ⟨Group416.side35842,Group416.side35842_sound⟩
def t35843 : Card gx false := ⟨Group416.side35843,Group416.side35843_sound⟩
def t35844 : Card gx false := ⟨Group416.side35844,Group416.side35844_sound⟩
def t35845 : Card gx false := ⟨Group416.side35845,Group416.side35845_sound⟩
def t35846 : Card gx false := ⟨Group416.side35846,Group416.side35846_sound⟩
def t35847 : Card gx false := ⟨Group416.side35847,Group416.side35847_sound⟩
def t35848 : Card gx false := ⟨Group416.side35848,Group416.side35848_sound⟩
def t35849 : Card gx false := ⟨Group416.side35849,Group416.side35849_sound⟩
def t35850 : Card gx false := ⟨Group416.side35850,Group416.side35850_sound⟩
def t35851 : Card gx false := ⟨Group416.side35851,Group416.side35851_sound⟩
def t35852 : Card gx false := ⟨Group416.side35852,Group416.side35852_sound⟩
def t35853 : Card gx false := ⟨Group416.side35853,Group416.side35853_sound⟩
def t35854 : Card gx false := ⟨Group416.side35854,Group416.side35854_sound⟩
def t35855 : Card gx false := ⟨Group416.side35855,Group416.side35855_sound⟩
def t35856 : Card gx false := ⟨Group416.side35856,Group416.side35856_sound⟩
def t35857 : Card gx false := ⟨Group416.side35857,Group416.side35857_sound⟩
def t32153 : Card gy true := ⟨Group388.side32153,Group388.side32153_sound⟩
def t35858 : Card gx false := ⟨Group416.side35858,Group416.side35858_sound⟩
def t35859 : Card gx false := ⟨Group416.side35859,Group416.side35859_sound⟩
def t35860 : Card gx false := ⟨Group416.side35860,Group416.side35860_sound⟩
def t35861 : Card gx false := ⟨Group416.side35861,Group416.side35861_sound⟩
def t32163 : Card gy true := ⟨Group388.side32163,Group388.side32163_sound⟩
def t35862 : Card gx false := ⟨Group416.side35862,Group416.side35862_sound⟩
def t35863 : Card gx false := ⟨Group416.side35863,Group416.side35863_sound⟩
def t35864 : Card gx false := ⟨Group416.side35864,Group416.side35864_sound⟩
def t35865 : Card gx false := ⟨Group416.side35865,Group416.side35865_sound⟩
def t35866 : Card gx false := ⟨Group416.side35866,Group416.side35866_sound⟩
def t35867 : Card gx false := ⟨Group416.side35867,Group416.side35867_sound⟩
def t35868 : Card gx false := ⟨Group416.side35868,Group416.side35868_sound⟩
def t32192 : Card gy true := ⟨Group388.side32192,Group388.side32192_sound⟩
def t32194 : Card gy true := ⟨Group388.side32194,Group388.side32194_sound⟩
def t32197 : Card gy true := ⟨Group388.side32197,Group388.side32197_sound⟩
def t35869 : Card gx false := ⟨Group416.side35869,Group416.side35869_sound⟩
def t35870 : Card gx false := ⟨Group416.side35870,Group416.side35870_sound⟩
def t35871 : Card gx false := ⟨Group416.side35871,Group416.side35871_sound⟩
def t35872 : Card gx false := ⟨Group416.side35872,Group416.side35872_sound⟩
def t35873 : Card gx false := ⟨Group416.side35873,Group416.side35873_sound⟩
def t35874 : Card gx false := ⟨Group416.side35874,Group416.side35874_sound⟩
def t32160 : Card gy true := ⟨Group388.side32160,Group388.side32160_sound⟩
def t35875 : Card gx false := ⟨Group416.side35875,Group416.side35875_sound⟩
def t35876 : Card gx false := ⟨Group416.side35876,Group416.side35876_sound⟩
def t35877 : Card gx false := ⟨Group416.side35877,Group416.side35877_sound⟩
def t35878 : Card gx false := ⟨Group416.side35878,Group416.side35878_sound⟩
def t35879 : Card gx false := ⟨Group416.side35879,Group416.side35879_sound⟩
def t35880 : Card gx false := ⟨Group416.side35880,Group416.side35880_sound⟩
def t35881 : Card gx false := ⟨Group416.side35881,Group416.side35881_sound⟩
def t35882 : Card gx false := ⟨Group416.side35882,Group416.side35882_sound⟩
def t35883 : Card gx false := ⟨Group416.side35883,Group416.side35883_sound⟩
def t32253 : Card gy true := ⟨Group389.side32253,Group389.side32253_sound⟩
def t35884 : Card gx false := ⟨Group416.side35884,Group416.side35884_sound⟩
def t35885 : Card gx false := ⟨Group416.side35885,Group416.side35885_sound⟩
def t35886 : Card gx false := ⟨Group416.side35886,Group416.side35886_sound⟩
def t35887 : Card gx false := ⟨Group416.side35887,Group416.side35887_sound⟩
def t35888 : Card gx false := ⟨Group416.side35888,Group416.side35888_sound⟩
def t35889 : Card gx false := ⟨Group416.side35889,Group416.side35889_sound⟩
def t35890 : Card gx false := ⟨Group416.side35890,Group416.side35890_sound⟩
def t35891 : Card gx false := ⟨Group416.side35891,Group416.side35891_sound⟩
def t31480 : Card gy true := ⟨Group380.side31480,Group380.side31480_sound⟩
def t35892 : Card gx false := ⟨Group416.side35892,Group416.side35892_sound⟩
def t35893 : Card gx false := ⟨Group416.side35893,Group416.side35893_sound⟩
def t35894 : Card gx false := ⟨Group416.side35894,Group416.side35894_sound⟩
def t35895 : Card gx false := ⟨Group416.side35895,Group416.side35895_sound⟩
def t35896 : Card gx false := ⟨Group416.side35896,Group416.side35896_sound⟩
def t35897 : Card gx false := ⟨Group416.side35897,Group416.side35897_sound⟩
def t35898 : Card gx false := ⟨Group416.side35898,Group416.side35898_sound⟩
def t35899 : Card gx false := ⟨Group416.side35899,Group416.side35899_sound⟩
def t35900 : Card gx false := ⟨Group416.side35900,Group416.side35900_sound⟩
def t35901 : Card gx false := ⟨Group416.side35901,Group416.side35901_sound⟩
def t35902 : Card gx false := ⟨Group416.side35902,Group416.side35902_sound⟩
def t35903 : Card gx false := ⟨Group416.side35903,Group416.side35903_sound⟩
def t35904 : Card gx false := ⟨Group416.side35904,Group416.side35904_sound⟩
def t35905 : Card gx false := ⟨Group416.side35905,Group416.side35905_sound⟩
def t35906 : Card gx false := ⟨Group416.side35906,Group416.side35906_sound⟩
def t32428 : Card gy true := ⟨Group391.side32428,Group391.side32428_sound⟩
def t35907 : Card gx false := ⟨Group416.side35907,Group416.side35907_sound⟩
def t35908 : Card gx false := ⟨Group416.side35908,Group416.side35908_sound⟩
def t35909 : Card gx false := ⟨Group416.side35909,Group416.side35909_sound⟩
def t35910 : Card gx false := ⟨Group416.side35910,Group416.side35910_sound⟩
def t35911 : Card gx false := ⟨Group416.side35911,Group416.side35911_sound⟩
def t35912 : Card gx false := ⟨Group416.side35912,Group416.side35912_sound⟩
def t35913 : Card gx false := ⟨Group416.side35913,Group416.side35913_sound⟩
def t35914 : Card gy true := ⟨Group416.side35914,Group416.side35914_sound⟩
def t35915 : Card gy true := ⟨Group416.side35915,Group416.side35915_sound⟩
def t35916 : Card gx false := ⟨Group416.side35916,Group416.side35916_sound⟩
def t35917 : Card gx false := ⟨Group416.side35917,Group416.side35917_sound⟩
def t35918 : Card gx false := ⟨Group416.side35918,Group416.side35918_sound⟩
def t35919 : Card gx false := ⟨Group416.side35919,Group416.side35919_sound⟩
def t35920 : Card gx false := ⟨Group416.side35920,Group416.side35920_sound⟩
def t35921 : Card gx false := ⟨Group416.side35921,Group416.side35921_sound⟩
def t35922 : Card gx false := ⟨Group416.side35922,Group416.side35922_sound⟩
def t35923 : Card gx false := ⟨Group416.side35923,Group416.side35923_sound⟩
def t35924 : Card gx false := ⟨Group416.side35924,Group416.side35924_sound⟩
def t35925 : Card gx false := ⟨Group416.side35925,Group416.side35925_sound⟩
def t35926 : Card gx false := ⟨Group416.side35926,Group416.side35926_sound⟩
def t35927 : Card gx false := ⟨Group416.side35927,Group416.side35927_sound⟩
def t35928 : Card gx false := ⟨Group416.side35928,Group416.side35928_sound⟩
def t35929 : Card gx false := ⟨Group416.side35929,Group416.side35929_sound⟩
def t35930 : Card gx false := ⟨Group417.side35930,Group417.side35930_sound⟩
def t35931 : Card gx false := ⟨Group417.side35931,Group417.side35931_sound⟩
def t35932 : Card gx false := ⟨Group417.side35932,Group417.side35932_sound⟩
def t35933 : Card gx false := ⟨Group417.side35933,Group417.side35933_sound⟩
def t35934 : Card gx false := ⟨Group417.side35934,Group417.side35934_sound⟩
def t35935 : Card gx false := ⟨Group417.side35935,Group417.side35935_sound⟩
def t35936 : Card gx false := ⟨Group417.side35936,Group417.side35936_sound⟩
def t35937 : Card gx false := ⟨Group417.side35937,Group417.side35937_sound⟩
def t35938 : Card gx false := ⟨Group417.side35938,Group417.side35938_sound⟩
def t35939 : Card gx false := ⟨Group417.side35939,Group417.side35939_sound⟩
def t35940 : Card gx false := ⟨Group417.side35940,Group417.side35940_sound⟩
def t35941 : Card gx false := ⟨Group417.side35941,Group417.side35941_sound⟩
def t35942 : Card gx false := ⟨Group417.side35942,Group417.side35942_sound⟩
def t35943 : Card gx false := ⟨Group417.side35943,Group417.side35943_sound⟩
def t35944 : Card gx false := ⟨Group417.side35944,Group417.side35944_sound⟩
def t35945 : Card gx false := ⟨Group417.side35945,Group417.side35945_sound⟩
def t35946 : Card gx false := ⟨Group417.side35946,Group417.side35946_sound⟩
def t35947 : Card gx false := ⟨Group417.side35947,Group417.side35947_sound⟩
def t35948 : Card gx false := ⟨Group417.side35948,Group417.side35948_sound⟩
def t35949 : Card gx false := ⟨Group417.side35949,Group417.side35949_sound⟩
def t35950 : Card gx false := ⟨Group417.side35950,Group417.side35950_sound⟩
def t35951 : Card gx false := ⟨Group417.side35951,Group417.side35951_sound⟩
def t35952 : Card gx false := ⟨Group417.side35952,Group417.side35952_sound⟩
def t35953 : Card gx false := ⟨Group417.side35953,Group417.side35953_sound⟩
def t35954 : Card gx false := ⟨Group417.side35954,Group417.side35954_sound⟩
def t35955 : Card gx false := ⟨Group417.side35955,Group417.side35955_sound⟩
def t35956 : Card gx false := ⟨Group417.side35956,Group417.side35956_sound⟩
def t35957 : Card gx false := ⟨Group417.side35957,Group417.side35957_sound⟩
def t35958 : Card gx false := ⟨Group417.side35958,Group417.side35958_sound⟩
def t35959 : Card gx false := ⟨Group417.side35959,Group417.side35959_sound⟩
def t31686 : Card gy true := ⟨Group383.side31686,Group383.side31686_sound⟩
def t31687 : Card gy true := ⟨Group383.side31687,Group383.side31687_sound⟩
def t35960 : Card gx false := ⟨Group417.side35960,Group417.side35960_sound⟩
def t35961 : Card gx false := ⟨Group417.side35961,Group417.side35961_sound⟩
def t35962 : Card gx false := ⟨Group417.side35962,Group417.side35962_sound⟩
def t35963 : Card gx false := ⟨Group417.side35963,Group417.side35963_sound⟩
def t35964 : Card gx false := ⟨Group417.side35964,Group417.side35964_sound⟩
def t35965 : Card gx false := ⟨Group417.side35965,Group417.side35965_sound⟩
def t35966 : Card gx false := ⟨Group417.side35966,Group417.side35966_sound⟩
def t35967 : Card gx false := ⟨Group417.side35967,Group417.side35967_sound⟩
def t35968 : Card gx false := ⟨Group417.side35968,Group417.side35968_sound⟩
def t35969 : Card gx false := ⟨Group417.side35969,Group417.side35969_sound⟩
def t35970 : Card gx false := ⟨Group417.side35970,Group417.side35970_sound⟩
def t35971 : Card gx false := ⟨Group417.side35971,Group417.side35971_sound⟩
def t35972 : Card gx false := ⟨Group417.side35972,Group417.side35972_sound⟩
def t35973 : Card gx false := ⟨Group417.side35973,Group417.side35973_sound⟩
def t32437 : Card gy true := ⟨Group391.side32437,Group391.side32437_sound⟩
def t32438 : Card gy true := ⟨Group391.side32438,Group391.side32438_sound⟩
def t32439 : Card gy true := ⟨Group391.side32439,Group391.side32439_sound⟩
def t32440 : Card gy true := ⟨Group391.side32440,Group391.side32440_sound⟩
def t35974 : Card gy true := ⟨Group417.side35974,Group417.side35974_sound⟩
def t35975 : Card gx false := ⟨Group417.side35975,Group417.side35975_sound⟩
def t35976 : Card gx false := ⟨Group417.side35976,Group417.side35976_sound⟩
def t35977 : Card gx false := ⟨Group417.side35977,Group417.side35977_sound⟩
def t35978 : Card gx false := ⟨Group417.side35978,Group417.side35978_sound⟩
def t35979 : Card gx false := ⟨Group417.side35979,Group417.side35979_sound⟩
def t35980 : Card gx false := ⟨Group417.side35980,Group417.side35980_sound⟩
def t35981 : Card gx false := ⟨Group417.side35981,Group417.side35981_sound⟩
def t35982 : Card gx false := ⟨Group417.side35982,Group417.side35982_sound⟩
def t35983 : Card gx false := ⟨Group417.side35983,Group417.side35983_sound⟩
def t35984 : Card gx false := ⟨Group417.side35984,Group417.side35984_sound⟩
def t35985 : Card gx false := ⟨Group417.side35985,Group417.side35985_sound⟩
def t35986 : Card gx false := ⟨Group417.side35986,Group417.side35986_sound⟩
def t35987 : Card gx false := ⟨Group417.side35987,Group417.side35987_sound⟩
def t32469 : Card gy true := ⟨Group391.side32469,Group391.side32469_sound⟩
def t32472 : Card gy true := ⟨Group391.side32472,Group391.side32472_sound⟩
def t35988 : Card gx false := ⟨Group417.side35988,Group417.side35988_sound⟩
def t35989 : Card gx false := ⟨Group417.side35989,Group417.side35989_sound⟩
def t35990 : Card gx false := ⟨Group417.side35990,Group417.side35990_sound⟩
def t35991 : Card gx false := ⟨Group417.side35991,Group417.side35991_sound⟩
def t35992 : Card gx false := ⟨Group417.side35992,Group417.side35992_sound⟩
def t35993 : Card gx false := ⟨Group417.side35993,Group417.side35993_sound⟩
def t32473 : Card gy true := ⟨Group391.side32473,Group391.side32473_sound⟩
def t32474 : Card gy true := ⟨Group391.side32474,Group391.side32474_sound⟩
def t32475 : Card gy true := ⟨Group391.side32475,Group391.side32475_sound⟩
def t32476 : Card gy true := ⟨Group391.side32476,Group391.side32476_sound⟩
def t32477 : Card gy true := ⟨Group391.side32477,Group391.side32477_sound⟩
def t32479 : Card gy true := ⟨Group391.side32479,Group391.side32479_sound⟩
def t35994 : Card gx false := ⟨Group417.side35994,Group417.side35994_sound⟩
def t35995 : Card gx false := ⟨Group417.side35995,Group417.side35995_sound⟩
def t35996 : Card gx false := ⟨Group417.side35996,Group417.side35996_sound⟩
def t32492 : Card gy true := ⟨Group391.side32492,Group391.side32492_sound⟩
def t32485 : Card gy true := ⟨Group391.side32485,Group391.side32485_sound⟩
def t32493 : Card gy true := ⟨Group391.side32493,Group391.side32493_sound⟩
def t32495 : Card gy true := ⟨Group391.side32495,Group391.side32495_sound⟩
def t35997 : Card gx false := ⟨Group417.side35997,Group417.side35997_sound⟩
def t35998 : Card gx false := ⟨Group417.side35998,Group417.side35998_sound⟩
def t35999 : Card gx false := ⟨Group417.side35999,Group417.side35999_sound⟩
def t32498 : Card gy true := ⟨Group391.side32498,Group391.side32498_sound⟩
def t32499 : Card gy true := ⟨Group391.side32499,Group391.side32499_sound⟩
def t36000 : Card gx false := ⟨Group417.side36000,Group417.side36000_sound⟩
def t36001 : Card gx false := ⟨Group417.side36001,Group417.side36001_sound⟩
def t32502 : Card gy true := ⟨Group391.side32502,Group391.side32502_sound⟩
def t32505 : Card gy true := ⟨Group391.side32505,Group391.side32505_sound⟩
def t32504 : Card gy true := ⟨Group391.side32504,Group391.side32504_sound⟩
def t36002 : Card gx false := ⟨Group417.side36002,Group417.side36002_sound⟩
def t32507 : Card gy true := ⟨Group391.side32507,Group391.side32507_sound⟩
def t32509 : Card gy true := ⟨Group391.side32509,Group391.side32509_sound⟩
def t32510 : Card gy true := ⟨Group391.side32510,Group391.side32510_sound⟩
def t32511 : Card gy true := ⟨Group391.side32511,Group391.side32511_sound⟩
def t32512 : Card gy true := ⟨Group391.side32512,Group391.side32512_sound⟩
def t32515 : Card gy true := ⟨Group391.side32515,Group391.side32515_sound⟩
def t31922 : Card gy true := ⟨Group385.side31922,Group385.side31922_sound⟩
def t32513 : Card gy true := ⟨Group391.side32513,Group391.side32513_sound⟩
def t32514 : Card gy true := ⟨Group391.side32514,Group391.side32514_sound⟩
def t32520 : Card gy true := ⟨Group391.side32520,Group391.side32520_sound⟩
def t32519 : Card gy true := ⟨Group391.side32519,Group391.side32519_sound⟩
def t32527 : Card gy true := ⟨Group391.side32527,Group391.side32527_sound⟩
def t32528 : Card gy true := ⟨Group391.side32528,Group391.side32528_sound⟩
def t36003 : Card gx false := ⟨Group417.side36003,Group417.side36003_sound⟩
def t36004 : Card gx false := ⟨Group417.side36004,Group417.side36004_sound⟩
def t32541 : Card gy true := ⟨Group391.side32541,Group391.side32541_sound⟩
def t32539 : Card gy true := ⟨Group391.side32539,Group391.side32539_sound⟩
def t32540 : Card gy true := ⟨Group391.side32540,Group391.side32540_sound⟩
def t32542 : Card gy true := ⟨Group391.side32542,Group391.side32542_sound⟩
def t32543 : Card gy true := ⟨Group391.side32543,Group391.side32543_sound⟩
def t32544 : Card gy true := ⟨Group391.side32544,Group391.side32544_sound⟩
def t32545 : Card gy true := ⟨Group391.side32545,Group391.side32545_sound⟩
def t32546 : Card gy true := ⟨Group391.side32546,Group391.side32546_sound⟩
def t32551 : Card gy true := ⟨Group391.side32551,Group391.side32551_sound⟩
def t32549 : Card gy true := ⟨Group391.side32549,Group391.side32549_sound⟩
def t32550 : Card gy true := ⟨Group391.side32550,Group391.side32550_sound⟩
def t32553 : Card gy true := ⟨Group391.side32553,Group391.side32553_sound⟩
def t32552 : Card gy true := ⟨Group391.side32552,Group391.side32552_sound⟩
def t36005 : Card gy true := ⟨Group417.side36005,Group417.side36005_sound⟩
def t32554 : Card gy true := ⟨Group391.side32554,Group391.side32554_sound⟩
def t32555 : Card gy true := ⟨Group391.side32555,Group391.side32555_sound⟩
def t32089 : Card gy true := ⟨Group387.side32089,Group387.side32089_sound⟩
def t32090 : Card gy true := ⟨Group387.side32090,Group387.side32090_sound⟩
def t32556 : Card gy true := ⟨Group391.side32556,Group391.side32556_sound⟩
def t32557 : Card gy true := ⟨Group391.side32557,Group391.side32557_sound⟩
def t36006 : Card gy true := ⟨Group417.side36006,Group417.side36006_sound⟩
def t36007 : Card gy true := ⟨Group417.side36007,Group417.side36007_sound⟩
def t32560 : Card gy true := ⟨Group391.side32560,Group391.side32560_sound⟩
def t32561 : Card gy true := ⟨Group391.side32561,Group391.side32561_sound⟩
def t32562 : Card gy true := ⟨Group391.side32562,Group391.side32562_sound⟩
def t32563 : Card gy true := ⟨Group391.side32563,Group391.side32563_sound⟩
def t32558 : Card gy true := ⟨Group391.side32558,Group391.side32558_sound⟩
def t32559 : Card gy true := ⟨Group391.side32559,Group391.side32559_sound⟩
def t32564 : Card gy true := ⟨Group391.side32564,Group391.side32564_sound⟩
def t36008 : Card gx false := ⟨Group417.side36008,Group417.side36008_sound⟩
def t36009 : Card gx false := ⟨Group417.side36009,Group417.side36009_sound⟩
def t36010 : Card gx false := ⟨Group417.side36010,Group417.side36010_sound⟩
def t36011 : Card gx false := ⟨Group417.side36011,Group417.side36011_sound⟩
def t36012 : Card gx false := ⟨Group417.side36012,Group417.side36012_sound⟩
def t36013 : Card gx false := ⟨Group417.side36013,Group417.side36013_sound⟩
def t36014 : Card gx false := ⟨Group417.side36014,Group417.side36014_sound⟩
def t36015 : Card gx false := ⟨Group417.side36015,Group417.side36015_sound⟩
def t36016 : Card gx false := ⟨Group417.side36016,Group417.side36016_sound⟩
def t31802 : Card gy true := ⟨Group384.side31802,Group384.side31802_sound⟩
def t36017 : Card gx false := ⟨Group417.side36017,Group417.side36017_sound⟩
def t36018 : Card gx false := ⟨Group417.side36018,Group417.side36018_sound⟩
def t36019 : Card gx false := ⟨Group417.side36019,Group417.side36019_sound⟩
def t36020 : Card gx false := ⟨Group417.side36020,Group417.side36020_sound⟩
def t36021 : Card gx false := ⟨Group417.side36021,Group417.side36021_sound⟩
def t36022 : Card gx false := ⟨Group417.side36022,Group417.side36022_sound⟩
def t36023 : Card gx false := ⟨Group417.side36023,Group417.side36023_sound⟩
def t36024 : Card gx false := ⟨Group417.side36024,Group417.side36024_sound⟩
def t31848 : Card gy true := ⟨Group384.side31848,Group384.side31848_sound⟩
def t31849 : Card gy true := ⟨Group384.side31849,Group384.side31849_sound⟩
def t31856 : Card gy true := ⟨Group385.side31856,Group385.side31856_sound⟩
def t31857 : Card gy true := ⟨Group385.side31857,Group385.side31857_sound⟩
def t31858 : Card gy true := ⟨Group385.side31858,Group385.side31858_sound⟩
def t31859 : Card gy true := ⟨Group385.side31859,Group385.side31859_sound⟩
def t36025 : Card gx false := ⟨Group417.side36025,Group417.side36025_sound⟩
def t36026 : Card gx false := ⟨Group417.side36026,Group417.side36026_sound⟩
def t36027 : Card gx false := ⟨Group417.side36027,Group417.side36027_sound⟩
def t36028 : Card gy true := ⟨Group417.side36028,Group417.side36028_sound⟩
def t36029 : Card gy true := ⟨Group417.side36029,Group417.side36029_sound⟩
def t36030 : Card gx false := ⟨Group417.side36030,Group417.side36030_sound⟩
def t36031 : Card gx false := ⟨Group417.side36031,Group417.side36031_sound⟩
def t36032 : Card gx false := ⟨Group417.side36032,Group417.side36032_sound⟩
def t36033 : Card gx false := ⟨Group417.side36033,Group417.side36033_sound⟩
def t36034 : Card gx false := ⟨Group417.side36034,Group417.side36034_sound⟩
def t36035 : Card gx false := ⟨Group417.side36035,Group417.side36035_sound⟩
def t36036 : Card gx false := ⟨Group417.side36036,Group417.side36036_sound⟩
def t36037 : Card gx false := ⟨Group417.side36037,Group417.side36037_sound⟩
def t36038 : Card gx false := ⟨Group417.side36038,Group417.side36038_sound⟩
def t36039 : Card gx false := ⟨Group417.side36039,Group417.side36039_sound⟩
def t32623 : Card gy true := ⟨Group392.side32623,Group392.side32623_sound⟩
def t32625 : Card gy true := ⟨Group392.side32625,Group392.side32625_sound⟩
def t32088 : Card gy true := ⟨Group387.side32088,Group387.side32088_sound⟩
def t36040 : Card gx false := ⟨Group417.side36040,Group417.side36040_sound⟩
def t32628 : Card gy true := ⟨Group392.side32628,Group392.side32628_sound⟩
def t32629 : Card gy true := ⟨Group392.side32629,Group392.side32629_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35713 t31475)
(.stop 63 t35713 t31476))
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35714 t31475)
(.stop 63 t35714 t31476))
(.right false 125000000000000000000000000
(.stop 63 t35715 t31475)
(.left true 255000000000000000000000000
(.stop 63 t35717 t31476)
(.stop 95 t35716 t31476)))))
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35718 t31482)
(.stop 63 t35719 t31482))
(.left false 125000000000000000000000000
(.stop 63 t35718 t31483)
(.right true 255000000000000000000000000
(.stop 63 t35719 t31487)
(.stop 95 t35719 t31485))))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35714 t31490)
(.left true 255000000000000000000000000
(.stop 63 t35721 t31489)
(.stop 95 t35720 t31489)))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35717 t31490)
(.stop 63 t35717 t31489))
(.right true 255000000000000000000000000
(.stop 95 t35716 t31490)
(.right false 312500000000000000000000000
(.stop 95 t35716 t31496)
(.stop 95 t35716 t31498)))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35721 t31487)
(.stop 63 t35720 t31487))
(.left true 255000000000000000000000000
(.stop 95 t35721 t31485)
(.left false 312500000000000000000000000
(.stop 63 t35722 t31485)
(.stop 95 t35723 t31485))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35717 t31487)
(.right true 148750000000000000000000000
(.stop 63 t35716 t31501)
(.stop 95 t35716 t31500)))
(.left true 255000000000000000000000000
(.stop 95 t35717 t31485)
(.right false 437500000000000000000000000
(.stop 127 t35716 t31494)
(.left false 437500000000000000000000000
(.stop 95 t35724 t31495)
(.stop 95 t35725 t31495)))))))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t35718 t31505)
(.stop 63 t35718 t31504))
(.right true 255000000000000000000000000
(.stop 63 t35719 t31505)
(.left false 187500000000000000000000000
(.stop 63 t35726 t31504)
(.stop 95 t35727 t31504))))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35718 t31515)
(.stop 95 t35718 t31511))
(.right true 255000000000000000000000000
(.stop 63 t35719 t31515)
(.left false 187500000000000000000000000
(.stop 95 t35726 t31511)
(.left true 255000000000000000000000000
(.stop 95 t35729 t31511)
(.stop 95 t35728 t31511))))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35721 t31505)
(.stop 95 t35720 t31505))
(.left true 255000000000000000000000000
(.stop 127 t35721 t31504)
(.left false 312500000000000000000000000
(.stop 95 t35722 t31504)
(.stop 127 t35723 t31504))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35714 t31538)
(.left true 255000000000000000000000000
(.stop 63 t35721 t31537)
(.stop 63 t35720 t31537)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35731 t31511)
(.stop 95 t35730 t31511))
(.left false 312500000000000000000000000
(.stop 95 t35722 t31511)
(.right false 687500000000000000000000000
(.stop 95 t35723 t31513)
(.stop 95 t35723 t31514))))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35717 t31505)
(.right true 148750000000000000000000000
(.stop 63 t35716 t31526)
(.stop 95 t35716 t31525)))
(.left true 255000000000000000000000000
(.stop 95 t35717 t31515)
(.right true 148750000000000000000000000
(.stop 63 t35716 t31538)
(.stop 95 t35716 t31537))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35733 t31504)
(.stop 95 t35732 t31504))
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35724 t31507)
(.stop 95 t35724 t31508))
(.right false 562500000000000000000000000
(.stop 95 t35725 t31507)
(.stop 127 t35725 t31508))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35733 t31511)
(.stop 95 t35732 t31511))
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35724 t31513)
(.stop 127 t35724 t31514))
(.right true 318750000000000000000000000
(.stop 127 t35725 t31696)
(.right false 687500000000000000000000000
(.stop 95 t35725 t31527)
(.stop 127 t35725 t31530)))))))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35718 t31551)
(.stop 95 t35718 t31703))
(.right true 255000000000000000000000000
(.stop 95 t35719 t31551)
(.left false 187500000000000000000000000
(.stop 95 t35726 t31703)
(.left true 255000000000000000000000000
(.stop 95 t35729 t31703)
(.stop 95 t35728 t31703)))))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35718 t31572)
(.right false 937500000000000000000000000
(.stop 95 t35718 t31564)
(.stop 95 t35718 t31565)))
(.right true 255000000000000000000000000
(.stop 95 t35719 t31572)
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35726 t31564)
(.stop 95 t35726 t31565))
(.left true 255000000000000000000000000
(.stop 95 t35729 t31741)
(.stop 127 t35728 t31741))))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35714 t31563)
(.left true 255000000000000000000000000
(.stop 63 t35721 t31562)
(.stop 95 t35720 t31562)))
(.right true 148750000000000000000000000
(.stop 63 t35714 t31584)
(.left true 255000000000000000000000000
(.stop 63 t35721 t31583)
(.stop 95 t35720 t31583))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35731 t31703)
(.stop 127 t35730 t31703))
(.left false 312500000000000000000000000
(.stop 127 t35722 t31703)
(.right false 812500000000000000000000000
(.stop 95 t35723 t31547)
(.stop 127 t35723 t31548))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35731 t31741)
(.left false 312500000000000000000000000
(.stop 95 t35734 t31741)
(.stop 95 t35735 t31741)))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35722 t31564)
(.stop 95 t35722 t31565))
(.right false 937500000000000000000000000
(.stop 127 t35723 t31564)
(.stop 127 t35723 t31565))))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35717 t31551)
(.right true 148750000000000000000000000
(.stop 63 t35716 t31563)
(.stop 95 t35716 t31562)))
(.left true 255000000000000000000000000
(.stop 127 t35717 t31572)
(.right true 148750000000000000000000000
(.stop 63 t35716 t31584)
(.stop 95 t35716 t31583))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35733 t31703)
(.stop 127 t35732 t31703))
(.left true 148750000000000000000000000
(.stop 95 t35733 t31741)
(.stop 127 t35732 t31741)))
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35724 t31699)
(.right false 812500000000000000000000000
(.stop 95 t35724 t31556)
(.stop 127 t35724 t31554)))
(.right true 318750000000000000000000000
(.stop 127 t35725 t31699)
(.left true 318750000000000000000000000
(.stop 127 t35737 t31698)
(.stop 127 t35736 t31698))))
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35724 t31701)
(.right false 937500000000000000000000000
(.stop 127 t35724 t31566)
(.stop 95 t35724 t31569)))
(.right true 318750000000000000000000000
(.stop 127 t35725 t31701)
(.left true 318750000000000000000000000
(.stop 127 t35737 t31700)
(.stop 127 t35736 t31700)))))))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t35739 t31475)
(.stop 63 t35738 t31475))
(.left true 255000000000000000000000000
(.stop 63 t35739 t31476)
(.right false 187500000000000000000000000
(.stop 95 t35738 t31479)
(.right true 255000000000000000000000000
(.stop 95 t35738 t31604)
(.stop 95 t35738 t31602)))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35743 t31475)
(.right false 62500000000000000000000000
(.stop 95 t35740 t31606)
(.left false 687500000000000000000000000
(.stop 63 t35741 t31608)
(.stop 95 t35742 t31608))))
(.left true 255000000000000000000000000
(.stop 95 t35743 t31476)
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35741 t31479)
(.right true 255000000000000000000000000
(.stop 95 t35742 t31612)
(.stop 95 t35742 t31611)))
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35741 t31604)
(.stop 95 t35742 t31604))
(.left false 687500000000000000000000000
(.stop 95 t35741 t31602)
(.stop 127 t35742 t31602)))))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35739 t31490)
(.stop 95 t35739 t31489))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35738 t31619)
(.stop 95 t35738 t32271))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35744 t31496)
(.stop 95 t35745 t31496))
(.left false 562500000000000000000000000
(.stop 95 t35744 t31498)
(.stop 95 t35745 t31498)))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35743 t31490)
(.left true 148750000000000000000000000
(.stop 63 t35749 t31489)
(.stop 95 t35748 t31489)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35740 t31619)
(.right false 312500000000000000000000000
(.stop 127 t35740 t31617)
(.stop 127 t35740 t31618)))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35741 t31496)
(.left true 318750000000000000000000000
(.stop 95 t35747 t31496)
(.stop 127 t35746 t31496)))
(.left false 687500000000000000000000000
(.stop 127 t35741 t31498)
(.left true 318750000000000000000000000
(.stop 95 t35747 t31498)
(.stop 159 t35746 t31498)))))))
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35739 t31487)
(.left true 148750000000000000000000000
(.stop 63 t35751 t31485)
(.stop 95 t35750 t31485)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35738 t31501)
(.stop 127 t35738 t31500))
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35744 t31494)
(.stop 127 t35745 t31494))
(.left false 562500000000000000000000000
(.stop 127 t35744 t31495)
(.stop 127 t35745 t31495)))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35743 t31487)
(.left true 148750000000000000000000000
(.stop 63 t35749 t31485)
(.stop 95 t35748 t31485)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35740 t31501)
(.left false 687500000000000000000000000
(.stop 95 t35741 t31500)
(.stop 127 t35742 t31500)))
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35753 t31494)
(.stop 127 t35752 t31494))
(.left true 318750000000000000000000000
(.stop 95 t35747 t31494)
(.stop 159 t35746 t31494)))
(.left true 318750000000000000000000000
(.stop 127 t35754 t31495)
(.left false 687500000000000000000000000
(.stop 127 t35752 t31495)
(.stop 127 t35746 t31495)))))))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35757 t31475)
(.right false 62500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31606)
(.stop 95 t35756 t31606))
(.left false 812500000000000000000000000
(.stop 95 t35755 t31608)
(.right true 255000000000000000000000000
(.stop 95 t35756 t31645)
(.right false 93750000000000000000000000
(.stop 95 t35756 t31664)
(.stop 95 t35756 t31665))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t35761 t31476)
(.stop 63 t35760 t31476))
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35755 t31612)
(.right false 156250000000000000000000000
(.stop 95 t35755 t31647)
(.stop 95 t35755 t31648)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35756 t31671)
(.stop 95 t35756 t31670))
(.right false 156250000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35759 t31647)
(.stop 95 t35758 t31647))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31648)
(.stop 95 t35758 t31648)))))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35755 t31656)
(.stop 95 t35755 t31655))
(.right true 148750000000000000000000000
(.stop 95 t35756 t31656)
(.stop 95 t35756 t31655)))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.stop 127 t35755 t31613)
(.stop 159 t35755 t31614))
(.right false 218750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35759 t31613)
(.stop 127 t35758 t31613))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31614)
(.stop 191 t35758 t31614))))))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35768 t31475)
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35763 t31606)
(.stop 95 t35762 t31606))
(.right true 255000000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35763 t31645)
(.stop 95 t35762 t31645))
(.right false 93750000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35763 t31664)
(.stop 95 t35762 t31664))
(.left true 318750000000000000000000000
(.stop 63 t35763 t31665)
(.stop 95 t35762 t31665)))))
(.right false 62500000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t31606)
(.right false 31250000000000000000000000
(.stop 95 t35764 t32328)
(.stop 95 t35764 t32329)))
(.right true 255000000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t31645)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31645)
(.stop 95 t35767 t31645)))
(.right false 93750000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t31664)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31664)
(.stop 95 t35767 t31664)))
(.left true 318750000000000000000000000
(.stop 63 t35765 t31665)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31665)
(.stop 127 t35767 t31665))))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t35776 t31476)
(.stop 95 t35775 t31476))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35771 t31671)
(.left true 318750000000000000000000000
(.stop 63 t35763 t31670)
(.stop 95 t35762 t31670)))
(.right false 156250000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35763 t31647)
(.left false 906250000000000000000000000
(.stop 95 t35769 t31647)
(.stop 95 t35770 t31647)))
(.left true 318750000000000000000000000
(.stop 95 t35763 t31648)
(.left false 906250000000000000000000000
(.stop 95 t35769 t31648)
(.stop 127 t35770 t31648)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 127 t35774 t31671)
(.left true 318750000000000000000000000
(.stop 63 t35765 t31670)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31670)
(.stop 95 t35767 t31670))))
(.right false 156250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31647)
(.left false 968750000000000000000000000
(.stop 127 t35766 t31647)
(.right false 140625000000000000000000000
(.stop 127 t35767 t32365)
(.left false 984375000000000000000000000
(.stop 95 t35772 t32366)
(.stop 127 t35773 t32366)))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31648)
(.left false 968750000000000000000000000
(.right false 171875000000000000000000000
(.stop 127 t35766 t32369)
(.stop 127 t35766 t32370))
(.right false 171875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t35772 t32369)
(.stop 127 t35773 t32369))
(.left false 984375000000000000000000000
(.stop 127 t35772 t32370)
(.stop 159 t35773 t32370))))))))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35771 t31656)
(.left true 318750000000000000000000000
(.stop 95 t35763 t31655)
(.stop 95 t35762 t31655)))
(.right true 148750000000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t31656)
(.stop 95 t35764 t31656))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31655)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31655)
(.stop 95 t35767 t31655)))))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31613)
(.left false 906250000000000000000000000
(.stop 127 t35769 t31613)
(.stop 159 t35770 t31613)))
(.left true 318750000000000000000000000
(.stop 95 t35763 t31614)
(.left false 906250000000000000000000000
(.stop 127 t35769 t31614)
(.right true 318750000000000000000000000
(.stop 95 t35770 t31675)
(.stop 127 t35770 t31674)))))
(.right false 218750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31613)
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35766 t31677)
(.stop 159 t35766 t31676))
(.right true 318750000000000000000000000
(.stop 127 t35767 t31677)
(.right false 203125000000000000000000000
(.stop 127 t35767 t32377)
(.stop 127 t35767 t32378)))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31614)
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35766 t31675)
(.stop 159 t35766 t31674))
(.right true 318750000000000000000000000
(.stop 127 t35767 t31675)
(.stop 159 t35767 t31674)))))))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35757 t31490)
(.left true 148750000000000000000000000
(.stop 63 t35761 t31489)
(.stop 95 t35760 t31489)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31619)
(.right false 312500000000000000000000000
(.stop 95 t35756 t31688)
(.stop 95 t35756 t31689)))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31617)
(.stop 127 t35756 t31617))
(.left false 812500000000000000000000000
(.stop 95 t35755 t31618)
(.stop 95 t35756 t31618))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35778 t31496)
(.right false 281250000000000000000000000
(.stop 127 t35777 t31625)
(.stop 127 t35777 t31626)))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31496)
(.right false 281250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t35779 t31625)
(.stop 127 t35780 t31625))
(.stop 191 t35758 t31626))))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35778 t31498)
(.right true 318750000000000000000000000
(.stop 127 t35777 t31629)
(.stop 127 t35777 t31628)))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31498)
(.right true 318750000000000000000000000
(.stop 127 t35758 t31629)
(.stop 159 t35758 t31628)))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35776 t31482)
(.right true 255000000000000000000000000
(.stop 63 t35775 t31490)
(.stop 95 t35775 t31489)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35771 t31688)
(.stop 95 t35771 t31689))
(.right false 312500000000000000000000000
(.stop 127 t35774 t31688)
(.right true 79687500000000000000000000
(.stop 95 t35774 t32406)
(.stop 95 t35774 t32405))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31617)
(.stop 95 t35762 t31617))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31617)
(.stop 127 t35764 t31617)))
(.left false 937500000000000000000000000
(.stop 127 t35771 t31618)
(.stop 127 t35774 t31618))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31496)
(.right false 281250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t35769 t31625)
(.stop 191 t35770 t31625))
(.right true 318750000000000000000000000
(.stop 127 t35762 t31683)
(.stop 127 t35762 t31682))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31496)
(.right false 281250000000000000000000000
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35766 t31685)
(.stop 127 t35766 t31684))
(.right true 318750000000000000000000000
(.stop 127 t35767 t31685)
(.stop 127 t35767 t31684)))
(.right true 318750000000000000000000000
(.stop 127 t35764 t31683)
(.stop 159 t35764 t31682)))))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31498)
(.right true 318750000000000000000000000
(.stop 127 t35762 t31629)
(.stop 191 t35762 t31628)))
(.left true 318750000000000000000000000
(.stop 127 t35765 t31498)
(.right true 318750000000000000000000000
(.stop 127 t35764 t31629)
(.right false 343750000000000000000000000
(.stop 127 t35764 t31630)
(.stop 127 t35764 t31631)))))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35761 t31487)
(.stop 95 t35760 t31487))
(.left true 148750000000000000000000000
(.stop 63 t35761 t31485)
(.stop 95 t35760 t31485)))
(.right true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35776 t31487)
(.stop 95 t35775 t31487))
(.left true 148750000000000000000000000
(.stop 63 t35776 t31485)
(.stop 95 t35775 t31485))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31501)
(.stop 127 t35756 t31501))
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35755 t31640)
(.stop 95 t35755 t31641))
(.right false 437500000000000000000000000
(.stop 95 t35756 t31640)
(.stop 95 t35756 t31641))))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35778 t31494)
(.right true 318750000000000000000000000
(.stop 127 t35777 t31639)
(.stop 127 t35777 t31638)))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31494)
(.right true 318750000000000000000000000
(.stop 127 t35758 t31639)
(.stop 127 t35758 t31638))))
(.left true 318750000000000000000000000
(.stop 191 t35782 t31495)
(.right true 318750000000000000000000000
(.stop 127 t35781 t31637)
(.stop 159 t35781 t31636)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35771 t31693)
(.stop 95 t35771 t31692))
(.right true 79687500000000000000000000
(.stop 95 t35774 t31693)
(.stop 127 t35774 t31692)))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35771 t31640)
(.stop 95 t35771 t31641))
(.right false 437500000000000000000000000
(.stop 127 t35774 t31640)
(.stop 95 t35774 t31641))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35763 t31494)
(.right true 318750000000000000000000000
(.stop 127 t35762 t31639)
(.stop 127 t35762 t31638)))
(.left true 318750000000000000000000000
(.stop 127 t35765 t31494)
(.right true 318750000000000000000000000
(.stop 127 t35764 t31639)
(.stop 127 t35764 t31638))))
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35763 t31495)
(.stop 95 t35765 t31495))
(.right true 318750000000000000000000000
(.stop 159 t35783 t31637)
(.stop 191 t35783 t31636))))))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35739 t31505)
(.right true 148750000000000000000000000
(.stop 95 t35738 t31526)
(.stop 127 t35738 t31525)))
(.left true 255000000000000000000000000
(.stop 127 t35739 t31515)
(.right true 148750000000000000000000000
(.stop 95 t35738 t31538)
(.stop 95 t35738 t31537))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35749 t31505)
(.stop 95 t35748 t31505))
(.right true 148750000000000000000000000
(.stop 63 t35743 t31538)
(.stop 95 t35743 t31537)))
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35740 t31526)
(.left false 687500000000000000000000000
(.stop 95 t35741 t31525)
(.stop 95 t35742 t31525)))
(.right true 148750000000000000000000000
(.stop 95 t35740 t31538)
(.stop 159 t35740 t31537)))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35751 t31504)
(.stop 95 t35750 t31504))
(.left true 148750000000000000000000000
(.stop 63 t35749 t31504)
(.stop 95 t35748 t31504)))
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35751 t31511)
(.stop 95 t35750 t31511))
(.left true 148750000000000000000000000
(.stop 95 t35749 t31511)
(.stop 95 t35748 t31511))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35744 t32429)
(.stop 159 t35745 t32429))
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35744 t31539)
(.stop 127 t35745 t31539))
(.left false 562500000000000000000000000
(.stop 127 t35744 t31520)
(.stop 127 t35745 t31520))))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 255 t35740 t31540)
(.stop 159 t35740 t31521))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35754 t31539)
(.stop 127 t35754 t31520))
(.right false 562500000000000000000000000
(.stop 159 t35784 t31539)
(.stop 127 t35784 t31520)))))
(.left false 625000000000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35744 t31696)
(.stop 127 t35745 t31696))
(.left true 318750000000000000000000000
(.stop 191 t35787 t31694)
(.left false 562500000000000000000000000
(.stop 127 t35785 t31694)
(.stop 127 t35786 t31694))))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35754 t31696)
(.stop 159 t35784 t31696))
(.left true 318750000000000000000000000
(.stop 159 t35754 t31694)
(.right false 687500000000000000000000000
(.stop 127 t35784 t31527)
(.stop 127 t35784 t31530))))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35739 t31563)
(.stop 95 t35739 t31562))
(.right true 148750000000000000000000000
(.stop 63 t35739 t31584)
(.stop 95 t35739 t31583)))
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35743 t31563)
(.stop 95 t35743 t31562))
(.right true 148750000000000000000000000
(.stop 63 t35743 t31584)
(.stop 95 t35743 t31583))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35738 t31563)
(.stop 95 t35738 t31562))
(.right true 148750000000000000000000000
(.stop 95 t35738 t31584)
(.stop 95 t35738 t31583)))
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t35740 t31563)
(.right true 79687500000000000000000000
(.stop 95 t35740 t31731)
(.stop 95 t35740 t31730)))
(.right false 875000000000000000000000000
(.stop 127 t35740 t31562)
(.stop 127 t35740 t31583)))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35751 t31703)
(.stop 95 t35750 t31703))
(.left true 148750000000000000000000000
(.stop 95 t35749 t31703)
(.stop 95 t35748 t31703)))
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35751 t31741)
(.stop 95 t35750 t31741))
(.left true 148750000000000000000000000
(.stop 95 t35749 t31741)
(.stop 95 t35748 t31741))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35744 t31699)
(.stop 127 t35745 t31699))
(.left true 318750000000000000000000000
(.stop 159 t35787 t31698)
(.left false 562500000000000000000000000
(.stop 127 t35785 t31698)
(.stop 127 t35786 t31698))))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35744 t31701)
(.stop 127 t35745 t31701))
(.left true 318750000000000000000000000
(.stop 127 t35787 t31700)
(.left false 562500000000000000000000000
(.stop 127 t35785 t31700)
(.stop 127 t35786 t31700)))))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35754 t31699)
(.stop 159 t35784 t31699))
(.left true 318750000000000000000000000
(.stop 127 t35754 t31698)
(.stop 159 t35784 t31698)))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35754 t31701)
(.stop 159 t35784 t31701))
(.left true 318750000000000000000000000
(.stop 127 t35754 t31700)
(.stop 159 t35784 t31700))))))))
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35761 t31505)
(.stop 95 t35760 t31505))
(.left true 148750000000000000000000000
(.stop 63 t35761 t31515)
(.stop 95 t35760 t31515)))
(.right false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35776 t31505)
(.stop 95 t35775 t31505))
(.left true 148750000000000000000000000
(.stop 63 t35776 t31515)
(.stop 95 t35775 t31515))))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31526)
(.right true 79687500000000000000000000
(.stop 95 t35756 t31723)
(.stop 95 t35756 t31722)))
(.left false 812500000000000000000000000
(.stop 127 t35755 t31525)
(.stop 159 t35756 t31525)))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31538)
(.right true 79687500000000000000000000
(.stop 95 t35756 t31717)
(.stop 95 t35756 t31716)))
(.left false 812500000000000000000000000
(.stop 127 t35755 t31537)
(.stop 127 t35756 t31537))))
(.right true 148750000000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35771 t31723)
(.stop 95 t35771 t31722))
(.right true 79687500000000000000000000
(.stop 127 t35774 t31723)
(.stop 95 t35774 t31722)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35771 t31717)
(.stop 95 t35771 t31716))
(.right true 79687500000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t31717)
(.stop 95 t35764 t31717))
(.stop 95 t35774 t31716))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35771 t31718)
(.stop 95 t35771 t31719))
(.right true 207187500000000000000000000
(.stop 95 t35774 t31721)
(.stop 95 t35774 t31720)))
(.left false 937500000000000000000000000
(.stop 127 t35771 t31537)
(.stop 127 t35774 t31537))))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35761 t31504)
(.stop 95 t35760 t31504))
(.left true 148750000000000000000000000
(.stop 63 t35776 t31504)
(.stop 95 t35775 t31504)))
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35761 t31511)
(.stop 95 t35760 t31511))
(.left true 148750000000000000000000000
(.stop 95 t35776 t31511)
(.stop 95 t35775 t31511))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35755 t31540)
(.stop 127 t35756 t31540))
(.left true 318750000000000000000000000
(.stop 95 t35782 t31521)
(.stop 127 t35781 t31521)))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35782 t31539)
(.stop 127 t35782 t31520))
(.right false 562500000000000000000000000
(.stop 127 t35781 t31539)
(.stop 127 t35781 t31520))))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t35788 t32429)
(.right false 562500000000000000000000000
(.stop 127 t35783 t31540)
(.stop 127 t35783 t31521)))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35788 t31539)
(.stop 127 t35788 t31520))
(.right false 562500000000000000000000000
(.stop 127 t35783 t31539)
(.stop 127 t35783 t31520)))))
(.left false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35782 t31696)
(.stop 191 t35781 t31696))
(.left true 318750000000000000000000000
(.stop 127 t35782 t31694)
(.stop 159 t35781 t31694)))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35788 t31696)
(.stop 159 t35783 t31696))
(.left true 318750000000000000000000000
(.stop 127 t35788 t31694)
(.stop 159 t35783 t31694)))))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35757 t31563)
(.stop 95 t35757 t31562))
(.right true 148750000000000000000000000
(.stop 63 t35757 t31584)
(.stop 95 t35757 t31583)))
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35776 t31551)
(.stop 95 t35775 t31551))
(.right true 148750000000000000000000000
(.stop 63 t35768 t31584)
(.stop 95 t35768 t31583))))
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.right true 79687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31729)
(.stop 95 t35756 t31729))
(.stop 95 t35789 t31728))
(.right true 79687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31731)
(.stop 95 t35756 t31731))
(.stop 95 t35789 t31730)))
(.right false 875000000000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t35789 t31725)
(.stop 95 t35789 t31724))
(.right true 207187500000000000000000000
(.stop 95 t35789 t31727)
(.stop 95 t35789 t31726))))
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.right true 79687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35771 t31729)
(.left true 318750000000000000000000000
(.stop 63 t35765 t31729)
(.stop 95 t35764 t31729)))
(.stop 127 t35790 t31728))
(.right true 79687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35771 t31731)
(.left true 318750000000000000000000000
(.stop 63 t35765 t31731)
(.stop 95 t35764 t31731)))
(.stop 95 t35790 t31730)))
(.right false 875000000000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t35790 t31725)
(.stop 95 t35790 t31724))
(.right true 207187500000000000000000000
(.stop 95 t35790 t31727)
(.stop 95 t35790 t31726))))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t35761 t31703)
(.stop 95 t35776 t31703))
(.left false 875000000000000000000000000
(.stop 95 t35760 t31703)
(.stop 95 t35775 t31703)))
(.left true 148750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t35761 t31741)
(.stop 95 t35776 t31741))
(.left false 875000000000000000000000000
(.stop 95 t35760 t31741)
(.stop 95 t35775 t31741))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35782 t31699)
(.stop 159 t35781 t31699))
(.left true 318750000000000000000000000
(.stop 127 t35782 t31698)
(.stop 127 t35781 t31698)))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35782 t31701)
(.stop 127 t35781 t31701))
(.left true 318750000000000000000000000
(.stop 127 t35782 t31700)
(.stop 127 t35781 t31700))))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35788 t31699)
(.stop 127 t35783 t31699))
(.left true 318750000000000000000000000
(.stop 127 t35788 t31698)
(.stop 127 t35783 t31698)))
(.right true 318750000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35788 t31701)
(.stop 127 t35783 t31701))
(.left true 318750000000000000000000000
(.stop 127 t35788 t31700)
(.stop 127 t35783 t31700)))))))))))

theorem tree11_ok : Route.test 92 359 62352073599888 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t35713 t31743)
(.right true 412812500000000000000000000
(.stop 47 t35713 t31744)
(.stop 47 t35713 t31745)))
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t35714 t31743)
(.right true 412812500000000000000000000
(.stop 63 t35715 t31746)
(.stop 63 t35715 t31747)))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35714 t31744)
(.stop 63 t35714 t31745))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35717 t31744)
(.stop 95 t35716 t31744))
(.right true 503828125000000000000000000
(.stop 63 t35715 t31750)
(.stop 47 t35715 t31751))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t35713 t31752)
(.right false 125000000000000000000000000
(.stop 47 t35791 t31754)
(.stop 63 t35791 t31755)))
(.left false 250000000000000000000000000
(.stop 31 t35713 t31756)
(.stop 31 t35791 t31756))))
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35718 t31757)
(.stop 63 t35719 t31757))
(.left false 125000000000000000000000000
(.stop 47 t35718 t31758)
(.stop 63 t35719 t31758)))
(.right true 412812500000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t35718 t31759)
(.stop 95 t35719 t31759))
(.left false 125000000000000000000000000
(.stop 63 t35718 t31760)
(.right true 503828125000000000000000000
(.stop 63 t35719 t31763)
(.stop 63 t35719 t31764)))))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t35714 t31765)
(.stop 95 t35714 t31766))
(.right false 312500000000000000000000000
(.stop 63 t35714 t31838)
(.stop 95 t35714 t31839)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35717 t31757)
(.right false 312500000000000000000000000
(.stop 95 t35716 t31765)
(.stop 95 t35716 t31766)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35715 t31769)
(.stop 47 t35715 t31770))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35717 t31771)
(.stop 63 t35716 t31771))
(.stop 63 t35715 t31772)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35721 t31759)
(.left false 312500000000000000000000000
(.stop 95 t35722 t31759)
(.stop 95 t35723 t31759)))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35721 t31763)
(.right false 437500000000000000000000000
(.stop 63 t35720 t31773)
(.stop 95 t35720 t31774)))
(.stop 95 t35714 t31764)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35733 t31759)
(.stop 95 t35732 t31759))
(.right false 437500000000000000000000000
(.stop 127 t35716 t31761)
(.left false 437500000000000000000000000
(.stop 95 t35724 t31762)
(.stop 95 t35725 t31762))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35717 t31763)
(.stop 63 t35717 t31764))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35716 t31773)
(.stop 95 t35716 t31774))
(.stop 95 t35716 t31764)))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t35713 t31775)
(.right true 795078125000000000000000000
(.stop 47 t35713 t31779)
(.stop 47 t35713 t31780)))
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t35791 t31777)
(.stop 47 t35791 t31778))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35714 t31779)
(.stop 47 t35714 t31780))
(.right true 795078125000000000000000000
(.stop 63 t35715 t31779)
(.stop 47 t35715 t31780)))))
(.right false 375000000000000000000000000
(.stop 47 t35792 t31782)
(.left false 250000000000000000000000000
(.stop 31 t35713 t31783)
(.stop 31 t35791 t31783))))))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35739 t31746)
(.stop 95 t35738 t31746))
(.right true 503828125000000000000000000
(.stop 63 t35793 t31786)
(.stop 47 t35793 t31787)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35743 t31746)
(.right false 62500000000000000000000000
(.stop 95 t35740 t31784)
(.left false 687500000000000000000000000
(.stop 63 t35741 t31785)
(.stop 95 t35742 t31785))))
(.left true 255000000000000000000000000
(.stop 63 t35743 t31747)
(.right true 503828125000000000000000000
(.stop 95 t35740 t31786)
(.stop 47 t35740 t31787)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35739 t31744)
(.right false 187500000000000000000000000
(.stop 95 t35738 t31748)
(.stop 95 t35738 t31749)))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35739 t31750)
(.stop 95 t35738 t31750))
(.stop 63 t35793 t31751)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35743 t31744)
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35741 t31748)
(.stop 95 t35742 t31748))
(.left false 687500000000000000000000000
(.stop 95 t35741 t31749)
(.right false 218750000000000000000000000
(.stop 95 t35742 t31793)
(.stop 127 t35742 t31794)))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35743 t31750)
(.stop 47 t35743 t31751))
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35740 t31788)
(.stop 95 t35740 t31789))
(.stop 63 t35740 t31751))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t35793 t31754)
(.stop 47 t35794 t31754))
(.left false 625000000000000000000000000
(.stop 47 t35793 t31755)
(.right true 795078125000000000000000000
(.stop 47 t35794 t31798)
(.stop 47 t35794 t31799))))
(.stop 47 t35795 t31756)))
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35757 t31746)
(.right false 62500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31784)
(.stop 95 t35756 t31784))
(.left false 812500000000000000000000000
(.stop 95 t35755 t31785)
(.right false 93750000000000000000000000
(.stop 95 t35756 t31801)
(.right true 358203125000000000000000000
(.stop 95 t35756 t31807)
(.stop 95 t35756 t31808))))))
(.left true 255000000000000000000000000
(.stop 63 t35757 t31747)
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t35789 t31803)
(.stop 95 t35789 t31804))
(.stop 63 t35789 t31787))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35768 t31746)
(.right false 62500000000000000000000000
(.left false 937500000000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t35771 t31805)
(.right true 358203125000000000000000000
(.stop 95 t35771 t32579)
(.stop 95 t35771 t32580)))
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35774 t32581)
(.stop 95 t35774 t32582))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t32579)
(.stop 95 t35764 t32579))
(.left true 318750000000000000000000000
(.stop 63 t35765 t32580)
(.stop 95 t35764 t32580)))))
(.left false 937500000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35763 t31809)
(.stop 95 t35762 t31809))
(.stop 95 t35771 t31810))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35763 t31807)
(.stop 95 t35762 t31807))
(.left true 318750000000000000000000000
(.stop 63 t35763 t31808)
(.stop 95 t35762 t31808))))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t31809)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31809)
(.stop 95 t35767 t31809)))
(.left true 318750000000000000000000000
(.stop 63 t35765 t31810)
(.stop 95 t35764 t31810)))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35765 t31807)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31807)
(.stop 127 t35767 t31807)))
(.left true 318750000000000000000000000
(.stop 63 t35765 t31808)
(.left false 968750000000000000000000000
(.stop 95 t35766 t31808)
(.stop 95 t35767 t31808))))))))
(.left true 255000000000000000000000000
(.stop 63 t35768 t31747)
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35771 t31803)
(.stop 95 t35774 t31803))
(.left false 937500000000000000000000000
(.stop 95 t35771 t31804)
(.right true 453769531250000000000000000
(.stop 95 t35774 t35796)
(.stop 63 t35774 t35797))))
(.right false 62500000000000000000000000
(.stop 63 t35790 t35798)
(.stop 63 t35790 t35799))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35757 t31744)
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t35755 t31791)
(.right true 358203125000000000000000000
(.stop 95 t35755 t31811)
(.stop 95 t35755 t31812)))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35759 t31813)
(.stop 95 t35758 t31813))
(.stop 95 t35756 t31814))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35759 t31811)
(.stop 95 t35758 t31811))
(.left true 318750000000000000000000000
(.stop 63 t35759 t31812)
(.stop 95 t35758 t31812)))))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35755 t31815)
(.stop 95 t35755 t31816))
(.right true 358203125000000000000000000
(.stop 127 t35755 t31795)
(.stop 127 t35755 t31796)))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35759 t31815)
(.stop 127 t35758 t31815))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31816)
(.stop 127 t35758 t31816)))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35759 t31795)
(.stop 127 t35758 t31795))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31796)
(.stop 127 t35758 t31796)))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35757 t31750)
(.stop 47 t35757 t31751))
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35755 t31788)
(.stop 95 t35756 t31788))
(.left false 812500000000000000000000000
(.stop 95 t35755 t31789)
(.right true 453769531250000000000000000
(.stop 95 t35756 t31817)
(.stop 63 t35756 t31818))))
(.right false 187500000000000000000000000
(.stop 63 t35789 t31819)
(.stop 63 t35789 t31820)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t35776 t31744)
(.stop 63 t35775 t31744))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 63 t35763 t31813)
(.left false 906250000000000000000000000
(.stop 95 t35769 t31813)
(.stop 95 t35770 t31813)))
(.left true 318750000000000000000000000
(.stop 63 t35763 t31814)
(.left false 906250000000000000000000000
(.stop 95 t35769 t31814)
(.stop 95 t35770 t31814))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31811)
(.left false 906250000000000000000000000
(.stop 95 t35769 t31811)
(.stop 127 t35770 t31811)))
(.left true 318750000000000000000000000
(.stop 95 t35763 t31812)
(.left false 906250000000000000000000000
(.stop 95 t35769 t31812)
(.stop 127 t35770 t31812)))))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31813)
(.left false 968750000000000000000000000
(.stop 127 t35766 t31813)
(.right false 140625000000000000000000000
(.stop 127 t35767 t32587)
(.stop 127 t35767 t32588))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31814)
(.left false 968750000000000000000000000
(.stop 127 t35766 t31814)
(.right true 380957031250000000000000000
(.stop 95 t35767 t35800)
(.stop 95 t35767 t35801)))))
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31811)
(.left false 968750000000000000000000000
(.right false 171875000000000000000000000
(.stop 127 t35766 t32589)
(.stop 127 t35766 t32590))
(.right false 171875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t35772 t32589)
(.stop 127 t35773 t32589))
(.left false 984375000000000000000000000
(.stop 127 t35772 t32590)
(.stop 127 t35773 t32590)))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31812)
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 95 t35766 t32591)
(.stop 95 t35766 t32592))
(.right true 380957031250000000000000000
(.stop 127 t35767 t32591)
(.stop 95 t35767 t32592)))))))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31815)
(.left false 906250000000000000000000000
(.stop 127 t35769 t31815)
(.stop 127 t35770 t31815)))
(.left true 318750000000000000000000000
(.stop 95 t35763 t31816)
(.left false 906250000000000000000000000
(.stop 127 t35769 t31816)
(.right true 380957031250000000000000000
(.stop 95 t35770 t31823)
(.stop 95 t35770 t31824)))))
(.left true 318750000000000000000000000
(.stop 95 t35763 t31794)
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t35769 t31795)
(.stop 127 t35770 t31795))
(.left false 906250000000000000000000000
(.stop 127 t35769 t31796)
(.right true 380957031250000000000000000
(.stop 127 t35770 t31821)
(.stop 95 t35770 t31822))))))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31815)
(.left false 968750000000000000000000000
(.right false 203125000000000000000000000
(.stop 127 t35766 t32593)
(.stop 127 t35766 t32594))
(.right false 203125000000000000000000000
(.stop 191 t35767 t32593)
(.stop 159 t35767 t32594))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31816)
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35766 t31823)
(.stop 95 t35766 t31824))
(.right true 380957031250000000000000000
(.stop 159 t35767 t31823)
(.stop 95 t35767 t31824)))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31794)
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t35766 t31795)
(.right false 234375000000000000000000000
(.stop 127 t35767 t32595)
(.stop 127 t35767 t32596)))
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35766 t31821)
(.stop 95 t35766 t31822))
(.right true 380957031250000000000000000
(.stop 159 t35767 t31821)
(.stop 127 t35767 t31822)))))))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35768 t31750)
(.stop 63 t35768 t31751))
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35771 t31825)
(.stop 63 t35771 t31826))
(.right true 453769531250000000000000000
(.right false 156250000000000000000000000
(.stop 95 t35774 t35802)
(.stop 95 t35774 t35803))
(.stop 95 t35774 t31826)))
(.stop 95 t35790 t31819))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 218750000000000000000000000
(.stop 95 t35771 t31827)
(.stop 95 t35771 t31828))
(.stop 95 t35771 t31818))
(.right true 453769531250000000000000000
(.right false 218750000000000000000000000
(.stop 95 t35774 t31827)
(.left true 318750000000000000000000000
(.stop 63 t35765 t31828)
(.stop 95 t35764 t31828)))
(.stop 95 t35774 t31818)))
(.left false 937500000000000000000000000
(.stop 63 t35771 t31820)
(.stop 63 t35774 t31820))))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35804 t31831)
(.stop 47 t35804 t31832))
(.right true 795078125000000000000000000
(.stop 63 t35805 t31831)
(.stop 47 t35805 t31832)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35804 t31798)
(.stop 47 t35804 t31799))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t35768 t31798)
(.stop 47 t35790 t31798))
(.stop 47 t35805 t31799))))
(.right false 125000000000000000000000000
(.stop 47 t35806 t31834)
(.stop 47 t35806 t31835)))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t35739 t31765)
(.stop 95 t35739 t31766))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35744 t31765)
(.stop 95 t35745 t31765))
(.left false 562500000000000000000000000
(.stop 95 t35744 t31766)
(.stop 95 t35745 t31766))))
(.right false 312500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35739 t31838)
(.right true 503828125000000000000000000
(.stop 95 t35738 t31769)
(.stop 63 t35738 t31770)))
(.left true 255000000000000000000000000
(.stop 95 t35739 t31839)
(.right true 503828125000000000000000000
(.stop 95 t35738 t31771)
(.stop 63 t35738 t31772)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35749 t31757)
(.stop 95 t35748 t31757))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35741 t31765)
(.right false 281250000000000000000000000
(.stop 127 t35742 t31836)
(.stop 191 t35742 t31837)))
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35753 t31766)
(.stop 127 t35752 t31766))
(.left true 318750000000000000000000000
(.stop 95 t35747 t31766)
(.right false 343750000000000000000000000
(.stop 127 t35746 t31844)
(.stop 127 t35746 t31845))))))
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35743 t31838)
(.right true 503828125000000000000000000
(.stop 63 t35743 t31771)
(.stop 63 t35743 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35741 t31769)
(.stop 95 t35742 t31769))
(.stop 63 t35740 t31770))
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35741 t31771)
(.stop 95 t35742 t31771))
(.stop 95 t35740 t31772))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35751 t31759)
(.stop 95 t35750 t31759))
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35744 t31761)
(.stop 127 t35745 t31761))
(.left false 562500000000000000000000000
(.stop 127 t35744 t31762)
(.stop 127 t35745 t31762))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t35739 t31773)
(.stop 95 t35739 t31774))
(.stop 95 t35739 t31764))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t35738 t31773)
(.left false 562500000000000000000000000
(.stop 95 t35744 t31774)
(.stop 95 t35745 t31774)))
(.right false 437500000000000000000000000
(.stop 63 t35738 t31852)
(.stop 95 t35738 t31853)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35749 t31759)
(.stop 95 t35748 t31759))
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35753 t31761)
(.stop 127 t35752 t31761))
(.left true 318750000000000000000000000
(.stop 95 t35747 t31761)
(.stop 159 t35746 t31761)))
(.left true 318750000000000000000000000
(.stop 127 t35754 t31762)
(.left false 687500000000000000000000000
(.stop 127 t35752 t31762)
(.stop 127 t35746 t31762)))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35749 t31763)
(.stop 95 t35748 t31763))
(.right false 437500000000000000000000000
(.stop 63 t35743 t31852)
(.stop 63 t35743 t31853)))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35741 t31773)
(.stop 127 t35742 t31773))
(.left false 687500000000000000000000000
(.stop 127 t35741 t31774)
(.stop 159 t35742 t31774)))
(.right false 437500000000000000000000000
(.stop 95 t35740 t31852)
(.stop 95 t35740 t31853)))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35761 t31757)
(.stop 95 t35760 t31757))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t35755 t31840)
(.stop 127 t35755 t31841))
(.left true 318750000000000000000000000
(.stop 95 t35778 t31837)
(.stop 159 t35777 t31837)))
(.right false 281250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35759 t31836)
(.right true 358203125000000000000000000
(.stop 127 t35758 t31840)
(.stop 159 t35758 t31841)))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31837)
(.right true 358203125000000000000000000
(.stop 127 t35758 t31842)
(.stop 127 t35758 t31843)))))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35778 t31766)
(.right false 343750000000000000000000000
(.stop 127 t35777 t31844)
(.stop 127 t35777 t31845)))
(.left true 318750000000000000000000000
(.stop 127 t35759 t31766)
(.right false 343750000000000000000000000
(.stop 191 t35758 t31844)
(.stop 127 t35758 t31845))))))
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35757 t31769)
(.stop 63 t35757 t31770))
(.right true 503828125000000000000000000
(.stop 95 t35757 t31771)
(.stop 63 t35757 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35755 t31769)
(.right true 453769531250000000000000000
(.stop 127 t35756 t31866)
(.stop 95 t35756 t31867)))
(.stop 95 t35789 t31770))
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35755 t31850)
(.stop 95 t35755 t31851))
(.right true 453769531250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35759 t31850)
(.stop 127 t35758 t31850))
(.stop 95 t35756 t31851)))
(.stop 95 t35789 t31772)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35776 t31757)
(.stop 127 t35775 t31757))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.right false 281250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31836)
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t35769 t31840)
(.stop 127 t35770 t31840))
(.left false 906250000000000000000000000
(.stop 127 t35769 t31841)
(.stop 159 t35770 t31841))))
(.left true 318750000000000000000000000
(.stop 95 t35763 t31837)
(.right true 358203125000000000000000000
(.stop 159 t35762 t31842)
(.left false 906250000000000000000000000
(.stop 127 t35769 t31843)
(.stop 127 t35770 t31843)))))
(.right false 281250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31836)
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t35766 t31840)
(.stop 127 t35767 t31840))
(.left false 968750000000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35766 t31868)
(.stop 127 t35766 t31869))
(.right true 380957031250000000000000000
(.stop 127 t35767 t31868)
(.stop 127 t35767 t31869)))))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31837)
(.right true 358203125000000000000000000
(.stop 159 t35764 t31842)
(.left false 968750000000000000000000000
(.stop 159 t35766 t31843)
(.stop 159 t35767 t31843))))))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35763 t31766)
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t35762 t31846)
(.stop 159 t35762 t31847))
(.stop 159 t35762 t31845)))
(.left true 318750000000000000000000000
(.stop 127 t35765 t31766)
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t35764 t31846)
(.stop 159 t35764 t31847))
(.stop 191 t35764 t31845))))))
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35768 t31769)
(.stop 63 t35768 t31770))
(.right true 503828125000000000000000000
(.stop 95 t35768 t31771)
(.stop 63 t35768 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.stop 95 t35771 t31872)
(.stop 127 t35771 t31873))
(.stop 95 t35771 t31867))
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31872)
(.stop 95 t35764 t31872))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31873)
(.stop 127 t35764 t31873)))
(.stop 95 t35774 t31867)))
(.left false 937500000000000000000000000
(.stop 95 t35771 t31770)
(.stop 95 t35774 t31770)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31850)
(.stop 127 t35762 t31850))
(.stop 95 t35771 t31851))
(.right true 453769531250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35765 t31850)
(.right false 343750000000000000000000000
(.stop 127 t35764 t31874)
(.stop 127 t35764 t31875)))
(.stop 127 t35774 t31851)))
(.left false 937500000000000000000000000
(.stop 95 t35771 t31772)
(.stop 95 t35774 t31772)))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35761 t31759)
(.stop 95 t35760 t31759))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35761 t31763)
(.stop 95 t35760 t31763))
(.right false 437500000000000000000000000
(.stop 63 t35757 t31852)
(.stop 95 t35757 t31853))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35776 t31759)
(.stop 127 t35775 t31759))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35776 t31763)
(.stop 63 t35776 t31764))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35775 t31773)
(.stop 95 t35775 t31774))
(.stop 95 t35775 t31764)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35778 t31761)
(.stop 159 t35777 t31761))
(.left true 318750000000000000000000000
(.stop 127 t35759 t31761)
(.right true 358203125000000000000000000
(.stop 127 t35758 t31854)
(.stop 159 t35758 t31855))))
(.left true 318750000000000000000000000
(.stop 159 t35782 t31762)
(.left false 812500000000000000000000000
(.stop 127 t35777 t31762)
(.stop 159 t35758 t31762))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35763 t31761)
(.right true 358203125000000000000000000
(.stop 159 t35762 t31854)
(.stop 159 t35762 t31855)))
(.left true 318750000000000000000000000
(.stop 127 t35765 t31761)
(.right true 358203125000000000000000000
(.stop 159 t35764 t31854)
(.stop 191 t35764 t31855))))
(.left true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35763 t31762)
(.stop 127 t35765 t31762))
(.left false 937500000000000000000000000
(.stop 159 t35762 t31762)
(.stop 191 t35764 t31762)))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t35755 t31860)
(.stop 95 t35755 t31861))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31773)
(.right true 453769531250000000000000000
(.stop 127 t35758 t31860)
(.stop 95 t35758 t31861))))
(.left false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35778 t31774)
(.stop 127 t35777 t31774))
(.left true 318750000000000000000000000
(.stop 95 t35759 t31774)
(.stop 127 t35758 t31774))))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31852)
(.stop 95 t35756 t31852))
(.left false 812500000000000000000000000
(.stop 95 t35755 t31853)
(.stop 95 t35756 t31853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31773)
(.right true 453769531250000000000000000
(.stop 127 t35762 t31860)
(.stop 95 t35762 t31861)))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31773)
(.right true 453769531250000000000000000
(.stop 127 t35764 t31860)
(.stop 127 t35764 t31861))))
(.left false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35763 t31774)
(.stop 159 t35762 t31774))
(.left true 318750000000000000000000000
(.stop 95 t35765 t31774)
(.stop 159 t35764 t31774))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35771 t31852)
(.stop 127 t35774 t31852))
(.left false 937500000000000000000000000
(.stop 95 t35771 t31853)
(.stop 127 t35774 t31853)))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35793 t31777)
(.stop 47 t35793 t31778))
(.right true 795078125000000000000000000
(.stop 63 t35794 t31777)
(.stop 47 t35794 t31778)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t35793 t31779)
(.stop 47 t35793 t31780))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35743 t31779)
(.stop 63 t35740 t31779))
(.stop 47 t35794 t31780))))
(.right false 375000000000000000000000000
(.stop 31 t35795 t31782)
(.stop 47 t35795 t31783)))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 47 t35804 t31882)
(.stop 63 t35804 t31883))
(.stop 47 t35804 t31778))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t35768 t31777)
(.stop 63 t35790 t31777))
(.stop 47 t35805 t31778)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35757 t31779)
(.stop 95 t35789 t31779))
(.stop 47 t35804 t31780))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35768 t31779)
(.right false 437500000000000000000000000
(.stop 63 t35790 t35807)
(.stop 63 t35790 t35808)))
(.stop 47 t35805 t31780))))
(.right false 375000000000000000000000000
(.stop 47 t35806 t31782)
(.left false 875000000000000000000000000
(.stop 31 t35804 t31783)
(.stop 47 t35805 t31783))))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t35792 t31884)
(.stop 23 t35792 t31885))
(.right true 2160312500000000000000000000
(.stop 47 t35792 t31886)
(.stop 23 t35792 t31887)))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t35795 t31884)
(.stop 23 t35795 t31885))
(.right true 2160312500000000000000000000
(.stop 31 t35806 t31884)
(.stop 23 t35806 t31885)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 31 t35795 t31886)
(.stop 47 t35806 t31886))
(.left false 750000000000000000000000000
(.stop 23 t35795 t31887)
(.stop 23 t35806 t31887)))))
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t35792 t31888)
(.stop 15 t35792 t31889))
(.right true 3907812500000000000000000000
(.stop 23 t35792 t31891)
(.stop 15 t35792 t31892)))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t35809 t31888)
(.stop 23 t35809 t31889))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t35795 t31891)
(.stop 23 t35806 t31891))
(.stop 23 t35809 t31892))))))
(.right true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35718 t31893)
(.right true 503828125000000000000000000
(.stop 63 t35718 t31894)
(.stop 63 t35718 t31895)))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35726 t31893)
(.stop 95 t35727 t31893))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t35719 t31898)
(.stop 95 t35719 t31899))
(.right false 562500000000000000000000000
(.stop 63 t35719 t31900)
(.stop 63 t35719 t31901)))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t35718 t31928)
(.right true 503828125000000000000000000
(.stop 95 t35718 t32508)
(.right false 687500000000000000000000000
(.stop 63 t35718 t31906)
(.stop 63 t35718 t31907))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35726 t31928)
(.left true 255000000000000000000000000
(.stop 95 t35729 t31928)
(.stop 95 t35728 t31928)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35726 t31904)
(.stop 95 t35727 t31904))
(.left false 187500000000000000000000000
(.stop 95 t35726 t31905)
(.stop 95 t35727 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t35719 t31906)
(.left false 187500000000000000000000000
(.stop 63 t35726 t31907)
(.stop 95 t35727 t31907)))))))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35731 t31893)
(.stop 95 t35730 t31893))
(.left false 312500000000000000000000000
(.stop 95 t35722 t31893)
(.stop 127 t35723 t31893)))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t35721 t31898)
(.stop 95 t35721 t31899))
(.left false 312500000000000000000000000
(.stop 95 t35722 t31894)
(.stop 127 t35723 t31894)))
(.right false 562500000000000000000000000
(.stop 95 t35714 t31900)
(.left true 255000000000000000000000000
(.stop 63 t35721 t31901)
(.stop 95 t35720 t31901)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35733 t31893)
(.stop 95 t35732 t31893))
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35724 t31896)
(.stop 95 t35724 t31897))
(.right false 562500000000000000000000000
(.stop 95 t35725 t31896)
(.stop 127 t35725 t31897))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35733 t31894)
(.stop 95 t35732 t31894))
(.right false 562500000000000000000000000
(.stop 63 t35717 t31900)
(.stop 95 t35717 t31901)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35716 t31898)
(.stop 159 t35716 t31899))
(.right false 562500000000000000000000000
(.stop 95 t35716 t31900)
(.stop 95 t35716 t31901))))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35731 t31928)
(.right false 687500000000000000000000000
(.stop 95 t35730 t31902)
(.stop 95 t35730 t31903)))
(.left false 312500000000000000000000000
(.stop 127 t35722 t31928)
(.right false 687500000000000000000000000
(.stop 95 t35723 t31902)
(.stop 95 t35723 t31903))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35721 t31904)
(.left true 148750000000000000000000000
(.stop 63 t35731 t31905)
(.stop 95 t35730 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t35721 t31906)
(.stop 95 t35721 t31907)))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35722 t31904)
(.stop 95 t35722 t31905))
(.right false 687500000000000000000000000
(.stop 95 t35723 t31904)
(.stop 95 t35723 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t35720 t31906)
(.left false 312500000000000000000000000
(.stop 95 t35722 t31907)
(.stop 95 t35723 t31907))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35733 t31928)
(.stop 127 t35732 t31928))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35733 t32508)
(.right false 687500000000000000000000000
(.stop 95 t35732 t31904)
(.stop 95 t35732 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t35717 t31906)
(.left true 148750000000000000000000000
(.stop 63 t35733 t31907)
(.stop 95 t35732 t31907)))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35724 t31902)
(.stop 127 t35724 t31903))
(.right false 687500000000000000000000000
(.stop 127 t35725 t31902)
(.stop 127 t35725 t31903)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35724 t31904)
(.stop 95 t35724 t31905))
(.right false 687500000000000000000000000
(.stop 95 t35725 t31904)
(.stop 127 t35725 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t35716 t31906)
(.stop 191 t35716 t31907))))))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t35713 t31915)
(.stop 47 t35713 t31916))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t35714 t31915)
(.stop 47 t35714 t31916))
(.right true 795078125000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t35715 t31931)
(.stop 63 t35715 t31932))
(.stop 47 t35715 t31916))))
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t35718 t31917)
(.right false 687500000000000000000000000
(.stop 63 t35719 t31919)
(.stop 63 t35719 t31920)))
(.stop 63 t35713 t31918))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35714 t31919)
(.stop 95 t35714 t31920))
(.stop 47 t35714 t31918))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35717 t31919)
(.stop 63 t35717 t31920))
(.stop 127 t35716 t31917))
(.stop 63 t35715 t31918)))))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t35713 t31921)
(.stop 47 t35791 t31921))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35713 t31923)
(.stop 31 t35713 t31924))
(.right true 1231953125000000000000000000
(.stop 47 t35791 t31923)
(.stop 31 t35791 t31924))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35751 t31893)
(.stop 95 t35750 t31893))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35751 t31894)
(.stop 95 t35750 t31894))
(.right false 562500000000000000000000000
(.stop 63 t35739 t31900)
(.stop 95 t35739 t31901))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35749 t31893)
(.stop 95 t35748 t31893))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35749 t31894)
(.stop 63 t35749 t31895))
(.right true 503828125000000000000000000
(.stop 95 t35748 t31894)
(.stop 95 t35748 t31895)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35744 t31896)
(.stop 127 t35745 t31896))
(.left false 562500000000000000000000000
(.stop 127 t35744 t31897)
(.stop 127 t35745 t31897)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35744 t31898)
(.stop 95 t35745 t31898))
(.left false 562500000000000000000000000
(.stop 95 t35744 t31899)
(.stop 127 t35745 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t35738 t31900)
(.stop 95 t35738 t31901))))
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35754 t31896)
(.stop 191 t35784 t31896))
(.left true 318750000000000000000000000
(.stop 127 t35754 t31897)
(.stop 159 t35784 t31897)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35741 t31898)
(.stop 127 t35742 t31898))
(.left true 318750000000000000000000000
(.stop 127 t35754 t31899)
(.stop 159 t35784 t31899)))
(.right false 562500000000000000000000000
(.stop 127 t35740 t31900)
(.stop 127 t35740 t31901))))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35751 t31928)
(.stop 127 t35750 t31928))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35751 t32508)
(.stop 95 t35751 t31927))
(.right true 503828125000000000000000000
(.stop 127 t35750 t32508)
(.right false 687500000000000000000000000
(.stop 95 t35750 t31906)
(.stop 95 t35750 t31907)))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35749 t31928)
(.stop 127 t35748 t31928))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35749 t32508)
(.stop 95 t35749 t31927))
(.right true 503828125000000000000000000
(.stop 127 t35748 t32508)
(.stop 127 t35748 t31927)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35787 t31902)
(.stop 127 t35787 t31903))
(.left false 562500000000000000000000000
(.stop 159 t35785 t31928)
(.stop 159 t35786 t31928)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35744 t31904)
(.stop 127 t35745 t31904))
(.left true 318750000000000000000000000
(.stop 127 t35787 t31905)
(.stop 159 t35810 t31905)))
(.right false 687500000000000000000000000
(.stop 127 t35738 t31906)
(.stop 127 t35738 t31907))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35754 t31902)
(.stop 127 t35754 t31903))
(.right false 687500000000000000000000000
(.stop 159 t35784 t31902)
(.stop 127 t35784 t31903)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35754 t31904)
(.stop 127 t35754 t31905))
(.right false 687500000000000000000000000
(.stop 127 t35784 t31904)
(.stop 127 t35784 t31905)))
(.right false 687500000000000000000000000
(.stop 127 t35740 t31906)
(.stop 127 t35740 t31907)))))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35761 t31893)
(.stop 127 t35760 t31893))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35761 t31894)
(.stop 63 t35761 t31895))
(.right true 503828125000000000000000000
(.stop 127 t35760 t31894)
(.stop 95 t35760 t31895))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35776 t31893)
(.stop 127 t35775 t31893))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35776 t31894)
(.stop 63 t35776 t31895))
(.right true 503828125000000000000000000
(.stop 127 t35775 t31894)
(.stop 127 t35775 t31895)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t35782 t31896)
(.stop 127 t35782 t31897))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35777 t31896)
(.stop 127 t35758 t31896))
(.stop 159 t35781 t31897)))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 191 t35788 t31896)
(.stop 127 t35788 t31897))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35762 t31896)
(.stop 127 t35764 t31896))
(.stop 159 t35783 t31897))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35782 t31898)
(.left false 812500000000000000000000000
(.stop 127 t35777 t31898)
(.stop 127 t35758 t31898)))
(.left true 318750000000000000000000000
(.stop 127 t35782 t31899)
(.stop 159 t35781 t31899)))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35755 t31900)
(.stop 95 t35756 t31900))
(.left true 318750000000000000000000000
(.stop 95 t35782 t31901)
(.stop 127 t35781 t31901))))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t35788 t31898)
(.left false 937500000000000000000000000
(.stop 127 t35762 t31898)
(.stop 127 t35764 t31898)))
(.left true 318750000000000000000000000
(.stop 127 t35788 t31899)
(.stop 159 t35783 t31899)))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35771 t31900)
(.stop 127 t35774 t31900))
(.left true 318750000000000000000000000
(.stop 127 t35788 t31901)
(.stop 127 t35783 t31901)))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35761 t31928)
(.stop 127 t35760 t31928))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35761 t32508)
(.stop 95 t35761 t31927))
(.right true 503828125000000000000000000
(.stop 127 t35760 t32508)
(.stop 127 t35760 t31927))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35776 t31928)
(.stop 127 t35775 t31928))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35776 t32508)
(.stop 95 t35776 t31927))
(.right true 503828125000000000000000000
(.stop 127 t35775 t32508)
(.stop 127 t35775 t31927)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35782 t31902)
(.stop 127 t35782 t31903))
(.right false 687500000000000000000000000
(.stop 159 t35781 t31902)
(.stop 127 t35781 t31903)))
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35788 t31902)
(.stop 127 t35788 t31903))
(.right false 687500000000000000000000000
(.stop 159 t35783 t31902)
(.stop 127 t35783 t31903))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35782 t31904)
(.stop 127 t35782 t31905))
(.right false 687500000000000000000000000
(.stop 127 t35781 t31904)
(.stop 127 t35781 t31905)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35782 t31906)
(.stop 127 t35781 t31906))
(.left true 318750000000000000000000000
(.stop 95 t35782 t31907)
(.stop 127 t35781 t31907))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35788 t31904)
(.stop 127 t35788 t31905))
(.right false 687500000000000000000000000
(.stop 127 t35783 t31904)
(.stop 127 t35783 t31905)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35788 t31906)
(.stop 127 t35783 t31906))
(.left true 318750000000000000000000000
(.stop 95 t35788 t31907)
(.stop 127 t35783 t31907)))))))))
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35739 t31915)
(.stop 95 t35738 t31915))
(.stop 47 t35793 t31916))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35743 t31915)
(.stop 95 t35740 t31915))
(.stop 47 t35794 t31916)))
(.right true 1231953125000000000000000000
(.stop 47 t35795 t31933)
(.stop 31 t35795 t31934)))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35739 t31919)
(.stop 95 t35739 t31920))
(.right false 687500000000000000000000000
(.stop 63 t35738 t31919)
(.stop 95 t35738 t31920)))
(.stop 95 t35793 t31918))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35743 t31919)
(.stop 95 t35743 t31920))
(.right false 687500000000000000000000000
(.stop 63 t35740 t31919)
(.stop 95 t35740 t31920)))
(.left true 255000000000000000000000000
(.stop 63 t35743 t31918)
(.stop 63 t35740 t31918))))
(.right true 1231953125000000000000000000
(.stop 63 t35795 t31923)
(.stop 31 t35795 t31924))))
(.right false 625000000000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35757 t31915)
(.stop 95 t35789 t31915))
(.stop 47 t35804 t31916))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t35768 t31931)
(.stop 63 t35768 t31932))
(.right false 562500000000000000000000000
(.stop 63 t35790 t31931)
(.stop 95 t35790 t31932)))
(.stop 63 t35805 t31916)))
(.right true 1231953125000000000000000000
(.stop 47 t35806 t31933)
(.stop 31 t35806 t31934)))
(.right true 995312500000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35761 t31917)
(.stop 95 t35760 t31917))
(.stop 63 t35757 t31918))
(.right true 795078125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35776 t31917)
(.stop 95 t35775 t31917))
(.stop 95 t35768 t31918)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35789 t31919)
(.stop 95 t35789 t31920))
(.stop 63 t35789 t31918))
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35790 t31919)
(.stop 95 t35790 t31920))
(.stop 63 t35790 t31918))))
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t35804 t31923)
(.stop 47 t35805 t31923))
(.stop 47 t35806 t31924)))))))
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35718 t31935)
(.stop 95 t35718 t31936))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35718 t31937)
(.stop 95 t35718 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35718 t31941)
(.left false 62500000000000000000000000
(.stop 63 t35811 t31942)
(.stop 95 t35812 t31942)))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35726 t31935)
(.stop 95 t35726 t31936))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35729 t31935)
(.stop 95 t35729 t31936))
(.right false 812500000000000000000000000
(.stop 95 t35728 t31935)
(.stop 95 t35728 t31936))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35726 t31937)
(.stop 95 t35726 t31938))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35729 t31937)
(.stop 95 t35728 t31937))
(.left true 255000000000000000000000000
(.stop 95 t35729 t31938)
(.stop 95 t35728 t31938))))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35726 t31941)
(.stop 95 t35727 t31941))
(.left false 187500000000000000000000000
(.stop 95 t35726 t31942)
(.left true 255000000000000000000000000
(.stop 95 t35729 t31942)
(.stop 95 t35728 t31942)))))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35718 t31962)
(.left false 62500000000000000000000000
(.stop 95 t35811 t32038)
(.stop 95 t35812 t32038)))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35811 t32020)
(.stop 95 t35812 t32020))
(.left false 62500000000000000000000000
(.stop 95 t35811 t32044)
(.stop 95 t35812 t32044)))
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35811 t32045)
(.stop 95 t35812 t32045))
(.left false 62500000000000000000000000
(.stop 95 t35811 t32046)
(.right true 562988281250000000000000000
(.stop 95 t35812 t32030)
(.stop 95 t35812 t31993))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35726 t31962)
(.stop 95 t35726 t32038))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35729 t31962)
(.stop 95 t35729 t32038))
(.right false 937500000000000000000000000
(.stop 95 t35728 t31962)
(.stop 95 t35728 t32038))))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t35726 t32020)
(.left true 255000000000000000000000000
(.stop 95 t35729 t32020)
(.stop 95 t35728 t32020)))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35726 t31981)
(.stop 95 t35726 t31982))
(.left true 255000000000000000000000000
(.stop 95 t35729 t32044)
(.stop 95 t35728 t32044))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35814 t32045)
(.stop 95 t35813 t32045))
(.left true 255000000000000000000000000
(.stop 95 t35729 t32045)
(.stop 95 t35728 t32045)))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35726 t32030)
(.stop 95 t35726 t31993))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35729 t32030)
(.stop 95 t35729 t31993))
(.stop 127 t35728 t32046))))))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35731 t32064)
(.left false 312500000000000000000000000
(.stop 95 t35734 t32064)
(.stop 95 t35735 t32064)))
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35722 t31935)
(.stop 95 t35722 t31936))
(.right false 812500000000000000000000000
(.stop 95 t35723 t31935)
(.stop 95 t35723 t31936))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35731 t31937)
(.stop 95 t35731 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35730 t31937)
(.stop 127 t35730 t31938)))
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35731 t31941)
(.stop 95 t35730 t31941))
(.left true 148750000000000000000000000
(.stop 95 t35731 t31942)
(.stop 127 t35730 t31942))))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35722 t31937)
(.stop 95 t35722 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35723 t31937)
(.stop 95 t35723 t31938)))
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35722 t31941)
(.stop 95 t35723 t31941))
(.left false 312500000000000000000000000
(.stop 95 t35722 t31942)
(.stop 95 t35723 t31942))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35731 t31962)
(.stop 95 t35731 t32038))
(.right false 937500000000000000000000000
(.stop 127 t35730 t31962)
(.stop 127 t35730 t32038)))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35731 t32020)
(.left false 312500000000000000000000000
(.stop 95 t35734 t32020)
(.stop 95 t35735 t32020)))
(.left true 148750000000000000000000000
(.stop 95 t35731 t32044)
(.left false 312500000000000000000000000
(.stop 95 t35734 t32044)
(.stop 95 t35735 t32044))))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 127 t35731 t32045)
(.left false 312500000000000000000000000
(.stop 95 t35734 t32045)
(.stop 95 t35735 t32045)))
(.left true 148750000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35731 t32030)
(.stop 95 t35731 t31993))
(.left false 312500000000000000000000000
(.stop 95 t35734 t32046)
(.stop 95 t35735 t32046))))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35722 t31962)
(.stop 95 t35722 t32038))
(.right false 937500000000000000000000000
(.stop 127 t35723 t31962)
(.stop 127 t35723 t32038)))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35722 t32020)
(.stop 95 t35722 t32044))
(.right true 503828125000000000000000000
(.stop 95 t35722 t32045)
(.stop 127 t35722 t32046)))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35723 t32020)
(.stop 127 t35723 t32045))
(.right false 937500000000000000000000000
(.stop 95 t35723 t32044)
(.stop 127 t35723 t32046)))))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35733 t32064)
(.right false 812500000000000000000000000
(.stop 95 t35732 t31935)
(.stop 95 t35732 t31936)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35733 t31937)
(.stop 95 t35733 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35733 t31941)
(.stop 95 t35733 t31942)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35732 t31937)
(.stop 95 t35732 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35732 t31941)
(.stop 95 t35732 t31942)))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35724 t31935)
(.stop 127 t35724 t31936))
(.right false 812500000000000000000000000
(.stop 127 t35725 t31935)
(.stop 127 t35725 t31936)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35724 t31937)
(.stop 127 t35724 t31938))
(.right false 812500000000000000000000000
(.stop 127 t35725 t31937)
(.stop 127 t35725 t31938)))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35724 t31941)
(.stop 95 t35725 t31941))
(.left false 437500000000000000000000000
(.stop 95 t35724 t31942)
(.stop 95 t35725 t31942))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35733 t31962)
(.stop 95 t35733 t32038))
(.right false 937500000000000000000000000
(.stop 95 t35732 t31962)
(.stop 95 t35732 t32038)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35733 t32020)
(.stop 127 t35733 t32044))
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35816 t32045)
(.stop 95 t35815 t32045))
(.right true 562988281250000000000000000
(.stop 127 t35733 t32030)
(.stop 127 t35733 t31993))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35732 t32020)
(.stop 127 t35732 t32045))
(.right false 937500000000000000000000000
(.stop 127 t35732 t32044)
(.stop 159 t35732 t32046)))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35724 t31962)
(.stop 127 t35724 t32038))
(.left true 318750000000000000000000000
(.stop 127 t35737 t32067)
(.stop 159 t35736 t32067)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35724 t32020)
(.stop 127 t35724 t32045))
(.right false 937500000000000000000000000
(.stop 127 t35725 t32020)
(.stop 127 t35725 t32045)))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35724 t32044)
(.stop 95 t35725 t32044))
(.left false 437500000000000000000000000
(.stop 95 t35724 t32046)
(.stop 127 t35725 t32046)))))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35718 t32049)
(.stop 63 t35718 t32050))
(.right false 812500000000000000000000000
(.stop 63 t35719 t32049)
(.left false 187500000000000000000000000
(.stop 63 t35726 t32050)
(.stop 95 t35727 t32050))))
(.left false 125000000000000000000000000
(.stop 63 t35718 t32051)
(.right false 812500000000000000000000000
(.stop 47 t35719 t32052)
(.stop 63 t35719 t32053))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35721 t32049)
(.stop 95 t35720 t32049))
(.left true 255000000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35721 t35817)
(.stop 63 t35721 t35818))
(.stop 95 t35720 t32050)))
(.right false 812500000000000000000000000
(.stop 47 t35714 t32052)
(.stop 63 t35714 t32053)))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35717 t32049)
(.left true 148750000000000000000000000
(.stop 95 t35733 t32050)
(.stop 95 t35732 t32050)))
(.right false 812500000000000000000000000
(.stop 95 t35716 t32049)
(.stop 95 t35716 t32050)))
(.right false 812500000000000000000000000
(.stop 63 t35715 t32052)
(.left true 255000000000000000000000000
(.stop 63 t35717 t32053)
(.stop 63 t35716 t32053))))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35713 t32054)
(.stop 31 t35713 t32055))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t35714 t32054)
(.stop 47 t35715 t32054))
(.stop 31 t35791 t32055))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 63 t35718 t32082)
(.stop 63 t35718 t32083))
(.right true 708613281250000000000000000
(.stop 95 t35718 t32057)
(.stop 63 t35718 t32058)))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35726 t32056)
(.right true 708613281250000000000000000
(.stop 95 t35727 t32082)
(.stop 63 t35727 t32083)))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35726 t32057)
(.stop 63 t35726 t32058))
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35729 t32057)
(.stop 95 t35728 t32057))
(.stop 95 t35727 t32058)))))
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t35718 t32059)
(.stop 63 t35719 t32059))
(.left false 125000000000000000000000000
(.stop 63 t35718 t32060)
(.right true 890644531250000000000000000
(.stop 63 t35719 t35819)
(.stop 47 t35719 t35820)))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35731 t32056)
(.stop 127 t35730 t32056))
(.left false 312500000000000000000000000
(.stop 95 t35722 t32056)
(.stop 95 t35723 t32056)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35731 t32057)
(.stop 95 t35731 t32058))
(.right true 708613281250000000000000000
(.stop 95 t35730 t32057)
(.stop 95 t35730 t32058)))
(.left false 312500000000000000000000000
(.stop 95 t35722 t32061)
(.stop 95 t35723 t32061))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35721 t32059)
(.stop 63 t35720 t32059))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t35721 t35819)
(.stop 63 t35721 t35820))
(.stop 63 t35720 t32060))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35733 t32082)
(.stop 63 t35733 t32083))
(.stop 95 t35732 t32056))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35733 t32057)
(.stop 95 t35733 t32058))
(.stop 127 t35732 t32061)))
(.right false 937500000000000000000000000
(.stop 127 t35716 t32056)
(.left false 437500000000000000000000000
(.stop 95 t35724 t32061)
(.stop 95 t35725 t32061))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t35717 t32059)
(.stop 63 t35716 t32059))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t35717 t35819)
(.stop 63 t35717 t35820))
(.stop 63 t35716 t32060))))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t35713 t32079)
(.stop 47 t35713 t32080))
(.stop 47 t35713 t32063))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t35714 t32079)
(.stop 47 t35714 t32080))
(.right false 937500000000000000000000000
(.stop 47 t35715 t32079)
(.stop 63 t35715 t32080)))
(.stop 47 t35791 t32063))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35751 t32064)
(.stop 127 t35750 t32064))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35751 t31937)
(.stop 95 t35751 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35751 t31941)
(.stop 95 t35751 t31942)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35750 t31937)
(.stop 95 t35750 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35750 t31941)
(.stop 95 t35750 t31942)))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35749 t32064)
(.stop 127 t35748 t32064))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35749 t31937)
(.stop 95 t35749 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35749 t31941)
(.stop 95 t35749 t31942)))
(.right true 503828125000000000000000000
(.stop 159 t35748 t32518)
(.right false 812500000000000000000000000
(.stop 95 t35748 t31941)
(.stop 95 t35748 t31942))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35787 t31935)
(.stop 127 t35787 t31936))
(.left false 562500000000000000000000000
(.stop 159 t35785 t32064)
(.stop 127 t35786 t32064)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35787 t31937)
(.stop 127 t35787 t31938))
(.right false 812500000000000000000000000
(.stop 127 t35810 t31937)
(.stop 127 t35810 t31938)))
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35744 t31941)
(.stop 95 t35745 t31941))
(.left true 318750000000000000000000000
(.stop 127 t35787 t31942)
(.stop 127 t35810 t31942)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 191 t35754 t32064)
(.right false 812500000000000000000000000
(.stop 127 t35784 t31935)
(.stop 127 t35784 t31936)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 319 t35754 t32518)
(.right false 812500000000000000000000000
(.stop 127 t35784 t31937)
(.stop 127 t35784 t31938)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t35754 t31941)
(.stop 127 t35784 t31941))
(.left true 318750000000000000000000000
(.stop 127 t35754 t31942)
(.stop 127 t35784 t31942)))))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35751 t31962)
(.stop 95 t35751 t32038))
(.stop 159 t35750 t32067))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35751 t32020)
(.right true 562988281250000000000000000
(.stop 95 t35751 t31981)
(.stop 95 t35751 t31982)))
(.right true 503828125000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35822 t32045)
(.stop 95 t35821 t32045))
(.left true 79687500000000000000000000
(.stop 95 t35822 t32046)
(.stop 95 t35821 t32046))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35750 t32020)
(.stop 95 t35750 t32045))
(.right false 937500000000000000000000000
(.stop 95 t35750 t32044)
(.stop 127 t35750 t32046)))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35749 t31962)
(.stop 95 t35749 t32038))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35749 t32020)
(.left true 79687500000000000000000000
(.stop 95 t35824 t32045)
(.stop 95 t35823 t32045)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35824 t32044)
(.stop 95 t35823 t32044))
(.left true 79687500000000000000000000
(.stop 95 t35824 t32046)
(.stop 95 t35823 t32046)))))
(.right true 412812500000000000000000000
(.stop 127 t35748 t32067)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35748 t32020)
(.stop 95 t35748 t32045))
(.right false 937500000000000000000000000
(.stop 95 t35748 t32044)
(.stop 95 t35748 t32046))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35787 t31962)
(.stop 127 t35787 t32038))
(.left false 562500000000000000000000000
(.stop 127 t35785 t32067)
(.stop 127 t35786 t32067)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35787 t32020)
(.stop 127 t35787 t32045))
(.right false 937500000000000000000000000
(.stop 127 t35810 t32020)
(.stop 127 t35810 t32045)))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35787 t32044)
(.stop 127 t35810 t32044))
(.left true 318750000000000000000000000
(.stop 127 t35787 t32046)
(.stop 127 t35810 t32046)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t35754 t32067)
(.stop 159 t35784 t32067))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 255 t35754 t32072)
(.stop 159 t35784 t32072))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35754 t32044)
(.stop 127 t35754 t32046))
(.right false 937500000000000000000000000
(.stop 127 t35784 t32044)
(.stop 95 t35784 t32046))))))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t35761 t32064)
(.left true 79687500000000000000000000
(.stop 95 t35826 t32064)
(.stop 95 t35825 t32064)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35761 t31937)
(.stop 95 t35761 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35761 t31941)
(.stop 95 t35761 t31942)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35776 t31937)
(.stop 95 t35776 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35776 t31941)
(.left true 79687500000000000000000000
(.stop 95 t35826 t31942)
(.stop 95 t35825 t31942))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t35760 t32064)
(.right true 503828125000000000000000000
(.stop 127 t35760 t32518)
(.right false 812500000000000000000000000
(.stop 95 t35760 t31941)
(.stop 95 t35760 t31942))))
(.right true 412812500000000000000000000
(.stop 127 t35775 t32064)
(.right true 503828125000000000000000000
(.stop 127 t35775 t32518)
(.right false 812500000000000000000000000
(.stop 95 t35775 t31941)
(.stop 95 t35775 t31942))))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35761 t31962)
(.stop 95 t35761 t32038))
(.right false 937500000000000000000000000
(.stop 95 t35776 t31962)
(.stop 95 t35776 t32038)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35828 t32020)
(.stop 95 t35827 t32020))
(.left true 79687500000000000000000000
(.stop 95 t35828 t32045)
(.stop 95 t35827 t32045)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35828 t32044)
(.stop 95 t35827 t32044))
(.left true 79687500000000000000000000
(.stop 95 t35828 t32046)
(.stop 95 t35827 t32046))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35826 t32020)
(.stop 95 t35825 t32020))
(.left true 79687500000000000000000000
(.stop 95 t35826 t32045)
(.stop 95 t35825 t32045)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35826 t32044)
(.stop 95 t35825 t32044))
(.left true 79687500000000000000000000
(.stop 95 t35826 t32046)
(.stop 95 t35825 t32046))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t35760 t32067)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35760 t32020)
(.stop 95 t35760 t32045))
(.right false 937500000000000000000000000
(.stop 95 t35760 t32044)
(.stop 95 t35760 t32046))))
(.right true 412812500000000000000000000
(.stop 127 t35775 t32067)
(.right true 503828125000000000000000000
(.stop 159 t35775 t32072)
(.right false 937500000000000000000000000
(.stop 95 t35775 t32044)
(.stop 95 t35775 t32046)))))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t35782 t32064)
(.stop 159 t35781 t32064))
(.left true 318750000000000000000000000
(.stop 159 t35788 t32064)
(.stop 159 t35783 t32064)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 191 t35782 t32518)
(.stop 191 t35781 t32518))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35782 t31941)
(.stop 95 t35782 t31942))
(.right false 812500000000000000000000000
(.stop 127 t35781 t31941)
(.stop 95 t35781 t31942))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t35788 t32518)
(.stop 159 t35783 t32518))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35788 t31941)
(.stop 95 t35788 t31942))
(.right false 812500000000000000000000000
(.stop 95 t35783 t31941)
(.stop 95 t35783 t31942))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35782 t32067)
(.stop 127 t35781 t32067))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t35782 t32072)
(.stop 127 t35781 t32072))
(.left true 318750000000000000000000000
(.stop 191 t35782 t32073)
(.stop 127 t35781 t32073))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35788 t32067)
(.stop 127 t35783 t32067))
(.left true 318750000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35788 t32072)
(.stop 159 t35788 t32073))
(.right true 503828125000000000000000000
(.stop 127 t35783 t32072)
(.stop 127 t35783 t32073))))))))
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35751 t32049)
(.stop 95 t35750 t32049))
(.left true 148750000000000000000000000
(.stop 95 t35751 t32050)
(.stop 95 t35750 t32050)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35749 t32049)
(.stop 95 t35749 t32050))
(.right false 812500000000000000000000000
(.stop 95 t35748 t32049)
(.stop 95 t35748 t32050))))
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35739 t32052)
(.stop 63 t35739 t32053))
(.right false 812500000000000000000000000
(.stop 63 t35743 t32052)
(.stop 95 t35743 t32053))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35738 t32049)
(.stop 95 t35738 t32050))
(.stop 63 t35738 t32051))
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35740 t32049)
(.stop 95 t35740 t32050))
(.stop 63 t35740 t32051))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t35793 t32054)
(.stop 63 t35794 t32054))
(.stop 47 t35795 t32055)))
(.right true 995312500000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35751 t32082)
(.stop 63 t35751 t32083))
(.stop 95 t35750 t32056))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35751 t32057)
(.stop 95 t35751 t32058))
(.stop 95 t35750 t32061)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35749 t32082)
(.stop 95 t35749 t32083))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35824 t32057)
(.stop 95 t35823 t32057))
(.stop 95 t35749 t32058)))
(.right false 937500000000000000000000000
(.stop 95 t35748 t32056)
(.stop 95 t35748 t32061))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35739 t32059)
(.left true 148750000000000000000000000
(.stop 95 t35751 t32060)
(.stop 63 t35750 t32060)))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35749 t32059)
(.stop 63 t35748 t32059))
(.left true 148750000000000000000000000
(.stop 95 t35749 t32060)
(.stop 63 t35748 t32060)))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35738 t32056)
(.stop 127 t35738 t32061))
(.right false 937500000000000000000000000
(.stop 63 t35738 t32059)
(.stop 63 t35738 t32060)))
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35740 t32056)
(.stop 127 t35740 t32061))
(.stop 95 t35740 t32078))))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t35793 t32079)
(.stop 63 t35793 t32080))
(.right false 937500000000000000000000000
(.stop 63 t35794 t32079)
(.left true 255000000000000000000000000
(.stop 63 t35743 t32080)
(.stop 47 t35740 t32080))))
(.right false 937500000000000000000000000
(.stop 47 t35795 t35829)
(.stop 47 t35795 t35830)))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35761 t32049)
(.stop 95 t35761 t32050))
(.right false 812500000000000000000000000
(.stop 95 t35760 t32049)
(.stop 95 t35760 t32050)))
(.right false 812500000000000000000000000
(.stop 63 t35757 t32052)
(.stop 95 t35757 t32053)))
(.right true 795078125000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35776 t32049)
(.stop 95 t35776 t32050))
(.stop 127 t35775 t32081))
(.right false 812500000000000000000000000
(.stop 95 t35768 t32052)
(.left true 148750000000000000000000000
(.stop 63 t35776 t32053)
(.stop 63 t35775 t32053)))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35789 t32049)
(.stop 95 t35789 t32050))
(.stop 63 t35789 t32051))
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35790 t32049)
(.stop 95 t35790 t32050))
(.stop 63 t35790 t32051))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35761 t32082)
(.stop 95 t35761 t32083))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35828 t32057)
(.stop 95 t35827 t32057))
(.stop 95 t35761 t32058)))
(.right false 937500000000000000000000000
(.stop 95 t35760 t32056)
(.stop 95 t35760 t32061)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35776 t32082)
(.stop 95 t35776 t32083))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35826 t32057)
(.stop 63 t35825 t32057))
(.stop 95 t35776 t32058)))
(.right false 937500000000000000000000000
(.stop 95 t35775 t32056)
(.stop 95 t35775 t32061))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t35761 t32059)
(.stop 63 t35760 t32059))
(.left true 148750000000000000000000000
(.stop 95 t35761 t32060)
(.stop 63 t35760 t32060)))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t35776 t32059)
(.stop 63 t35775 t32059))
(.left true 148750000000000000000000000
(.stop 95 t35776 t32060)
(.stop 63 t35775 t32060)))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35789 t32056)
(.stop 95 t35789 t32061))
(.right false 937500000000000000000000000
(.stop 95 t35790 t32056)
(.stop 95 t35790 t32061)))
(.left false 875000000000000000000000000
(.stop 95 t35789 t32078)
(.stop 95 t35790 t32078)))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t35757 t32054)
(.stop 47 t35789 t32054))
(.left true 255000000000000000000000000
(.stop 63 t35768 t32054)
(.stop 47 t35790 t32054)))
(.left false 875000000000000000000000000
(.stop 47 t35804 t32055)
(.stop 47 t35805 t32055)))
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t35757 t32079)
(.stop 63 t35757 t32080))
(.stop 47 t35789 t32062))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35768 t32079)
(.stop 63 t35768 t32080))
(.stop 47 t35790 t32062)))
(.left false 875000000000000000000000000
(.stop 47 t35804 t32063)
(.stop 63 t35805 t32063)))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t35792 t32084)
(.stop 31 t35792 t32085))
(.right false 625000000000000000000000000
(.stop 23 t35792 t32086)
(.stop 23 t35792 t32087)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35795 t32084)
(.stop 31 t35795 t32085))
(.right false 625000000000000000000000000
(.stop 31 t35806 t32084)
(.stop 31 t35806 t32085)))
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35795 t32086)
(.stop 23 t35795 t32087))
(.right false 625000000000000000000000000
(.stop 23 t35806 t32086)
(.stop 23 t35806 t32087)))))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t35792 t32091)
(.stop 15 t35792 t32092))
(.right false 625000000000000000000000000
(.stop 15 t35792 t32093)
(.stop 15 t35792 t32094)))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35809 t32091)
(.stop 23 t35809 t32092))
(.right false 625000000000000000000000000
(.stop 15 t35809 t32093)
(.stop 23 t35809 t32094)))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35792 t35831)
(.stop 23 t35792 t35832))
(.stop 23 t35792 t32096))
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t35792 t32097)
(.stop 23 t35792 t32098))
(.stop 31 t35792 t32099)))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 47 t35795 t32095)
(.right true 1814453125000000000000000000
(.stop 31 t35806 t35831)
(.stop 23 t35806 t35832)))
(.left false 750000000000000000000000000
(.stop 23 t35795 t32096)
(.stop 23 t35806 t32096)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35795 t32097)
(.stop 23 t35795 t32098))
(.right true 1814453125000000000000000000
(.stop 47 t35806 t32097)
(.stop 23 t35806 t32098)))
(.left false 750000000000000000000000000
(.stop 31 t35795 t32099)
(.stop 47 t35806 t32099)))))
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t35792 t32100)
(.stop 15 t35792 t32101))
(.right true 3907812500000000000000000000
(.stop 23 t35792 t32102)
(.stop 23 t35792 t32103)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t35795 t32100)
(.stop 15 t35806 t32100))
(.left false 750000000000000000000000000
(.stop 15 t35795 t32101)
(.stop 15 t35806 t32101)))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t35795 t32102)
(.stop 23 t35806 t32102))
(.left false 750000000000000000000000000
(.stop 23 t35795 t32103)
(.right true 4435703125000000000000000000
(.stop 11 t35806 t32104)
(.stop 11 t35806 t32105))))))))))

theorem tree10_ok : Route.test 92 359 62352073599888 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t35833 t31472)
(.left true 412812500000000000000000000
(.stop 47 t35834 t31472)
(.stop 47 t35835 t31472)))
(.left false 125000000000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t35833 t31482)
(.left true 412812500000000000000000000
(.stop 63 t35836 t31483)
(.stop 47 t35837 t31483)))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35834 t31482)
(.stop 47 t35835 t31482))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35834 t31487)
(.stop 63 t35834 t31485))
(.stop 63 t35835 t31483)))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t35838 t31472)
(.left false 125000000000000000000000000
(.stop 47 t35839 t32117)
(.stop 47 t35840 t32117)))
(.stop 31 t35841 t32145)))
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35842 t31475)
(.stop 63 t35842 t31476))
(.stop 63 t35843 t31472))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35844 t31475)
(.stop 63 t35845 t31475))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t35846 t31476)
(.stop 95 t35847 t31476))
(.stop 95 t35845 t31476))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35842 t31490)
(.stop 95 t35842 t31489))
(.stop 95 t35843 t31482))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35842 t31487)
(.left false 312500000000000000000000000
(.stop 95 t35848 t31485)
(.stop 95 t35849 t31485)))
(.left false 312500000000000000000000000
(.stop 63 t35850 t31483)
(.right true 255000000000000000000000000
(.stop 63 t35851 t31487)
(.stop 63 t35851 t31485)))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35844 t31490)
(.right false 312500000000000000000000000
(.stop 95 t35844 t31496)
(.stop 95 t35844 t31498)))
(.left true 503828125000000000000000000
(.stop 127 t35852 t31482)
(.stop 47 t35853 t31482)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35844 t31501)
(.stop 95 t35844 t31500))
(.left false 437500000000000000000000000
(.stop 127 t35846 t31485)
(.right false 437500000000000000000000000
(.stop 95 t35847 t31494)
(.stop 95 t35847 t31495))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35852 t31487)
(.stop 47 t35853 t31487))
(.left true 503828125000000000000000000
(.stop 95 t35852 t31485)
(.stop 63 t35853 t31485)))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t35854 t31472)
(.stop 47 t35855 t31472))
(.left false 375000000000000000000000000
(.stop 47 t35854 t32117)
(.right false 375000000000000000000000000
(.stop 47 t35855 t31482)
(.stop 47 t35855 t31483))))
(.left false 375000000000000000000000000
(.stop 31 t35856 t32145)
(.stop 31 t35857 t32145)))))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t35836 t31505)
(.stop 63 t35836 t31504))
(.stop 63 t35837 t32153))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35836 t31515)
(.stop 95 t35836 t31511))
(.right true 255000000000000000000000000
(.stop 47 t35837 t31515)
(.stop 63 t35837 t31511))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35834 t31505)
(.left false 187500000000000000000000000
(.stop 63 t35858 t31504)
(.stop 95 t35859 t31504)))
(.left true 503828125000000000000000000
(.stop 95 t35860 t32153)
(.stop 47 t35861 t32153)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35834 t31515)
(.left false 187500000000000000000000000
(.stop 95 t35858 t31511)
(.stop 95 t35859 t31511)))
(.right true 255000000000000000000000000
(.stop 63 t35835 t31515)
(.left true 503828125000000000000000000
(.stop 63 t35860 t31511)
(.stop 47 t35861 t31511))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35839 t32163)
(.stop 63 t35840 t32163))
(.stop 31 t35841 t32163)))
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35836 t31551)
(.left false 62500000000000000000000000
(.stop 63 t35862 t31703)
(.stop 95 t35863 t31703)))
(.right true 255000000000000000000000000
(.stop 47 t35837 t31551)
(.stop 95 t35837 t31703)))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35836 t31572)
(.stop 63 t35837 t31572))
(.left true 412812500000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35862 t31741)
(.stop 95 t35863 t31741))
(.left true 503828125000000000000000000
(.stop 63 t35864 t31741)
(.stop 47 t35865 t31741)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35834 t31551)
(.left false 187500000000000000000000000
(.stop 95 t35858 t31703)
(.stop 127 t35859 t31703)))
(.right true 255000000000000000000000000
(.stop 63 t35835 t31551)
(.left true 503828125000000000000000000
(.stop 95 t35860 t31703)
(.stop 47 t35861 t31703))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35834 t31572)
(.left false 187500000000000000000000000
(.stop 95 t35858 t31741)
(.right false 937500000000000000000000000
(.stop 95 t35859 t31564)
(.stop 95 t35859 t31565))))
(.right true 255000000000000000000000000
(.stop 63 t35835 t31572)
(.left false 187500000000000000000000000
(.stop 95 t35866 t31741)
(.left true 503828125000000000000000000
(.stop 63 t35867 t31741)
(.stop 47 t35868 t31741)))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t35839 t32192)
(.stop 47 t35839 t32194))
(.right false 875000000000000000000000000
(.stop 47 t35840 t32192)
(.stop 47 t35840 t32194)))
(.stop 47 t35841 t32197))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35842 t31505)
(.left false 312500000000000000000000000
(.stop 95 t35848 t31504)
(.stop 127 t35849 t31504)))
(.right true 255000000000000000000000000
(.stop 95 t35843 t31505)
(.left false 312500000000000000000000000
(.stop 63 t35850 t31504)
(.stop 95 t35851 t31504))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35842 t31538)
(.stop 95 t35842 t31537))
(.left false 312500000000000000000000000
(.stop 127 t35848 t31511)
(.right false 687500000000000000000000000
(.stop 95 t35849 t31513)
(.stop 95 t35849 t31514))))
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35850 t31515)
(.stop 63 t35851 t31515))
(.left false 312500000000000000000000000
(.stop 95 t35850 t31511)
(.left true 503828125000000000000000000
(.stop 95 t35869 t31511)
(.stop 47 t35870 t31511))))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35844 t31526)
(.stop 95 t35844 t31525))
(.left true 503828125000000000000000000
(.stop 95 t35852 t31505)
(.stop 47 t35853 t31505)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35844 t31538)
(.stop 95 t35844 t31537))
(.left true 503828125000000000000000000
(.stop 95 t35852 t31515)
(.stop 63 t35853 t31515))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35846 t31507)
(.stop 95 t35846 t31508))
(.right false 562500000000000000000000000
(.stop 95 t35847 t31507)
(.stop 127 t35847 t31508)))
(.left true 503828125000000000000000000
(.stop 127 t35852 t31504)
(.stop 63 t35853 t31504)))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35846 t31513)
(.stop 127 t35846 t31514))
(.right true 318750000000000000000000000
(.stop 127 t35847 t31696)
(.stop 159 t35847 t31694)))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35871 t31511)
(.stop 95 t35872 t31511))
(.stop 63 t35853 t31511))))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35842 t31563)
(.stop 95 t35842 t31562))
(.left false 312500000000000000000000000
(.stop 63 t35850 t31551)
(.stop 63 t35851 t31551)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35842 t31584)
(.stop 95 t35842 t31583))
(.left false 312500000000000000000000000
(.stop 63 t35850 t31572)
(.stop 95 t35851 t31572))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35848 t31547)
(.stop 95 t35848 t31548))
(.right false 812500000000000000000000000
(.stop 127 t35849 t31547)
(.stop 127 t35849 t31548)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35873 t31703)
(.stop 47 t35874 t31703))
(.left true 503828125000000000000000000
(.stop 95 t35869 t31703)
(.stop 63 t35870 t31703))))
(.left true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35848 t31564)
(.stop 95 t35848 t31565))
(.right false 937500000000000000000000000
(.stop 127 t35849 t31564)
(.stop 127 t35849 t31565)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35873 t31741)
(.stop 63 t35874 t31741))
(.left true 503828125000000000000000000
(.stop 95 t35869 t31741)
(.stop 63 t35870 t31741))))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35844 t31563)
(.stop 95 t35844 t31562))
(.right true 148750000000000000000000000
(.stop 63 t35845 t31563)
(.left true 503828125000000000000000000
(.stop 95 t35852 t31562)
(.stop 63 t35853 t31562))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35844 t31584)
(.stop 95 t35844 t31583))
(.right true 148750000000000000000000000
(.stop 63 t35845 t31584)
(.left true 503828125000000000000000000
(.stop 95 t35852 t31583)
(.stop 63 t35853 t31583)))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35846 t31699)
(.stop 159 t35846 t31698))
(.right true 318750000000000000000000000
(.stop 127 t35847 t31699)
(.stop 159 t35847 t31698)))
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35846 t31701)
(.stop 191 t35846 t31700))
(.right true 318750000000000000000000000
(.stop 127 t35847 t31701)
(.stop 159 t35847 t31700))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35871 t31703)
(.stop 95 t35872 t31703))
(.stop 63 t35853 t31703))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35871 t31741)
(.stop 95 t35872 t31741))
(.stop 95 t35853 t31741)))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t35854 t32153)
(.stop 47 t35854 t32160))
(.right false 625000000000000000000000000
(.stop 47 t35855 t32153)
(.stop 63 t35855 t32160)))
(.stop 47 t35875 t32163))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t35854 t32192)
(.left true 795078125000000000000000000
(.stop 47 t35876 t32194)
(.stop 31 t35877 t32194)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35878 t32192)
(.stop 31 t35879 t32192))
(.left true 795078125000000000000000000
(.stop 63 t35878 t32194)
(.stop 47 t35879 t32194))))
(.left false 375000000000000000000000000
(.stop 31 t35856 t32197)
(.stop 31 t35857 t32197)))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t35880 t32145)
(.stop 23 t35881 t32145))
(.left true 2160312500000000000000000000
(.stop 23 t35882 t32145)
(.stop 23 t35883 t32145)))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t35880 t32163)
(.stop 23 t35881 t32163))
(.left true 2160312500000000000000000000
(.stop 23 t35880 t32197)
(.stop 23 t35881 t32197)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t35882 t32163)
(.stop 23 t35882 t32197))
(.stop 23 t35883 t32253))))
(.left false 250000000000000000000000000
(.right false 500000000000000000000000000
(.stop 23 t35884 t32145)
(.left true 3907812500000000000000000000
(.stop 23 t35885 t32253)
(.stop 15 t35886 t32253)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t35887 t32145)
(.stop 15 t35888 t32145))
(.left true 3907812500000000000000000000
(.stop 23 t35887 t32253)
(.stop 15 t35888 t32253))))))
(.left false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35889 t31475)
(.stop 63 t35890 t31475))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35889 t31479)
(.left false 562500000000000000000000000
(.stop 95 t35891 t31480)
(.stop 95 t35892 t31480)))
(.left true 503828125000000000000000000
(.stop 95 t35893 t31476)
(.stop 47 t35894 t31476))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31475)
(.right false 62500000000000000000000000
(.stop 63 t35896 t31606)
(.stop 95 t35896 t31608)))
(.left true 503828125000000000000000000
(.stop 95 t35897 t31475)
(.stop 63 t35898 t31475)))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31479)
(.right true 255000000000000000000000000
(.stop 95 t35896 t31612)
(.stop 95 t35896 t31611)))
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31604)
(.stop 95 t35896 t31604))
(.left false 687500000000000000000000000
(.stop 95 t35895 t31602)
(.stop 127 t35896 t31602))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35897 t31479)
(.left false 687500000000000000000000000
(.stop 63 t35899 t31480)
(.stop 95 t35900 t31480)))
(.stop 63 t35898 t31476)))))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35889 t31619)
(.left false 562500000000000000000000000
(.stop 95 t35891 t32271)
(.stop 95 t35892 t32271)))
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35891 t31496)
(.stop 95 t35892 t31496))
(.left false 562500000000000000000000000
(.stop 95 t35891 t31498)
(.stop 95 t35892 t31498))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35893 t31490)
(.stop 63 t35894 t31490))
(.left true 503828125000000000000000000
(.stop 95 t35893 t31489)
(.stop 63 t35894 t31489))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35889 t31501)
(.left false 562500000000000000000000000
(.stop 95 t35891 t31500)
(.stop 95 t35892 t31500)))
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35891 t31494)
(.stop 127 t35892 t31494))
(.left false 562500000000000000000000000
(.stop 127 t35891 t31495)
(.stop 127 t35892 t31495))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35893 t31487)
(.stop 63 t35894 t31487))
(.left true 503828125000000000000000000
(.stop 159 t35893 t31485)
(.stop 63 t35894 t31485)))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t35895 t31619)
(.stop 95 t35896 t31619))
(.left false 687500000000000000000000000
(.stop 95 t35895 t32271)
(.right false 312500000000000000000000000
(.stop 95 t35896 t31617)
(.stop 95 t35896 t31618))))
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31496)
(.right false 281250000000000000000000000
(.stop 95 t35896 t31625)
(.stop 127 t35896 t31626)))
(.left false 687500000000000000000000000
(.stop 127 t35895 t31498)
(.right true 318750000000000000000000000
(.stop 127 t35896 t31629)
(.stop 159 t35896 t31628)))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35899 t31490)
(.stop 95 t35900 t31490))
(.stop 63 t35898 t31490))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35897 t31496)
(.stop 95 t35897 t31498))
(.stop 63 t35898 t31489))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31501)
(.stop 95 t35896 t31501))
(.left false 687500000000000000000000000
(.stop 95 t35895 t31500)
(.stop 127 t35896 t31500)))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35897 t31501)
(.stop 95 t35897 t31500))
(.stop 63 t35898 t31487)))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t35895 t31494)
(.right true 318750000000000000000000000
(.stop 127 t35896 t31639)
(.stop 127 t35896 t31638)))
(.left false 687500000000000000000000000
(.stop 127 t35895 t31495)
(.stop 191 t35896 t31495)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35897 t31494)
(.stop 95 t35897 t31495))
(.stop 95 t35898 t31485)))))))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t35901 t31472)
(.right false 375000000000000000000000000
(.stop 47 t35901 t31482)
(.stop 63 t35901 t31483)))
(.stop 31 t35902 t32145))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35903 t31472)
(.stop 47 t35904 t31472))
(.right false 375000000000000000000000000
(.stop 63 t35905 t31482)
(.left true 795078125000000000000000000
(.stop 47 t35903 t31483)
(.stop 47 t35904 t31483))))
(.stop 47 t35906 t32145))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35889 t31526)
(.stop 159 t35889 t31525))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35893 t31526)
(.stop 95 t35893 t31525))
(.stop 63 t35894 t31505)))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35889 t31538)
(.stop 127 t35889 t31537))
(.right true 148750000000000000000000000
(.stop 95 t35890 t31538)
(.left true 503828125000000000000000000
(.stop 95 t35893 t31537)
(.stop 63 t35894 t31537)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35891 t31507)
(.stop 127 t35891 t31508))
(.right true 318750000000000000000000000
(.stop 127 t35892 t32429)
(.stop 191 t35892 t32428)))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35907 t31504)
(.stop 95 t35908 t31504))
(.stop 63 t35894 t31504)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35891 t31696)
(.stop 127 t35892 t31696))
(.left false 562500000000000000000000000
(.stop 159 t35891 t31694)
(.stop 159 t35892 t31694)))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35907 t31511)
(.stop 95 t35908 t31511))
(.stop 95 t35894 t31511)))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35909 t31526)
(.left false 687500000000000000000000000
(.stop 95 t35895 t31525)
(.stop 95 t35896 t31525)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35897 t31526)
(.stop 63 t35898 t31526))
(.left true 503828125000000000000000000
(.stop 95 t35897 t31525)
(.stop 63 t35898 t31525))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35909 t31538)
(.left false 687500000000000000000000000
(.stop 95 t35895 t31537)
(.stop 95 t35896 t31537)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35897 t31538)
(.stop 63 t35898 t31538))
(.left true 503828125000000000000000000
(.stop 95 t35897 t31537)
(.stop 63 t35898 t31537)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t35895 t32429)
(.stop 159 t35896 t32429))
(.right false 562500000000000000000000000
(.stop 191 t35909 t31539)
(.stop 159 t35909 t31520)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35899 t31504)
(.stop 127 t35900 t31504))
(.stop 95 t35898 t31504)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35895 t31696)
(.stop 127 t35896 t31696))
(.left false 687500000000000000000000000
(.stop 159 t35895 t31694)
(.stop 127 t35896 t31694)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35897 t31696)
(.stop 127 t35897 t31694))
(.stop 95 t35898 t31511))))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35889 t31563)
(.stop 95 t35889 t31562))
(.right true 148750000000000000000000000
(.stop 95 t35890 t31563)
(.left true 503828125000000000000000000
(.stop 95 t35893 t31562)
(.stop 63 t35894 t31562))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35889 t31584)
(.stop 95 t35889 t31583))
(.right true 148750000000000000000000000
(.stop 95 t35890 t31584)
(.left true 503828125000000000000000000
(.stop 95 t35893 t31583)
(.stop 63 t35894 t31583)))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35891 t31699)
(.stop 127 t35892 t31699))
(.left false 562500000000000000000000000
(.stop 127 t35891 t31698)
(.stop 127 t35892 t31698)))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35891 t31701)
(.stop 127 t35892 t31701))
(.left false 562500000000000000000000000
(.stop 127 t35891 t31700)
(.stop 127 t35892 t31700))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35907 t31703)
(.stop 127 t35908 t31703))
(.stop 95 t35894 t31703))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35907 t31741)
(.stop 127 t35908 t31741))
(.stop 95 t35894 t31741)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 127 t35909 t31563)
(.left false 687500000000000000000000000
(.stop 95 t35895 t31584)
(.stop 95 t35896 t31584)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35897 t31563)
(.stop 63 t35898 t31563))
(.left true 503828125000000000000000000
(.stop 95 t35897 t31584)
(.stop 63 t35898 t31584))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35909 t31562)
(.left true 503828125000000000000000000
(.stop 95 t35897 t31562)
(.stop 63 t35898 t31562)))
(.left true 412812500000000000000000000
(.stop 127 t35909 t31583)
(.left true 503828125000000000000000000
(.stop 95 t35897 t31583)
(.stop 63 t35898 t31583)))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35895 t31699)
(.stop 127 t35896 t31699))
(.left false 687500000000000000000000000
(.stop 127 t35895 t31698)
(.stop 127 t35896 t31698)))
(.right true 318750000000000000000000000
(.stop 191 t35909 t31701)
(.stop 191 t35909 t31700)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35897 t31699)
(.stop 159 t35897 t31698))
(.stop 95 t35898 t31703))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35897 t31701)
(.stop 159 t35897 t31700))
(.left false 687500000000000000000000000
(.stop 95 t35910 t31741)
(.stop 95 t35911 t31741))))))))
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35912 t32153)
(.stop 47 t35913 t32153))
(.left true 795078125000000000000000000
(.stop 63 t35912 t32160)
(.stop 47 t35913 t32160)))
(.stop 31 t35902 t32163))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35903 t32153)
(.stop 47 t35904 t32153))
(.left true 795078125000000000000000000
(.stop 63 t35903 t32160)
(.stop 47 t35904 t32160)))
(.stop 31 t35906 t32163)))
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35912 t32192)
(.stop 47 t35913 t32192))
(.left true 795078125000000000000000000
(.stop 63 t35912 t32194)
(.stop 47 t35913 t32194)))
(.stop 31 t35902 t32197))
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 127 t35903 t35915)
(.stop 47 t35904 t35915))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t35903 t31703)
(.stop 63 t35903 t31741))
(.stop 47 t35904 t35914)))
(.stop 47 t35906 t32197))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35916 t32145)
(.stop 23 t35917 t32145))
(.stop 23 t35918 t32145))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 31 t35919 t32163)
(.left false 625000000000000000000000000
(.stop 23 t35916 t32197)
(.stop 23 t35917 t32197)))
(.left false 625000000000000000000000000
(.stop 23 t35920 t32253)
(.stop 23 t35921 t32253))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t35922 t32145)
(.stop 15 t35923 t32145))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t35924 t32253)
(.stop 15 t35925 t32253))
(.left false 625000000000000000000000000
(.stop 15 t35926 t32253)
(.stop 15 t35927 t32253))))))
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35928 t31606)
(.stop 95 t35928 t31608))
(.right false 62500000000000000000000000
(.stop 95 t35929 t31606)
(.right true 255000000000000000000000000
(.stop 95 t35929 t31645)
(.right false 93750000000000000000000000
(.stop 95 t35929 t31664)
(.stop 95 t35929 t31665)))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35930 t31475)
(.stop 95 t35931 t31475))
(.stop 63 t35932 t31475)))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35928 t31612)
(.right false 156250000000000000000000000
(.stop 95 t35928 t31647)
(.stop 95 t35928 t31648)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35929 t31671)
(.stop 95 t35929 t31670))
(.right false 156250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t35933 t31647)
(.stop 95 t35934 t31647))
(.left false 843750000000000000000000000
(.stop 95 t35933 t31648)
(.stop 127 t35934 t31648)))))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35928 t31656)
(.stop 95 t35928 t31655))
(.right true 148750000000000000000000000
(.stop 95 t35929 t31656)
(.stop 95 t35929 t31655)))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.stop 127 t35928 t31613)
(.stop 159 t35928 t31614))
(.right false 218750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t35933 t31613)
(.left true 358203125000000000000000000
(.stop 95 t35935 t31613)
(.stop 95 t35936 t31613)))
(.left false 843750000000000000000000000
(.stop 127 t35933 t31614)
(.left true 358203125000000000000000000
(.stop 127 t35935 t31614)
(.stop 95 t35936 t31614)))))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35930 t31479)
(.stop 95 t35931 t31479))
(.left false 812500000000000000000000000
(.stop 95 t35930 t31480)
(.stop 127 t35931 t31480)))
(.stop 95 t35932 t31476))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35937 t31606)
(.stop 95 t35938 t31606))
(.right true 255000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35937 t31645)
(.stop 95 t35938 t31645))
(.right false 93750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35937 t31664)
(.stop 95 t35938 t31664))
(.left false 906250000000000000000000000
(.stop 95 t35937 t31665)
(.stop 127 t35938 t31665)))))
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35939 t31606)
(.right false 31250000000000000000000000
(.stop 95 t35940 t32328)
(.stop 95 t35940 t32329)))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35941 t31645)
(.stop 95 t35942 t31645))
(.left true 358203125000000000000000000
(.stop 95 t35943 t31645)
(.stop 95 t35944 t31645)))
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t35939 t31664)
(.left true 358203125000000000000000000
(.stop 95 t35941 t31665)
(.stop 95 t35942 t31665)))
(.right false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35943 t31664)
(.stop 95 t35944 t31664))
(.left true 358203125000000000000000000
(.stop 127 t35943 t31665)
(.stop 95 t35944 t31665)))))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35945 t31475)
(.stop 63 t35946 t31475))
(.left true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35947 t31606)
(.stop 95 t35947 t31608))
(.stop 63 t35948 t31475))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35953 t31671)
(.left false 906250000000000000000000000
(.stop 95 t35937 t31670)
(.stop 95 t35938 t31670)))
(.right false 156250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t35937 t31647)
(.left true 358203125000000000000000000
(.stop 95 t35949 t31647)
(.stop 95 t35950 t31647)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35951 t31648)
(.stop 95 t35952 t31648))
(.left true 358203125000000000000000000
(.stop 127 t35949 t31648)
(.stop 95 t35950 t31648)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 127 t35956 t31671)
(.left false 968750000000000000000000000
(.stop 127 t35939 t31670)
(.left true 358203125000000000000000000
(.stop 95 t35943 t31670)
(.stop 95 t35944 t31670))))
(.right false 156250000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35941 t31647)
(.stop 95 t35942 t31647))
(.left true 358203125000000000000000000
(.right false 140625000000000000000000000
(.stop 127 t35943 t32365)
(.left false 984375000000000000000000000
(.stop 95 t35954 t32366)
(.stop 127 t35955 t32366)))
(.stop 95 t35944 t31647)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right false 171875000000000000000000000
(.stop 127 t35941 t32369)
(.stop 127 t35941 t32370))
(.stop 95 t35942 t31648))
(.left true 358203125000000000000000000
(.right false 171875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t35954 t32369)
(.stop 127 t35955 t32369))
(.left false 984375000000000000000000000
(.stop 127 t35954 t32370)
(.stop 127 t35955 t32370)))
(.stop 95 t35944 t31648))))))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35953 t31656)
(.left false 906250000000000000000000000
(.stop 95 t35937 t31655)
(.stop 127 t35938 t31655)))
(.right true 148750000000000000000000000
(.stop 159 t35956 t31656)
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35941 t31655)
(.stop 95 t35942 t31655))
(.left true 358203125000000000000000000
(.stop 95 t35943 t31655)
(.stop 95 t35944 t31655)))))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31613)
(.stop 95 t35952 t31613))
(.left true 358203125000000000000000000
(.stop 159 t35949 t31613)
(.stop 95 t35950 t31613)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31614)
(.stop 95 t35952 t31614))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35949 t31675)
(.stop 127 t35949 t31674))
(.stop 95 t35950 t31614))))
(.right false 218750000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35941 t31677)
(.stop 159 t35941 t31676))
(.stop 95 t35942 t31613))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35943 t31677)
(.right false 203125000000000000000000000
(.stop 127 t35943 t32377)
(.stop 127 t35943 t32378)))
(.stop 127 t35944 t31613)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35941 t31675)
(.stop 127 t35941 t31674))
(.stop 127 t35942 t31614))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35943 t31675)
(.stop 159 t35943 t31674))
(.stop 127 t35944 t31614)))))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35945 t31479)
(.right true 255000000000000000000000000
(.stop 95 t35945 t31604)
(.stop 95 t35945 t31602)))
(.stop 95 t35946 t31476))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35947 t31612)
(.stop 95 t35947 t31611))
(.right true 255000000000000000000000000
(.stop 95 t35947 t31604)
(.stop 95 t35947 t31602)))
(.stop 95 t35948 t31476))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31619)
(.right false 312500000000000000000000000
(.stop 95 t35929 t31688)
(.stop 95 t35929 t31689)))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31617)
(.stop 127 t35929 t31617))
(.left false 812500000000000000000000000
(.stop 95 t35928 t31618)
(.stop 95 t35929 t31618))))
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.right false 281250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35957 t31625)
(.stop 95 t35958 t31625))
(.left true 358203125000000000000000000
(.stop 127 t35957 t31626)
(.stop 95 t35958 t31626)))
(.right false 281250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t35933 t31625)
(.left true 358203125000000000000000000
(.stop 127 t35935 t31625)
(.stop 95 t35936 t31625)))
(.left false 843750000000000000000000000
(.stop 159 t35933 t31626)
(.right true 318750000000000000000000000
(.stop 127 t35934 t31683)
(.stop 127 t35934 t31682)))))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35928 t31629)
(.right false 343750000000000000000000000
(.stop 127 t35928 t31630)
(.stop 127 t35928 t31631)))
(.right true 318750000000000000000000000
(.stop 255 t35929 t31629)
(.right false 343750000000000000000000000
(.stop 159 t35929 t31630)
(.stop 127 t35929 t31631))))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35959 t31619)
(.left false 812500000000000000000000000
(.stop 95 t35930 t32271)
(.stop 95 t35931 t32271)))
(.stop 95 t35932 t31490))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31496)
(.stop 95 t35931 t31496))
(.stop 159 t35959 t31498))
(.stop 95 t35932 t31489))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35953 t31688)
(.stop 95 t35953 t31689))
(.right false 312500000000000000000000000
(.stop 95 t35956 t31688)
(.right true 79687500000000000000000000
(.stop 95 t35956 t32406)
(.stop 95 t35956 t32405))))
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35937 t31617)
(.stop 127 t35938 t31617))
(.stop 127 t35953 t31618))
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t35939 t31617)
(.stop 127 t35940 t31617))
(.stop 127 t35956 t31618))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35945 t31619)
(.stop 95 t35945 t32271))
(.stop 95 t35946 t31490))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35947 t31619)
(.right false 312500000000000000000000000
(.stop 95 t35947 t31617)
(.stop 95 t35947 t31618)))
(.stop 95 t35948 t31490))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.right false 281250000000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31625)
(.stop 95 t35952 t31625))
(.left true 358203125000000000000000000
(.stop 159 t35949 t31625)
(.stop 95 t35950 t31625)))
(.left false 906250000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35937 t31683)
(.stop 127 t35937 t31682))
(.right true 318750000000000000000000000
(.stop 127 t35938 t31683)
(.stop 159 t35938 t31682))))
(.right false 281250000000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35941 t31685)
(.stop 127 t35941 t31684))
(.stop 127 t35942 t31625))
(.left true 358203125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35943 t31685)
(.stop 127 t35943 t31684))
(.stop 127 t35944 t31625)))
(.left false 968750000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35939 t31683)
(.stop 159 t35939 t31682))
(.right true 318750000000000000000000000
(.stop 127 t35940 t31683)
(.stop 159 t35940 t31682)))))
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t35953 t31686)
(.stop 127 t35953 t31687))
(.right false 343750000000000000000000000
(.stop 159 t35953 t31630)
(.stop 127 t35953 t31631)))
(.right true 318750000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t35956 t31686)
(.stop 127 t35956 t31687))
(.right false 343750000000000000000000000
(.stop 159 t35956 t31630)
(.stop 127 t35956 t31631)))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31496)
(.stop 63 t35946 t31496))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31496)
(.stop 63 t35948 t31496)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31498)
(.stop 63 t35946 t31498))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31498)
(.stop 63 t35948 t31498)))))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31501)
(.stop 127 t35929 t31501))
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35928 t31640)
(.stop 95 t35928 t31641))
(.right false 437500000000000000000000000
(.stop 95 t35929 t31640)
(.stop 95 t35929 t31641))))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35959 t31501)
(.stop 63 t35932 t31501))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31500)
(.stop 95 t35931 t31500))
(.stop 95 t35932 t31500))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35928 t31639)
(.stop 127 t35928 t31638))
(.right true 318750000000000000000000000
(.stop 127 t35929 t31639)
(.stop 159 t35929 t31638)))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35928 t31637)
(.stop 127 t35928 t31636))
(.right true 318750000000000000000000000
(.stop 127 t35929 t31637)
(.stop 127 t35929 t31636))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t35959 t31494)
(.stop 127 t35959 t31495))
(.stop 95 t35932 t31485))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35953 t31693)
(.stop 95 t35953 t31692))
(.right true 79687500000000000000000000
(.stop 95 t35956 t31693)
(.stop 95 t35956 t31692)))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35953 t31640)
(.stop 95 t35953 t31641))
(.right false 437500000000000000000000000
(.stop 95 t35956 t31640)
(.stop 95 t35956 t31641))))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31501)
(.stop 63 t35946 t31501))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31501)
(.stop 63 t35948 t31501)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31500)
(.stop 63 t35946 t31500))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31500)
(.stop 95 t35948 t31500)))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35953 t31639)
(.stop 159 t35953 t31638))
(.right true 318750000000000000000000000
(.stop 127 t35956 t31639)
(.stop 159 t35956 t31638)))
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35953 t31637)
(.stop 127 t35953 t31636))
(.right true 318750000000000000000000000
(.stop 127 t35956 t31637)
(.stop 127 t35956 t31636))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35945 t31494)
(.stop 95 t35947 t31494))
(.left false 937500000000000000000000000
(.stop 95 t35945 t31495)
(.stop 95 t35947 t31495)))
(.left false 937500000000000000000000000
(.stop 95 t35946 t31485)
(.stop 95 t35948 t31485))))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35960 t31472)
(.stop 47 t35961 t31472))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35960 t31482)
(.stop 47 t35961 t31482))
(.left true 795078125000000000000000000
(.stop 63 t35960 t31483)
(.stop 47 t35961 t31483))))
(.right false 250000000000000000000000000
(.stop 47 t35962 t31472)
(.stop 47 t35962 t32117)))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.stop 63 t35963 t31475)
(.stop 63 t35963 t31476))
(.stop 47 t35964 t31472))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35965 t31482)
(.stop 63 t35966 t31482))
(.stop 47 t35964 t31482))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35963 t31487)
(.stop 63 t35963 t31485))
(.stop 47 t35964 t31483))))
(.right false 250000000000000000000000000
(.stop 47 t35967 t31472)
(.left true 1231953125000000000000000000
(.stop 47 t35968 t32117)
(.stop 31 t35969 t32117))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31526)
(.right true 79687500000000000000000000
(.stop 95 t35929 t31723)
(.stop 95 t35929 t31722)))
(.left false 812500000000000000000000000
(.stop 127 t35928 t31525)
(.stop 127 t35929 t31525)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35959 t31526)
(.stop 63 t35932 t31526))
(.left true 503828125000000000000000000
(.stop 127 t35959 t31525)
(.stop 95 t35932 t31525))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31538)
(.right true 79687500000000000000000000
(.stop 95 t35929 t31717)
(.stop 95 t35929 t31716)))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31538)
(.stop 95 t35931 t31538))
(.stop 95 t35932 t31538)))
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31537)
(.stop 127 t35929 t31537))
(.left true 503828125000000000000000000
(.stop 127 t35959 t31537)
(.stop 95 t35932 t31537)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t35928 t32429)
(.stop 159 t35929 t32429))
(.right false 562500000000000000000000000
(.stop 159 t35970 t31539)
(.stop 159 t35970 t31520)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35959 t32429)
(.stop 159 t35959 t32428))
(.stop 95 t35932 t31504)))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35928 t31696)
(.stop 127 t35929 t31696))
(.left false 812500000000000000000000000
(.stop 127 t35928 t31694)
(.stop 127 t35929 t31694)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35959 t31696)
(.stop 127 t35959 t31694))
(.stop 95 t35932 t31511)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35953 t31723)
(.stop 95 t35953 t31722))
(.right true 79687500000000000000000000
(.stop 95 t35956 t31723)
(.stop 95 t35956 t31722)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35953 t31717)
(.stop 95 t35953 t31716))
(.right true 79687500000000000000000000
(.stop 127 t35956 t31717)
(.stop 95 t35956 t31716))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31526)
(.stop 63 t35946 t31526))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31526)
(.stop 95 t35948 t31526)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31538)
(.stop 63 t35946 t31538))
(.left true 503828125000000000000000000
(.stop 127 t35947 t31538)
(.stop 95 t35948 t31538)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35953 t31525)
(.stop 159 t35956 t31525))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31525)
(.stop 95 t35946 t31525))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31525)
(.stop 95 t35948 t31525))))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35953 t31537)
(.stop 127 t35956 t31537))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31537)
(.stop 95 t35946 t31537))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31537)
(.stop 95 t35948 t31537))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t35953 t32429)
(.stop 159 t35956 t32429))
(.right false 562500000000000000000000000
(.stop 159 t35971 t31539)
(.stop 127 t35971 t31520)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35945 t32429)
(.stop 127 t35947 t32429))
(.stop 191 t35972 t32428))
(.left false 937500000000000000000000000
(.stop 95 t35946 t31504)
(.stop 95 t35948 t31504))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35953 t31696)
(.stop 127 t35956 t31696))
(.stop 159 t35971 t31694))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35972 t31696)
(.stop 127 t35972 t31694))
(.right true 318750000000000000000000000
(.stop 95 t35973 t31696)
(.stop 95 t35973 t31694)))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31563)
(.right true 79687500000000000000000000
(.stop 95 t35929 t31729)
(.stop 95 t35929 t31728)))
(.right true 79687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31731)
(.stop 95 t35929 t31731))
(.stop 95 t35970 t31730)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31563)
(.stop 95 t35931 t31563))
(.stop 95 t35932 t31563))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31584)
(.stop 95 t35931 t31584))
(.stop 95 t35932 t31584))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31562)
(.stop 95 t35929 t31562))
(.left true 503828125000000000000000000
(.stop 95 t35959 t31562)
(.stop 95 t35932 t31562)))
(.left true 412812500000000000000000000
(.stop 159 t35970 t31583)
(.left true 503828125000000000000000000
(.stop 95 t35959 t31583)
(.stop 95 t35932 t31583)))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35953 t31729)
(.stop 95 t35953 t31728))
(.right true 79687500000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t35956 t32438)
(.stop 95 t35956 t32437))
(.stop 95 t35956 t31728)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35953 t31731)
(.stop 95 t35953 t31730))
(.right true 79687500000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t35956 t32440)
(.stop 95 t35956 t32439))
(.stop 95 t35956 t31730))))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31563)
(.stop 63 t35946 t31563))
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35947 t31729)
(.stop 95 t35947 t31728))
(.stop 95 t35948 t31563)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31584)
(.stop 95 t35946 t31584))
(.left true 503828125000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35947 t31731)
(.stop 95 t35947 t31730))
(.stop 95 t35948 t31584)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35953 t31562)
(.stop 127 t35956 t31562))
(.left true 503828125000000000000000000
(.stop 127 t35972 t31562)
(.stop 95 t35973 t31562)))
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35953 t31583)
(.stop 95 t35956 t31583))
(.left true 503828125000000000000000000
(.stop 127 t35972 t31583)
(.stop 95 t35973 t31583))))))
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t35970 t31699)
(.stop 159 t35970 t31698))
(.right true 318750000000000000000000000
(.stop 159 t35970 t31701)
(.stop 127 t35970 t31700)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35959 t31699)
(.stop 127 t35959 t31698))
(.right true 318750000000000000000000000
(.stop 95 t35932 t31699)
(.stop 95 t35932 t31698)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35959 t31701)
(.stop 127 t35959 t31700))
(.right true 318750000000000000000000000
(.stop 95 t35932 t31701)
(.stop 95 t35932 t31700)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t35971 t31699)
(.stop 127 t35971 t31698))
(.right true 318750000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35972 t31699)
(.stop 95 t35973 t31699))
(.left true 503828125000000000000000000
(.stop 127 t35972 t31698)
(.stop 95 t35973 t31698))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35971 t31701)
(.stop 127 t35971 t31700))
(.right true 318750000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35972 t31701)
(.stop 95 t35973 t31701))
(.left true 503828125000000000000000000
(.stop 127 t35972 t31700)
(.stop 95 t35973 t31700))))))))
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t35960 t31505)
(.stop 63 t35960 t31515))
(.stop 47 t35961 t35974))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35960 t31504)
(.stop 47 t35961 t31504))
(.left true 795078125000000000000000000
(.stop 63 t35960 t31511)
(.stop 47 t35961 t31511))))
(.stop 47 t35962 t32163))
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t35963 t31505)
(.left false 937500000000000000000000000
(.stop 63 t35965 t31515)
(.stop 63 t35966 t31515)))
(.stop 95 t35964 t35974))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35963 t31504)
(.stop 47 t35964 t31504))
(.left true 795078125000000000000000000
(.stop 95 t35963 t31511)
(.stop 47 t35964 t31511))))
(.left true 1231953125000000000000000000
(.stop 47 t35968 t32163)
(.stop 31 t35969 t32163))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t35960 t31551)
(.stop 95 t35960 t31572))
(.stop 63 t35961 t35915))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t35960 t31703)
(.stop 63 t35960 t31741))
(.stop 63 t35961 t35914)))
(.left true 1231953125000000000000000000
(.stop 47 t35975 t32197)
(.stop 31 t35976 t32197)))
(.left true 995312500000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35963 t31563)
(.stop 63 t35963 t31562))
(.right true 148750000000000000000000000
(.stop 63 t35963 t31584)
(.stop 63 t35963 t31583)))
(.right false 875000000000000000000000000
(.stop 63 t35964 t31551)
(.stop 63 t35964 t31572)))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t35963 t31703)
(.stop 95 t35963 t31741))
(.stop 63 t35964 t35914)))
(.left true 1231953125000000000000000000
(.stop 63 t35968 t32197)
(.stop 31 t35969 t32197)))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t35977 t32145)
(.stop 23 t35978 t32145))
(.left true 2160312500000000000000000000
(.stop 31 t35979 t32145)
(.stop 23 t35980 t32145)))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t35977 t32163)
(.stop 23 t35977 t32197))
(.stop 23 t35978 t32253))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 31 t35979 t32163)
(.stop 31 t35979 t32197))
(.right false 750000000000000000000000000
(.stop 23 t35980 t32163)
(.stop 23 t35980 t32197)))))
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t35981 t32145)
(.stop 11 t35982 t32145))
(.left true 3907812500000000000000000000
(.stop 15 t35981 t32253)
(.stop 15 t35982 t32253)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t35983 t32145)
(.stop 15 t35984 t32145))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t35983 t32163)
(.stop 15 t35983 t32197))
(.left true 4435703125000000000000000000
(.stop 11 t35985 t32253)
(.stop 11 t35986 t32253)))))))))

theorem tree01_ok : Route.test 92 359 62352073599888 tree01 x0 y1 = true := by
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
(.stop 47 t35833 t31743)
(.stop 63 t35987 t31743))
(.left false 125000000000000000000000000
(.stop 63 t35833 t32469)
(.right true 412812500000000000000000000
(.stop 63 t35987 t31744)
(.stop 63 t35987 t31745))))
(.left true 995312500000000000000000000
(.stop 47 t35838 t32472)
(.stop 31 t35841 t32472)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35988 t31754)
(.stop 47 t35988 t31755))
(.stop 31 t35988 t31756))
(.right true 995312500000000000000000000
(.stop 47 t35989 t31752)
(.stop 23 t35989 t31756))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35842 t31743)
(.stop 47 t35843 t31743))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35842 t31744)
(.stop 47 t35843 t31744))
(.left true 412812500000000000000000000
(.stop 63 t35842 t31745)
(.stop 47 t35843 t31745))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35844 t31746)
(.stop 63 t35845 t31746))
(.left true 412812500000000000000000000
(.stop 63 t35844 t31747)
(.stop 47 t35845 t31747)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35844 t31744)
(.stop 63 t35845 t31744))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35844 t31750)
(.stop 47 t35844 t31751))
(.stop 63 t35845 t31745)))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t35990 t31754)
(.stop 47 t35991 t31754))
(.left false 375000000000000000000000000
(.stop 47 t35990 t31755)
(.stop 47 t35991 t31755)))
(.stop 47 t35992 t31756)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t35854 t32472)
(.stop 47 t35855 t32472))
(.stop 31 t35875 t32472))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t35993 t31752)
(.stop 23 t35993 t31756))
(.stop 23 t35875 t32473)))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35833 t31757)
(.stop 63 t35833 t31758))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35834 t31757)
(.stop 47 t35835 t31757))
(.left true 412812500000000000000000000
(.stop 63 t35834 t31758)
(.stop 47 t35835 t31758))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35836 t31759)
(.stop 47 t35837 t31759))
(.left true 412812500000000000000000000
(.stop 63 t35836 t31760)
(.stop 47 t35837 t31760)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t35834 t31759)
(.right true 503828125000000000000000000
(.stop 63 t35834 t31763)
(.stop 63 t35834 t31764)))
(.right true 412812500000000000000000000
(.stop 63 t35835 t31759)
(.stop 63 t35835 t31760)))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t35838 t32474)
(.stop 47 t35838 t32475))
(.stop 31 t35841 t32476)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35988 t31777)
(.stop 47 t35988 t31778))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35833 t31779)
(.stop 47 t35833 t31780))
(.right true 795078125000000000000000000
(.stop 47 t35987 t31779)
(.stop 47 t35987 t31780))))
(.right false 375000000000000000000000000
(.stop 31 t35988 t31782)
(.stop 47 t35988 t31783)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t35838 t32477)
(.stop 23 t35841 t32477))
(.stop 23 t35989 t32479))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35842 t31757)
(.stop 63 t35843 t31757))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t35842 t31838)
(.stop 63 t35842 t31839))
(.stop 63 t35843 t31758)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35844 t31765)
(.stop 127 t35844 t31766))
(.left true 503828125000000000000000000
(.stop 63 t35852 t31757)
(.stop 47 t35853 t31757)))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35844 t31838)
(.right true 503828125000000000000000000
(.stop 95 t35844 t31771)
(.stop 63 t35844 t31772)))
(.right false 312500000000000000000000000
(.stop 63 t35845 t31838)
(.stop 63 t35845 t31839)))))
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35848 t31759)
(.stop 95 t35849 t31759))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t35842 t31773)
(.stop 95 t35842 t31774))
(.stop 63 t35842 t31764)))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35850 t31759)
(.stop 63 t35851 t31759))
(.left false 312500000000000000000000000
(.stop 63 t35850 t31760)
(.stop 63 t35851 t31760))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35846 t31761)
(.stop 95 t35847 t31761))
(.left false 437500000000000000000000000
(.stop 95 t35846 t31762)
(.stop 95 t35847 t31762)))
(.left true 503828125000000000000000000
(.stop 95 t35852 t31759)
(.stop 63 t35853 t31759)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35844 t31773)
(.stop 127 t35844 t31774))
(.right false 437500000000000000000000000
(.stop 63 t35844 t31852)
(.stop 63 t35844 t31853)))
(.right true 503828125000000000000000000
(.stop 95 t35845 t31763)
(.stop 47 t35845 t31764))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t35854 t32474)
(.stop 47 t35854 t32475))
(.right false 375000000000000000000000000
(.stop 47 t35855 t32474)
(.stop 63 t35855 t32475)))
(.stop 47 t35875 t32476)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35990 t31777)
(.stop 31 t35990 t31778))
(.right true 795078125000000000000000000
(.stop 47 t35991 t31777)
(.stop 47 t35991 t31778)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t35990 t31779)
(.stop 47 t35990 t31780))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35844 t31779)
(.stop 47 t35845 t31779))
(.stop 47 t35991 t31780))))
(.right false 375000000000000000000000000
(.stop 31 t35992 t31782)
(.stop 47 t35992 t31783)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t35993 t32477)
(.stop 23 t35875 t32477))
(.stop 31 t35994 t32479))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35988 t31884)
(.stop 23 t35989 t31884))
(.stop 31 t35995 t31885))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35992 t31884)
(.stop 23 t35994 t31884))
(.left true 631250000000000000000000000
(.stop 23 t35992 t31885)
(.stop 15 t35994 t31885))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t35988 t31886)
(.stop 23 t35989 t31886))
(.left true 631250000000000000000000000
(.stop 31 t35992 t31886)
(.stop 23 t35994 t31886)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35988 t31887)
(.stop 15 t35989 t31887))
(.left true 631250000000000000000000000
(.stop 23 t35992 t31887)
(.stop 15 t35994 t31887)))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t35995 t31888)
(.stop 23 t35996 t31888))
(.left false 250000000000000000000000000
(.stop 15 t35995 t31889)
(.stop 23 t35996 t31889)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t35995 t31891)
(.left true 631250000000000000000000000
(.stop 15 t35992 t31891)
(.stop 15 t35994 t31891)))
(.left false 250000000000000000000000000
(.stop 23 t35995 t31892)
(.stop 23 t35996 t31892))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t35880 t32492)
(.stop 23 t35881 t32492))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35880 t32476)
(.stop 23 t35880 t32485))
(.stop 23 t35881 t32493)))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35882 t32472)
(.stop 23 t35882 t32473))
(.right true 631250000000000000000000000
(.stop 23 t35882 t32476)
(.stop 23 t35882 t32485)))
(.right false 250000000000000000000000000
(.stop 23 t35883 t32492)
(.stop 23 t35883 t32493))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35885 t32495)
(.stop 23 t35886 t32495))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t35887 t32492)
(.stop 23 t35887 t32493))
(.left false 375000000000000000000000000
(.stop 15 t35997 t32495)
(.stop 15 t35998 t32495)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t35999 t32498)
(.stop 15 t35999 t32499))
(.right false 250000000000000000000000000
(.stop 15 t36000 t32498)
(.stop 15 t36000 t32499)))
(.right false 250000000000000000000000000
(.stop 23 t36001 t32502)
(.left false 250000000000000000000000000
(.stop 15 t35999 t32505)
(.stop 15 t36000 t32505))))
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t35884 t32504)
(.left true 3907812500000000000000000000
(.stop 11 t35887 t32504)
(.stop 11 t35888 t32504)))
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t35884 t32502)
(.stop 11 t35884 t32505))
(.right false 250000000000000000000000000
(.stop 11 t36002 t32502)
(.stop 11 t36002 t32505)))))))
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
(.stop 63 t35836 t31893)
(.right true 503828125000000000000000000
(.stop 63 t35836 t31894)
(.stop 63 t35836 t31895)))
(.right true 412812500000000000000000000
(.stop 63 t35837 t31893)
(.stop 63 t35837 t32507)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35858 t31893)
(.stop 95 t35859 t31893))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35858 t31894)
(.stop 95 t35859 t31894))
(.stop 95 t35834 t31895)))
(.right true 412812500000000000000000000
(.stop 95 t35835 t31893)
(.left true 503828125000000000000000000
(.stop 63 t35860 t32507)
(.stop 47 t35861 t32507)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t35862 t31928)
(.stop 95 t35863 t31928))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35836 t31904)
(.stop 63 t35836 t31905))
(.right false 687500000000000000000000000
(.stop 63 t35836 t31906)
(.stop 63 t35836 t31907))))
(.right true 412812500000000000000000000
(.stop 63 t35837 t31928)
(.stop 95 t35837 t32509)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35858 t31928)
(.stop 127 t35859 t31928))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35858 t32508)
(.right false 687500000000000000000000000
(.stop 95 t35859 t31904)
(.stop 95 t35859 t31905)))
(.right false 687500000000000000000000000
(.stop 95 t35834 t31906)
(.stop 127 t35834 t31907))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35860 t31928)
(.stop 47 t35861 t31928))
(.left true 503828125000000000000000000
(.stop 95 t35860 t32509)
(.stop 47 t35861 t32509))))))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35839 t32510)
(.stop 47 t35840 t32510))
(.left false 125000000000000000000000000
(.stop 47 t35839 t32511)
(.stop 47 t35840 t32511)))
(.stop 31 t35841 t32512)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t35833 t31915)
(.stop 47 t35833 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35834 t31915)
(.stop 47 t35835 t31915))
(.stop 47 t35987 t31916)))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35836 t31917)
(.stop 47 t35837 t31917))
(.stop 63 t35833 t31918))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35834 t31917)
(.stop 47 t35835 t31917))
(.stop 95 t35987 t31918))))
(.right false 625000000000000000000000000
(.stop 47 t35988 t31921)
(.right true 1231953125000000000000000000
(.stop 47 t35988 t31923)
(.stop 31 t35988 t31924))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t35838 t32515)
(.stop 23 t35841 t32515))
(.right false 625000000000000000000000000
(.stop 23 t35989 t31921)
(.stop 23 t35989 t31922)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35848 t31893)
(.stop 159 t35849 t31893))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35848 t31894)
(.stop 127 t35849 t31894))
(.right false 562500000000000000000000000
(.stop 63 t35842 t31900)
(.stop 95 t35842 t31901))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35850 t31893)
(.stop 95 t35851 t31893))
(.left false 312500000000000000000000000
(.stop 63 t35850 t32507)
(.stop 95 t35851 t32507))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35848 t31902)
(.stop 95 t35848 t31903))
(.right false 687500000000000000000000000
(.stop 95 t35849 t31902)
(.stop 95 t35849 t31903)))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35848 t31904)
(.stop 95 t35848 t31905))
(.right false 687500000000000000000000000
(.stop 63 t35848 t31906)
(.stop 95 t35848 t31907)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35849 t31904)
(.stop 95 t35849 t31905))
(.right false 687500000000000000000000000
(.stop 95 t35849 t31906)
(.stop 95 t35849 t31907)))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35850 t31928)
(.left true 503828125000000000000000000
(.stop 95 t35869 t31928)
(.stop 47 t35870 t31928)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35873 t32509)
(.stop 47 t35874 t32509))
(.left true 503828125000000000000000000
(.stop 95 t35869 t32509)
(.stop 47 t35870 t32509))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35846 t31896)
(.stop 95 t35846 t31897))
(.right false 562500000000000000000000000
(.stop 95 t35847 t31896)
(.stop 127 t35847 t31897)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35846 t31898)
(.stop 95 t35846 t31899))
(.right false 562500000000000000000000000
(.stop 95 t35847 t31898)
(.stop 95 t35847 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t35844 t31900)
(.stop 95 t35844 t31901))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35852 t31893)
(.stop 63 t35853 t31893))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35852 t31894)
(.stop 63 t35852 t31895))
(.stop 47 t35853 t32507))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35846 t31902)
(.stop 127 t35846 t31903))
(.right false 687500000000000000000000000
(.stop 127 t35847 t31902)
(.stop 127 t35847 t31903)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35846 t31904)
(.stop 95 t35846 t31905))
(.right false 687500000000000000000000000
(.stop 95 t35847 t31904)
(.stop 127 t35847 t31905)))
(.right false 687500000000000000000000000
(.stop 127 t35844 t31906)
(.left false 437500000000000000000000000
(.stop 95 t35846 t31907)
(.stop 95 t35847 t31907)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35871 t31928)
(.stop 95 t35872 t31928))
(.stop 63 t35853 t31928))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35852 t32508)
(.stop 63 t35852 t31927))
(.stop 63 t35853 t32509))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t35854 t32510)
(.stop 63 t35854 t32511))
(.right false 625000000000000000000000000
(.stop 63 t35855 t32510)
(.left true 795078125000000000000000000
(.stop 47 t35878 t32511)
(.stop 31 t35879 t32511))))
(.left false 375000000000000000000000000
(.stop 31 t35856 t32512)
(.stop 31 t35857 t32512))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35842 t31915)
(.stop 47 t35843 t31915))
(.stop 47 t35990 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35844 t31915)
(.stop 47 t35845 t31915))
(.stop 47 t35991 t31916)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35842 t31919)
(.stop 63 t35842 t31920))
(.stop 47 t35843 t31917))
(.left true 412812500000000000000000000
(.stop 47 t35842 t31918)
(.stop 47 t35843 t31918)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35844 t31919)
(.stop 95 t35844 t31920))
(.stop 47 t35845 t31917))
(.left true 412812500000000000000000000
(.stop 47 t35844 t31918)
(.stop 47 t35845 t31918)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35992 t31933)
(.stop 31 t35992 t31934))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t35990 t31923)
(.stop 47 t35991 t31923))
(.stop 31 t35992 t31924))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t35993 t32513)
(.stop 31 t35993 t32514))
(.stop 23 t35875 t32515))
(.right false 625000000000000000000000000
(.stop 23 t35994 t31921)
(.stop 31 t35994 t31922))))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35862 t32064)
(.stop 95 t35863 t32064))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35836 t31937)
(.left false 62500000000000000000000000
(.stop 95 t35862 t31938)
(.stop 95 t35863 t31938)))
(.right false 812500000000000000000000000
(.stop 95 t35836 t31941)
(.left false 62500000000000000000000000
(.stop 95 t35862 t31942)
(.stop 95 t35863 t31942)))))
(.right true 412812500000000000000000000
(.stop 95 t35837 t32064)
(.left true 503828125000000000000000000
(.stop 63 t35864 t32520)
(.stop 47 t35865 t32520))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35858 t31935)
(.stop 95 t35858 t31936))
(.right false 812500000000000000000000000
(.stop 95 t35859 t31935)
(.stop 95 t35859 t31936)))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35858 t31937)
(.stop 95 t35858 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35859 t31937)
(.stop 95 t35859 t31938)))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35858 t31941)
(.stop 95 t35859 t31941))
(.left false 187500000000000000000000000
(.stop 95 t35858 t31942)
(.stop 95 t35859 t31942)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35860 t32064)
(.stop 47 t35861 t32064))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35860 t32518)
(.stop 63 t35860 t32519))
(.stop 47 t35861 t32520)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35862 t31962)
(.stop 95 t35862 t32038))
(.right false 937500000000000000000000000
(.stop 95 t35863 t31962)
(.stop 95 t35863 t32038)))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35862 t32020)
(.stop 95 t35863 t32020))
(.left false 62500000000000000000000000
(.stop 95 t35862 t32044)
(.stop 95 t35863 t32044)))
(.right true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35862 t32045)
(.stop 95 t35863 t32045))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35862 t32030)
(.stop 95 t35862 t31993))
(.right true 562988281250000000000000000
(.stop 95 t35863 t32030)
(.stop 95 t35863 t31993))))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35864 t32067)
(.stop 47 t35865 t32067))
(.right false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35864 t32527)
(.stop 47 t35865 t32527))
(.left true 503828125000000000000000000
(.stop 63 t35864 t32528)
(.stop 47 t35865 t32528)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35858 t31962)
(.stop 95 t35858 t32038))
(.right false 937500000000000000000000000
(.stop 95 t35859 t31962)
(.stop 95 t35859 t32038)))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35858 t32020)
(.stop 127 t35858 t32044))
(.right true 503828125000000000000000000
(.stop 95 t35859 t32020)
(.stop 159 t35859 t32044)))
(.left false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35858 t32045)
(.right true 562988281250000000000000000
(.stop 95 t35858 t32030)
(.stop 95 t35858 t31993)))
(.right true 503828125000000000000000000
(.stop 127 t35859 t32045)
(.right true 562988281250000000000000000
(.stop 95 t35859 t32030)
(.stop 95 t35859 t31993))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t36003 t32067)
(.stop 47 t36004 t32067))
(.left true 503828125000000000000000000
(.stop 63 t35867 t32067)
(.stop 47 t35868 t32067)))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35860 t32527)
(.stop 95 t35860 t32528))
(.stop 63 t35861 t32541))))))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35839 t32539)
(.stop 47 t35840 t32539))
(.left false 125000000000000000000000000
(.stop 47 t35839 t32540)
(.stop 63 t35840 t32540)))
(.right false 875000000000000000000000000
(.stop 31 t35841 t32539)
(.stop 31 t35841 t32540))))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35836 t32049)
(.stop 95 t35836 t32050))
(.stop 47 t35837 t32081))
(.right false 812500000000000000000000000
(.stop 63 t35833 t32052)
(.left true 412812500000000000000000000
(.stop 47 t35836 t32053)
(.stop 47 t35837 t32053))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35834 t32049)
(.left false 187500000000000000000000000
(.stop 63 t35858 t32050)
(.stop 63 t35859 t32050)))
(.stop 47 t35835 t32081))
(.left true 412812500000000000000000000
(.stop 95 t35834 t32051)
(.stop 47 t35835 t32051))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35833 t32054)
(.stop 47 t35987 t32054))
(.stop 47 t35988 t32055)))
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35836 t32082)
(.stop 63 t35836 t32083))
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35862 t32057)
(.stop 95 t35863 t32057))
(.stop 95 t35836 t32058)))
(.stop 63 t35837 t32542))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35836 t32059)
(.stop 47 t35837 t32059))
(.left true 412812500000000000000000000
(.stop 63 t35836 t32060)
(.stop 47 t35837 t32060))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35858 t32056)
(.stop 95 t35859 t32056))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35858 t32057)
(.stop 63 t35858 t32058))
(.stop 95 t35859 t32061)))
(.stop 63 t35835 t32542))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35834 t32059)
(.stop 47 t35835 t32059))
(.left true 412812500000000000000000000
(.stop 63 t35834 t32060)
(.stop 47 t35835 t32060)))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t35833 t32079)
(.stop 63 t35833 t32080))
(.right false 937500000000000000000000000
(.stop 47 t35987 t32079)
(.stop 47 t35987 t32080)))
(.stop 63 t35988 t32063))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t35838 t32543)
(.stop 23 t35841 t32543))
(.stop 31 t35989 t32544))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t35838 t32545)
(.stop 23 t35841 t32545))
(.stop 31 t35989 t32546)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35848 t31935)
(.stop 95 t35848 t31936))
(.right false 812500000000000000000000000
(.stop 127 t35849 t31935)
(.stop 127 t35849 t31936)))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35848 t31937)
(.stop 95 t35848 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35848 t31941)
(.stop 95 t35848 t31942)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35849 t31937)
(.stop 127 t35849 t31938))
(.right false 812500000000000000000000000
(.stop 95 t35849 t31941)
(.stop 95 t35849 t31942)))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35873 t32064)
(.stop 47 t35874 t32064))
(.left true 503828125000000000000000000
(.stop 95 t35869 t32064)
(.stop 63 t35870 t32064)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35873 t32520)
(.stop 47 t35874 t32520))
(.left true 503828125000000000000000000
(.stop 95 t35869 t32520)
(.stop 47 t35870 t32520)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35848 t31962)
(.stop 127 t35848 t32038))
(.right false 937500000000000000000000000
(.stop 127 t35849 t31962)
(.stop 127 t35849 t32038)))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35848 t32020)
(.stop 127 t35848 t32044))
(.right true 503828125000000000000000000
(.stop 127 t35848 t32045)
(.stop 159 t35848 t32046)))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35849 t32020)
(.stop 127 t35849 t32045))
(.right false 937500000000000000000000000
(.stop 127 t35849 t32044)
(.stop 127 t35849 t32046)))))
(.left false 312500000000000000000000000
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35873 t32067)
(.stop 63 t35874 t32067))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35873 t32527)
(.stop 95 t35873 t32528))
(.stop 63 t35874 t32541)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35869 t32067)
(.stop 63 t35870 t32067))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35869 t32527)
(.stop 95 t35869 t32528))
(.stop 63 t35870 t32541))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35846 t31935)
(.stop 127 t35846 t31936))
(.right false 812500000000000000000000000
(.stop 127 t35847 t31935)
(.stop 127 t35847 t31936)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35846 t31937)
(.stop 127 t35846 t31938))
(.right false 812500000000000000000000000
(.stop 127 t35847 t31937)
(.stop 127 t35847 t31938)))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35846 t31941)
(.stop 95 t35846 t31942))
(.right false 812500000000000000000000000
(.stop 95 t35847 t31941)
(.stop 95 t35847 t31942)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35871 t32064)
(.stop 95 t35872 t32064))
(.stop 95 t35853 t32064))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35852 t32518)
(.stop 63 t35852 t32519))
(.stop 63 t35853 t32520))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35846 t31962)
(.stop 127 t35846 t32038))
(.stop 319 t35847 t32067))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35846 t32020)
(.stop 127 t35846 t32045))
(.right false 937500000000000000000000000
(.stop 127 t35847 t32020)
(.stop 127 t35847 t32045)))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35846 t32044)
(.stop 127 t35846 t32046))
(.right false 937500000000000000000000000
(.stop 95 t35847 t32044)
(.stop 95 t35847 t32046)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35871 t32067)
(.stop 95 t35872 t32067))
(.stop 95 t35853 t32067))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35871 t32072)
(.stop 63 t35871 t32073))
(.right true 503828125000000000000000000
(.stop 95 t35872 t32072)
(.stop 63 t35872 t32073)))
(.stop 95 t35853 t32541))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t35854 t32539)
(.left true 795078125000000000000000000
(.stop 47 t35876 t32540)
(.stop 47 t35877 t32540)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35878 t32539)
(.stop 47 t35879 t32539))
(.left true 795078125000000000000000000
(.stop 63 t35878 t32540)
(.stop 47 t35879 t32540))))
(.left false 375000000000000000000000000
(.stop 47 t35856 t32551)
(.stop 47 t35857 t32551))))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35842 t32049)
(.left false 312500000000000000000000000
(.stop 95 t35848 t32050)
(.stop 95 t35849 t32050)))
(.stop 63 t35843 t32081))
(.left true 412812500000000000000000000
(.stop 95 t35842 t32051)
(.stop 47 t35843 t32051)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35844 t32049)
(.stop 95 t35844 t32050))
(.stop 63 t35845 t32081))
(.left true 412812500000000000000000000
(.stop 63 t35844 t32051)
(.stop 47 t35845 t32051))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35990 t32054)
(.stop 31 t35990 t32055))
(.right true 1231953125000000000000000000
(.stop 47 t35991 t32054)
(.stop 31 t35991 t32055))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35848 t32056)
(.stop 95 t35849 t32056))
(.left false 312500000000000000000000000
(.stop 95 t35848 t32061)
(.stop 95 t35849 t32061)))
(.stop 63 t35843 t32542))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35842 t32059)
(.stop 63 t35842 t32060))
(.stop 47 t35843 t32078)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35844 t32056)
(.stop 127 t35844 t32061))
(.stop 63 t35845 t32542))
(.left true 412812500000000000000000000
(.stop 159 t35844 t32078)
(.stop 47 t35845 t32078))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t35990 t32079)
(.stop 47 t35990 t32080))
(.stop 47 t35990 t32063))
(.right true 1231953125000000000000000000
(.stop 95 t35991 t32062)
(.stop 47 t35991 t32063)))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t35993 t32543)
(.stop 23 t35993 t32544))
(.stop 23 t35875 t32549))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t35993 t32545)
(.stop 23 t35875 t32545))
(.left true 995312500000000000000000000
(.stop 23 t35993 t32546)
(.stop 23 t35875 t32546))))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35880 t32512)
(.stop 23 t35880 t32550))
(.stop 23 t35881 t32553))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35882 t32512)
(.stop 23 t35882 t32550))
(.right true 631250000000000000000000000
(.stop 23 t35883 t32512)
(.stop 15 t35883 t32550))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t35880 t32551)
(.stop 23 t35881 t32551))
(.left true 2160312500000000000000000000
(.stop 23 t35880 t32552)
(.stop 15 t35881 t32552)))
(.right true 631250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t35882 t32551)
(.stop 23 t35883 t32551))
(.left true 2160312500000000000000000000
(.stop 23 t35882 t32552)
(.stop 15 t35883 t32552)))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35885 t32553)
(.stop 15 t35886 t32553))
(.left true 3907812500000000000000000000
(.stop 23 t35887 t32553)
(.stop 15 t35888 t32553)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35885 t32551)
(.stop 15 t35885 t32552))
(.stop 23 t35886 t36005))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35887 t32551)
(.stop 15 t35887 t32552))
(.right true 631250000000000000000000000
(.stop 15 t35888 t32551)
(.stop 11 t35888 t32552)))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35988 t32084)
(.stop 23 t35989 t32084))
(.left true 631250000000000000000000000
(.stop 31 t35988 t32085)
(.stop 23 t35989 t32085)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35992 t32084)
(.stop 31 t35992 t32085))
(.stop 23 t35994 t32554)))
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35995 t32086)
(.left true 631250000000000000000000000
(.stop 23 t35988 t32087)
(.stop 15 t35989 t32087)))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35992 t32086)
(.stop 15 t35994 t32086))
(.left true 631250000000000000000000000
(.stop 23 t35992 t32087)
(.stop 15 t35994 t32087)))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t35995 t32091)
(.stop 23 t35996 t32091))
(.left false 250000000000000000000000000
(.stop 23 t35995 t32092)
(.stop 23 t35996 t32092)))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35995 t32093)
(.stop 15 t35996 t32093))
(.left false 250000000000000000000000000
(.stop 15 t35995 t32094)
(.stop 15 t35996 t32094)))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t35999 t32555)
(.stop 23 t36000 t32555))
(.left false 250000000000000000000000000
(.stop 15 t35884 t32555)
(.stop 15 t36002 t32555)))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t36001 t32089)
(.left false 250000000000000000000000000
(.stop 11 t35999 t32090)
(.stop 11 t36000 t32090)))
(.left false 250000000000000000000000000
(.stop 15 t35884 t32556)
(.right true 3907812500000000000000000000
(.stop 11 t36002 t32089)
(.stop 11 t36002 t32090))))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 47 t35988 t32095)
(.stop 23 t35989 t32095))
(.left true 631250000000000000000000000
(.stop 31 t35992 t32095)
(.stop 23 t35994 t32095)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35988 t32096)
(.stop 15 t35989 t32096))
(.left true 631250000000000000000000000
(.stop 23 t35992 t32096)
(.stop 15 t35994 t32096))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35988 t32097)
(.stop 23 t35988 t32098))
(.stop 23 t35989 t32557))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35992 t32097)
(.stop 23 t35992 t32098))
(.stop 23 t35994 t32557)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t35988 t32099)
(.stop 15 t35989 t32099))
(.left true 631250000000000000000000000
(.stop 23 t35992 t32099)
(.stop 15 t35994 t32099)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 15 t35995 t36006)
(.stop 15 t35995 t36007))
(.left true 631250000000000000000000000
(.stop 15 t35992 t32100)
(.stop 11 t35994 t32100)))
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 15 t35995 t32560)
(.stop 11 t35995 t32561))
(.right true 4435703125000000000000000000
(.stop 15 t35996 t32560)
(.stop 11 t35996 t32561))))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t35995 t32562)
(.stop 15 t35995 t32563))
(.right true 3416328125000000000000000000
(.stop 23 t35996 t32562)
(.stop 23 t35996 t32563)))
(.right true 4435703125000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35995 t32104)
(.stop 15 t35996 t32104))
(.left false 250000000000000000000000000
(.stop 15 t35995 t32105)
(.stop 23 t35996 t32105))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35999 t32558)
(.stop 15 t36000 t32558))
(.left false 250000000000000000000000000
(.stop 23 t35999 t32559)
(.right true 2160312500000000000000000000
(.stop 11 t36000 t32557)
(.stop 11 t36000 t32099))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t35884 t32558)
(.stop 15 t35884 t32559))
(.right false 875000000000000000000000000
(.stop 15 t36002 t32558)
(.stop 23 t36002 t32559))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t36001 t32100)
(.stop 11 t36001 t32101))
(.right true 3907812500000000000000000000
(.stop 15 t36001 t32102)
(.left false 250000000000000000000000000
(.stop 11 t35999 t32103)
(.stop 11 t36000 t32103))))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t35884 t32564)
(.right true 3907812500000000000000000000
(.stop 11 t36002 t32100)
(.stop 7 t36002 t32101)))
(.left false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t35884 t32102)
(.stop 11 t35884 t32103))
(.right true 3907812500000000000000000000
(.stop 11 t36002 t32102)
(.stop 11 t36002 t32103))))))))))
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
(.stop 95 t35889 t31746)
(.stop 95 t35890 t31746))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35889 t31786)
(.stop 47 t35889 t31787))
(.stop 63 t35890 t31747)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35889 t31748)
(.left false 562500000000000000000000000
(.stop 63 t35891 t31749)
(.stop 95 t35892 t31749)))
(.left true 503828125000000000000000000
(.stop 95 t35893 t31744)
(.stop 47 t35894 t31744)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t35889 t31788)
(.stop 63 t35889 t31789))
(.stop 63 t35889 t31751))
(.right true 503828125000000000000000000
(.stop 63 t35890 t31750)
(.stop 47 t35890 t31751)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35909 t31784)
(.left false 687500000000000000000000000
(.stop 63 t35895 t31785)
(.stop 95 t35896 t31785)))
(.left true 503828125000000000000000000
(.stop 95 t35897 t31746)
(.stop 63 t35898 t31746)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35909 t31786)
(.stop 63 t35909 t31787))
(.right true 503828125000000000000000000
(.stop 63 t36008 t31786)
(.stop 47 t36008 t31787))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31748)
(.stop 127 t35896 t31748))
(.left false 687500000000000000000000000
(.stop 95 t35895 t31749)
(.right false 218750000000000000000000000
(.stop 95 t35896 t31793)
(.stop 127 t35896 t31794))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35897 t31748)
(.stop 95 t35897 t31749))
(.stop 63 t35898 t31744)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35909 t31788)
(.left false 687500000000000000000000000
(.stop 63 t35895 t31789)
(.stop 95 t35896 t31789)))
(.stop 63 t35909 t31751))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35897 t31750)
(.stop 47 t35898 t31750))
(.stop 47 t36008 t31751))))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t36009 t31754)
(.right true 795078125000000000000000000
(.stop 47 t36009 t31798)
(.stop 31 t36009 t31799)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36010 t31831)
(.stop 47 t36010 t31832))
(.right true 795078125000000000000000000
(.stop 63 t36010 t31798)
(.stop 47 t36010 t31799))))
(.right false 125000000000000000000000000
(.stop 47 t36011 t31834)
(.stop 47 t36011 t31835))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35901 t31743)
(.stop 63 t35901 t32469))
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35903 t31743)
(.stop 47 t35904 t31743))
(.left true 795078125000000000000000000
(.stop 47 t35903 t32469)
(.stop 47 t35904 t32469))))
(.left false 625000000000000000000000000
(.stop 31 t35902 t32472)
(.stop 31 t35906 t32472)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36012 t31752)
(.stop 23 t36012 t31756))
(.stop 31 t36013 t32473))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35891 t31765)
(.stop 95 t35892 t31765))
(.left false 562500000000000000000000000
(.stop 95 t35891 t31766)
(.stop 127 t35892 t31766)))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t35893 t31765)
(.stop 95 t35893 t31766))
(.stop 63 t35894 t31757)))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35889 t31769)
(.stop 63 t35889 t31770))
(.right true 503828125000000000000000000
(.stop 127 t35889 t31771)
(.stop 63 t35889 t31772)))
(.right false 312500000000000000000000000
(.stop 95 t35890 t31838)
(.right true 503828125000000000000000000
(.stop 63 t35890 t31771)
(.stop 47 t35890 t31772)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35895 t31765)
(.right false 281250000000000000000000000
(.stop 127 t35896 t31836)
(.stop 159 t35896 t31837)))
(.left false 687500000000000000000000000
(.stop 191 t35895 t31766)
(.right false 343750000000000000000000000
(.stop 159 t35896 t31844)
(.stop 127 t35896 t31845))))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35897 t31765)
(.stop 63 t35898 t31765))
(.left true 503828125000000000000000000
(.stop 95 t35897 t31766)
(.stop 63 t35898 t31766))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31769)
(.stop 95 t35896 t31769))
(.stop 63 t35909 t31770))
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31771)
(.stop 95 t35896 t31771))
(.stop 95 t35909 t31772)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t36008 t31769)
(.stop 47 t36008 t31770))
(.right true 503828125000000000000000000
(.stop 95 t36008 t31771)
(.stop 47 t36008 t31772))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35891 t31761)
(.stop 127 t35892 t31761))
(.left false 562500000000000000000000000
(.stop 127 t35891 t31762)
(.stop 127 t35892 t31762)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35893 t31761)
(.stop 95 t35893 t31762))
(.stop 63 t35894 t31759)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35891 t31773)
(.stop 95 t35892 t31773))
(.left false 562500000000000000000000000
(.stop 95 t35891 t31774)
(.stop 95 t35892 t31774)))
(.right false 437500000000000000000000000
(.stop 95 t35889 t31852)
(.stop 95 t35889 t31853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35893 t31763)
(.stop 47 t35894 t31763))
(.stop 63 t35890 t31764))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t35895 t31761)
(.right true 358203125000000000000000000
(.stop 127 t35896 t31854)
(.stop 159 t35896 t31855)))
(.left false 687500000000000000000000000
(.stop 127 t35895 t31762)
(.stop 159 t35896 t31762)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35897 t31761)
(.stop 95 t35897 t31762))
(.stop 95 t35898 t31759)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35895 t31773)
(.stop 127 t35896 t31773))
(.left false 687500000000000000000000000
(.stop 127 t35895 t31774)
(.stop 127 t35896 t31774)))
(.right false 437500000000000000000000000
(.stop 95 t35909 t31852)
(.stop 95 t35909 t31853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35897 t31763)
(.stop 63 t35898 t31763))
(.stop 63 t36008 t31764))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t36009 t31777)
(.stop 47 t36009 t31778))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35909 t31777)
(.stop 47 t36008 t31777))
(.stop 47 t36010 t31778)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35889 t31779)
(.stop 47 t35890 t31779))
(.stop 47 t36009 t31780))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35909 t31779)
(.stop 47 t36008 t31779))
(.stop 47 t36010 t31780))))
(.right false 375000000000000000000000000
(.stop 47 t36011 t31782)
(.left false 625000000000000000000000000
(.stop 31 t36009 t31783)
(.stop 47 t36010 t31783)))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.stop 95 t35901 t32474)
(.left true 795078125000000000000000000
(.stop 47 t35912 t32475)
(.stop 47 t35913 t32475)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35903 t32474)
(.stop 47 t35904 t32474))
(.left true 795078125000000000000000000
(.stop 63 t35903 t32475)
(.stop 47 t35904 t32475))))
(.left false 625000000000000000000000000
(.stop 31 t35902 t32476)
(.stop 31 t35906 t32476)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35901 t32477)
(.stop 31 t35905 t32477))
(.stop 23 t36012 t32479))
(.stop 47 t36013 t32485)))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t36011 t31884)
(.stop 23 t36011 t31885))
(.right true 2160312500000000000000000000
(.stop 23 t36014 t31884)
(.stop 15 t36014 t31885)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t36011 t31886)
(.stop 23 t36014 t31886))
(.left true 631250000000000000000000000
(.stop 23 t36011 t31887)
(.stop 15 t36014 t31887))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t36015 t31888)
(.stop 23 t36015 t31889))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36011 t31891)
(.stop 15 t36014 t31891))
(.left true 631250000000000000000000000
(.stop 15 t36011 t31892)
(.stop 11 t36014 t31892))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35916 t32492)
(.right true 631250000000000000000000000
(.stop 23 t35917 t32472)
(.stop 23 t35917 t32473)))
(.right true 631250000000000000000000000
(.stop 31 t35919 t32476)
(.stop 23 t35919 t32485)))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t35920 t32492)
(.stop 23 t35920 t32493))
(.right false 250000000000000000000000000
(.stop 23 t35921 t32492)
(.stop 23 t35921 t32493))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35924 t32495)
(.right false 250000000000000000000000000
(.stop 15 t35925 t32492)
(.stop 15 t35925 t32493)))
(.left false 625000000000000000000000000
(.stop 15 t35926 t32495)
(.right false 250000000000000000000000000
(.stop 15 t35927 t32492)
(.stop 15 t35927 t32493)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t36016 t32498)
(.stop 23 t36016 t32499))
(.right false 250000000000000000000000000
(.stop 15 t36016 t32502)
(.stop 15 t36016 t32505)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t35922 t32504)
(.stop 15 t35923 t32504))
(.right false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35922 t32502)
(.stop 11 t35923 t32502))
(.left true 3907812500000000000000000000
(.stop 11 t35922 t32505)
(.stop 11 t35923 t32505)))))))
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31784)
(.stop 95 t35929 t31784))
(.left false 812500000000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t35928 t31801)
(.stop 95 t35928 t31802))
(.right false 93750000000000000000000000
(.stop 95 t35929 t31801)
(.right true 358203125000000000000000000
(.stop 95 t35929 t31807)
(.stop 95 t35929 t31808)))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31746)
(.stop 95 t35931 t31746))
(.stop 63 t35932 t31746)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35970 t31803)
(.left false 812500000000000000000000000
(.stop 63 t35928 t31804)
(.stop 63 t35929 t31804)))
(.stop 63 t35970 t31787))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35959 t31786)
(.stop 47 t35932 t31786))
(.stop 47 t36017 t31787))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t35928 t31791)
(.right true 358203125000000000000000000
(.stop 95 t35928 t31811)
(.stop 95 t35928 t31812)))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t35933 t31813)
(.stop 95 t35934 t31813))
(.stop 127 t35929 t31814))
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t35933 t31811)
(.stop 127 t35934 t31811))
(.left false 843750000000000000000000000
(.stop 95 t35933 t31812)
(.stop 95 t35934 t31812)))))
(.left false 812500000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t35928 t31815)
(.stop 95 t35928 t31816))
(.right true 358203125000000000000000000
(.stop 127 t35928 t31795)
(.stop 127 t35928 t31796)))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t35933 t31815)
(.stop 127 t35934 t31815))
(.left false 843750000000000000000000000
(.stop 95 t35933 t31816)
(.stop 159 t35934 t31816)))
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t35933 t31795)
(.stop 159 t35934 t31795))
(.left false 843750000000000000000000000
(.stop 127 t35933 t31796)
(.left true 358203125000000000000000000
(.stop 95 t35935 t31796)
(.stop 95 t35936 t31796)))))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35930 t31748)
(.stop 95 t35931 t31748))
(.left false 812500000000000000000000000
(.stop 95 t35930 t31749)
(.stop 95 t35931 t31749)))
(.stop 95 t35932 t31744)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31788)
(.stop 95 t35929 t31788))
(.left false 812500000000000000000000000
(.stop 95 t35928 t31789)
(.right true 453769531250000000000000000
(.stop 95 t35929 t31817)
(.stop 63 t35929 t31818))))
(.right false 187500000000000000000000000
(.stop 63 t35970 t31819)
(.stop 63 t35970 t31820)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35959 t31750)
(.stop 47 t35932 t31750))
(.stop 63 t36017 t31751)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t35953 t31805)
(.right true 358203125000000000000000000
(.stop 95 t35953 t32579)
(.stop 95 t35953 t32580)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35937 t31809)
(.stop 95 t35938 t31809))
(.stop 95 t35953 t31810))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35937 t31807)
(.stop 127 t35938 t31807))
(.left false 906250000000000000000000000
(.stop 95 t35937 t31808)
(.stop 95 t35938 t31808)))))
(.right false 62500000000000000000000000
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35956 t32581)
(.stop 95 t35956 t32582))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35939 t32579)
(.stop 95 t35940 t32579))
(.left false 968750000000000000000000000
(.stop 95 t35939 t32580)
(.stop 95 t35940 t32580))))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35939 t31809)
(.left true 358203125000000000000000000
(.stop 95 t35943 t31809)
(.stop 95 t35944 t31809)))
(.left false 968750000000000000000000000
(.stop 95 t35939 t31810)
(.left true 358203125000000000000000000
(.stop 95 t35943 t31810)
(.stop 95 t35944 t31810))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35941 t31807)
(.stop 95 t35942 t31807))
(.left true 358203125000000000000000000
(.stop 127 t35943 t31807)
(.stop 95 t35944 t31807)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35941 t31808)
(.stop 95 t35942 t31808))
(.left true 358203125000000000000000000
(.stop 95 t35943 t31808)
(.stop 95 t35944 t31808)))))))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35945 t31784)
(.stop 95 t35945 t31785))
(.stop 63 t35946 t31746))
(.left true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35947 t31784)
(.stop 95 t35947 t31785))
(.stop 63 t35948 t31746))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t35953 t31803)
(.stop 95 t35953 t31804))
(.right false 62500000000000000000000000
(.stop 95 t35956 t31803)
(.right true 453769531250000000000000000
(.stop 95 t35956 t35796)
(.stop 63 t35956 t35797))))
(.left false 937500000000000000000000000
(.stop 63 t35953 t31787)
(.stop 63 t35956 t31787)))
(.left false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t36018 t31786)
(.stop 47 t36018 t31787))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35947 t31786)
(.stop 47 t35948 t31786))
(.stop 47 t36019 t31787)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t35937 t31813)
(.left true 358203125000000000000000000
(.stop 95 t35949 t31813)
(.stop 95 t35950 t31813)))
(.left false 906250000000000000000000000
(.stop 95 t35937 t31814)
(.left true 358203125000000000000000000
(.stop 95 t35949 t31814)
(.stop 95 t35950 t31814))))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35951 t31811)
(.stop 95 t35952 t31811))
(.left true 358203125000000000000000000
(.stop 127 t35949 t31811)
(.stop 95 t35950 t31811)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35951 t31812)
(.stop 95 t35952 t31812))
(.left true 358203125000000000000000000
(.stop 127 t35949 t31812)
(.stop 95 t35950 t31812)))))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35941 t31813)
(.stop 95 t35942 t31813))
(.left true 358203125000000000000000000
(.right false 140625000000000000000000000
(.stop 127 t35943 t32587)
(.stop 127 t35943 t32588))
(.stop 95 t35944 t31813)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35941 t31814)
(.stop 95 t35942 t31814))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 95 t35943 t35800)
(.stop 95 t35943 t35801))
(.stop 95 t35944 t31814))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right false 171875000000000000000000000
(.stop 127 t35941 t32589)
(.stop 127 t35941 t32590))
(.stop 95 t35942 t31811))
(.left true 358203125000000000000000000
(.right false 171875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t35954 t32589)
(.stop 127 t35955 t32589))
(.left false 984375000000000000000000000
(.stop 127 t35954 t32590)
(.stop 127 t35955 t32590)))
(.stop 95 t35944 t31811)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 95 t35941 t32591)
(.stop 95 t35941 t32592))
(.stop 95 t35942 t31812))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35943 t32591)
(.stop 95 t35943 t32592))
(.stop 95 t35944 t31812))))))
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31815)
(.stop 95 t35952 t31815))
(.left true 358203125000000000000000000
(.stop 127 t35949 t31815)
(.stop 95 t35950 t31815)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31816)
(.stop 95 t35952 t31816))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 95 t35949 t31823)
(.stop 95 t35949 t31824))
(.stop 95 t35950 t31816))))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31795)
(.stop 95 t35952 t31795))
(.left true 358203125000000000000000000
(.stop 127 t35949 t31795)
(.stop 95 t35950 t31795)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31796)
(.stop 95 t35952 t31796))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35949 t31821)
(.stop 95 t35949 t31822))
(.stop 95 t35950 t31796)))))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right false 203125000000000000000000000
(.stop 127 t35941 t32593)
(.stop 127 t35941 t32594))
(.stop 95 t35942 t31815))
(.left true 358203125000000000000000000
(.right false 203125000000000000000000000
(.stop 159 t35943 t32593)
(.stop 127 t35943 t32594))
(.stop 95 t35944 t31815)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35941 t31823)
(.stop 95 t35941 t31824))
(.stop 95 t35942 t31816))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 159 t35943 t31823)
(.stop 95 t35943 t31824))
(.stop 95 t35944 t31816))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t35941 t31795)
(.stop 95 t35942 t31795))
(.left true 358203125000000000000000000
(.stop 191 t35943 t31795)
(.stop 95 t35944 t31795)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35941 t31821)
(.stop 95 t35941 t31822))
(.stop 95 t35942 t31796))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 159 t35943 t31821)
(.stop 127 t35943 t31822))
(.stop 95 t35944 t31796)))))))
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31748)
(.stop 63 t35946 t31748))
(.left true 503828125000000000000000000
(.stop 95 t35945 t31749)
(.stop 63 t35946 t31749)))
(.right false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35947 t31748)
(.stop 63 t35948 t31748))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31749)
(.stop 63 t35948 t31749)))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35953 t31825)
(.stop 63 t35953 t31826))
(.right true 453769531250000000000000000
(.right false 156250000000000000000000000
(.stop 95 t35956 t35802)
(.stop 95 t35956 t35803))
(.stop 95 t35956 t31826)))
(.stop 95 t35971 t31819))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 218750000000000000000000000
(.stop 95 t35953 t31827)
(.stop 95 t35953 t31828))
(.stop 95 t35953 t31818))
(.right true 453769531250000000000000000
(.right false 218750000000000000000000000
(.stop 127 t35956 t31827)
(.left false 968750000000000000000000000
(.stop 95 t35939 t31828)
(.stop 95 t35940 t31828)))
(.stop 95 t35956 t31818)))
(.left false 937500000000000000000000000
(.stop 63 t35953 t31820)
(.stop 63 t35956 t31820))))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t36018 t31788)
(.stop 95 t36018 t31789))
(.right false 187500000000000000000000000
(.stop 95 t36019 t31788)
(.stop 95 t36019 t31789)))
(.stop 95 t36020 t31751))))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t36021 t31831)
(.stop 47 t36021 t31832))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35970 t31798)
(.stop 47 t36017 t31798))
(.stop 47 t36021 t31799)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35971 t31831)
(.stop 47 t36020 t31831))
(.stop 47 t36022 t31832))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35971 t31798)
(.stop 47 t36020 t31798))
(.stop 47 t36022 t31799))))
(.left false 875000000000000000000000000
(.stop 47 t36021 t31756)
(.right false 125000000000000000000000000
(.stop 31 t36022 t31834)
(.stop 31 t36022 t31835)))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35960 t31743)
(.stop 47 t35961 t31743))
(.left true 795078125000000000000000000
(.stop 95 t35960 t32469)
(.stop 47 t35961 t32469)))
(.stop 47 t35962 t32472))
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t31746)
(.stop 47 t35963 t31747))
(.stop 47 t35964 t31743))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t31744)
(.stop 47 t35963 t31745))
(.stop 47 t35964 t32469)))
(.left true 1231953125000000000000000000
(.stop 47 t35968 t32472)
(.stop 31 t35969 t32472))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t36023 t31752)
(.stop 23 t36023 t31756))
(.stop 23 t35962 t32473))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36024 t31752)
(.stop 23 t36024 t31756))
(.stop 31 t35967 t32473)))))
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
(.stop 127 t35928 t31840)
(.stop 127 t35928 t31841))
(.right true 358203125000000000000000000
(.stop 127 t35928 t31842)
(.stop 159 t35928 t31843)))
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t35933 t31840)
(.stop 159 t35934 t31840))
(.left false 843750000000000000000000000
(.stop 127 t35933 t31841)
(.left true 358203125000000000000000000
(.stop 127 t35935 t31841)
(.stop 95 t35936 t31841))))
(.right true 358203125000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t35933 t31842)
(.stop 127 t35934 t31842))
(.left false 843750000000000000000000000
(.stop 127 t35933 t31843)
(.stop 159 t35934 t31843)))))
(.left false 812500000000000000000000000
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t35928 t31846)
(.stop 159 t35928 t31847))
(.stop 159 t35928 t31845))
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t35929 t31846)
(.left false 843750000000000000000000000
(.stop 127 t35933 t31847)
(.stop 127 t35934 t31847)))
(.stop 255 t35929 t31845))))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31765)
(.stop 95 t35931 t31765))
(.stop 95 t35932 t31765))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35930 t31766)
(.stop 95 t35931 t31766))
(.stop 95 t35932 t31766))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t35928 t31769)
(.right true 453769531250000000000000000
(.stop 127 t35929 t31866)
(.stop 95 t35929 t31867)))
(.stop 95 t35970 t31770))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35959 t31769)
(.stop 47 t35932 t31769))
(.stop 63 t36017 t31770)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35928 t31850)
(.stop 95 t35928 t31851))
(.right true 453769531250000000000000000
(.stop 159 t35929 t31850)
(.stop 95 t35929 t31851)))
(.left false 812500000000000000000000000
(.stop 95 t35928 t31772)
(.stop 95 t35929 t31772)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35959 t31771)
(.stop 47 t35932 t31771))
(.stop 63 t36017 t31772)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31840)
(.stop 95 t35952 t31840))
(.left true 358203125000000000000000000
(.stop 127 t35949 t31840)
(.stop 95 t35950 t31840)))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31841)
(.stop 95 t35952 t31841))
(.left true 358203125000000000000000000
(.stop 159 t35949 t31841)
(.stop 95 t35950 t31841))))
(.right true 358203125000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t35937 t31842)
(.stop 159 t35938 t31842))
(.left false 906250000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35951 t31843)
(.stop 95 t35952 t31843))
(.left true 358203125000000000000000000
(.stop 127 t35949 t31843)
(.stop 95 t35950 t31843)))))
(.right false 281250000000000000000000000
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35941 t31840)
(.stop 95 t35942 t31840))
(.left true 358203125000000000000000000
(.stop 127 t35943 t31840)
(.stop 95 t35944 t31840)))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35941 t31868)
(.stop 127 t35941 t31869))
(.stop 95 t35942 t31841))
(.left true 358203125000000000000000000
(.right true 380957031250000000000000000
(.stop 127 t35943 t31868)
(.stop 127 t35943 t31869))
(.stop 95 t35944 t31841))))
(.right true 358203125000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t35939 t31842)
(.stop 191 t35940 t31842))
(.left false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 159 t35941 t31843)
(.stop 95 t35942 t31843))
(.left true 358203125000000000000000000
(.stop 159 t35943 t31843)
(.stop 95 t35944 t31843))))))
(.left false 937500000000000000000000000
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t35953 t31846)
(.left false 906250000000000000000000000
(.stop 159 t35937 t31847)
(.stop 159 t35938 t31847)))
(.right true 358203125000000000000000000
(.stop 159 t35953 t31848)
(.stop 159 t35953 t31849)))
(.right false 343750000000000000000000000
(.right true 358203125000000000000000000
(.stop 255 t35956 t31846)
(.left false 968750000000000000000000000
(.stop 159 t35939 t31847)
(.stop 191 t35940 t31847)))
(.right true 358203125000000000000000000
(.stop 159 t35956 t31848)
(.stop 191 t35956 t31849)))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31765)
(.stop 63 t35946 t31765))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31765)
(.stop 63 t35948 t31765)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35945 t31766)
(.stop 63 t35946 t31766))
(.left true 503828125000000000000000000
(.stop 95 t35947 t31766)
(.stop 63 t35948 t31766)))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.stop 95 t35953 t31872)
(.stop 127 t35953 t31873))
(.stop 95 t35953 t31867))
(.right true 453769531250000000000000000
(.right false 281250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35939 t31872)
(.stop 95 t35940 t31872))
(.left false 968750000000000000000000000
(.stop 95 t35939 t31873)
(.stop 127 t35940 t31873)))
(.stop 95 t35956 t31867)))
(.left false 937500000000000000000000000
(.stop 95 t35953 t31770)
(.stop 95 t35956 t31770)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36018 t31769)
(.stop 95 t36019 t31769))
(.stop 63 t36020 t31770)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.right false 343750000000000000000000000
(.stop 127 t35953 t31874)
(.stop 127 t35953 t31875))
(.stop 95 t35953 t31851))
(.right true 453769531250000000000000000
(.right false 343750000000000000000000000
(.stop 159 t35956 t31874)
(.stop 127 t35956 t31875))
(.stop 127 t35956 t31851)))
(.left false 937500000000000000000000000
(.stop 95 t35953 t31772)
(.stop 95 t35956 t31772)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36018 t31771)
(.stop 95 t36019 t31771))
(.stop 63 t36020 t31772))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 358203125000000000000000000
(.stop 159 t35928 t31854)
(.stop 191 t35928 t31855))
(.right true 358203125000000000000000000
(.stop 159 t35929 t31854)
(.stop 319 t35929 t31855)))
(.left false 812500000000000000000000000
(.stop 159 t35928 t31762)
(.stop 191 t35929 t31762)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t35959 t31761)
(.stop 127 t35959 t31762))
(.stop 95 t35932 t31759)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.right true 453769531250000000000000000
(.stop 127 t35928 t31860)
(.stop 95 t35928 t31861))
(.right true 453769531250000000000000000
(.stop 127 t35929 t31860)
(.stop 95 t35929 t31861)))
(.left false 812500000000000000000000000
(.stop 159 t35928 t31774)
(.stop 159 t35929 t31774)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31852)
(.stop 95 t35929 t31852))
(.left false 812500000000000000000000000
(.stop 95 t35928 t31853)
(.stop 95 t35929 t31853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35959 t31773)
(.stop 63 t35932 t31773))
(.stop 159 t36017 t31774))
(.stop 95 t36017 t31764))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 358203125000000000000000000
(.stop 191 t35953 t31854)
(.right false 406250000000000000000000000
(.stop 159 t35953 t31856)
(.stop 127 t35953 t31857)))
(.right true 358203125000000000000000000
(.stop 191 t35956 t31854)
(.right false 406250000000000000000000000
(.stop 159 t35956 t31856)
(.stop 127 t35956 t31857))))
(.left false 937500000000000000000000000
(.stop 255 t35953 t31762)
(.right true 358203125000000000000000000
(.stop 127 t35956 t31858)
(.stop 159 t35956 t31859))))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 319 t35972 t31761)
(.stop 127 t35972 t31762))
(.left false 937500000000000000000000000
(.stop 95 t35946 t31759)
(.stop 95 t35948 t31759))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 159 t35953 t31860)
(.stop 127 t35953 t31861))
(.right true 453769531250000000000000000
(.stop 191 t35956 t31860)
(.stop 127 t35956 t31861)))
(.left false 937500000000000000000000000
(.stop 191 t35953 t31774)
(.stop 255 t35956 t31774)))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35953 t31852)
(.stop 127 t35956 t31852))
(.left false 937500000000000000000000000
(.stop 95 t35953 t31853)
(.stop 127 t35956 t31853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t36018 t31773)
(.stop 95 t36019 t31773))
(.left false 937500000000000000000000000
(.stop 95 t36018 t31774)
(.stop 95 t36019 t31774)))
(.right false 437500000000000000000000000
(.stop 95 t36020 t31852)
(.stop 95 t36020 t31853)))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35970 t31777)
(.stop 47 t36017 t31777))
(.stop 47 t36021 t31778))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35971 t31777)
(.stop 47 t36020 t31777))
(.stop 47 t36022 t31778)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35970 t31779)
(.stop 47 t36017 t31779))
(.stop 47 t36021 t31780))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t35971 t35807)
(.stop 63 t35971 t35808))
(.stop 47 t36020 t31779))
(.stop 63 t36022 t31780))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t36021 t31782)
(.stop 47 t36022 t31782))
(.left false 875000000000000000000000000
(.stop 47 t36021 t31783)
(.stop 47 t36022 t31783)))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35960 t31757)
(.stop 47 t35960 t31758))
(.stop 47 t35961 t32474))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35960 t31759)
(.stop 47 t35960 t31760))
(.stop 47 t35961 t32475)))
(.stop 63 t35962 t32476))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t31757)
(.stop 47 t35963 t31758))
(.stop 47 t35964 t32474))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t31759)
(.stop 47 t35963 t31760))
(.stop 47 t35964 t32475)))
(.right false 375000000000000000000000000
(.stop 47 t35967 t32474)
(.stop 47 t35967 t32475))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t36023 t32477)
(.stop 23 t35962 t32477))
(.stop 31 t36025 t32479))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36024 t32477)
(.stop 23 t36024 t32479))
(.stop 31 t35967 t32485))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t36026 t31884)
(.stop 23 t36026 t31885))
(.left false 875000000000000000000000000
(.stop 23 t36025 t32498)
(.right true 2160312500000000000000000000
(.stop 23 t36027 t31884)
(.stop 15 t36027 t31885))))
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t36026 t36028)
(.stop 23 t36026 t36029))
(.stop 23 t36026 t31887))
(.right true 2160312500000000000000000000
(.left false 875000000000000000000000000
(.stop 23 t36025 t31886)
(.stop 23 t36027 t31886))
(.stop 23 t36030 t31887))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36026 t31888)
(.stop 15 t36030 t31888))
(.left true 631250000000000000000000000
(.stop 15 t36026 t31889)
(.stop 15 t36030 t31889)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36026 t31891)
(.stop 15 t36030 t31891))
(.left true 631250000000000000000000000
(.stop 15 t36026 t31892)
(.stop 15 t36030 t31892))))))
(.left true 2961250000000000000000000000
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35977 t32472)
(.stop 23 t35977 t32473))
(.right true 631250000000000000000000000
(.stop 23 t35977 t32476)
(.stop 23 t35977 t32485)))
(.right false 250000000000000000000000000
(.stop 23 t35978 t32492)
(.stop 23 t35978 t32493)))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t35979 t32472)
(.stop 23 t35979 t32473))
(.right true 631250000000000000000000000
(.stop 23 t35979 t32476)
(.stop 23 t35979 t32485)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35980 t32472)
(.stop 15 t35980 t32473))
(.right true 631250000000000000000000000
(.stop 23 t35980 t32476)
(.stop 15 t35980 t32485)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t36031 t32498)
(.stop 15 t36031 t32499))
(.right false 250000000000000000000000000
(.stop 23 t36032 t32498)
(.left true 2160312500000000000000000000
(.stop 11 t35979 t32499)
(.stop 11 t35980 t32499))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t36031 t32502)
(.stop 15 t36032 t32502))
(.left false 875000000000000000000000000
(.stop 15 t36031 t32505)
(.right true 3907812500000000000000000000
(.stop 11 t36032 t31891)
(.stop 11 t36032 t31892))))))
(.right true 1505000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t35981 t32492)
(.stop 15 t35981 t32493))
(.left true 4435703125000000000000000000
(.stop 15 t36033 t32495)
(.stop 15 t36034 t32495)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 15 t36035 t32492)
(.stop 15 t36036 t32492))
(.left true 3416328125000000000000000000
(.stop 15 t36035 t32493)
(.stop 15 t36036 t32493)))
(.left true 4435703125000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t35985 t32492)
(.stop 11 t35985 t32493))
(.left false 937500000000000000000000000
(.stop 11 t36037 t32495)
(.stop 15 t36038 t32495)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35981 t32504)
(.stop 11 t35982 t32504))
(.left true 3907812500000000000000000000
(.stop 15 t35983 t32504)
(.right false 250000000000000000000000000
(.stop 11 t35984 t32498)
(.stop 11 t35984 t32499))))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t36039 t32502)
(.left true 3907812500000000000000000000
(.stop 11 t35981 t32505)
(.stop 7 t35982 t32505)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t35983 t32502)
(.stop 11 t35983 t32505))
(.right false 250000000000000000000000000
(.stop 11 t35984 t32502)
(.stop 11 t35984 t32505)))))))))
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35891 t31896)
(.stop 127 t35892 t31896))
(.left false 562500000000000000000000000
(.stop 127 t35891 t31897)
(.stop 127 t35892 t31897)))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35907 t31893)
(.stop 95 t35908 t31893))
(.stop 95 t35894 t31893)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35891 t31898)
(.stop 95 t35892 t31898))
(.left false 562500000000000000000000000
(.stop 95 t35891 t31899)
(.stop 127 t35892 t31899)))
(.right false 562500000000000000000000000
(.stop 95 t35889 t31900)
(.stop 95 t35889 t31901)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35893 t31894)
(.stop 63 t35894 t31894))
(.stop 63 t35890 t31895))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35895 t31896)
(.stop 127 t35896 t31896))
(.left false 687500000000000000000000000
(.stop 127 t35895 t31897)
(.stop 127 t35896 t31897)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35899 t31893)
(.stop 127 t35900 t31893))
(.stop 95 t35898 t31893)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35895 t31898)
(.stop 127 t35896 t31898))
(.left false 687500000000000000000000000
(.stop 127 t35895 t31899)
(.stop 127 t35896 t31899)))
(.right false 562500000000000000000000000
(.stop 127 t35909 t31900)
(.stop 127 t35909 t31901)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35897 t31894)
(.stop 63 t35898 t31894))
(.stop 95 t36008 t31895)))))
(.left false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35891 t31902)
(.stop 127 t35891 t31903))
(.stop 255 t35892 t31928))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35891 t31904)
(.stop 127 t35892 t31904))
(.left false 562500000000000000000000000
(.stop 127 t35891 t31905)
(.stop 127 t35892 t31905)))
(.right false 687500000000000000000000000
(.stop 127 t35889 t31906)
(.stop 127 t35889 t31907))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35907 t31928)
(.stop 95 t35908 t31928))
(.stop 95 t35894 t31928))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35893 t32508)
(.stop 63 t35893 t31927))
(.stop 63 t35894 t32509))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 191 t35909 t31902)
(.stop 159 t35909 t31903))
(.left true 503828125000000000000000000
(.stop 191 t35897 t31928)
(.stop 95 t35898 t31928)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35909 t31904)
(.stop 159 t35909 t31905))
(.right false 687500000000000000000000000
(.stop 127 t35909 t31906)
(.stop 127 t35909 t31907)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35897 t32508)
(.stop 63 t35898 t32508))
(.stop 95 t36008 t31927))))))
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35912 t32510)
(.stop 47 t35913 t32510))
(.left true 795078125000000000000000000
(.stop 63 t35912 t32511)
(.stop 47 t35913 t32511)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35903 t32510)
(.stop 47 t35904 t32510))
(.left true 795078125000000000000000000
(.stop 63 t35903 t32511)
(.stop 47 t35904 t32511))))
(.left false 625000000000000000000000000
(.stop 31 t35902 t32512)
(.stop 47 t35906 t32512))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35889 t31915)
(.stop 47 t35890 t31915))
(.stop 63 t36009 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35909 t31915)
(.stop 47 t36008 t31915))
(.stop 63 t36010 t31916)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35889 t31917)
(.stop 47 t35890 t31917))
(.stop 95 t36009 t31918))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35909 t31917)
(.stop 63 t36008 t31917))
(.stop 95 t36010 t31918))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t36009 t31921)
(.stop 47 t36010 t31921))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36009 t31923)
(.stop 31 t36009 t31924))
(.right true 1231953125000000000000000000
(.stop 47 t36010 t31923)
(.stop 31 t36010 t31924)))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t35901 t32515)
(.stop 47 t35905 t32515))
(.stop 31 t36012 t32623))
(.right true 995312500000000000000000000
(.stop 23 t36013 t32515)
(.stop 23 t36013 t32623)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t35891 t32064)
(.stop 159 t35892 t32064))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t35891 t32518)
(.stop 159 t35892 t32518))
(.right false 812500000000000000000000000
(.stop 159 t35889 t31941)
(.stop 159 t35889 t31942))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35907 t32064)
(.stop 95 t35908 t32064))
(.stop 95 t35894 t32064))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35893 t32518)
(.stop 95 t35893 t32519))
(.stop 63 t35894 t32520))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t35891 t32067)
(.stop 127 t35892 t32067))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t35891 t32072)
(.stop 127 t35892 t32072))
(.right false 937500000000000000000000000
(.stop 127 t35889 t32044)
(.stop 127 t35889 t32046))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35907 t32067)
(.stop 95 t35908 t32067))
(.stop 95 t35894 t32067))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35893 t32072)
(.stop 95 t35893 t32073))
(.stop 95 t35894 t32541)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35895 t32064)
(.stop 127 t35896 t32064))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35909 t31937)
(.stop 127 t35909 t31938))
(.right false 812500000000000000000000000
(.stop 127 t35909 t31941)
(.stop 127 t35909 t31942))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 159 t35897 t32064)
(.stop 95 t35898 t32064))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35897 t32518)
(.stop 95 t35897 t32519))
(.stop 95 t35898 t32520))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t35909 t32067)
(.right true 503828125000000000000000000
(.stop 159 t35909 t32072)
(.stop 191 t35909 t32073)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 159 t35897 t32067)
(.stop 95 t35898 t32067))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35897 t32072)
(.stop 95 t35897 t32073))
(.stop 95 t35898 t32541))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35889 t32049)
(.stop 95 t35889 t32050))
(.stop 63 t35890 t32081))
(.left true 412812500000000000000000000
(.stop 63 t35889 t32051)
(.stop 47 t35890 t32051)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35909 t32049)
(.stop 95 t35909 t32050))
(.stop 63 t36008 t32081))
(.left true 412812500000000000000000000
(.stop 63 t35909 t32051)
(.stop 47 t36008 t32051))))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36009 t32054)
(.stop 31 t36009 t32055))
(.right true 1231953125000000000000000000
(.stop 47 t36010 t32054)
(.stop 31 t36010 t32055))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35889 t32056)
(.stop 95 t35889 t32061))
(.stop 63 t35890 t32542))
(.left true 412812500000000000000000000
(.stop 95 t35889 t32078)
(.stop 47 t35890 t32078)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35909 t32056)
(.stop 95 t35909 t32061))
(.stop 63 t36008 t32542))
(.left true 412812500000000000000000000
(.stop 95 t35909 t32078)
(.stop 47 t36008 t32078))))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t36009 t32062)
(.stop 47 t36009 t32063))
(.right true 1231953125000000000000000000
(.stop 63 t36010 t32062)
(.stop 31 t36010 t32063))))))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35912 t32539)
(.stop 47 t35913 t32539))
(.left true 795078125000000000000000000
(.stop 63 t35912 t32540)
(.stop 47 t35913 t32540)))
(.stop 47 t35902 t32551))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t35903 t32539)
(.stop 47 t35904 t32539))
(.left true 795078125000000000000000000
(.stop 95 t35903 t32540)
(.stop 47 t35904 t32540)))
(.right false 875000000000000000000000000
(.stop 31 t35906 t32539)
(.stop 31 t35906 t32540))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35901 t32543)
(.stop 31 t35905 t32543))
(.stop 23 t36012 t32544))
(.stop 31 t36013 t32549))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35901 t32545)
(.stop 47 t35905 t32545))
(.stop 23 t36012 t32546))
(.right true 995312500000000000000000000
(.stop 23 t36013 t32545)
(.stop 15 t36013 t32546)))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t35919 t32512)
(.stop 23 t35919 t32550))
(.left false 625000000000000000000000000
(.stop 23 t35920 t32553)
(.stop 23 t35921 t32553)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35916 t32551)
(.stop 23 t35917 t32551))
(.right false 875000000000000000000000000
(.stop 23 t35919 t32549)
(.stop 23 t35919 t32625)))
(.right true 631250000000000000000000000
(.stop 23 t35918 t32551)
(.stop 23 t35918 t32552))))
(.right false 750000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t35924 t32553)
(.stop 15 t35925 t32553))
(.left false 625000000000000000000000000
(.stop 15 t35926 t32553)
(.stop 15 t35927 t32553)))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35924 t32551)
(.stop 11 t35924 t32552))
(.right true 631250000000000000000000000
(.stop 15 t35925 t32551)
(.stop 11 t35925 t32552)))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t35926 t32551)
(.stop 11 t35926 t32552))
(.right true 631250000000000000000000000
(.stop 11 t35927 t32551)
(.stop 11 t35927 t32552)))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t36011 t32084)
(.stop 31 t36011 t32085))
(.stop 23 t36014 t32554))
(.left true 631250000000000000000000000
(.stop 31 t36011 t32088)
(.stop 15 t36014 t32088)))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t36015 t32091)
(.left true 631250000000000000000000000
(.stop 15 t36011 t32092)
(.stop 11 t36014 t32092)))
(.right false 625000000000000000000000000
(.stop 15 t36015 t32093)
(.left true 631250000000000000000000000
(.stop 11 t36011 t32094)
(.stop 11 t36014 t32094)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t35919 t32555)
(.stop 11 t35918 t32555))
(.right true 3907812500000000000000000000
(.stop 11 t36016 t32089)
(.stop 11 t36016 t32090)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35922 t32555)
(.stop 11 t35923 t32555))
(.left true 3907812500000000000000000000
(.stop 11 t35922 t32556)
(.stop 11 t35923 t32556)))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t36011 t32095)
(.stop 23 t36014 t32095))
(.left true 631250000000000000000000000
(.stop 23 t36011 t32096)
(.stop 15 t36014 t32096)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t36011 t32097)
(.stop 23 t36011 t32098))
(.stop 23 t36014 t32557))
(.left true 631250000000000000000000000
(.stop 23 t36011 t32099)
(.stop 15 t36014 t32099))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36011 t32100)
(.stop 11 t36014 t32100))
(.left true 631250000000000000000000000
(.stop 11 t36011 t32101)
(.stop 11 t36014 t32101)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36011 t32102)
(.stop 15 t36014 t32102))
(.right true 4435703125000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t36011 t32104)
(.stop 11 t36014 t32104))
(.left true 631250000000000000000000000
(.stop 11 t36011 t32105)
(.stop 11 t36014 t32105))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 15 t36016 t32095)
(.stop 11 t36016 t32096))
(.right true 2160312500000000000000000000
(.stop 15 t36016 t32557)
(.stop 11 t36016 t32099)))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t35922 t32558)
(.stop 11 t35922 t32559))
(.right false 875000000000000000000000000
(.stop 11 t35923 t32558)
(.stop 11 t35923 t32559))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t36016 t32100)
(.stop 11 t36016 t32101))
(.right true 3907812500000000000000000000
(.stop 11 t36016 t32102)
(.stop 11 t36016 t32103)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t36040 t32100)
(.stop 11 t36040 t32101))
(.right true 3907812500000000000000000000
(.stop 11 t36040 t32102)
(.left true 3907812500000000000000000000
(.stop 7 t35922 t32103)
(.stop 7 t35923 t32103)))))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t35928 t31896)
(.stop 159 t35929 t31896))
(.left false 812500000000000000000000000
(.stop 127 t35928 t31897)
(.stop 127 t35929 t31897)))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35959 t31896)
(.stop 127 t35959 t31897))
(.stop 95 t35932 t31893)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35928 t31898)
(.stop 127 t35929 t31898))
(.stop 191 t35970 t31899))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35928 t31900)
(.stop 95 t35929 t31900))
(.stop 159 t35970 t31901)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35959 t31894)
(.stop 63 t35932 t31894))
(.stop 95 t36017 t31895))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t35953 t31896)
(.stop 159 t35956 t31896))
(.stop 319 t35971 t31897))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35972 t31896)
(.stop 127 t35972 t31897))
(.stop 127 t35973 t31893)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35953 t31898)
(.stop 127 t35956 t31898))
(.stop 255 t35971 t31899))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35953 t31900)
(.stop 127 t35956 t31900))
(.left false 937500000000000000000000000
(.stop 95 t35953 t31901)
(.stop 95 t35956 t31901))))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35972 t31894)
(.stop 95 t35973 t31894))
(.right false 562500000000000000000000000
(.stop 95 t36020 t31900)
(.stop 95 t36020 t31901))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35970 t31902)
(.stop 127 t35970 t31903))
(.left true 503828125000000000000000000
(.stop 159 t35959 t31928)
(.stop 95 t35932 t31928)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35970 t31904)
(.stop 127 t35970 t31905))
(.right false 687500000000000000000000000
(.stop 127 t35970 t31906)
(.stop 127 t35970 t31907)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35959 t32508)
(.stop 63 t35932 t32508))
(.stop 95 t36017 t31927))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35971 t31902)
(.stop 127 t35971 t31903))
(.left true 503828125000000000000000000
(.stop 127 t35972 t31928)
(.stop 95 t35973 t31928)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35971 t31904)
(.stop 127 t35971 t31905))
(.right false 687500000000000000000000000
(.stop 127 t35971 t31906)
(.stop 127 t35971 t31907)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35972 t32508)
(.stop 95 t35973 t32508))
(.stop 127 t36020 t31927))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t35960 t32510)
(.stop 47 t35961 t32510))
(.left true 795078125000000000000000000
(.stop 95 t35960 t32511)
(.stop 47 t35961 t32511)))
(.right false 625000000000000000000000000
(.stop 47 t35962 t32510)
(.stop 47 t35962 t32511)))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t31893)
(.stop 47 t35963 t32507))
(.stop 47 t35964 t32510))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t31928)
(.stop 63 t35963 t32509))
(.stop 47 t35964 t32511)))
(.right false 625000000000000000000000000
(.stop 47 t35967 t32510)
(.stop 47 t35967 t32511)))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35970 t31915)
(.stop 47 t36017 t31915))
(.stop 63 t36021 t31916))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t35971 t31931)
(.stop 95 t35971 t31932))
(.stop 63 t36020 t31915))
(.stop 63 t36022 t31916)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35970 t31919)
(.stop 95 t35970 t31920))
(.stop 63 t36017 t31917))
(.stop 95 t36021 t31918))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35971 t31919)
(.stop 95 t35971 t31920))
(.stop 63 t36020 t31917))
(.left true 412812500000000000000000000
(.stop 63 t35971 t31918)
(.stop 47 t36020 t31918)))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t36021 t31921)
(.stop 47 t36022 t31921))
(.left false 875000000000000000000000000
(.stop 95 t36021 t31922)
(.right true 1231953125000000000000000000
(.stop 47 t36022 t31923)
(.stop 31 t36022 t31924)))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 63 t36023 t32515)
(.stop 23 t35962 t32515))
(.left true 995312500000000000000000000
(.stop 23 t36023 t32623)
(.stop 15 t35962 t32623)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36024 t32513)
(.stop 47 t36024 t32514))
(.stop 23 t35967 t32515))
(.left true 995312500000000000000000000
(.stop 23 t36024 t32623)
(.stop 15 t35967 t32623))))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t35970 t32064)
(.left true 503828125000000000000000000
(.stop 127 t35959 t32064)
(.stop 95 t35932 t32064)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 191 t35970 t32518)
(.right false 812500000000000000000000000
(.stop 127 t35970 t31941)
(.stop 95 t35970 t31942)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35959 t32518)
(.stop 63 t35932 t32518))
(.stop 95 t36017 t32519))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t35970 t32067)
(.right true 503828125000000000000000000
(.stop 127 t35970 t32072)
(.stop 127 t35970 t32073)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35959 t32067)
(.stop 95 t35932 t32067))
(.left true 503828125000000000000000000
(.stop 127 t35959 t32541)
(.stop 95 t35932 t32541)))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t35971 t32064)
(.left true 503828125000000000000000000
(.stop 127 t35972 t32064)
(.stop 95 t35973 t32064)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 159 t35971 t32518)
(.right false 812500000000000000000000000
(.stop 95 t35971 t31941)
(.stop 95 t35971 t31942)))
(.right true 503828125000000000000000000
(.stop 127 t36020 t32518)
(.stop 95 t36020 t32519))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35971 t32067)
(.stop 159 t36020 t32067))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35971 t32072)
(.stop 127 t35971 t32073))
(.right true 503828125000000000000000000
(.stop 127 t36020 t32072)
(.stop 95 t36020 t32073))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t35970 t32081)
(.stop 63 t36017 t32081))
(.left true 412812500000000000000000000
(.stop 63 t35970 t32051)
(.stop 47 t36017 t32051)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t35971 t32081)
(.stop 63 t36020 t32081))
(.left true 412812500000000000000000000
(.stop 63 t35971 t32051)
(.stop 47 t36020 t32051))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35970 t32542)
(.stop 63 t36017 t32542))
(.left true 412812500000000000000000000
(.stop 95 t35970 t32078)
(.stop 47 t36017 t32078)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35971 t32542)
(.stop 63 t36020 t32542))
(.left true 412812500000000000000000000
(.stop 95 t35971 t32078)
(.stop 47 t36020 t32078)))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t36021 t32054)
(.stop 31 t36021 t32055))
(.right true 1231953125000000000000000000
(.stop 47 t36022 t32054)
(.stop 31 t36022 t32055)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t36021 t32062)
(.stop 31 t36021 t32063))
(.right true 1231953125000000000000000000
(.stop 63 t36022 t32062)
(.stop 31 t36022 t32063))))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t35960 t32539)
(.stop 47 t35961 t32539))
(.left true 795078125000000000000000000
(.stop 95 t35960 t32540)
(.stop 47 t35961 t32540)))
(.right false 875000000000000000000000000
(.stop 47 t35962 t32539)
(.stop 47 t35962 t32540)))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t32064)
(.stop 63 t35963 t32520))
(.stop 63 t35964 t32539))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35963 t32067)
(.stop 63 t35963 t32541))
(.stop 63 t35964 t32540)))
(.right false 875000000000000000000000000
(.stop 47 t35967 t32539)
(.stop 47 t35967 t32540))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t36023 t32543)
(.stop 23 t36023 t32544))
(.stop 23 t35962 t32549))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t36023 t32545)
(.stop 23 t35962 t32545))
(.stop 31 t36025 t32546)))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36024 t32543)
(.stop 23 t36024 t32544))
(.stop 31 t35967 t32549))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t36024 t32545)
(.stop 23 t36024 t32546))
(.stop 31 t35967 t32625)))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35977 t32512)
(.stop 23 t35977 t32550))
(.right true 631250000000000000000000000
(.stop 15 t35978 t32512)
(.stop 15 t35978 t32550)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35979 t32512)
(.stop 23 t35979 t32550))
(.right true 631250000000000000000000000
(.stop 15 t35980 t32512)
(.stop 15 t35980 t32550))))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35977 t32551)
(.stop 23 t35977 t32552))
(.right true 631250000000000000000000000
(.stop 15 t35978 t32551)
(.stop 15 t35978 t32552)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t35979 t32551)
(.stop 31 t35979 t32552))
(.right true 631250000000000000000000000
(.stop 23 t35980 t32551)
(.stop 15 t35980 t32552)))))
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35981 t32553)
(.left true 4435703125000000000000000000
(.stop 11 t36033 t32553)
(.stop 11 t36034 t32553)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35983 t32512)
(.stop 11 t35983 t32550))
(.left true 4435703125000000000000000000
(.stop 15 t35985 t32553)
(.stop 15 t35986 t32553))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35981 t32551)
(.stop 11 t35981 t32552))
(.right true 631250000000000000000000000
(.stop 11 t35982 t32551)
(.stop 11 t35982 t32552)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35983 t32551)
(.stop 15 t35983 t32552))
(.right true 631250000000000000000000000
(.stop 15 t35984 t32551)
(.left true 4435703125000000000000000000
(.stop 11 t35985 t32552)
(.stop 11 t35986 t32552))))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t36026 t32084)
(.stop 31 t36026 t32085))
(.left false 875000000000000000000000000
(.stop 23 t36025 t32554)
(.stop 23 t36027 t32554)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t36026 t32086)
(.stop 23 t36026 t32087))
(.left false 875000000000000000000000000
(.stop 15 t36025 t32088)
(.stop 15 t36027 t32088))))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t36026 t32089)
(.stop 23 t36030 t32089))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t36026 t32093)
(.stop 11 t36030 t32093))
(.left true 631250000000000000000000000
(.stop 11 t36026 t32094)
(.stop 11 t36030 t32094)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t35977 t32555)
(.stop 11 t35978 t32555))
(.left true 2160312500000000000000000000
(.stop 15 t35979 t32555)
(.stop 11 t35980 t32555)))
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t36031 t32089)
(.stop 11 t36032 t32089))
(.left false 875000000000000000000000000
(.stop 11 t36031 t32090)
(.stop 11 t36032 t32090))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35981 t32555)
(.stop 11 t35982 t32555))
(.left true 3907812500000000000000000000
(.stop 11 t35983 t32555)
(.stop 11 t35984 t32555)))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35981 t32556)
(.stop 11 t35982 t32556))
(.left true 3907812500000000000000000000
(.stop 11 t35983 t32556)
(.stop 15 t35984 t32556))))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 47 t36026 t32095)
(.left false 875000000000000000000000000
(.stop 23 t36025 t32095)
(.stop 23 t36027 t32095)))
(.left true 631250000000000000000000000
(.stop 23 t36026 t32096)
(.stop 23 t36030 t32096)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t36021 t32557)
(.stop 31 t36022 t32557))
(.left false 875000000000000000000000000
(.stop 23 t36025 t32557)
(.stop 23 t36027 t32557)))
(.left true 631250000000000000000000000
(.stop 23 t36026 t32099)
(.stop 31 t36030 t32099))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36026 t32100)
(.stop 15 t36030 t32100))
(.left true 631250000000000000000000000
(.stop 11 t36026 t32101)
(.stop 15 t36030 t32101)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t36026 t32102)
(.stop 23 t36030 t32102))
(.left true 631250000000000000000000000
(.stop 15 t36026 t32103)
(.left false 875000000000000000000000000
(.stop 11 t36025 t32103)
(.stop 11 t36027 t32103))))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 23 t36031 t32558)
(.right true 2160312500000000000000000000
(.stop 11 t36031 t32557)
(.stop 11 t36031 t32099)))
(.right false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 11 t35979 t32558)
(.stop 11 t35980 t32558))
(.left true 2160312500000000000000000000
(.stop 11 t35979 t32559)
(.stop 11 t35980 t32559))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t36031 t32100)
(.stop 11 t36032 t32100))
(.left false 875000000000000000000000000
(.stop 11 t36031 t32101)
(.stop 11 t36032 t32101)))
(.right true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t36031 t32102)
(.stop 11 t36032 t32102))
(.left false 875000000000000000000000000
(.stop 11 t36031 t32103)
(.stop 11 t36032 t32103)))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35981 t32628)
(.stop 15 t35982 t32628))
(.left true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.stop 11 t35983 t32558)
(.stop 11 t35983 t32559))
(.right false 875000000000000000000000000
(.stop 11 t35984 t32558)
(.stop 11 t35984 t32559))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t35981 t32564)
(.stop 7 t35982 t32564))
(.right true 3907812500000000000000000000
(.stop 11 t36039 t32102)
(.stop 11 t36039 t32103)))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t35983 t32564)
(.stop 11 t35984 t32564))
(.left true 3907812500000000000000000000
(.stop 11 t35983 t32629)
(.right true 3907812500000000000000000000
(.stop 7 t35984 t32102)
(.stop 7 t35984 t32103)))))))))))))

theorem tree00_ok : Route.test 92 359 62352073599888 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R067
