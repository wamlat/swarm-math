import Subthree.CheckedTree
import Subthree.Sides.Part392
import Subthree.Sides.Part393
import Subthree.Sides.Part394
import Subthree.Sides.Part395

/-! All 3104 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R063
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b5,8,7,-9,81920099,57646148583545⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨160,92,0,90⟩
def gy : Grid := ⟨140,92,0,0⟩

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

def t32630 : Card gx false := ⟨Group392.side32630,Group392.side32630_sound⟩
def t32631 : Card gy true := ⟨Group392.side32631,Group392.side32631_sound⟩
def t32632 : Card gx false := ⟨Group392.side32632,Group392.side32632_sound⟩
def t32633 : Card gy true := ⟨Group392.side32633,Group392.side32633_sound⟩
def t32634 : Card gy true := ⟨Group392.side32634,Group392.side32634_sound⟩
def t32635 : Card gy true := ⟨Group392.side32635,Group392.side32635_sound⟩
def t32636 : Card gy true := ⟨Group392.side32636,Group392.side32636_sound⟩
def t32637 : Card gx false := ⟨Group392.side32637,Group392.side32637_sound⟩
def t32638 : Card gx false := ⟨Group392.side32638,Group392.side32638_sound⟩
def t32639 : Card gy true := ⟨Group392.side32639,Group392.side32639_sound⟩
def t32640 : Card gy true := ⟨Group392.side32640,Group392.side32640_sound⟩
def t32641 : Card gy true := ⟨Group392.side32641,Group392.side32641_sound⟩
def t32642 : Card gy true := ⟨Group392.side32642,Group392.side32642_sound⟩
def t32643 : Card gy true := ⟨Group392.side32643,Group392.side32643_sound⟩
def t32644 : Card gx false := ⟨Group392.side32644,Group392.side32644_sound⟩
def t32645 : Card gx false := ⟨Group392.side32645,Group392.side32645_sound⟩
def t32646 : Card gx false := ⟨Group392.side32646,Group392.side32646_sound⟩
def t32647 : Card gx false := ⟨Group392.side32647,Group392.side32647_sound⟩
def t32648 : Card gx false := ⟨Group392.side32648,Group392.side32648_sound⟩
def t32649 : Card gy true := ⟨Group392.side32649,Group392.side32649_sound⟩
def t32650 : Card gy true := ⟨Group392.side32650,Group392.side32650_sound⟩
def t32651 : Card gx false := ⟨Group392.side32651,Group392.side32651_sound⟩
def t32652 : Card gx false := ⟨Group392.side32652,Group392.side32652_sound⟩
def t32653 : Card gx false := ⟨Group392.side32653,Group392.side32653_sound⟩
def t32654 : Card gx false := ⟨Group392.side32654,Group392.side32654_sound⟩
def t32655 : Card gy true := ⟨Group392.side32655,Group392.side32655_sound⟩
def t32656 : Card gx false := ⟨Group392.side32656,Group392.side32656_sound⟩
def t32657 : Card gy true := ⟨Group392.side32657,Group392.side32657_sound⟩
def t32658 : Card gy true := ⟨Group392.side32658,Group392.side32658_sound⟩
def t32659 : Card gy true := ⟨Group392.side32659,Group392.side32659_sound⟩
def t32660 : Card gx false := ⟨Group392.side32660,Group392.side32660_sound⟩
def t32661 : Card gy true := ⟨Group392.side32661,Group392.side32661_sound⟩
def t32662 : Card gy true := ⟨Group392.side32662,Group392.side32662_sound⟩
def t32663 : Card gy true := ⟨Group392.side32663,Group392.side32663_sound⟩
def t32664 : Card gy true := ⟨Group392.side32664,Group392.side32664_sound⟩
def t32665 : Card gy true := ⟨Group392.side32665,Group392.side32665_sound⟩
def t32666 : Card gy true := ⟨Group392.side32666,Group392.side32666_sound⟩
def t32667 : Card gy true := ⟨Group392.side32667,Group392.side32667_sound⟩
def t32668 : Card gy true := ⟨Group392.side32668,Group392.side32668_sound⟩
def t32669 : Card gy true := ⟨Group392.side32669,Group392.side32669_sound⟩
def t32670 : Card gy true := ⟨Group392.side32670,Group392.side32670_sound⟩
def t32671 : Card gy true := ⟨Group392.side32671,Group392.side32671_sound⟩
def t32672 : Card gy true := ⟨Group392.side32672,Group392.side32672_sound⟩
def t32673 : Card gy true := ⟨Group392.side32673,Group392.side32673_sound⟩
def t32674 : Card gy true := ⟨Group392.side32674,Group392.side32674_sound⟩
def t32675 : Card gy true := ⟨Group392.side32675,Group392.side32675_sound⟩
def t32676 : Card gy true := ⟨Group392.side32676,Group392.side32676_sound⟩
def t32677 : Card gy true := ⟨Group392.side32677,Group392.side32677_sound⟩
def t32678 : Card gy true := ⟨Group392.side32678,Group392.side32678_sound⟩
def t32679 : Card gy true := ⟨Group392.side32679,Group392.side32679_sound⟩
def t32680 : Card gy true := ⟨Group392.side32680,Group392.side32680_sound⟩
def t32681 : Card gy true := ⟨Group392.side32681,Group392.side32681_sound⟩
def t32682 : Card gy true := ⟨Group392.side32682,Group392.side32682_sound⟩
def t32683 : Card gy true := ⟨Group392.side32683,Group392.side32683_sound⟩
def t32684 : Card gy true := ⟨Group392.side32684,Group392.side32684_sound⟩
def t32685 : Card gy true := ⟨Group392.side32685,Group392.side32685_sound⟩
def t32686 : Card gy true := ⟨Group392.side32686,Group392.side32686_sound⟩
def t32687 : Card gx false := ⟨Group392.side32687,Group392.side32687_sound⟩
def t32688 : Card gy true := ⟨Group392.side32688,Group392.side32688_sound⟩
def t32689 : Card gy true := ⟨Group392.side32689,Group392.side32689_sound⟩
def t32690 : Card gy true := ⟨Group392.side32690,Group392.side32690_sound⟩
def t32691 : Card gy true := ⟨Group392.side32691,Group392.side32691_sound⟩
def t32692 : Card gy true := ⟨Group392.side32692,Group392.side32692_sound⟩
def t32693 : Card gy true := ⟨Group392.side32693,Group392.side32693_sound⟩
def t32694 : Card gx false := ⟨Group392.side32694,Group392.side32694_sound⟩
def t32695 : Card gx false := ⟨Group392.side32695,Group392.side32695_sound⟩
def t32696 : Card gy true := ⟨Group392.side32696,Group392.side32696_sound⟩
def t32697 : Card gy true := ⟨Group392.side32697,Group392.side32697_sound⟩
def t32698 : Card gy true := ⟨Group392.side32698,Group392.side32698_sound⟩
def t32699 : Card gy true := ⟨Group392.side32699,Group392.side32699_sound⟩
def t32700 : Card gy true := ⟨Group392.side32700,Group392.side32700_sound⟩
def t32701 : Card gy true := ⟨Group392.side32701,Group392.side32701_sound⟩
def t32702 : Card gy true := ⟨Group392.side32702,Group392.side32702_sound⟩
def t32703 : Card gy true := ⟨Group392.side32703,Group392.side32703_sound⟩
def t32704 : Card gy true := ⟨Group392.side32704,Group392.side32704_sound⟩
def t32705 : Card gy true := ⟨Group392.side32705,Group392.side32705_sound⟩
def t32706 : Card gy true := ⟨Group392.side32706,Group392.side32706_sound⟩
def t32707 : Card gx false := ⟨Group392.side32707,Group392.side32707_sound⟩
def t32708 : Card gx false := ⟨Group392.side32708,Group392.side32708_sound⟩
def t32709 : Card gx false := ⟨Group392.side32709,Group392.side32709_sound⟩
def t32710 : Card gx false := ⟨Group392.side32710,Group392.side32710_sound⟩
def t32711 : Card gx false := ⟨Group392.side32711,Group392.side32711_sound⟩
def t32712 : Card gy true := ⟨Group392.side32712,Group392.side32712_sound⟩
def t32713 : Card gy true := ⟨Group392.side32713,Group392.side32713_sound⟩
def t32714 : Card gx false := ⟨Group392.side32714,Group392.side32714_sound⟩
def t32715 : Card gx false := ⟨Group392.side32715,Group392.side32715_sound⟩
def t32716 : Card gx false := ⟨Group392.side32716,Group392.side32716_sound⟩
def t32717 : Card gy true := ⟨Group392.side32717,Group392.side32717_sound⟩
def t32718 : Card gx false := ⟨Group392.side32718,Group392.side32718_sound⟩
def t32719 : Card gy true := ⟨Group392.side32719,Group392.side32719_sound⟩
def t32720 : Card gy true := ⟨Group392.side32720,Group392.side32720_sound⟩
def t32721 : Card gy true := ⟨Group392.side32721,Group392.side32721_sound⟩
def t32722 : Card gx false := ⟨Group392.side32722,Group392.side32722_sound⟩
def t32723 : Card gx false := ⟨Group392.side32723,Group392.side32723_sound⟩
def t32724 : Card gx false := ⟨Group392.side32724,Group392.side32724_sound⟩
def t32725 : Card gy true := ⟨Group392.side32725,Group392.side32725_sound⟩
def t32726 : Card gx false := ⟨Group392.side32726,Group392.side32726_sound⟩
def t32727 : Card gy true := ⟨Group392.side32727,Group392.side32727_sound⟩
def t32728 : Card gy true := ⟨Group392.side32728,Group392.side32728_sound⟩
def t32729 : Card gy true := ⟨Group392.side32729,Group392.side32729_sound⟩
def t32730 : Card gx false := ⟨Group392.side32730,Group392.side32730_sound⟩
def t32731 : Card gx false := ⟨Group392.side32731,Group392.side32731_sound⟩
def t32732 : Card gy true := ⟨Group392.side32732,Group392.side32732_sound⟩
def t32733 : Card gy true := ⟨Group392.side32733,Group392.side32733_sound⟩
def t32734 : Card gy true := ⟨Group392.side32734,Group392.side32734_sound⟩
def t32735 : Card gy true := ⟨Group392.side32735,Group392.side32735_sound⟩
def t32736 : Card gy true := ⟨Group392.side32736,Group392.side32736_sound⟩
def t32737 : Card gy true := ⟨Group392.side32737,Group392.side32737_sound⟩
def t32738 : Card gy true := ⟨Group392.side32738,Group392.side32738_sound⟩
def t32739 : Card gx false := ⟨Group392.side32739,Group392.side32739_sound⟩
def t32740 : Card gy true := ⟨Group392.side32740,Group392.side32740_sound⟩
def t32741 : Card gx false := ⟨Group392.side32741,Group392.side32741_sound⟩
def t32742 : Card gy true := ⟨Group392.side32742,Group392.side32742_sound⟩
def t32743 : Card gy true := ⟨Group392.side32743,Group392.side32743_sound⟩
def t32744 : Card gx false := ⟨Group392.side32744,Group392.side32744_sound⟩
def t32745 : Card gx false := ⟨Group392.side32745,Group392.side32745_sound⟩
def t32746 : Card gx false := ⟨Group392.side32746,Group392.side32746_sound⟩
def t32747 : Card gx false := ⟨Group393.side32747,Group393.side32747_sound⟩
def t32748 : Card gy true := ⟨Group393.side32748,Group393.side32748_sound⟩
def t32749 : Card gy true := ⟨Group393.side32749,Group393.side32749_sound⟩
def t32750 : Card gx false := ⟨Group393.side32750,Group393.side32750_sound⟩
def t32751 : Card gx false := ⟨Group393.side32751,Group393.side32751_sound⟩
def t32752 : Card gx false := ⟨Group393.side32752,Group393.side32752_sound⟩
def t32753 : Card gx false := ⟨Group393.side32753,Group393.side32753_sound⟩
def t32754 : Card gx false := ⟨Group393.side32754,Group393.side32754_sound⟩
def t32755 : Card gx false := ⟨Group393.side32755,Group393.side32755_sound⟩
def t32756 : Card gx false := ⟨Group393.side32756,Group393.side32756_sound⟩
def t32757 : Card gx false := ⟨Group393.side32757,Group393.side32757_sound⟩
def t32758 : Card gx false := ⟨Group393.side32758,Group393.side32758_sound⟩
def t32759 : Card gx false := ⟨Group393.side32759,Group393.side32759_sound⟩
def t32760 : Card gx false := ⟨Group393.side32760,Group393.side32760_sound⟩
def t32761 : Card gx false := ⟨Group393.side32761,Group393.side32761_sound⟩
def t32762 : Card gx false := ⟨Group393.side32762,Group393.side32762_sound⟩
def t32763 : Card gx false := ⟨Group393.side32763,Group393.side32763_sound⟩
def t32764 : Card gy true := ⟨Group393.side32764,Group393.side32764_sound⟩
def t32765 : Card gy true := ⟨Group393.side32765,Group393.side32765_sound⟩
def t32766 : Card gy true := ⟨Group393.side32766,Group393.side32766_sound⟩
def t32767 : Card gy true := ⟨Group393.side32767,Group393.side32767_sound⟩
def t32768 : Card gy true := ⟨Group393.side32768,Group393.side32768_sound⟩
def t32769 : Card gy true := ⟨Group393.side32769,Group393.side32769_sound⟩
def t32770 : Card gy true := ⟨Group393.side32770,Group393.side32770_sound⟩
def t32771 : Card gy true := ⟨Group393.side32771,Group393.side32771_sound⟩
def t32772 : Card gy true := ⟨Group393.side32772,Group393.side32772_sound⟩
def t32773 : Card gy true := ⟨Group393.side32773,Group393.side32773_sound⟩
def t32774 : Card gy true := ⟨Group393.side32774,Group393.side32774_sound⟩
def t32775 : Card gx false := ⟨Group393.side32775,Group393.side32775_sound⟩
def t32776 : Card gy true := ⟨Group393.side32776,Group393.side32776_sound⟩
def t32777 : Card gx false := ⟨Group393.side32777,Group393.side32777_sound⟩
def t32778 : Card gy true := ⟨Group393.side32778,Group393.side32778_sound⟩
def t32779 : Card gy true := ⟨Group393.side32779,Group393.side32779_sound⟩
def t32780 : Card gx false := ⟨Group393.side32780,Group393.side32780_sound⟩
def t32781 : Card gy true := ⟨Group393.side32781,Group393.side32781_sound⟩
def t32782 : Card gx false := ⟨Group393.side32782,Group393.side32782_sound⟩
def t32783 : Card gy true := ⟨Group393.side32783,Group393.side32783_sound⟩
def t32784 : Card gy true := ⟨Group393.side32784,Group393.side32784_sound⟩
def t32785 : Card gy true := ⟨Group393.side32785,Group393.side32785_sound⟩
def t32786 : Card gy true := ⟨Group393.side32786,Group393.side32786_sound⟩
def t32787 : Card gy true := ⟨Group393.side32787,Group393.side32787_sound⟩
def t32788 : Card gx false := ⟨Group393.side32788,Group393.side32788_sound⟩
def t32789 : Card gx false := ⟨Group393.side32789,Group393.side32789_sound⟩
def t32790 : Card gy true := ⟨Group393.side32790,Group393.side32790_sound⟩
def t32791 : Card gy true := ⟨Group393.side32791,Group393.side32791_sound⟩
def t32792 : Card gx false := ⟨Group393.side32792,Group393.side32792_sound⟩
def t32793 : Card gx false := ⟨Group393.side32793,Group393.side32793_sound⟩
def t32794 : Card gx false := ⟨Group393.side32794,Group393.side32794_sound⟩
def t32795 : Card gx false := ⟨Group393.side32795,Group393.side32795_sound⟩
def t32796 : Card gy true := ⟨Group393.side32796,Group393.side32796_sound⟩
def t32797 : Card gx false := ⟨Group393.side32797,Group393.side32797_sound⟩
def t32798 : Card gx false := ⟨Group393.side32798,Group393.side32798_sound⟩
def t32799 : Card gy true := ⟨Group393.side32799,Group393.side32799_sound⟩
def t32800 : Card gy true := ⟨Group393.side32800,Group393.side32800_sound⟩
def t32801 : Card gy true := ⟨Group393.side32801,Group393.side32801_sound⟩
def t32802 : Card gy true := ⟨Group393.side32802,Group393.side32802_sound⟩
def t32803 : Card gy true := ⟨Group393.side32803,Group393.side32803_sound⟩
def t32804 : Card gy true := ⟨Group393.side32804,Group393.side32804_sound⟩
def t32805 : Card gy true := ⟨Group393.side32805,Group393.side32805_sound⟩
def t32806 : Card gy true := ⟨Group393.side32806,Group393.side32806_sound⟩
def t32807 : Card gy true := ⟨Group393.side32807,Group393.side32807_sound⟩
def t32808 : Card gy true := ⟨Group393.side32808,Group393.side32808_sound⟩
def t32809 : Card gy true := ⟨Group393.side32809,Group393.side32809_sound⟩
def t32810 : Card gy true := ⟨Group393.side32810,Group393.side32810_sound⟩
def t32811 : Card gy true := ⟨Group393.side32811,Group393.side32811_sound⟩
def t32812 : Card gy true := ⟨Group393.side32812,Group393.side32812_sound⟩
def t32813 : Card gy true := ⟨Group393.side32813,Group393.side32813_sound⟩
def t32814 : Card gy true := ⟨Group393.side32814,Group393.side32814_sound⟩
def t32815 : Card gy true := ⟨Group393.side32815,Group393.side32815_sound⟩
def t32816 : Card gy true := ⟨Group393.side32816,Group393.side32816_sound⟩
def t32817 : Card gy true := ⟨Group393.side32817,Group393.side32817_sound⟩
def t32818 : Card gy true := ⟨Group393.side32818,Group393.side32818_sound⟩
def t32819 : Card gx false := ⟨Group393.side32819,Group393.side32819_sound⟩
def t32820 : Card gx false := ⟨Group393.side32820,Group393.side32820_sound⟩
def t32821 : Card gx false := ⟨Group393.side32821,Group393.side32821_sound⟩
def t32822 : Card gx false := ⟨Group393.side32822,Group393.side32822_sound⟩
def t32823 : Card gx false := ⟨Group393.side32823,Group393.side32823_sound⟩
def t32824 : Card gx false := ⟨Group393.side32824,Group393.side32824_sound⟩
def t32825 : Card gy true := ⟨Group393.side32825,Group393.side32825_sound⟩
def t32826 : Card gx false := ⟨Group393.side32826,Group393.side32826_sound⟩
def t32827 : Card gx false := ⟨Group393.side32827,Group393.side32827_sound⟩
def t32828 : Card gx false := ⟨Group393.side32828,Group393.side32828_sound⟩
def t32829 : Card gx false := ⟨Group393.side32829,Group393.side32829_sound⟩
def t32830 : Card gy true := ⟨Group393.side32830,Group393.side32830_sound⟩
def t32831 : Card gy true := ⟨Group393.side32831,Group393.side32831_sound⟩
def t32832 : Card gy true := ⟨Group393.side32832,Group393.side32832_sound⟩
def t32833 : Card gy true := ⟨Group393.side32833,Group393.side32833_sound⟩
def t32834 : Card gy true := ⟨Group393.side32834,Group393.side32834_sound⟩
def t32835 : Card gy true := ⟨Group393.side32835,Group393.side32835_sound⟩
def t32836 : Card gy true := ⟨Group393.side32836,Group393.side32836_sound⟩
def t32837 : Card gy true := ⟨Group393.side32837,Group393.side32837_sound⟩
def t32838 : Card gy true := ⟨Group393.side32838,Group393.side32838_sound⟩
def t32839 : Card gy true := ⟨Group393.side32839,Group393.side32839_sound⟩
def t32840 : Card gx false := ⟨Group393.side32840,Group393.side32840_sound⟩
def t32841 : Card gx false := ⟨Group393.side32841,Group393.side32841_sound⟩
def t32842 : Card gx false := ⟨Group393.side32842,Group393.side32842_sound⟩
def t32843 : Card gx false := ⟨Group393.side32843,Group393.side32843_sound⟩
def t32844 : Card gx false := ⟨Group393.side32844,Group393.side32844_sound⟩
def t32845 : Card gx false := ⟨Group393.side32845,Group393.side32845_sound⟩
def t32846 : Card gx false := ⟨Group393.side32846,Group393.side32846_sound⟩
def t32847 : Card gx false := ⟨Group393.side32847,Group393.side32847_sound⟩
def t32848 : Card gx false := ⟨Group393.side32848,Group393.side32848_sound⟩
def t32849 : Card gx false := ⟨Group393.side32849,Group393.side32849_sound⟩
def t32850 : Card gx false := ⟨Group393.side32850,Group393.side32850_sound⟩
def t32851 : Card gx false := ⟨Group393.side32851,Group393.side32851_sound⟩
def t32852 : Card gx false := ⟨Group393.side32852,Group393.side32852_sound⟩
def t32853 : Card gx false := ⟨Group393.side32853,Group393.side32853_sound⟩
def t32854 : Card gx false := ⟨Group393.side32854,Group393.side32854_sound⟩
def t32855 : Card gx false := ⟨Group393.side32855,Group393.side32855_sound⟩
def t32856 : Card gx false := ⟨Group393.side32856,Group393.side32856_sound⟩
def t32857 : Card gx false := ⟨Group393.side32857,Group393.side32857_sound⟩
def t32858 : Card gx false := ⟨Group393.side32858,Group393.side32858_sound⟩
def t32859 : Card gx false := ⟨Group393.side32859,Group393.side32859_sound⟩
def t32860 : Card gx false := ⟨Group393.side32860,Group393.side32860_sound⟩
def t32861 : Card gx false := ⟨Group393.side32861,Group393.side32861_sound⟩
def t32862 : Card gx false := ⟨Group393.side32862,Group393.side32862_sound⟩
def t32863 : Card gx false := ⟨Group393.side32863,Group393.side32863_sound⟩
def t32864 : Card gy true := ⟨Group393.side32864,Group393.side32864_sound⟩
def t32865 : Card gy true := ⟨Group393.side32865,Group393.side32865_sound⟩
def t32866 : Card gy true := ⟨Group393.side32866,Group393.side32866_sound⟩
def t32867 : Card gx false := ⟨Group393.side32867,Group393.side32867_sound⟩
def t32868 : Card gx false := ⟨Group393.side32868,Group393.side32868_sound⟩
def t32869 : Card gx false := ⟨Group393.side32869,Group393.side32869_sound⟩
def t32870 : Card gx false := ⟨Group393.side32870,Group393.side32870_sound⟩
def t32871 : Card gx false := ⟨Group393.side32871,Group393.side32871_sound⟩
def t32872 : Card gx false := ⟨Group393.side32872,Group393.side32872_sound⟩
def t32873 : Card gx false := ⟨Group393.side32873,Group393.side32873_sound⟩
def t32874 : Card gx false := ⟨Group393.side32874,Group393.side32874_sound⟩
def t32875 : Card gx false := ⟨Group393.side32875,Group393.side32875_sound⟩
def t32876 : Card gx false := ⟨Group393.side32876,Group393.side32876_sound⟩
def t32877 : Card gx false := ⟨Group393.side32877,Group393.side32877_sound⟩
def t32878 : Card gx false := ⟨Group393.side32878,Group393.side32878_sound⟩
def t32879 : Card gx false := ⟨Group393.side32879,Group393.side32879_sound⟩
def t32880 : Card gx false := ⟨Group393.side32880,Group393.side32880_sound⟩
def t32881 : Card gx false := ⟨Group394.side32881,Group394.side32881_sound⟩
def t32882 : Card gx false := ⟨Group394.side32882,Group394.side32882_sound⟩
def t32883 : Card gx false := ⟨Group394.side32883,Group394.side32883_sound⟩
def t32884 : Card gx false := ⟨Group394.side32884,Group394.side32884_sound⟩
def t32885 : Card gy true := ⟨Group394.side32885,Group394.side32885_sound⟩
def t32886 : Card gy true := ⟨Group394.side32886,Group394.side32886_sound⟩
def t32887 : Card gy true := ⟨Group394.side32887,Group394.side32887_sound⟩
def t32888 : Card gy true := ⟨Group394.side32888,Group394.side32888_sound⟩
def t32889 : Card gy true := ⟨Group394.side32889,Group394.side32889_sound⟩
def t32890 : Card gy true := ⟨Group394.side32890,Group394.side32890_sound⟩
def t32891 : Card gy true := ⟨Group394.side32891,Group394.side32891_sound⟩
def t32892 : Card gy true := ⟨Group394.side32892,Group394.side32892_sound⟩
def t32893 : Card gy true := ⟨Group394.side32893,Group394.side32893_sound⟩
def t32894 : Card gy true := ⟨Group394.side32894,Group394.side32894_sound⟩
def t32895 : Card gy true := ⟨Group394.side32895,Group394.side32895_sound⟩
def t32896 : Card gy true := ⟨Group394.side32896,Group394.side32896_sound⟩
def t32897 : Card gy true := ⟨Group394.side32897,Group394.side32897_sound⟩
def t32898 : Card gy true := ⟨Group394.side32898,Group394.side32898_sound⟩
def t32899 : Card gy true := ⟨Group394.side32899,Group394.side32899_sound⟩
def t32900 : Card gy true := ⟨Group394.side32900,Group394.side32900_sound⟩
def t32901 : Card gy true := ⟨Group394.side32901,Group394.side32901_sound⟩
def t32902 : Card gy true := ⟨Group394.side32902,Group394.side32902_sound⟩
def t32903 : Card gy true := ⟨Group394.side32903,Group394.side32903_sound⟩
def t32904 : Card gy true := ⟨Group394.side32904,Group394.side32904_sound⟩
def t32905 : Card gy true := ⟨Group394.side32905,Group394.side32905_sound⟩
def t32906 : Card gy true := ⟨Group394.side32906,Group394.side32906_sound⟩
def t32907 : Card gy true := ⟨Group394.side32907,Group394.side32907_sound⟩
def t32908 : Card gy true := ⟨Group394.side32908,Group394.side32908_sound⟩
def t32909 : Card gy true := ⟨Group394.side32909,Group394.side32909_sound⟩
def t32910 : Card gy true := ⟨Group394.side32910,Group394.side32910_sound⟩
def t32911 : Card gy true := ⟨Group394.side32911,Group394.side32911_sound⟩
def t32912 : Card gy true := ⟨Group394.side32912,Group394.side32912_sound⟩
def t32913 : Card gy true := ⟨Group394.side32913,Group394.side32913_sound⟩
def t32914 : Card gy true := ⟨Group394.side32914,Group394.side32914_sound⟩
def t32915 : Card gy true := ⟨Group394.side32915,Group394.side32915_sound⟩
def t32916 : Card gy true := ⟨Group394.side32916,Group394.side32916_sound⟩
def t32917 : Card gy true := ⟨Group394.side32917,Group394.side32917_sound⟩
def t32918 : Card gy true := ⟨Group394.side32918,Group394.side32918_sound⟩
def t32919 : Card gy true := ⟨Group394.side32919,Group394.side32919_sound⟩
def t32920 : Card gy true := ⟨Group394.side32920,Group394.side32920_sound⟩
def t32921 : Card gy true := ⟨Group394.side32921,Group394.side32921_sound⟩
def t32922 : Card gy true := ⟨Group394.side32922,Group394.side32922_sound⟩
def t32923 : Card gy true := ⟨Group394.side32923,Group394.side32923_sound⟩
def t32924 : Card gy true := ⟨Group394.side32924,Group394.side32924_sound⟩
def t32925 : Card gy true := ⟨Group394.side32925,Group394.side32925_sound⟩
def t32926 : Card gy true := ⟨Group394.side32926,Group394.side32926_sound⟩
def t32927 : Card gy true := ⟨Group394.side32927,Group394.side32927_sound⟩
def t32928 : Card gy true := ⟨Group394.side32928,Group394.side32928_sound⟩
def t32929 : Card gy true := ⟨Group394.side32929,Group394.side32929_sound⟩
def t32930 : Card gx false := ⟨Group394.side32930,Group394.side32930_sound⟩
def t32931 : Card gx false := ⟨Group394.side32931,Group394.side32931_sound⟩
def t32932 : Card gx false := ⟨Group394.side32932,Group394.side32932_sound⟩
def t32933 : Card gx false := ⟨Group394.side32933,Group394.side32933_sound⟩
def t32934 : Card gx false := ⟨Group394.side32934,Group394.side32934_sound⟩
def t32935 : Card gx false := ⟨Group394.side32935,Group394.side32935_sound⟩
def t32936 : Card gx false := ⟨Group394.side32936,Group394.side32936_sound⟩
def t32937 : Card gx false := ⟨Group394.side32937,Group394.side32937_sound⟩
def t32938 : Card gx false := ⟨Group394.side32938,Group394.side32938_sound⟩
def t32939 : Card gx false := ⟨Group394.side32939,Group394.side32939_sound⟩
def t32940 : Card gx false := ⟨Group394.side32940,Group394.side32940_sound⟩
def t32941 : Card gy true := ⟨Group394.side32941,Group394.side32941_sound⟩
def t32942 : Card gy true := ⟨Group394.side32942,Group394.side32942_sound⟩
def t32943 : Card gx false := ⟨Group394.side32943,Group394.side32943_sound⟩
def t32944 : Card gx false := ⟨Group394.side32944,Group394.side32944_sound⟩
def t32945 : Card gx false := ⟨Group394.side32945,Group394.side32945_sound⟩
def t32946 : Card gx false := ⟨Group394.side32946,Group394.side32946_sound⟩
def t32947 : Card gx false := ⟨Group394.side32947,Group394.side32947_sound⟩
def t32948 : Card gx false := ⟨Group394.side32948,Group394.side32948_sound⟩
def t32949 : Card gy true := ⟨Group394.side32949,Group394.side32949_sound⟩
def t32950 : Card gy true := ⟨Group394.side32950,Group394.side32950_sound⟩
def t32951 : Card gx false := ⟨Group394.side32951,Group394.side32951_sound⟩
def t32952 : Card gx false := ⟨Group394.side32952,Group394.side32952_sound⟩
def t32953 : Card gx false := ⟨Group394.side32953,Group394.side32953_sound⟩
def t32954 : Card gx false := ⟨Group394.side32954,Group394.side32954_sound⟩
def t32955 : Card gx false := ⟨Group394.side32955,Group394.side32955_sound⟩
def t32956 : Card gx false := ⟨Group394.side32956,Group394.side32956_sound⟩
def t32957 : Card gy true := ⟨Group394.side32957,Group394.side32957_sound⟩
def t32958 : Card gy true := ⟨Group394.side32958,Group394.side32958_sound⟩
def t32959 : Card gx false := ⟨Group394.side32959,Group394.side32959_sound⟩
def t32960 : Card gx false := ⟨Group394.side32960,Group394.side32960_sound⟩
def t32961 : Card gx false := ⟨Group394.side32961,Group394.side32961_sound⟩
def t32962 : Card gx false := ⟨Group394.side32962,Group394.side32962_sound⟩
def t32963 : Card gx false := ⟨Group394.side32963,Group394.side32963_sound⟩
def t32964 : Card gx false := ⟨Group394.side32964,Group394.side32964_sound⟩
def t32965 : Card gx false := ⟨Group394.side32965,Group394.side32965_sound⟩
def t32966 : Card gx false := ⟨Group394.side32966,Group394.side32966_sound⟩
def t32967 : Card gx false := ⟨Group394.side32967,Group394.side32967_sound⟩
def t32968 : Card gx false := ⟨Group394.side32968,Group394.side32968_sound⟩
def t32969 : Card gx false := ⟨Group394.side32969,Group394.side32969_sound⟩
def t32970 : Card gy true := ⟨Group394.side32970,Group394.side32970_sound⟩
def t32971 : Card gx false := ⟨Group394.side32971,Group394.side32971_sound⟩
def t32972 : Card gx false := ⟨Group394.side32972,Group394.side32972_sound⟩
def t32973 : Card gx false := ⟨Group394.side32973,Group394.side32973_sound⟩
def t32974 : Card gx false := ⟨Group394.side32974,Group394.side32974_sound⟩
def t32975 : Card gx false := ⟨Group394.side32975,Group394.side32975_sound⟩
def t32976 : Card gx false := ⟨Group394.side32976,Group394.side32976_sound⟩
def t32977 : Card gx false := ⟨Group394.side32977,Group394.side32977_sound⟩
def t32978 : Card gx false := ⟨Group394.side32978,Group394.side32978_sound⟩
def t32979 : Card gx false := ⟨Group394.side32979,Group394.side32979_sound⟩
def t32980 : Card gx false := ⟨Group394.side32980,Group394.side32980_sound⟩
def t32981 : Card gx false := ⟨Group394.side32981,Group394.side32981_sound⟩
def t32982 : Card gx false := ⟨Group394.side32982,Group394.side32982_sound⟩
def t32983 : Card gx false := ⟨Group394.side32983,Group394.side32983_sound⟩
def t32984 : Card gx false := ⟨Group394.side32984,Group394.side32984_sound⟩
def t32985 : Card gx false := ⟨Group394.side32985,Group394.side32985_sound⟩
def t32986 : Card gy true := ⟨Group394.side32986,Group394.side32986_sound⟩
def t32987 : Card gx false := ⟨Group394.side32987,Group394.side32987_sound⟩
def t32988 : Card gx false := ⟨Group394.side32988,Group394.side32988_sound⟩
def t32989 : Card gy true := ⟨Group394.side32989,Group394.side32989_sound⟩
def t32990 : Card gy true := ⟨Group394.side32990,Group394.side32990_sound⟩
def t32991 : Card gx false := ⟨Group394.side32991,Group394.side32991_sound⟩
def t32992 : Card gx false := ⟨Group394.side32992,Group394.side32992_sound⟩
def t32993 : Card gx false := ⟨Group394.side32993,Group394.side32993_sound⟩
def t32994 : Card gx false := ⟨Group394.side32994,Group394.side32994_sound⟩
def t32995 : Card gx false := ⟨Group394.side32995,Group394.side32995_sound⟩
def t32996 : Card gx false := ⟨Group394.side32996,Group394.side32996_sound⟩
def t32997 : Card gx false := ⟨Group394.side32997,Group394.side32997_sound⟩
def t32998 : Card gx false := ⟨Group394.side32998,Group394.side32998_sound⟩
def t32999 : Card gx false := ⟨Group394.side32999,Group394.side32999_sound⟩
def t33000 : Card gx false := ⟨Group394.side33000,Group394.side33000_sound⟩
def t33001 : Card gy true := ⟨Group394.side33001,Group394.side33001_sound⟩
def t33002 : Card gy true := ⟨Group394.side33002,Group394.side33002_sound⟩
def t33003 : Card gx false := ⟨Group394.side33003,Group394.side33003_sound⟩
def t33004 : Card gx false := ⟨Group394.side33004,Group394.side33004_sound⟩
def t33005 : Card gy true := ⟨Group394.side33005,Group394.side33005_sound⟩
def t33006 : Card gy true := ⟨Group394.side33006,Group394.side33006_sound⟩
def t33007 : Card gy true := ⟨Group394.side33007,Group394.side33007_sound⟩
def t33008 : Card gy true := ⟨Group394.side33008,Group394.side33008_sound⟩
def t33009 : Card gx false := ⟨Group394.side33009,Group394.side33009_sound⟩
def t33010 : Card gx false := ⟨Group394.side33010,Group394.side33010_sound⟩
def t33011 : Card gx false := ⟨Group394.side33011,Group394.side33011_sound⟩
def t33012 : Card gx false := ⟨Group394.side33012,Group394.side33012_sound⟩
def t33013 : Card gy true := ⟨Group394.side33013,Group394.side33013_sound⟩
def t33014 : Card gy true := ⟨Group394.side33014,Group394.side33014_sound⟩
def t33015 : Card gx false := ⟨Group394.side33015,Group394.side33015_sound⟩
def t33016 : Card gx false := ⟨Group394.side33016,Group394.side33016_sound⟩
def t33017 : Card gx false := ⟨Group394.side33017,Group394.side33017_sound⟩
def t33018 : Card gx false := ⟨Group394.side33018,Group394.side33018_sound⟩
def t33019 : Card gx false := ⟨Group394.side33019,Group394.side33019_sound⟩
def t33020 : Card gx false := ⟨Group394.side33020,Group394.side33020_sound⟩
def t33021 : Card gx false := ⟨Group394.side33021,Group394.side33021_sound⟩
def t33022 : Card gx false := ⟨Group394.side33022,Group394.side33022_sound⟩
def t33023 : Card gx false := ⟨Group394.side33023,Group394.side33023_sound⟩
def t33024 : Card gx false := ⟨Group394.side33024,Group394.side33024_sound⟩
def t33025 : Card gy true := ⟨Group394.side33025,Group394.side33025_sound⟩
def t33026 : Card gy true := ⟨Group394.side33026,Group394.side33026_sound⟩
def t33027 : Card gx false := ⟨Group394.side33027,Group394.side33027_sound⟩
def t33028 : Card gx false := ⟨Group394.side33028,Group394.side33028_sound⟩
def t33029 : Card gx false := ⟨Group394.side33029,Group394.side33029_sound⟩
def t33030 : Card gx false := ⟨Group394.side33030,Group394.side33030_sound⟩
def t33031 : Card gx false := ⟨Group394.side33031,Group394.side33031_sound⟩
def t33032 : Card gx false := ⟨Group394.side33032,Group394.side33032_sound⟩
def t33033 : Card gx false := ⟨Group394.side33033,Group394.side33033_sound⟩
def t33034 : Card gx false := ⟨Group394.side33034,Group394.side33034_sound⟩
def t33035 : Card gx false := ⟨Group394.side33035,Group394.side33035_sound⟩
def t33036 : Card gx false := ⟨Group394.side33036,Group394.side33036_sound⟩
def t33037 : Card gx false := ⟨Group394.side33037,Group394.side33037_sound⟩
def t33038 : Card gx false := ⟨Group394.side33038,Group394.side33038_sound⟩
def t33039 : Card gx false := ⟨Group394.side33039,Group394.side33039_sound⟩
def t33040 : Card gx false := ⟨Group394.side33040,Group394.side33040_sound⟩
def t33041 : Card gx false := ⟨Group394.side33041,Group394.side33041_sound⟩
def t33042 : Card gx false := ⟨Group394.side33042,Group394.side33042_sound⟩
def t33043 : Card gx false := ⟨Group394.side33043,Group394.side33043_sound⟩
def t33044 : Card gx false := ⟨Group394.side33044,Group394.side33044_sound⟩
def t33045 : Card gy true := ⟨Group394.side33045,Group394.side33045_sound⟩
def t33046 : Card gy true := ⟨Group394.side33046,Group394.side33046_sound⟩
def t33047 : Card gx false := ⟨Group394.side33047,Group394.side33047_sound⟩
def t33048 : Card gx false := ⟨Group394.side33048,Group394.side33048_sound⟩
def t33049 : Card gy true := ⟨Group394.side33049,Group394.side33049_sound⟩
def t33050 : Card gy true := ⟨Group394.side33050,Group394.side33050_sound⟩
def t33051 : Card gx false := ⟨Group394.side33051,Group394.side33051_sound⟩
def t33052 : Card gx false := ⟨Group394.side33052,Group394.side33052_sound⟩
def t33053 : Card gx false := ⟨Group394.side33053,Group394.side33053_sound⟩
def t33054 : Card gx false := ⟨Group394.side33054,Group394.side33054_sound⟩
def t33055 : Card gy true := ⟨Group394.side33055,Group394.side33055_sound⟩
def t33056 : Card gy true := ⟨Group394.side33056,Group394.side33056_sound⟩
def t33057 : Card gx false := ⟨Group394.side33057,Group394.side33057_sound⟩
def t33058 : Card gy true := ⟨Group394.side33058,Group394.side33058_sound⟩
def t33059 : Card gy true := ⟨Group394.side33059,Group394.side33059_sound⟩
def t33060 : Card gx false := ⟨Group394.side33060,Group394.side33060_sound⟩
def t33061 : Card gx false := ⟨Group394.side33061,Group394.side33061_sound⟩
def t33062 : Card gy true := ⟨Group394.side33062,Group394.side33062_sound⟩
def t33063 : Card gy true := ⟨Group394.side33063,Group394.side33063_sound⟩
def t33064 : Card gx false := ⟨Group394.side33064,Group394.side33064_sound⟩
def t33065 : Card gy true := ⟨Group394.side33065,Group394.side33065_sound⟩
def t33066 : Card gy true := ⟨Group394.side33066,Group394.side33066_sound⟩
def t33067 : Card gx false := ⟨Group394.side33067,Group394.side33067_sound⟩
def t33068 : Card gx false := ⟨Group394.side33068,Group394.side33068_sound⟩
def t33069 : Card gx false := ⟨Group394.side33069,Group394.side33069_sound⟩
def t33070 : Card gx false := ⟨Group394.side33070,Group394.side33070_sound⟩
def t33071 : Card gx false := ⟨Group394.side33071,Group394.side33071_sound⟩
def t33072 : Card gx false := ⟨Group394.side33072,Group394.side33072_sound⟩
def t33073 : Card gx false := ⟨Group394.side33073,Group394.side33073_sound⟩
def t33074 : Card gx false := ⟨Group394.side33074,Group394.side33074_sound⟩
def t33075 : Card gx false := ⟨Group394.side33075,Group394.side33075_sound⟩
def t33076 : Card gx false := ⟨Group394.side33076,Group394.side33076_sound⟩
def t33077 : Card gx false := ⟨Group394.side33077,Group394.side33077_sound⟩
def t33078 : Card gx false := ⟨Group394.side33078,Group394.side33078_sound⟩
def t33079 : Card gx false := ⟨Group394.side33079,Group394.side33079_sound⟩
def t33080 : Card gx false := ⟨Group395.side33080,Group395.side33080_sound⟩
def t33081 : Card gx false := ⟨Group395.side33081,Group395.side33081_sound⟩
def t33082 : Card gx false := ⟨Group395.side33082,Group395.side33082_sound⟩
def t33083 : Card gx false := ⟨Group395.side33083,Group395.side33083_sound⟩
def t33084 : Card gx false := ⟨Group395.side33084,Group395.side33084_sound⟩
def t33085 : Card gx false := ⟨Group395.side33085,Group395.side33085_sound⟩
def t33086 : Card gx false := ⟨Group395.side33086,Group395.side33086_sound⟩
def t33087 : Card gx false := ⟨Group395.side33087,Group395.side33087_sound⟩
def t33088 : Card gx false := ⟨Group395.side33088,Group395.side33088_sound⟩
def t33089 : Card gx false := ⟨Group395.side33089,Group395.side33089_sound⟩
def t33090 : Card gx false := ⟨Group395.side33090,Group395.side33090_sound⟩
def t33091 : Card gx false := ⟨Group395.side33091,Group395.side33091_sound⟩
def t33092 : Card gx false := ⟨Group395.side33092,Group395.side33092_sound⟩
def t33093 : Card gx false := ⟨Group395.side33093,Group395.side33093_sound⟩
def t33094 : Card gx false := ⟨Group395.side33094,Group395.side33094_sound⟩
def t33095 : Card gx false := ⟨Group395.side33095,Group395.side33095_sound⟩
def t33096 : Card gx false := ⟨Group395.side33096,Group395.side33096_sound⟩
def t33097 : Card gx false := ⟨Group395.side33097,Group395.side33097_sound⟩
def t33098 : Card gx false := ⟨Group395.side33098,Group395.side33098_sound⟩
def t33099 : Card gx false := ⟨Group395.side33099,Group395.side33099_sound⟩
def t33100 : Card gx false := ⟨Group395.side33100,Group395.side33100_sound⟩
def t33101 : Card gx false := ⟨Group395.side33101,Group395.side33101_sound⟩
def t33102 : Card gx false := ⟨Group395.side33102,Group395.side33102_sound⟩
def t33103 : Card gx false := ⟨Group395.side33103,Group395.side33103_sound⟩
def t33104 : Card gx false := ⟨Group395.side33104,Group395.side33104_sound⟩
def t33105 : Card gx false := ⟨Group395.side33105,Group395.side33105_sound⟩
def t33106 : Card gx false := ⟨Group395.side33106,Group395.side33106_sound⟩
def t33107 : Card gx false := ⟨Group395.side33107,Group395.side33107_sound⟩
def t33108 : Card gx false := ⟨Group395.side33108,Group395.side33108_sound⟩
def t33109 : Card gx false := ⟨Group395.side33109,Group395.side33109_sound⟩
def t33110 : Card gx false := ⟨Group395.side33110,Group395.side33110_sound⟩
def t33111 : Card gx false := ⟨Group395.side33111,Group395.side33111_sound⟩
def t33112 : Card gx false := ⟨Group395.side33112,Group395.side33112_sound⟩
def t33113 : Card gx false := ⟨Group395.side33113,Group395.side33113_sound⟩
def t33114 : Card gx false := ⟨Group395.side33114,Group395.side33114_sound⟩
def t33115 : Card gx false := ⟨Group395.side33115,Group395.side33115_sound⟩
def t33116 : Card gx false := ⟨Group395.side33116,Group395.side33116_sound⟩
def t33117 : Card gx false := ⟨Group395.side33117,Group395.side33117_sound⟩
def t33118 : Card gx false := ⟨Group395.side33118,Group395.side33118_sound⟩
def t33119 : Card gx false := ⟨Group395.side33119,Group395.side33119_sound⟩
def t33120 : Card gx false := ⟨Group395.side33120,Group395.side33120_sound⟩
def t33121 : Card gx false := ⟨Group395.side33121,Group395.side33121_sound⟩
def t33122 : Card gx false := ⟨Group395.side33122,Group395.side33122_sound⟩
def t33123 : Card gx false := ⟨Group395.side33123,Group395.side33123_sound⟩
def t33124 : Card gx false := ⟨Group395.side33124,Group395.side33124_sound⟩
def t33125 : Card gx false := ⟨Group395.side33125,Group395.side33125_sound⟩
def t33126 : Card gx false := ⟨Group395.side33126,Group395.side33126_sound⟩
def t33127 : Card gx false := ⟨Group395.side33127,Group395.side33127_sound⟩
def t33128 : Card gx false := ⟨Group395.side33128,Group395.side33128_sound⟩
def t33129 : Card gy true := ⟨Group395.side33129,Group395.side33129_sound⟩
def t33130 : Card gy true := ⟨Group395.side33130,Group395.side33130_sound⟩
def t33131 : Card gy true := ⟨Group395.side33131,Group395.side33131_sound⟩
def t33132 : Card gy true := ⟨Group395.side33132,Group395.side33132_sound⟩
def t33133 : Card gx false := ⟨Group395.side33133,Group395.side33133_sound⟩
def t33134 : Card gx false := ⟨Group395.side33134,Group395.side33134_sound⟩
def t33135 : Card gy true := ⟨Group395.side33135,Group395.side33135_sound⟩
def t33136 : Card gx false := ⟨Group395.side33136,Group395.side33136_sound⟩
def t33137 : Card gy true := ⟨Group395.side33137,Group395.side33137_sound⟩
def t33138 : Card gy true := ⟨Group395.side33138,Group395.side33138_sound⟩
def t33139 : Card gy true := ⟨Group395.side33139,Group395.side33139_sound⟩
def t33140 : Card gx false := ⟨Group395.side33140,Group395.side33140_sound⟩
def t33141 : Card gx false := ⟨Group395.side33141,Group395.side33141_sound⟩
def t33142 : Card gx false := ⟨Group395.side33142,Group395.side33142_sound⟩
def t33143 : Card gy true := ⟨Group395.side33143,Group395.side33143_sound⟩
def t33144 : Card gx false := ⟨Group395.side33144,Group395.side33144_sound⟩
def t33145 : Card gx false := ⟨Group395.side33145,Group395.side33145_sound⟩
def t33146 : Card gy true := ⟨Group395.side33146,Group395.side33146_sound⟩
def t33147 : Card gx false := ⟨Group395.side33147,Group395.side33147_sound⟩
def t33148 : Card gy true := ⟨Group395.side33148,Group395.side33148_sound⟩
def t33149 : Card gy true := ⟨Group395.side33149,Group395.side33149_sound⟩
def t33150 : Card gx false := ⟨Group395.side33150,Group395.side33150_sound⟩
def t33151 : Card gx false := ⟨Group395.side33151,Group395.side33151_sound⟩
def t33152 : Card gy true := ⟨Group395.side33152,Group395.side33152_sound⟩
def t33153 : Card gy true := ⟨Group395.side33153,Group395.side33153_sound⟩
def t33154 : Card gx false := ⟨Group395.side33154,Group395.side33154_sound⟩
def t33155 : Card gy true := ⟨Group395.side33155,Group395.side33155_sound⟩
def t33156 : Card gx false := ⟨Group395.side33156,Group395.side33156_sound⟩
def t33157 : Card gy true := ⟨Group395.side33157,Group395.side33157_sound⟩
def t33158 : Card gy true := ⟨Group395.side33158,Group395.side33158_sound⟩
def t33159 : Card gy true := ⟨Group395.side33159,Group395.side33159_sound⟩
def t33160 : Card gy true := ⟨Group395.side33160,Group395.side33160_sound⟩
def t33161 : Card gy true := ⟨Group395.side33161,Group395.side33161_sound⟩
def t33162 : Card gx false := ⟨Group395.side33162,Group395.side33162_sound⟩
def t33163 : Card gx false := ⟨Group395.side33163,Group395.side33163_sound⟩
def t33164 : Card gx false := ⟨Group395.side33164,Group395.side33164_sound⟩
def t33165 : Card gx false := ⟨Group395.side33165,Group395.side33165_sound⟩
def t33166 : Card gy true := ⟨Group395.side33166,Group395.side33166_sound⟩
def t33167 : Card gx false := ⟨Group395.side33167,Group395.side33167_sound⟩
def t33168 : Card gx false := ⟨Group395.side33168,Group395.side33168_sound⟩
def t33169 : Card gx false := ⟨Group395.side33169,Group395.side33169_sound⟩
def t33170 : Card gx false := ⟨Group395.side33170,Group395.side33170_sound⟩
def t33171 : Card gx false := ⟨Group395.side33171,Group395.side33171_sound⟩
def t33172 : Card gx false := ⟨Group395.side33172,Group395.side33172_sound⟩
def t33173 : Card gx false := ⟨Group395.side33173,Group395.side33173_sound⟩
def t33174 : Card gx false := ⟨Group395.side33174,Group395.side33174_sound⟩
def t33175 : Card gy true := ⟨Group395.side33175,Group395.side33175_sound⟩
def t33176 : Card gy true := ⟨Group395.side33176,Group395.side33176_sound⟩
def t33177 : Card gy true := ⟨Group395.side33177,Group395.side33177_sound⟩
def t33178 : Card gy true := ⟨Group395.side33178,Group395.side33178_sound⟩
def t33179 : Card gy true := ⟨Group395.side33179,Group395.side33179_sound⟩
def t33180 : Card gy true := ⟨Group395.side33180,Group395.side33180_sound⟩
def t33181 : Card gy true := ⟨Group395.side33181,Group395.side33181_sound⟩
def t33182 : Card gy true := ⟨Group395.side33182,Group395.side33182_sound⟩
def t33183 : Card gx false := ⟨Group395.side33183,Group395.side33183_sound⟩
def t33184 : Card gx false := ⟨Group395.side33184,Group395.side33184_sound⟩
def t33185 : Card gx false := ⟨Group395.side33185,Group395.side33185_sound⟩
def t33186 : Card gx false := ⟨Group395.side33186,Group395.side33186_sound⟩
def t33187 : Card gx false := ⟨Group395.side33187,Group395.side33187_sound⟩
def t33188 : Card gx false := ⟨Group395.side33188,Group395.side33188_sound⟩
def t33189 : Card gx false := ⟨Group395.side33189,Group395.side33189_sound⟩
def t33190 : Card gx false := ⟨Group395.side33190,Group395.side33190_sound⟩
def t33191 : Card gy true := ⟨Group395.side33191,Group395.side33191_sound⟩
def t33192 : Card gy true := ⟨Group395.side33192,Group395.side33192_sound⟩
def t33193 : Card gy true := ⟨Group395.side33193,Group395.side33193_sound⟩
def t33194 : Card gy true := ⟨Group395.side33194,Group395.side33194_sound⟩
def t33195 : Card gy true := ⟨Group395.side33195,Group395.side33195_sound⟩
def t33196 : Card gy true := ⟨Group395.side33196,Group395.side33196_sound⟩
def t33197 : Card gx false := ⟨Group395.side33197,Group395.side33197_sound⟩
def t33198 : Card gx false := ⟨Group395.side33198,Group395.side33198_sound⟩
def t33199 : Card gy true := ⟨Group395.side33199,Group395.side33199_sound⟩
def t33200 : Card gx false := ⟨Group395.side33200,Group395.side33200_sound⟩
def t33201 : Card gy true := ⟨Group395.side33201,Group395.side33201_sound⟩
def t33202 : Card gy true := ⟨Group395.side33202,Group395.side33202_sound⟩
def t33203 : Card gy true := ⟨Group395.side33203,Group395.side33203_sound⟩
def t33204 : Card gy true := ⟨Group395.side33204,Group395.side33204_sound⟩
def t33205 : Card gy true := ⟨Group395.side33205,Group395.side33205_sound⟩
def t33206 : Card gy true := ⟨Group395.side33206,Group395.side33206_sound⟩
def t33207 : Card gy true := ⟨Group395.side33207,Group395.side33207_sound⟩
def t33208 : Card gy true := ⟨Group395.side33208,Group395.side33208_sound⟩
def t33209 : Card gy true := ⟨Group395.side33209,Group395.side33209_sound⟩
def t33210 : Card gy true := ⟨Group395.side33210,Group395.side33210_sound⟩
def t33211 : Card gy true := ⟨Group395.side33211,Group395.side33211_sound⟩
def t33212 : Card gy true := ⟨Group395.side33212,Group395.side33212_sound⟩
def t33213 : Card gy true := ⟨Group395.side33213,Group395.side33213_sound⟩
def t33214 : Card gy true := ⟨Group395.side33214,Group395.side33214_sound⟩
def t33215 : Card gy true := ⟨Group395.side33215,Group395.side33215_sound⟩
def t33216 : Card gy true := ⟨Group395.side33216,Group395.side33216_sound⟩
def t33217 : Card gy true := ⟨Group395.side33217,Group395.side33217_sound⟩
def t33218 : Card gy true := ⟨Group395.side33218,Group395.side33218_sound⟩
def t33219 : Card gy true := ⟨Group395.side33219,Group395.side33219_sound⟩
def t33220 : Card gx false := ⟨Group395.side33220,Group395.side33220_sound⟩
def t33221 : Card gx false := ⟨Group395.side33221,Group395.side33221_sound⟩
def t33222 : Card gx false := ⟨Group395.side33222,Group395.side33222_sound⟩
def t33223 : Card gx false := ⟨Group395.side33223,Group395.side33223_sound⟩
def t33224 : Card gx false := ⟨Group395.side33224,Group395.side33224_sound⟩
def t33225 : Card gy true := ⟨Group395.side33225,Group395.side33225_sound⟩
def t33226 : Card gy true := ⟨Group395.side33226,Group395.side33226_sound⟩
def t33227 : Card gy true := ⟨Group395.side33227,Group395.side33227_sound⟩
def t33228 : Card gy true := ⟨Group395.side33228,Group395.side33228_sound⟩
def t33229 : Card gx false := ⟨Group395.side33229,Group395.side33229_sound⟩
def t33230 : Card gx false := ⟨Group395.side33230,Group395.side33230_sound⟩
def t33231 : Card gx false := ⟨Group395.side33231,Group395.side33231_sound⟩
def t33232 : Card gy true := ⟨Group395.side33232,Group395.side33232_sound⟩
def t33233 : Card gy true := ⟨Group395.side33233,Group395.side33233_sound⟩
def t33234 : Card gx false := ⟨Group395.side33234,Group395.side33234_sound⟩
def t33235 : Card gx false := ⟨Group395.side33235,Group395.side33235_sound⟩
def t33236 : Card gx false := ⟨Group395.side33236,Group395.side33236_sound⟩
def t33237 : Card gx false := ⟨Group395.side33237,Group395.side33237_sound⟩
def t33238 : Card gx false := ⟨Group395.side33238,Group395.side33238_sound⟩
def t33239 : Card gx false := ⟨Group395.side33239,Group395.side33239_sound⟩
def t33240 : Card gx false := ⟨Group395.side33240,Group395.side33240_sound⟩
def t33241 : Card gx false := ⟨Group395.side33241,Group395.side33241_sound⟩
def t33242 : Card gx false := ⟨Group395.side33242,Group395.side33242_sound⟩
def t33243 : Card gx false := ⟨Group395.side33243,Group395.side33243_sound⟩
def t33244 : Card gx false := ⟨Group395.side33244,Group395.side33244_sound⟩
def t33245 : Card gx false := ⟨Group395.side33245,Group395.side33245_sound⟩
def t33246 : Card gx false := ⟨Group395.side33246,Group395.side33246_sound⟩
def t33247 : Card gx false := ⟨Group395.side33247,Group395.side33247_sound⟩
def t33248 : Card gx false := ⟨Group395.side33248,Group395.side33248_sound⟩
def t33249 : Card gx false := ⟨Group395.side33249,Group395.side33249_sound⟩
def t33250 : Card gx false := ⟨Group395.side33250,Group395.side33250_sound⟩
def t33251 : Card gx false := ⟨Group395.side33251,Group395.side33251_sound⟩
def t33252 : Card gx false := ⟨Group395.side33252,Group395.side33252_sound⟩
def t33253 : Card gx false := ⟨Group395.side33253,Group395.side33253_sound⟩
def t33254 : Card gx false := ⟨Group395.side33254,Group395.side33254_sound⟩
def t33255 : Card gx false := ⟨Group395.side33255,Group395.side33255_sound⟩
def t33256 : Card gx false := ⟨Group395.side33256,Group395.side33256_sound⟩
def t33257 : Card gx false := ⟨Group395.side33257,Group395.side33257_sound⟩
def t33258 : Card gx false := ⟨Group395.side33258,Group395.side33258_sound⟩
def t33259 : Card gx false := ⟨Group395.side33259,Group395.side33259_sound⟩
def t33260 : Card gx false := ⟨Group395.side33260,Group395.side33260_sound⟩
def t33261 : Card gx false := ⟨Group395.side33261,Group395.side33261_sound⟩
def t33262 : Card gx false := ⟨Group395.side33262,Group395.side33262_sound⟩
def t33263 : Card gx false := ⟨Group395.side33263,Group395.side33263_sound⟩
def t33264 : Card gx false := ⟨Group395.side33264,Group395.side33264_sound⟩
def t33265 : Card gx false := ⟨Group395.side33265,Group395.side33265_sound⟩
def t33266 : Card gx false := ⟨Group395.side33266,Group395.side33266_sound⟩
def t33267 : Card gx false := ⟨Group395.side33267,Group395.side33267_sound⟩
def t33268 : Card gx false := ⟨Group395.side33268,Group395.side33268_sound⟩
def t33269 : Card gx false := ⟨Group395.side33269,Group395.side33269_sound⟩
def t33270 : Card gy true := ⟨Group395.side33270,Group395.side33270_sound⟩
def t33271 : Card gy true := ⟨Group395.side33271,Group395.side33271_sound⟩
def t33272 : Card gy true := ⟨Group395.side33272,Group395.side33272_sound⟩
def t33273 : Card gy true := ⟨Group395.side33273,Group395.side33273_sound⟩
def t33274 : Card gx false := ⟨Group395.side33274,Group395.side33274_sound⟩
def t33275 : Card gx false := ⟨Group395.side33275,Group395.side33275_sound⟩
def t33276 : Card gx false := ⟨Group395.side33276,Group395.side33276_sound⟩
def t33277 : Card gx false := ⟨Group395.side33277,Group395.side33277_sound⟩
def t33278 : Card gx false := ⟨Group395.side33278,Group395.side33278_sound⟩
def t33279 : Card gx false := ⟨Group395.side33279,Group395.side33279_sound⟩
def t33280 : Card gx false := ⟨Group395.side33280,Group395.side33280_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t32630 t32631)
(.stop 47 t32632 t32631))
(.left false 250000000000000000000000000
(.stop 47 t32630 t32633)
(.right false 375000000000000000000000000
(.stop 47 t32632 t32634)
(.stop 47 t32632 t32635))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t32630 t32636)
(.left false 375000000000000000000000000
(.stop 47 t32637 t32636)
(.right true 255000000000000000000000000
(.stop 47 t32638 t32640)
(.stop 47 t32638 t32639))))
(.left false 250000000000000000000000000
(.stop 63 t32630 t32641)
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t32637 t32643)
(.stop 47 t32637 t32642))
(.right true 255000000000000000000000000
(.stop 47 t32638 t32643)
(.stop 63 t32638 t32642))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t32644 t32631)
(.right false 375000000000000000000000000
(.stop 47 t32644 t32634)
(.stop 63 t32644 t32635)))
(.right false 250000000000000000000000000
(.stop 47 t32645 t32631)
(.right false 375000000000000000000000000
(.stop 47 t32645 t32634)
(.left true 255000000000000000000000000
(.stop 47 t32647 t32635)
(.stop 47 t32646 t32635)))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t32644 t32640)
(.left true 255000000000000000000000000
(.stop 63 t32651 t32639)
(.right false 625000000000000000000000000
(.stop 47 t32648 t32649)
(.stop 63 t32648 t32650))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t32651 t32643)
(.stop 63 t32648 t32643))
(.left true 255000000000000000000000000
(.stop 95 t32651 t32642)
(.left false 625000000000000000000000000
(.stop 63 t32652 t32642)
(.stop 63 t32653 t32642)))))
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.stop 127 t32645 t32640)
(.left true 255000000000000000000000000
(.stop 63 t32647 t32639)
(.right false 625000000000000000000000000
(.stop 47 t32646 t32649)
(.stop 63 t32646 t32650))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t32647 t32643)
(.stop 63 t32646 t32643))
(.left true 255000000000000000000000000
(.stop 95 t32647 t32642)
(.right true 318750000000000000000000000
(.stop 63 t32646 t32657)
(.left true 318750000000000000000000000
(.stop 63 t32656 t32655)
(.stop 63 t32654 t32655)))))))))

theorem tree11_ok : Route.test 92 359 57646148583545 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t32630 t32658)
(.stop 47 t32632 t32658))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t32630 t32659)
(.stop 31 t32632 t32659))
(.stop 31 t32660 t32661)))
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32630 t32662)
(.stop 47 t32630 t32663))
(.right false 375000000000000000000000000
(.stop 47 t32632 t32662)
(.left false 375000000000000000000000000
(.stop 47 t32637 t32663)
(.stop 47 t32638 t32663))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t32630 t32664)
(.stop 31 t32632 t32664))
(.left false 250000000000000000000000000
(.stop 31 t32630 t32665)
(.stop 47 t32632 t32665)))
(.right false 375000000000000000000000000
(.stop 31 t32660 t32666)
(.left false 250000000000000000000000000
(.stop 31 t32630 t32667)
(.stop 31 t32632 t32667))))))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32644 t32668)
(.stop 47 t32644 t32669))
(.right false 125000000000000000000000000
(.stop 47 t32645 t32668)
(.stop 95 t32645 t32669)))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t32644 t32659)
(.stop 31 t32644 t32661))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32645 t32670)
(.stop 47 t32645 t32671))
(.stop 47 t32645 t32661))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32644 t32672)
(.stop 47 t32644 t32673))
(.left true 255000000000000000000000000
(.stop 63 t32651 t32663)
(.left false 625000000000000000000000000
(.stop 47 t32652 t32663)
(.stop 63 t32653 t32663))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t32647 t32662)
(.right true 412812500000000000000000000
(.stop 47 t32646 t32672)
(.stop 47 t32646 t32673)))
(.left true 255000000000000000000000000
(.stop 95 t32647 t32663)
(.right true 412812500000000000000000000
(.stop 47 t32646 t32674)
(.stop 63 t32646 t32675)))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32644 t32664)
(.stop 63 t32644 t32665))
(.right false 375000000000000000000000000
(.stop 31 t32644 t32666)
(.stop 47 t32644 t32667)))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32645 t32664)
(.right true 795078125000000000000000000
(.stop 63 t32645 t32676)
(.stop 47 t32645 t32677)))
(.right false 375000000000000000000000000
(.stop 31 t32645 t32666)
(.right true 1231953125000000000000000000
(.stop 31 t32645 t32678)
(.stop 31 t32645 t32679))))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t32660 t32680)
(.stop 23 t32660 t32681))
(.right true 2160312500000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t32660 t32682)
(.stop 23 t32660 t32683))
(.stop 23 t32660 t32684)))
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t32644 t32680)
(.stop 31 t32645 t32680))
(.left false 750000000000000000000000000
(.stop 23 t32644 t32681)
(.stop 23 t32645 t32681)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t32644 t32682)
(.stop 23 t32644 t32683))
(.right false 375000000000000000000000000
(.stop 23 t32645 t32682)
(.stop 23 t32645 t32683)))
(.left false 750000000000000000000000000
(.stop 23 t32644 t32684)
(.stop 23 t32645 t32684)))))
(.right false 250000000000000000000000000
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t32660 t32685)
(.stop 15 t32660 t32686))
(.right true 3907812500000000000000000000
(.stop 23 t32687 t32685)
(.stop 23 t32687 t32686)))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t32660 t32688)
(.stop 15 t32660 t32689))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t32644 t32688)
(.stop 23 t32645 t32688))
(.right false 375000000000000000000000000
(.stop 15 t32687 t32690)
(.stop 15 t32687 t32691)))))))
(.right true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32630 t32692)
(.stop 63 t32630 t32693))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32637 t32692)
(.stop 63 t32638 t32692))
(.left false 375000000000000000000000000
(.stop 63 t32637 t32693)
(.left true 255000000000000000000000000
(.stop 63 t32695 t32693)
(.stop 63 t32694 t32693)))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32630 t32696)
(.stop 95 t32630 t32697))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32637 t32696)
(.stop 47 t32638 t32696))
(.left false 375000000000000000000000000
(.stop 63 t32637 t32697)
(.right true 795078125000000000000000000
(.stop 47 t32638 t32698)
(.stop 47 t32638 t32699)))))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t32630 t32700)
(.stop 47 t32632 t32700))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32630 t32701)
(.stop 31 t32630 t32702))
(.right true 1231953125000000000000000000
(.stop 47 t32632 t32701)
(.stop 31 t32632 t32702))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32651 t32703)
(.stop 63 t32651 t32704))
(.left false 625000000000000000000000000
(.stop 63 t32652 t32692)
(.stop 95 t32653 t32692)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32709 t32693)
(.left false 625000000000000000000000000
(.stop 63 t32707 t32693)
(.stop 63 t32708 t32693)))
(.left false 625000000000000000000000000
(.stop 95 t32652 t32693)
(.right true 412812500000000000000000000
(.stop 47 t32653 t32705)
(.stop 63 t32653 t32706)))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32647 t32703)
(.stop 63 t32647 t32704))
(.right true 412812500000000000000000000
(.stop 63 t32646 t32703)
(.left false 875000000000000000000000000
(.stop 63 t32710 t32704)
(.stop 63 t32711 t32704))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32715 t32693)
(.stop 127 t32714 t32693))
(.right true 412812500000000000000000000
(.stop 63 t32646 t32705)
(.left false 875000000000000000000000000
(.stop 95 t32710 t32706)
(.right true 503828125000000000000000000
(.stop 63 t32711 t32712)
(.stop 63 t32711 t32713)))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32716 t32717)
(.stop 47 t32718 t32717))
(.stop 47 t32644 t32719))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32651 t32698)
(.stop 63 t32651 t32699))
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32652 t32698)
(.stop 47 t32653 t32698))
(.stop 95 t32648 t32699))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32644 t32720)
(.stop 31 t32644 t32721))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32716 t32701)
(.stop 47 t32718 t32701))
(.stop 47 t32644 t32702))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t32647 t32717)
(.stop 63 t32646 t32717))
(.left false 875000000000000000000000000
(.stop 47 t32722 t32719)
(.stop 47 t32723 t32719)))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t32647 t32698)
(.stop 95 t32647 t32699))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t32710 t32698)
(.stop 63 t32711 t32698))
(.left false 875000000000000000000000000
(.stop 47 t32710 t32699)
(.stop 63 t32711 t32699)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32645 t32720)
(.stop 31 t32645 t32721))
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t32722 t32701)
(.stop 63 t32723 t32701))
(.stop 63 t32645 t32702)))))))
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t32724 t32725)
(.stop 63 t32726 t32725))
(.left false 125000000000000000000000000
(.stop 63 t32724 t32727)
(.right true 412812500000000000000000000
(.stop 47 t32726 t32728)
(.stop 63 t32726 t32729))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t32731 t32725)
(.stop 63 t32730 t32725))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32731 t32728)
(.stop 95 t32731 t32729))
(.right true 412812500000000000000000000
(.stop 47 t32730 t32728)
(.stop 95 t32730 t32729))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t32695 t32725)
(.stop 95 t32694 t32725))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32695 t32728)
(.stop 95 t32695 t32729))
(.right true 412812500000000000000000000
(.stop 47 t32694 t32728)
(.stop 95 t32694 t32729))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t32630 t32732)
(.left false 125000000000000000000000000
(.stop 47 t32724 t32733)
(.stop 63 t32726 t32733)))
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t32724 t32734)
(.right false 937500000000000000000000000
(.stop 63 t32726 t32735)
(.stop 95 t32726 t32736)))
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32724 t32737)
(.right true 890644531250000000000000000
(.stop 63 t32724 t32738)
(.left false 62500000000000000000000000
(.stop 95 t32739 t32740)
(.right false 968750000000000000000000000
(.stop 63 t32741 t32742)
(.stop 63 t32741 t32743)))))
(.right false 937500000000000000000000000
(.stop 95 t32726 t32737)
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t32744 t32738)
(.stop 63 t32745 t32738))
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32744 t32742)
(.stop 95 t32744 t32743))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32747 t32742)
(.stop 95 t32747 t32743))
(.stop 95 t32746 t32740))))))))
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32637 t32732)
(.right false 812500000000000000000000000
(.stop 47 t32637 t32748)
(.stop 63 t32637 t32749)))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t32695 t32732)
(.stop 63 t32694 t32732))
(.left true 255000000000000000000000000
(.stop 63 t32695 t32733)
(.stop 63 t32694 t32733))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32731 t32735)
(.stop 95 t32731 t32736))
(.left false 312500000000000000000000000
(.stop 95 t32750 t32734)
(.stop 95 t32751 t32734)))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32731 t32737)
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32753 t32738)
(.stop 63 t32752 t32738))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32753 t32742)
(.stop 95 t32753 t32743))
(.left false 312500000000000000000000000
(.stop 95 t32754 t32740)
(.stop 95 t32755 t32740)))))
(.right false 937500000000000000000000000
(.stop 95 t32730 t32737)
(.left false 312500000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t32750 t32738)
(.stop 95 t32750 t32740))
(.right true 890644531250000000000000000
(.stop 63 t32751 t32738)
(.stop 95 t32751 t32740))))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32757 t32734)
(.stop 95 t32756 t32734))
(.right false 937500000000000000000000000
(.stop 63 t32694 t32735)
(.stop 95 t32694 t32736)))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32757 t32737)
(.stop 63 t32756 t32737))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t32757 t32738)
(.right false 968750000000000000000000000
(.stop 63 t32757 t32742)
(.left true 79687500000000000000000000
(.stop 63 t32763 t32743)
(.stop 63 t32762 t32743))))
(.right true 890644531250000000000000000
(.stop 95 t32756 t32738)
(.left false 437500000000000000000000000
(.stop 95 t32760 t32740)
(.stop 95 t32761 t32740)))))
(.right false 937500000000000000000000000
(.stop 95 t32694 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32694 t32738)
(.left false 437500000000000000000000000
(.stop 95 t32758 t32740)
(.stop 95 t32759 t32740)))))))))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32630 t32764)
(.stop 47 t32630 t32765))
(.right false 812500000000000000000000000
(.stop 31 t32630 t32766)
(.stop 47 t32630 t32767)))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 127 t32637 t32768)
(.right false 812500000000000000000000000
(.stop 47 t32638 t32764)
(.stop 63 t32638 t32765)))
(.left false 375000000000000000000000000
(.stop 127 t32637 t32769)
(.right false 812500000000000000000000000
(.stop 31 t32638 t32766)
(.stop 47 t32638 t32767)))))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32724 t32770)
(.right true 1109082031250000000000000000
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32739 t32771)
(.right true 1051059570312500000000000000
(.stop 63 t32739 t32772)
(.right false 984375000000000000000000000
(.stop 63 t32739 t32773)
(.stop 95 t32739 t32774))))
(.right false 968750000000000000000000000
(.stop 63 t32741 t32771)
(.right true 1051059570312500000000000000
(.stop 95 t32741 t32772)
(.left false 93750000000000000000000000
(.stop 95 t32775 t32776)
(.right false 984375000000000000000000000
(.stop 63 t32777 t32773)
(.stop 95 t32777 t32774))))))
(.right false 968750000000000000000000000
(.stop 63 t32724 t32778)
(.left false 62500000000000000000000000
(.right true 1169379882812500000000000000
(.right false 984375000000000000000000000
(.stop 63 t32739 t32779)
(.left false 31250000000000000000000000
(.stop 95 t32780 t32781)
(.stop 95 t32782 t32781)))
(.right false 984375000000000000000000000
(.stop 63 t32739 t32783)
(.right true 1200382080078125000000000000
(.left false 31250000000000000000000000
(.stop 95 t32780 t32784)
(.stop 95 t32782 t32784))
(.stop 95 t32739 t32785))))
(.right true 1169379882812500000000000000
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32775 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32775 t32786)
(.stop 95 t32775 t32787)))
(.right false 984375000000000000000000000
(.stop 63 t32777 t32779)
(.left true 255000000000000000000000000
(.right true 1138946533203125000000000000
(.stop 95 t32789 t32786)
(.stop 95 t32789 t32787))
(.stop 63 t32788 t32781))))
(.right false 984375000000000000000000000
(.stop 63 t32741 t32783)
(.left false 93750000000000000000000000
(.right true 1200382080078125000000000000
(.stop 95 t32775 t32784)
(.stop 95 t32775 t32785))
(.right true 1200382080078125000000000000
(.stop 127 t32777 t32784)
(.stop 95 t32777 t32785)))))))))
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t32726 t32790)
(.stop 47 t32726 t32791))
(.right true 1109082031250000000000000000
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32744 t32771)
(.right true 1051059570312500000000000000
(.left true 255000000000000000000000000
(.stop 95 t32793 t32772)
(.stop 63 t32792 t32772))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32795 t32776)
(.stop 95 t32794 t32776))
(.stop 63 t32792 t32776))))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32747 t32771)
(.right true 1051059570312500000000000000
(.stop 95 t32747 t32772)
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32798 t32773)
(.stop 95 t32798 t32774))
(.stop 63 t32797 t32776))))
(.right false 968750000000000000000000000
(.stop 63 t32746 t32771)
(.stop 95 t32746 t32796))))
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32744 t32778)
(.right true 1169379882812500000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32795 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32795 t32786)
(.stop 95 t32795 t32787)))
(.stop 95 t32794 t32799))
(.stop 63 t32792 t32799))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32795 t32783)
(.right true 1200382080078125000000000000
(.stop 95 t32795 t32784)
(.stop 95 t32795 t32785)))
(.stop 95 t32794 t32800))
(.stop 63 t32792 t32800))))
(.right false 968750000000000000000000000
(.stop 63 t32745 t32778)
(.left true 255000000000000000000000000
(.right true 1169379882812500000000000000
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32798 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32798 t32786)
(.stop 95 t32798 t32787)))
(.stop 95 t32797 t32799))
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32798 t32783)
(.right true 1200382080078125000000000000
(.stop 95 t32798 t32784)
(.stop 95 t32798 t32785)))
(.stop 95 t32797 t32800)))
(.stop 95 t32746 t32801)))))))
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t32724 t32802)
(.right true 1363925781250000000000000000
(.stop 47 t32726 t32803)
(.stop 47 t32726 t32804)))
(.left false 125000000000000000000000000
(.right true 1363925781250000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32724 t32805)
(.right true 1296801757812500000000000000
(.left false 62500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32739 t32806)
(.right true 1264093017578125000000000000
(.stop 95 t32739 t32807)
(.stop 95 t32739 t32808)))
(.right false 984375000000000000000000000
(.stop 63 t32741 t32806)
(.right true 1264093017578125000000000000
(.left false 93750000000000000000000000
(.stop 95 t32775 t32807)
(.stop 95 t32777 t32807))
(.stop 95 t32741 t32808))))
(.left false 62500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32739 t32809)
(.stop 63 t32739 t32810))
(.right false 984375000000000000000000000
(.stop 63 t32741 t32809)
(.stop 95 t32741 t32810)))))
(.right false 968750000000000000000000000
(.stop 47 t32724 t32811)
(.right true 1433325195312500000000000000
(.left false 62500000000000000000000000
(.stop 63 t32739 t32812)
(.stop 63 t32741 t32812))
(.stop 63 t32724 t32813))))
(.right true 1363925781250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t32726 t32805)
(.left false 187500000000000000000000000
(.right true 1296801757812500000000000000
(.left true 255000000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32793 t32806)
(.left true 148750000000000000000000000
(.right true 1264093017578125000000000000
(.stop 95 t32795 t32807)
(.stop 95 t32795 t32808))
(.stop 63 t32794 t32815)))
(.stop 63 t32792 t32814))
(.left true 255000000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32793 t32809)
(.stop 95 t32793 t32810))
(.stop 63 t32792 t32816)))
(.right true 1296801757812500000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32798 t32806)
(.right true 1264093017578125000000000000
(.stop 95 t32798 t32807)
(.stop 95 t32798 t32808)))
(.stop 63 t32797 t32814))
(.stop 63 t32746 t32814))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32798 t32816)
(.stop 63 t32797 t32816))
(.stop 63 t32746 t32816)))))
(.right false 968750000000000000000000000
(.stop 47 t32726 t32811)
(.left false 187500000000000000000000000
(.right true 1433325195312500000000000000
(.stop 63 t32744 t32812)
(.stop 63 t32744 t32813))
(.right true 1433325195312500000000000000
(.left true 255000000000000000000000000
(.stop 63 t32747 t32812)
(.stop 47 t32746 t32812))
(.stop 63 t32745 t32813))))))))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 159 t32637 t32790)
(.stop 95 t32637 t32791))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32753 t32771)
(.right true 1051059570312500000000000000
(.left false 312500000000000000000000000
(.stop 95 t32819 t32772)
(.stop 95 t32820 t32772))
(.left false 312500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t32822 t32776)
(.stop 63 t32821 t32776))
(.left true 79687500000000000000000000
(.stop 95 t32824 t32776)
(.stop 63 t32823 t32776)))))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32754 t32771)
(.stop 95 t32754 t32796))
(.right false 968750000000000000000000000
(.stop 63 t32755 t32771)
(.stop 95 t32755 t32796))))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32753 t32778)
(.right true 1169379882812500000000000000
(.left false 312500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32819 t32779)
(.left true 79687500000000000000000000
(.stop 95 t32822 t32781)
(.stop 63 t32821 t32781)))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32824 t32779)
(.stop 127 t32824 t32781))
(.stop 95 t32823 t32799)))
(.left false 312500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32819 t32783)
(.left true 79687500000000000000000000
(.stop 95 t32822 t32825)
(.stop 63 t32821 t32825)))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32824 t32783)
(.right true 1200382080078125000000000000
(.stop 95 t32824 t32784)
(.stop 95 t32824 t32785)))
(.stop 95 t32823 t32800)))))
(.right false 968750000000000000000000000
(.stop 63 t32752 t32778)
(.left false 312500000000000000000000000
(.stop 95 t32754 t32801)
(.stop 95 t32755 t32801)))))
(.right true 1109082031250000000000000000
(.left false 312500000000000000000000000
(.stop 127 t32750 t32817)
(.stop 95 t32751 t32817))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32750 t32778)
(.stop 95 t32750 t32801))
(.stop 95 t32751 t32818)))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.stop 63 t32695 t32790)
(.stop 63 t32695 t32791))
(.stop 95 t32694 t32770))
(.left true 255000000000000000000000000
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32757 t32771)
(.right true 1051059570312500000000000000
(.left true 79687500000000000000000000
(.stop 95 t32763 t32772)
(.stop 95 t32762 t32772))
(.left true 79687500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t32826 t32776)
(.stop 95 t32827 t32776))
(.stop 95 t32762 t32776))))
(.left false 437500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32760 t32771)
(.stop 95 t32760 t32796))
(.stop 127 t32761 t32817)))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32757 t32778)
(.right true 1169379882812500000000000000
(.left true 79687500000000000000000000
(.left false 437500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32826 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32826 t32786)
(.stop 95 t32826 t32787)))
(.right false 984375000000000000000000000
(.stop 63 t32827 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32827 t32786)
(.stop 95 t32827 t32787))))
(.stop 95 t32762 t32799))
(.left false 437500000000000000000000000
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32826 t32783)
(.right true 1200382080078125000000000000
(.stop 95 t32826 t32784)
(.stop 95 t32826 t32785)))
(.stop 63 t32828 t32800))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32827 t32783)
(.right true 1200382080078125000000000000
(.stop 95 t32827 t32784)
(.stop 95 t32827 t32785)))
(.stop 63 t32829 t32800)))))
(.right false 968750000000000000000000000
(.stop 63 t32756 t32778)
(.left false 437500000000000000000000000
(.stop 95 t32760 t32801)
(.stop 95 t32761 t32801)))))
(.right true 1109082031250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t32758 t32817)
(.stop 95 t32759 t32817))
(.left false 437500000000000000000000000
(.stop 95 t32758 t32818)
(.stop 95 t32759 t32818))))))
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.right true 1363925781250000000000000000
(.stop 63 t32637 t32803)
(.stop 47 t32637 t32804))
(.right true 1363925781250000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t32731 t32805)
(.left true 148750000000000000000000000
(.right true 1296801757812500000000000000
(.left false 312500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32819 t32806)
(.right true 1264093017578125000000000000
(.stop 127 t32819 t32807)
(.stop 95 t32819 t32808)))
(.right false 984375000000000000000000000
(.stop 63 t32820 t32806)
(.left true 79687500000000000000000000
(.stop 95 t32824 t32815)
(.stop 63 t32823 t32815))))
(.left false 312500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32819 t32809)
(.stop 95 t32819 t32810))
(.right false 984375000000000000000000000
(.stop 63 t32820 t32809)
(.stop 95 t32820 t32810))))
(.left false 312500000000000000000000000
(.stop 95 t32754 t32830)
(.stop 95 t32755 t32830))))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32750 t32805)
(.stop 63 t32750 t32830))
(.stop 95 t32751 t32831)))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32731 t32811)
(.right true 1433325195312500000000000000
(.left true 148750000000000000000000000
(.stop 95 t32753 t32812)
(.stop 63 t32752 t32812))
(.stop 95 t32731 t32813)))
(.stop 95 t32730 t32832))))
(.right false 937500000000000000000000000
(.right true 1363925781250000000000000000
(.left true 255000000000000000000000000
(.stop 63 t32695 t32803)
(.stop 47 t32694 t32803))
(.stop 63 t32638 t32804))
(.right true 1363925781250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32757 t32805)
(.right true 1296801757812500000000000000
(.left false 437500000000000000000000000
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32826 t32806)
(.right true 1264093017578125000000000000
(.stop 95 t32826 t32807)
(.stop 95 t32826 t32808)))
(.stop 63 t32828 t32814))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32827 t32806)
(.right true 1264093017578125000000000000
(.stop 95 t32827 t32807)
(.stop 95 t32827 t32808)))
(.stop 63 t32829 t32814)))
(.left false 437500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t32826 t32816)
(.stop 63 t32828 t32816))
(.left true 79687500000000000000000000
(.stop 95 t32827 t32816)
(.stop 63 t32829 t32816)))))
(.right false 968750000000000000000000000
(.stop 63 t32756 t32805)
(.right true 1296801757812500000000000000
(.stop 95 t32756 t32814)
(.stop 63 t32756 t32816))))
(.left false 437500000000000000000000000
(.stop 95 t32758 t32831)
(.stop 95 t32759 t32831)))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32695 t32811)
(.left true 148750000000000000000000000
(.right true 1433325195312500000000000000
(.stop 95 t32757 t32812)
(.stop 63 t32757 t32813))
(.stop 63 t32756 t32833)))
(.stop 63 t32694 t32832))))))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32709 t32725)
(.left false 625000000000000000000000000
(.stop 63 t32707 t32725)
(.stop 95 t32708 t32725)))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32709 t32728)
(.stop 95 t32709 t32729))
(.left false 625000000000000000000000000
(.stop 95 t32707 t32727)
(.stop 95 t32708 t32727))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32652 t32834)
(.stop 95 t32652 t32835))
(.right true 412812500000000000000000000
(.stop 47 t32653 t32834)
(.stop 95 t32653 t32835)))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32652 t32728)
(.right true 503828125000000000000000000
(.stop 63 t32652 t32836)
(.stop 63 t32652 t32837)))
(.right true 412812500000000000000000000
(.stop 63 t32653 t32728)
(.right true 503828125000000000000000000
(.stop 63 t32653 t32836)
(.stop 95 t32653 t32837))))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32715 t32725)
(.right true 412812500000000000000000000
(.stop 63 t32714 t32834)
(.stop 95 t32714 t32835)))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32715 t32728)
(.stop 95 t32715 t32729))
(.right true 412812500000000000000000000
(.stop 63 t32714 t32728)
(.left false 875000000000000000000000000
(.stop 95 t32844 t32729)
(.stop 95 t32845 t32729)))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32646 t32834)
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t32710 t32838)
(.stop 63 t32710 t32839))
(.right true 503828125000000000000000000
(.stop 63 t32711 t32838)
(.stop 95 t32711 t32839))))
(.right true 412812500000000000000000000
(.stop 95 t32646 t32728)
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t32841 t32729)
(.stop 95 t32840 t32729))
(.left true 318750000000000000000000000
(.stop 95 t32843 t32729)
(.stop 95 t32842 t32729)))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t32846 t32732)
(.stop 95 t32847 t32732))
(.left false 625000000000000000000000000
(.stop 95 t32846 t32733)
(.right false 812500000000000000000000000
(.stop 47 t32847 t32748)
(.stop 63 t32847 t32749))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32652 t32732)
(.stop 95 t32652 t32733))
(.right true 795078125000000000000000000
(.stop 95 t32653 t32732)
(.stop 95 t32653 t32733))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32852 t32734)
(.stop 95 t32707 t32734))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32853 t32735)
(.stop 63 t32853 t32736))
(.stop 95 t32708 t32734)))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32852 t32737)
(.stop 95 t32707 t32737))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t32852 t32738)
(.right false 968750000000000000000000000
(.stop 63 t32852 t32742)
(.left true 79687500000000000000000000
(.stop 95 t32855 t32743)
(.stop 63 t32854 t32743))))
(.right true 890644531250000000000000000
(.stop 95 t32707 t32738)
(.stop 95 t32707 t32740))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32853 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32853 t32738)
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32857 t32742)
(.stop 95 t32857 t32743))
(.stop 95 t32856 t32740))))
(.right false 937500000000000000000000000
(.stop 95 t32708 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32708 t32738)
(.stop 95 t32708 t32740))))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32652 t32735)
(.stop 95 t32652 t32736))
(.right false 937500000000000000000000000
(.stop 95 t32652 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32652 t32738)
(.left false 562500000000000000000000000
(.stop 95 t32848 t32740)
(.stop 95 t32849 t32740)))))
(.right true 795078125000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t32851 t32734)
(.stop 127 t32850 t32734))
(.right false 937500000000000000000000000
(.stop 95 t32653 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32653 t32738)
(.stop 159 t32653 t32740)))))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t32846 t32768)
(.stop 95 t32652 t32768))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32847 t32764)
(.stop 63 t32847 t32765))
(.stop 95 t32653 t32768)))
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32716 t32766)
(.stop 47 t32716 t32767))
(.right false 812500000000000000000000000
(.stop 47 t32718 t32766)
(.stop 63 t32718 t32767))))
(.right true 1231953125000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.right true 1109082031250000000000000000
(.stop 95 t32846 t32790)
(.stop 63 t32846 t32791))
(.right true 1109082031250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32852 t32771)
(.left true 79687500000000000000000000
(.right true 1051059570312500000000000000
(.stop 95 t32855 t32772)
(.left false 562500000000000000000000000
(.stop 95 t32858 t32776)
(.stop 95 t32859 t32776)))
(.stop 95 t32854 t32796)))
(.right false 968750000000000000000000000
(.stop 63 t32707 t32771)
(.stop 95 t32707 t32796)))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32852 t32778)
(.right true 1169379882812500000000000000
(.left true 79687500000000000000000000
(.left false 562500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32858 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32858 t32786)
(.stop 95 t32858 t32787)))
(.right false 984375000000000000000000000
(.stop 63 t32859 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32859 t32786)
(.stop 95 t32859 t32787))))
(.stop 95 t32854 t32799))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32855 t32783)
(.left false 562500000000000000000000000
(.right true 1200382080078125000000000000
(.stop 95 t32858 t32784)
(.stop 95 t32858 t32785))
(.right true 1200382080078125000000000000
(.stop 95 t32859 t32784)
(.stop 95 t32859 t32785))))
(.stop 95 t32854 t32800))))
(.right false 968750000000000000000000000
(.stop 63 t32707 t32778)
(.stop 95 t32707 t32801)))))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32853 t32770)
(.stop 63 t32708 t32770))
(.left true 148750000000000000000000000
(.right true 1109082031250000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32853 t32771)
(.left true 79687500000000000000000000
(.right true 1051059570312500000000000000
(.stop 95 t32857 t32772)
(.left false 687500000000000000000000000
(.stop 95 t32860 t32776)
(.right false 984375000000000000000000000
(.stop 63 t32861 t32773)
(.stop 95 t32861 t32774))))
(.stop 95 t32856 t32796)))
(.right false 968750000000000000000000000
(.stop 63 t32853 t32778)
(.right true 1169379882812500000000000000
(.left true 79687500000000000000000000
(.left false 687500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32860 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32860 t32786)
(.stop 95 t32860 t32787)))
(.right false 984375000000000000000000000
(.stop 63 t32861 t32779)
(.right true 1138946533203125000000000000
(.stop 95 t32861 t32786)
(.stop 95 t32861 t32787))))
(.stop 95 t32856 t32799))
(.left true 79687500000000000000000000
(.left false 687500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32860 t32783)
(.right true 1200382080078125000000000000
(.stop 95 t32860 t32784)
(.stop 95 t32860 t32785)))
(.right false 984375000000000000000000000
(.stop 63 t32861 t32783)
(.right true 1200382080078125000000000000
(.stop 95 t32861 t32784)
(.stop 95 t32861 t32785))))
(.stop 63 t32856 t32800)))))
(.right true 1109082031250000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32708 t32771)
(.stop 95 t32708 t32796))
(.right false 968750000000000000000000000
(.stop 63 t32708 t32778)
(.stop 95 t32708 t32801))))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32652 t32770)
(.right true 1109082031250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t32848 t32817)
(.stop 95 t32849 t32817))
(.left false 562500000000000000000000000
(.stop 95 t32848 t32818)
(.stop 95 t32849 t32818))))
(.right false 937500000000000000000000000
(.stop 95 t32653 t32770)
(.right true 1109082031250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t32851 t32817)
(.stop 95 t32850 t32817))
(.stop 127 t32653 t32818)))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1363925781250000000000000000
(.stop 63 t32846 t32803)
(.stop 47 t32846 t32804))
(.stop 63 t32652 t32802))
(.left true 255000000000000000000000000
(.right true 1363925781250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32852 t32805)
(.right true 1296801757812500000000000000
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32855 t32806)
(.left false 562500000000000000000000000
(.right true 1264093017578125000000000000
(.stop 95 t32858 t32807)
(.stop 95 t32858 t32808))
(.right true 1264093017578125000000000000
(.stop 95 t32859 t32807)
(.stop 95 t32859 t32808))))
(.stop 63 t32854 t32814))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32855 t32809)
(.stop 95 t32855 t32810))
(.stop 63 t32854 t32816))))
(.right false 968750000000000000000000000
(.stop 63 t32707 t32805)
(.stop 95 t32707 t32830)))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32852 t32811)
(.right true 1433325195312500000000000000
(.left true 79687500000000000000000000
(.stop 63 t32855 t32812)
(.stop 63 t32854 t32812))
(.stop 63 t32852 t32813)))
(.stop 63 t32707 t32832)))
(.right true 1363925781250000000000000000
(.stop 95 t32652 t32831)
(.stop 63 t32652 t32832))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 1363925781250000000000000000
(.stop 63 t32847 t32803)
(.stop 63 t32847 t32804))
(.stop 63 t32653 t32802))
(.left true 255000000000000000000000000
(.right true 1363925781250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32853 t32805)
(.right true 1296801757812500000000000000
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32857 t32806)
(.left false 687500000000000000000000000
(.right true 1264093017578125000000000000
(.stop 95 t32860 t32807)
(.stop 95 t32860 t32808))
(.right true 1264093017578125000000000000
(.stop 95 t32861 t32807)
(.stop 95 t32861 t32808))))
(.stop 63 t32856 t32814))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32857 t32809)
(.stop 95 t32857 t32810))
(.stop 63 t32856 t32816))))
(.stop 95 t32708 t32831))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32853 t32811)
(.right true 1433325195312500000000000000
(.left true 79687500000000000000000000
(.stop 63 t32857 t32812)
(.stop 63 t32856 t32812))
(.stop 63 t32853 t32813)))
(.stop 63 t32708 t32832)))
(.right true 1363925781250000000000000000
(.stop 95 t32653 t32831)
(.stop 63 t32653 t32832))))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32715 t32732)
(.stop 127 t32714 t32732))
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32862 t32733)
(.stop 63 t32844 t32733))
(.left true 148750000000000000000000000
(.stop 63 t32863 t32733)
(.stop 95 t32845 t32733))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t32710 t32732)
(.left true 318750000000000000000000000
(.stop 95 t32843 t32732)
(.stop 95 t32842 t32732)))
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t32710 t32748)
(.stop 63 t32710 t32749))
(.right false 812500000000000000000000000
(.stop 63 t32711 t32748)
(.stop 95 t32711 t32749)))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left true 148750000000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32862 t32735)
(.stop 63 t32862 t32736))
(.right false 937500000000000000000000000
(.stop 63 t32863 t32735)
(.stop 95 t32863 t32736)))
(.left false 875000000000000000000000000
(.stop 95 t32844 t32734)
(.stop 95 t32845 t32734)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t32862 t32737)
(.stop 95 t32863 t32737))
(.left false 875000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t32862 t32738)
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32868 t32742)
(.stop 95 t32868 t32743))
(.stop 95 t32867 t32740)))
(.right true 890644531250000000000000000
(.stop 95 t32863 t32738)
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32870 t32742)
(.stop 95 t32870 t32743))
(.stop 95 t32869 t32740)))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32844 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32844 t32738)
(.stop 95 t32844 t32740)))
(.right false 937500000000000000000000000
(.stop 95 t32845 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32845 t32738)
(.stop 95 t32845 t32740))))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t32841 t32734)
(.stop 127 t32840 t32734))
(.left true 318750000000000000000000000
(.stop 127 t32843 t32734)
(.stop 127 t32842 t32734)))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t32710 t32864)
(.stop 95 t32710 t32865))
(.right true 890644531250000000000000000
(.stop 95 t32710 t32738)
(.stop 127 t32710 t32740)))
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t32711 t32864)
(.stop 95 t32711 t32865))
(.left true 318750000000000000000000000
(.stop 127 t32843 t32866)
(.stop 127 t32842 t32866)))))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32871 t32764)
(.stop 63 t32871 t32765))
(.right false 812500000000000000000000000
(.stop 47 t32872 t32764)
(.stop 63 t32872 t32765)))
(.left false 875000000000000000000000000
(.stop 95 t32710 t32768)
(.right false 812500000000000000000000000
(.stop 47 t32711 t32764)
(.stop 63 t32711 t32765))))
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32722 t32766)
(.left true 255000000000000000000000000
(.stop 47 t32871 t32767)
(.stop 47 t32710 t32767)))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32872 t32766)
(.stop 63 t32872 t32767))
(.stop 63 t32711 t32769))))
(.right true 1231953125000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32862 t32770)
(.stop 63 t32844 t32770))
(.left true 148750000000000000000000000
(.right true 1109082031250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32868 t32771)
(.right true 1051059570312500000000000000
(.stop 95 t32868 t32772)
(.left false 812500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32873 t32773)
(.stop 95 t32873 t32774))
(.left true 41171875000000000000000000
(.stop 95 t32875 t32776)
(.stop 63 t32874 t32776)))))
(.right false 968750000000000000000000000
(.stop 63 t32867 t32771)
(.stop 95 t32867 t32796)))
(.right false 968750000000000000000000000
(.stop 63 t32862 t32778)
(.left true 79687500000000000000000000
(.right true 1169379882812500000000000000
(.left false 812500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32873 t32779)
(.left true 41171875000000000000000000
(.stop 95 t32877 t32781)
(.stop 63 t32876 t32781)))
(.right false 984375000000000000000000000
(.stop 63 t32878 t32779)
(.left true 41171875000000000000000000
(.stop 95 t32875 t32781)
(.stop 63 t32874 t32781))))
(.left false 812500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32873 t32783)
(.right true 1200382080078125000000000000
(.left true 41171875000000000000000000
(.stop 95 t32877 t32784)
(.stop 63 t32876 t32784))
(.left true 41171875000000000000000000
(.stop 95 t32877 t32785)
(.stop 63 t32876 t32785))))
(.right false 984375000000000000000000000
(.stop 63 t32878 t32783)
(.left true 41171875000000000000000000
(.stop 95 t32875 t32825)
(.stop 63 t32874 t32825)))))
(.stop 95 t32867 t32801))))
(.right true 1109082031250000000000000000
(.stop 95 t32844 t32817)
(.stop 95 t32844 t32818))))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t32863 t32770)
(.stop 63 t32845 t32770))
(.left true 148750000000000000000000000
(.right true 1109082031250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32870 t32771)
(.right true 1051059570312500000000000000
(.stop 95 t32870 t32772)
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t32880 t32776)
(.stop 63 t32879 t32776))
(.left true 41171875000000000000000000
(.stop 95 t32882 t32776)
(.stop 63 t32881 t32776)))))
(.stop 95 t32869 t32817))
(.right false 968750000000000000000000000
(.stop 95 t32863 t32778)
(.left true 79687500000000000000000000
(.right true 1169379882812500000000000000
(.left false 937500000000000000000000000
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32880 t32779)
(.stop 95 t32880 t32781))
(.stop 63 t32879 t32799))
(.left true 41171875000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32882 t32779)
(.stop 95 t32882 t32781))
(.stop 63 t32881 t32799)))
(.left false 937500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32883 t32783)
(.left true 41171875000000000000000000
(.stop 95 t32880 t32825)
(.stop 63 t32879 t32825)))
(.right false 984375000000000000000000000
(.stop 63 t32884 t32783)
(.left true 41171875000000000000000000
(.stop 95 t32882 t32825)
(.stop 63 t32881 t32825)))))
(.stop 95 t32869 t32801))))
(.right true 1109082031250000000000000000
(.stop 95 t32845 t32817)
(.stop 95 t32845 t32818)))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32710 t32770)
(.right true 1109082031250000000000000000
(.stop 127 t32710 t32817)
(.stop 95 t32710 t32818)))
(.right false 937500000000000000000000000
(.stop 95 t32711 t32770)
(.right true 1109082031250000000000000000
(.stop 127 t32711 t32817)
(.stop 95 t32711 t32818)))))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left false 875000000000000000000000000
(.right true 1363925781250000000000000000
(.stop 95 t32871 t32803)
(.stop 63 t32871 t32804))
(.right true 1363925781250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t32863 t32803)
(.stop 47 t32845 t32803))
(.stop 63 t32872 t32804)))
(.left false 875000000000000000000000000
(.right true 1363925781250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32862 t32805)
(.right true 1296801757812500000000000000
(.left true 79687500000000000000000000
(.left false 812500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32873 t32806)
(.right true 1264093017578125000000000000
(.stop 95 t32873 t32807)
(.stop 95 t32873 t32808)))
(.right false 984375000000000000000000000
(.stop 63 t32878 t32806)
(.right true 1264093017578125000000000000
(.stop 95 t32878 t32807)
(.stop 95 t32878 t32808))))
(.stop 63 t32867 t32814))
(.left true 79687500000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32868 t32809)
(.left false 812500000000000000000000000
(.stop 95 t32873 t32810)
(.stop 95 t32878 t32810)))
(.stop 63 t32867 t32816))))
(.stop 95 t32844 t32831))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32862 t32811)
(.right true 1433325195312500000000000000
(.left true 79687500000000000000000000
(.stop 63 t32868 t32812)
(.stop 63 t32867 t32812))
(.stop 63 t32862 t32813)))
(.stop 63 t32844 t32832)))
(.right true 1363925781250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32863 t32805)
(.left true 79687500000000000000000000
(.right true 1296801757812500000000000000
(.left false 937500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32883 t32806)
(.right true 1264093017578125000000000000
(.stop 95 t32883 t32807)
(.stop 95 t32883 t32808)))
(.right false 984375000000000000000000000
(.stop 63 t32884 t32806)
(.left true 41171875000000000000000000
(.stop 95 t32882 t32815)
(.stop 63 t32881 t32815))))
(.left false 937500000000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t32883 t32809)
(.stop 95 t32883 t32810))
(.right false 984375000000000000000000000
(.stop 63 t32884 t32809)
(.stop 95 t32884 t32810))))
(.stop 63 t32869 t32830)))
(.stop 95 t32845 t32831))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t32863 t32811)
(.right true 1433325195312500000000000000
(.left true 79687500000000000000000000
(.stop 95 t32870 t32812)
(.stop 47 t32869 t32812))
(.stop 95 t32863 t32813)))
(.stop 63 t32845 t32832)))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32710 t32802)
(.right true 1363925781250000000000000000
(.stop 95 t32710 t32831)
(.stop 63 t32710 t32832)))
(.right false 937500000000000000000000000
(.stop 63 t32711 t32802)
(.right true 1363925781250000000000000000
(.stop 63 t32711 t32831)
(.stop 47 t32711 t32832))))))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t32660 t32885)
(.right true 1814453125000000000000000000
(.stop 47 t32660 t32886)
(.stop 31 t32660 t32887)))
(.right false 625000000000000000000000000
(.stop 23 t32660 t32888)
(.stop 31 t32660 t32889)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t32644 t32885)
(.right true 1814453125000000000000000000
(.stop 31 t32644 t32886)
(.stop 23 t32644 t32887)))
(.right false 625000000000000000000000000
(.stop 31 t32645 t32885)
(.right true 1814453125000000000000000000
(.stop 31 t32645 t32886)
(.stop 23 t32645 t32887))))
(.right false 625000000000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t32644 t32888)
(.stop 23 t32645 t32888))
(.left false 750000000000000000000000000
(.stop 23 t32644 t32889)
(.stop 31 t32645 t32889)))))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t32660 t32890)
(.stop 23 t32660 t32891))
(.right false 625000000000000000000000000
(.stop 15 t32660 t32892)
(.stop 15 t32660 t32893)))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t32644 t32890)
(.stop 15 t32645 t32890))
(.left false 750000000000000000000000000
(.stop 23 t32644 t32891)
(.stop 23 t32645 t32891)))
(.right false 625000000000000000000000000
(.stop 15 t32687 t32892)
(.left false 750000000000000000000000000
(.stop 15 t32644 t32893)
(.stop 15 t32645 t32893))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 875000000000000000000000000
(.right true 1814453125000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t32630 t32894)
(.right false 812500000000000000000000000
(.stop 31 t32632 t32895)
(.stop 47 t32632 t32896)))
(.left false 250000000000000000000000000
(.stop 31 t32630 t32897)
(.stop 31 t32632 t32897)))
(.left false 250000000000000000000000000
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32630 t32898)
(.right true 1655175781250000000000000000
(.left false 125000000000000000000000000
(.stop 95 t32724 t32899)
(.right false 968750000000000000000000000
(.stop 47 t32726 t32900)
(.stop 63 t32726 t32901)))
(.stop 63 t32630 t32902)))
(.right false 937500000000000000000000000
(.stop 31 t32630 t32903)
(.stop 63 t32630 t32904)))
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32637 t32898)
(.stop 63 t32638 t32898))
(.left false 375000000000000000000000000
(.right true 1655175781250000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32637 t32900)
(.left true 255000000000000000000000000
(.stop 63 t32731 t32901)
(.stop 47 t32730 t32901)))
(.stop 47 t32637 t32902))
(.right true 1655175781250000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32695 t32900)
(.stop 95 t32695 t32901))
(.stop 47 t32694 t32899))
(.stop 63 t32638 t32902))))
(.right false 937500000000000000000000000
(.stop 31 t32632 t32903)
(.right true 1982832031250000000000000000
(.stop 47 t32632 t32905)
(.stop 31 t32632 t32906))))))
(.right false 875000000000000000000000000
(.right true 2542578125000000000000000000
(.stop 31 t32660 t32907)
(.stop 23 t32660 t32908))
(.right true 2542578125000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t32630 t32909)
(.right false 937500000000000000000000000
(.stop 23 t32632 t32910)
(.stop 31 t32632 t32911)))
(.right false 937500000000000000000000000
(.stop 23 t32660 t32912)
(.stop 23 t32660 t32913)))))
(.right true 2160312500000000000000000000
(.right false 875000000000000000000000000
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.right false 812500000000000000000000000
(.stop 31 t32644 t32895)
(.stop 63 t32644 t32896))
(.stop 47 t32644 t32897))
(.right true 1814453125000000000000000000
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 31 t32722 t32895)
(.stop 47 t32722 t32896))
(.right false 812500000000000000000000000
(.stop 31 t32723 t32895)
(.stop 47 t32723 t32896)))
(.right false 812500000000000000000000000
(.stop 31 t32645 t32914)
(.stop 47 t32645 t32915))))
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.left false 625000000000000000000000000
(.right true 1655175781250000000000000000
(.stop 47 t32716 t32916)
(.stop 47 t32716 t32917))
(.right true 1655175781250000000000000000
(.stop 47 t32718 t32916)
(.stop 47 t32718 t32917)))
(.left false 625000000000000000000000000
(.right true 1655175781250000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32846 t32900)
(.left true 148750000000000000000000000
(.stop 63 t32852 t32901)
(.stop 47 t32707 t32901)))
(.stop 47 t32652 t32899))
(.stop 191 t32716 t32902))
(.right true 1655175781250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32853 t32900)
(.stop 63 t32853 t32901))
(.stop 47 t32708 t32899))
(.stop 47 t32653 t32899))
(.left true 255000000000000000000000000
(.stop 63 t32847 t32902)
(.stop 31 t32653 t32902)))))
(.right false 937500000000000000000000000
(.stop 47 t32644 t32903)
(.left false 625000000000000000000000000
(.right true 1982832031250000000000000000
(.stop 47 t32716 t32905)
(.stop 31 t32716 t32906))
(.right true 1982832031250000000000000000
(.stop 47 t32718 t32905)
(.stop 31 t32718 t32906)))))
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.left false 875000000000000000000000000
(.right true 1655175781250000000000000000
(.stop 63 t32722 t32916)
(.stop 47 t32722 t32917))
(.left true 255000000000000000000000000
(.stop 95 t32872 t32898)
(.stop 47 t32711 t32898)))
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 1655175781250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32862 t32900)
(.stop 63 t32862 t32901))
(.stop 47 t32844 t32899))
(.stop 63 t32871 t32902))
(.stop 47 t32710 t32918))
(.left true 255000000000000000000000000
(.right true 1655175781250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t32863 t32900)
(.stop 63 t32863 t32901))
(.stop 47 t32845 t32899))
(.stop 95 t32872 t32902))
(.stop 47 t32711 t32918))))
(.right false 937500000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t32722 t32903)
(.stop 47 t32723 t32903))
(.left false 875000000000000000000000000
(.right true 1982832031250000000000000000
(.stop 47 t32722 t32905)
(.stop 31 t32722 t32906))
(.right true 1982832031250000000000000000
(.stop 63 t32723 t32905)
(.stop 31 t32723 t32906)))))))
(.right false 875000000000000000000000000
(.left false 750000000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t32644 t32907)
(.stop 23 t32644 t32908))
(.right true 2542578125000000000000000000
(.stop 31 t32645 t32907)
(.stop 23 t32645 t32908)))
(.left false 750000000000000000000000000
(.right true 2542578125000000000000000000
(.right false 937500000000000000000000000
(.stop 23 t32644 t32910)
(.stop 31 t32644 t32911))
(.stop 31 t32644 t32919))
(.right true 2542578125000000000000000000
(.right false 937500000000000000000000000
(.stop 31 t32645 t32910)
(.stop 63 t32645 t32911))
(.stop 47 t32645 t32919))))))
(.right true 3907812500000000000000000000
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t32660 t32920)
(.stop 15 t32660 t32921))
(.right true 3416328125000000000000000000
(.stop 23 t32660 t32922)
(.stop 23 t32660 t32923)))
(.right false 875000000000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t32644 t32924)
(.right true 3416328125000000000000000000
(.stop 23 t32645 t32920)
(.stop 15 t32645 t32921)))
(.left false 750000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t32644 t32922)
(.stop 23 t32644 t32923))
(.right true 3416328125000000000000000000
(.stop 23 t32645 t32922)
(.stop 23 t32645 t32923)))))
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.stop 23 t32660 t32925)
(.right true 4435703125000000000000000000
(.stop 15 t32660 t32926)
(.stop 15 t32660 t32927)))
(.right false 875000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 23 t32687 t32928)
(.stop 15 t32687 t32929))
(.right true 4435703125000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t32644 t32926)
(.stop 15 t32645 t32926))
(.left false 750000000000000000000000000
(.stop 15 t32644 t32927)
(.stop 15 t32645 t32927))))))))))

theorem tree10_ok : Route.test 92 359 57646148583545 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t32930 t32631)
(.left false 125000000000000000000000000
(.stop 47 t32931 t32633)
(.stop 47 t32932 t32633)))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t32933 t32631)
(.stop 47 t32933 t32633))
(.right false 250000000000000000000000000
(.stop 31 t32934 t32631)
(.stop 47 t32934 t32633))))
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32935 t32631)
(.stop 47 t32936 t32631))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32935 t32634)
(.stop 47 t32935 t32635))
(.right false 375000000000000000000000000
(.stop 47 t32936 t32634)
(.stop 47 t32936 t32635))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t32937 t32631)
(.stop 47 t32938 t32631))
(.left false 375000000000000000000000000
(.stop 47 t32937 t32633)
(.right false 375000000000000000000000000
(.stop 47 t32938 t32634)
(.stop 47 t32938 t32635))))
(.left false 375000000000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t32939 t32631)
(.stop 31 t32939 t32633))
(.right false 250000000000000000000000000
(.stop 31 t32940 t32631)
(.stop 47 t32940 t32633))))))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32931 t32941)
(.stop 47 t32931 t32942))
(.right false 625000000000000000000000000
(.stop 47 t32932 t32941)
(.stop 47 t32932 t32942)))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t32931 t32643)
(.stop 95 t32931 t32642))
(.left true 412812500000000000000000000
(.stop 63 t32943 t32641)
(.right true 255000000000000000000000000
(.stop 47 t32944 t32643)
(.stop 63 t32944 t32642)))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t32945 t32636)
(.stop 47 t32946 t32636))
(.left false 125000000000000000000000000
(.stop 31 t32947 t32636)
(.stop 31 t32948 t32636)))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32945 t32949)
(.stop 47 t32945 t32950))
(.left true 795078125000000000000000000
(.stop 47 t32951 t32641)
(.stop 47 t32952 t32641)))
(.left false 125000000000000000000000000
(.stop 47 t32947 t32641)
(.left true 1231953125000000000000000000
(.stop 47 t32953 t32641)
(.stop 31 t32954 t32641))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t32935 t32640)
(.right false 625000000000000000000000000
(.stop 47 t32935 t32649)
(.stop 63 t32935 t32650)))
(.right true 255000000000000000000000000
(.stop 95 t32936 t32640)
(.right false 625000000000000000000000000
(.stop 63 t32936 t32649)
(.stop 63 t32936 t32650))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t32935 t32643)
(.left true 412812500000000000000000000
(.stop 47 t32955 t32642)
(.right false 875000000000000000000000000
(.stop 47 t32956 t32957)
(.stop 63 t32956 t32958))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32959 t32643)
(.stop 63 t32960 t32643))
(.left true 412812500000000000000000000
(.stop 63 t32959 t32642)
(.right false 875000000000000000000000000
(.stop 63 t32960 t32957)
(.stop 63 t32960 t32958))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32961 t32636)
(.stop 47 t32962 t32636))
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32963 t32941)
(.stop 47 t32963 t32942))
(.stop 47 t32964 t32636)))
(.left false 375000000000000000000000000
(.stop 47 t32939 t32636)
(.left true 1231953125000000000000000000
(.stop 47 t32965 t32636)
(.stop 31 t32966 t32636))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32961 t32949)
(.stop 47 t32961 t32950))
(.right false 875000000000000000000000000
(.stop 47 t32962 t32949)
(.stop 47 t32962 t32950)))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t32963 t32643)
(.stop 127 t32963 t32642))
(.right false 875000000000000000000000000
(.stop 47 t32964 t32949)
(.stop 47 t32964 t32950))))
(.left false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32967 t32641)
(.stop 31 t32968 t32641))
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32965 t32949)
(.stop 47 t32965 t32950))
(.stop 47 t32966 t32641))))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 47 t32969 t32970)
(.stop 23 t32971 t32970))
(.left true 2160312500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t32972 t32970)
(.stop 47 t32973 t32970))
(.left false 375000000000000000000000000
(.stop 23 t32974 t32970)
(.stop 23 t32975 t32970))))
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 31 t32969 t32636)
(.left false 125000000000000000000000000
(.stop 31 t32976 t32641)
(.stop 31 t32977 t32641)))
(.right false 750000000000000000000000000
(.stop 23 t32971 t32636)
(.stop 23 t32971 t32641)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t32972 t32636)
(.stop 31 t32973 t32636))
(.left false 375000000000000000000000000
(.stop 31 t32972 t32641)
(.left true 1814453125000000000000000000
(.stop 31 t32978 t32641)
(.stop 23 t32979 t32641))))
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32974 t32636)
(.stop 23 t32975 t32636))
(.left false 375000000000000000000000000
(.stop 23 t32974 t32641)
(.stop 23 t32975 t32641))))))
(.left false 250000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t32980 t32970)
(.stop 23 t32981 t32970))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t32980 t32636)
(.stop 23 t32980 t32641))
(.right false 750000000000000000000000000
(.stop 23 t32981 t32636)
(.stop 23 t32981 t32641))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32982 t32970)
(.stop 23 t32983 t32970))
(.left false 375000000000000000000000000
(.stop 15 t32984 t32970)
(.stop 15 t32985 t32970)))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32982 t32636)
(.stop 23 t32983 t32636))
(.left false 375000000000000000000000000
(.stop 23 t32982 t32641)
(.stop 23 t32983 t32641)))
(.left false 375000000000000000000000000
(.stop 23 t32984 t32986)
(.stop 23 t32985 t32986)))))))
(.left true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32987 t32631)
(.stop 47 t32988 t32631))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32987 t32634)
(.stop 63 t32987 t32635))
(.right false 375000000000000000000000000
(.stop 47 t32988 t32634)
(.right true 255000000000000000000000000
(.stop 47 t32988 t32990)
(.stop 63 t32988 t32989)))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32991 t32631)
(.left true 795078125000000000000000000
(.stop 47 t32992 t32631)
(.stop 47 t32993 t32631)))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32991 t32634)
(.stop 63 t32991 t32635))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32992 t32634)
(.stop 47 t32993 t32634))
(.left true 795078125000000000000000000
(.stop 47 t32992 t32635)
(.stop 47 t32993 t32635)))))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t32994 t32631)
(.left true 1231953125000000000000000000
(.stop 47 t32995 t32633)
(.stop 31 t32996 t32633)))
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32997 t32631)
(.stop 47 t32998 t32631))
(.left true 1231953125000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32997 t32634)
(.stop 47 t32997 t32635))
(.stop 47 t32998 t32633))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32987 t33001)
(.stop 63 t32987 t33002))
(.right false 625000000000000000000000000
(.stop 63 t32987 t32649)
(.left true 412812500000000000000000000
(.stop 47 t32999 t32650)
(.stop 63 t33000 t32650))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t32988 t33006)
(.stop 63 t32988 t33005))
(.right false 625000000000000000000000000
(.stop 63 t32988 t32649)
(.left true 412812500000000000000000000
(.stop 47 t33003 t32650)
(.stop 63 t33004 t32650)))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t32987 t33008)
(.stop 63 t32987 t33007))
(.left true 412812500000000000000000000
(.stop 63 t32999 t32642)
(.right false 875000000000000000000000000
(.stop 63 t33000 t32957)
(.stop 95 t33000 t32958))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t32988 t33008)
(.stop 95 t32988 t33007))
(.left true 412812500000000000000000000
(.stop 63 t33003 t32642)
(.right false 875000000000000000000000000
(.stop 63 t33004 t32957)
(.left true 503828125000000000000000000
(.stop 63 t33009 t32958)
(.stop 63 t33010 t32958)))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t33011 t32640)
(.stop 63 t33011 t32639))
(.right false 625000000000000000000000000
(.stop 47 t33012 t32941)
(.stop 47 t33012 t32942)))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32992 t32640)
(.stop 95 t32993 t32640))
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32992 t32649)
(.stop 63 t32992 t32650))
(.right false 625000000000000000000000000
(.stop 47 t32993 t32649)
(.stop 63 t32993 t32650)))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32995 t32941)
(.stop 47 t32995 t32942))
(.stop 47 t32996 t32636))
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32997 t32941)
(.stop 63 t32997 t32942))
(.right false 625000000000000000000000000
(.stop 47 t32998 t32941)
(.stop 47 t32998 t32942)))))
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t33011 t32643)
(.stop 63 t33012 t32643))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t33011 t32957)
(.stop 63 t33011 t32958))
(.right false 875000000000000000000000000
(.stop 47 t33012 t32957)
(.stop 63 t33012 t32958))))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32992 t32643)
(.right false 875000000000000000000000000
(.stop 47 t32993 t33013)
(.stop 63 t32993 t33014)))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t32992 t32957)
(.stop 63 t32992 t32958))
(.right false 875000000000000000000000000
(.stop 63 t32993 t32957)
(.stop 63 t32993 t32958)))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32995 t32949)
(.left false 562500000000000000000000000
(.stop 47 t33015 t32950)
(.stop 47 t33016 t32950)))
(.right false 875000000000000000000000000
(.stop 47 t32996 t32949)
(.stop 47 t32996 t32950)))
(.left true 1231953125000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32997 t33013)
(.stop 47 t32997 t33014))
(.right false 875000000000000000000000000
(.stop 47 t32997 t32957)
(.stop 63 t32997 t32958)))
(.right false 875000000000000000000000000
(.stop 47 t32998 t32949)
(.left false 687500000000000000000000000
(.stop 47 t33017 t32950)
(.stop 47 t33018 t32950)))))))))
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t33019 t32631)
(.stop 63 t33020 t32631))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t33019 t32634)
(.stop 63 t33020 t32634))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33019 t32990)
(.stop 63 t33019 t32989))
(.right true 255000000000000000000000000
(.stop 63 t33020 t32990)
(.stop 63 t33020 t32989)))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33021 t32631)
(.stop 63 t33022 t32631))
(.left true 795078125000000000000000000
(.stop 63 t33023 t32631)
(.right false 125000000000000000000000000
(.stop 63 t33024 t33025)
(.stop 63 t33024 t33026))))
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33021 t32634)
(.stop 63 t33022 t32634))
(.left true 795078125000000000000000000
(.stop 63 t33021 t32635)
(.stop 95 t33022 t32635)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t33023 t32634)
(.left false 937500000000000000000000000
(.stop 47 t33027 t32634)
(.stop 63 t33028 t32634)))
(.left true 795078125000000000000000000
(.stop 63 t33023 t32635)
(.right true 255000000000000000000000000
(.stop 95 t33024 t32990)
(.stop 95 t33024 t32989))))))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33029 t32631)
(.stop 47 t33030 t32631))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32631)
(.stop 47 t33032 t32631)))
(.left true 1231953125000000000000000000
(.right false 375000000000000000000000000
(.stop 95 t33033 t32634)
(.left false 812500000000000000000000000
(.stop 47 t33029 t32635)
(.stop 63 t33030 t32635)))
(.right false 375000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33031 t32634)
(.stop 47 t33032 t32634))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32635)
(.stop 47 t33032 t32635)))))
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33034 t33025)
(.stop 47 t33034 t33026))
(.right false 125000000000000000000000000
(.stop 63 t33035 t33025)
(.left true 1109082031250000000000000000
(.stop 47 t33036 t33026)
(.stop 63 t33037 t33026))))
(.left false 937500000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33038 t33025)
(.stop 63 t33038 t33026))
(.right false 125000000000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33039 t33025)
(.stop 95 t33040 t33025))
(.left true 1363925781250000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33041 t33026)
(.stop 63 t33042 t33026))
(.left false 968750000000000000000000000
(.stop 47 t33043 t33026)
(.stop 63 t33044 t33026))))))
(.left true 1231953125000000000000000000
(.right false 375000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t33034 t32634)
(.right true 255000000000000000000000000
(.left true 1109082031250000000000000000
(.stop 47 t33036 t33046)
(.stop 63 t33037 t33046))
(.stop 127 t33035 t33045)))
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33034 t32990)
(.stop 63 t33034 t32989))
(.right true 255000000000000000000000000
(.left true 1109082031250000000000000000
(.stop 63 t33036 t32990)
(.stop 63 t33037 t32990))
(.stop 95 t33035 t32989))))
(.right false 375000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1363925781250000000000000000
(.stop 47 t33047 t32634)
(.stop 47 t33048 t32634))
(.left true 1363925781250000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33041 t33046)
(.stop 63 t33042 t33046))
(.stop 63 t33039 t33045))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33043 t33046)
(.stop 63 t33044 t33046))
(.stop 63 t33040 t33045))))
(.left false 937500000000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33047 t32635)
(.stop 63 t33048 t32635))
(.left true 1363925781250000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33039 t33050)
(.stop 63 t33039 t33049))
(.stop 63 t33039 t32989))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t33043 t32990)
(.right true 148750000000000000000000000
(.stop 63 t33044 t33050)
(.stop 47 t33044 t33049)))
(.stop 63 t33040 t32989))))))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t33019 t33006)
(.stop 63 t33019 t33005))
(.right true 148750000000000000000000000
(.stop 63 t33020 t33006)
(.stop 95 t33020 t33005)))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t33019 t32649)
(.left true 412812500000000000000000000
(.stop 47 t33051 t32650)
(.stop 63 t33052 t32650)))
(.right false 625000000000000000000000000
(.stop 95 t33020 t32649)
(.left true 412812500000000000000000000
(.stop 47 t33053 t32650)
(.stop 63 t33054 t32650)))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t33019 t33008)
(.stop 95 t33019 t33007))
(.right true 148750000000000000000000000
(.stop 63 t33020 t33008)
(.stop 95 t33020 t33007)))
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33051 t32642)
(.right false 875000000000000000000000000
(.stop 95 t33052 t32957)
(.stop 95 t33052 t32958)))
(.left true 412812500000000000000000000
(.stop 63 t33053 t32642)
(.right false 875000000000000000000000000
(.stop 95 t33054 t32957)
(.stop 95 t33054 t32958))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t33021 t32640)
(.right false 625000000000000000000000000
(.stop 63 t33022 t33001)
(.stop 63 t33022 t33002)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t33021 t32649)
(.stop 63 t33022 t32649))
(.left true 795078125000000000000000000
(.stop 63 t33021 t32650)
(.stop 63 t33022 t32650))))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t33023 t33006)
(.stop 63 t33023 t33005))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33027 t33001)
(.stop 63 t33028 t33001))
(.right true 148750000000000000000000000
(.stop 63 t33024 t33056)
(.stop 63 t33024 t33055))))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t33023 t32649)
(.stop 95 t33024 t32649))
(.left true 795078125000000000000000000
(.stop 63 t33023 t32650)
(.left false 937500000000000000000000000
(.stop 63 t33027 t32650)
(.stop 63 t33028 t32650))))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t33033 t33001)
(.stop 95 t33033 t33002))
(.right false 625000000000000000000000000
(.stop 63 t33033 t32649)
(.stop 95 t33033 t32650)))
(.right false 625000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33031 t32941)
(.stop 63 t33032 t32941))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32942)
(.stop 95 t33032 t32942))))
(.left true 1231953125000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t33001)
(.left true 1109082031250000000000000000
(.stop 63 t33036 t33001)
(.stop 95 t33037 t33001)))
(.left false 937500000000000000000000000
(.stop 95 t33034 t33002)
(.right true 148750000000000000000000000
(.stop 95 t33035 t33056)
(.stop 95 t33035 t33055))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32649)
(.stop 95 t33035 t32649))
(.left false 937500000000000000000000000
(.stop 63 t33034 t32650)
(.stop 95 t33035 t32650))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33047 t33001)
(.stop 47 t33048 t33001))
(.stop 63 t33038 t32649))
(.right true 255000000000000000000000000
(.left true 1363925781250000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33039 t33059)
(.stop 63 t33039 t33058))
(.right true 148750000000000000000000000
(.stop 127 t33040 t33059)
(.stop 63 t33040 t33058)))
(.stop 95 t33057 t32649)))
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33047 t33002)
(.stop 63 t33048 t33002))
(.stop 63 t33038 t32650))
(.right true 255000000000000000000000000
(.left true 1363925781250000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33039 t33056)
(.stop 63 t33039 t33055))
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33043 t33056)
(.stop 63 t33044 t33056))
(.stop 63 t33040 t33055)))
(.stop 95 t33057 t32650)))))))
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t33021 t32643)
(.right false 875000000000000000000000000
(.stop 63 t33022 t33013)
(.stop 95 t33022 t33014)))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t33021 t32957)
(.stop 95 t33021 t32958))
(.right false 875000000000000000000000000
(.stop 95 t33022 t32957)
(.left false 812500000000000000000000000
(.stop 63 t33060 t32958)
(.stop 63 t33061 t32958)))))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t33023 t33008)
(.stop 63 t33023 t33007))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33027 t33008)
(.stop 63 t33028 t33008))
(.right false 875000000000000000000000000
(.stop 63 t33024 t33062)
(.stop 95 t33024 t33063))))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t33023 t32957)
(.stop 95 t33023 t32958))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33027 t32957)
(.stop 95 t33028 t32957))
(.left false 937500000000000000000000000
(.stop 63 t33027 t32958)
(.stop 95 t33028 t32958))))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33029 t33013)
(.stop 63 t33030 t33013))
(.left false 812500000000000000000000000
(.stop 47 t33029 t33014)
(.stop 63 t33030 t33014)))
(.right false 875000000000000000000000000
(.stop 95 t33033 t32957)
(.stop 95 t33033 t32958)))
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33031 t32949)
(.right true 255000000000000000000000000
(.stop 47 t33032 t33013)
(.stop 47 t33032 t32957)))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33031 t33014)
(.stop 63 t33032 t33014))
(.stop 95 t33064 t32958))))
(.left true 1231953125000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33034 t33065)
(.stop 63 t33034 t33062))
(.right true 148750000000000000000000000
(.left true 1109082031250000000000000000
(.stop 47 t33036 t33065)
(.stop 63 t33037 t33065))
(.stop 95 t33035 t33062)))
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t33034 t33066)
(.stop 63 t33034 t33063))
(.right true 148750000000000000000000000
(.left true 1109082031250000000000000000
(.stop 63 t33036 t33066)
(.stop 63 t33037 t33066))
(.stop 95 t33035 t33063))))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32957)
(.stop 95 t33035 t32957))
(.left false 937500000000000000000000000
(.stop 95 t33034 t32958)
(.stop 95 t33035 t32958))))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right false 875000000000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33047 t33013)
(.stop 63 t33048 t33013))
(.left true 1363925781250000000000000000
(.stop 63 t33047 t33014)
(.stop 63 t33048 t33014)))
(.right false 875000000000000000000000000
(.left true 1363925781250000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33039 t33065)
(.stop 63 t33039 t33062))
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33043 t33065)
(.stop 63 t33044 t33065))
(.stop 63 t33040 t33062)))
(.left true 1363925781250000000000000000
(.right true 148750000000000000000000000
(.stop 95 t33039 t33066)
(.stop 63 t33039 t33063))
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33043 t33066)
(.stop 63 t33044 t33066))
(.stop 63 t33040 t33063)))))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33038 t32957)
(.stop 95 t33057 t32957))
(.left false 937500000000000000000000000
(.stop 63 t33038 t32958)
(.stop 95 t33057 t32958)))))))))))
(.left false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.left false 625000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t33067 t32970)
(.stop 23 t33068 t32970))
(.left true 1814453125000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t33069 t32631)
(.stop 31 t33069 t32633))
(.right false 250000000000000000000000000
(.stop 31 t33070 t32631)
(.stop 31 t33070 t32633))))
(.left false 625000000000000000000000000
(.stop 31 t33071 t32970)
(.left true 2542578125000000000000000000
(.stop 31 t33072 t32970)
(.stop 23 t33073 t32970))))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t33067 t32636)
(.stop 23 t33068 t32636))
(.left true 1814453125000000000000000000
(.stop 47 t33069 t32636)
(.stop 31 t33070 t32636)))
(.left false 625000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t33067 t32641)
(.stop 23 t33068 t32641))
(.left true 1814453125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t33069 t32949)
(.stop 47 t33069 t32950))
(.stop 47 t33070 t32641))))
(.left false 625000000000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t33071 t32636)
(.stop 31 t33071 t32641))
(.right false 750000000000000000000000000
(.left true 2542578125000000000000000000
(.stop 23 t33072 t32636)
(.stop 23 t33073 t32636))
(.left true 2542578125000000000000000000
(.stop 31 t33072 t32641)
(.stop 23 t33073 t32641))))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t33074 t32970)
(.left true 3416328125000000000000000000
(.stop 23 t33075 t32970)
(.stop 15 t33076 t32970)))
(.left false 625000000000000000000000000
(.stop 15 t33077 t32970)
(.stop 23 t33078 t32970)))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t33074 t32636)
(.stop 23 t33074 t32641))
(.right false 750000000000000000000000000
(.stop 23 t33079 t32636)
(.left true 3416328125000000000000000000
(.stop 23 t33075 t32641)
(.stop 15 t33076 t32641))))
(.left false 625000000000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t33077 t32636)
(.stop 15 t33077 t32641))
(.left true 4435703125000000000000000000
(.stop 15 t33080 t32986)
(.stop 15 t33081 t32986))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.left false 875000000000000000000000000
(.left true 1814453125000000000000000000
(.right false 250000000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t33082 t32631)
(.stop 47 t33083 t32631))
(.left false 812500000000000000000000000
(.stop 47 t33082 t32633)
(.right false 375000000000000000000000000
(.stop 47 t33083 t32634)
(.stop 47 t33083 t32635))))
(.right false 250000000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t33084 t32631)
(.stop 31 t33085 t32631))
(.left false 812500000000000000000000000
(.stop 31 t33084 t32633)
(.stop 47 t33085 t32633))))
(.left true 1814453125000000000000000000
(.right false 250000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1655175781250000000000000000
(.stop 47 t33086 t32631)
(.stop 47 t33087 t32631))
(.left true 1655175781250000000000000000
(.right false 125000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33088 t33025)
(.stop 47 t33089 t33025))
(.left false 968750000000000000000000000
(.stop 47 t33088 t33026)
(.stop 63 t33089 t33026)))
(.right false 125000000000000000000000000
(.stop 63 t33090 t33025)
(.left false 968750000000000000000000000
(.stop 47 t33091 t33026)
(.stop 47 t33092 t33026)))))
(.left false 937500000000000000000000000
(.right false 375000000000000000000000000
(.left true 1655175781250000000000000000
(.stop 47 t33086 t32634)
(.stop 47 t33087 t32634))
(.left true 1655175781250000000000000000
(.stop 47 t33086 t32635)
(.stop 47 t33087 t32635)))
(.right false 375000000000000000000000000
(.left true 1655175781250000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33088 t32634)
(.right true 255000000000000000000000000
(.stop 63 t33089 t33046)
(.stop 47 t33089 t33045)))
(.left false 968750000000000000000000000
(.stop 47 t33091 t32634)
(.stop 63 t33092 t32634)))
(.left true 1655175781250000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33088 t32990)
(.stop 95 t33089 t32990))
(.stop 47 t33093 t32989))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33091 t32990)
(.stop 63 t33092 t32990))
(.stop 47 t33090 t32989))))))
(.right false 250000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33094 t32631)
(.left true 1982832031250000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33095 t33025)
(.stop 47 t33095 t33026))
(.stop 47 t33096 t32631)))
(.left false 937500000000000000000000000
(.left true 1982832031250000000000000000
(.stop 47 t33097 t32633)
(.stop 31 t33098 t32633))
(.left true 1982832031250000000000000000
(.right false 375000000000000000000000000
(.stop 63 t33095 t32634)
(.stop 95 t33095 t32635))
(.right false 375000000000000000000000000
(.stop 47 t33096 t32634)
(.stop 47 t33096 t32635)))))))
(.left false 875000000000000000000000000
(.left true 2542578125000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t33099 t32631)
(.stop 31 t33099 t32633))
(.stop 31 t33100 t32970))
(.left true 2542578125000000000000000000
(.right false 250000000000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t33101 t32631)
(.stop 47 t33102 t32631))
(.left false 937500000000000000000000000
(.stop 31 t33101 t32633)
(.left true 2346894531250000000000000000
(.stop 31 t33103 t32633)
(.stop 31 t33104 t32633))))
(.left false 937500000000000000000000000
(.stop 31 t33105 t32970)
(.right false 250000000000000000000000000
(.stop 31 t33106 t32631)
(.stop 31 t33106 t32633))))))
(.left true 2160312500000000000000000000
(.left false 875000000000000000000000000
(.right false 750000000000000000000000000
(.left true 1814453125000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33082 t32636)
(.right false 625000000000000000000000000
(.stop 47 t33083 t32941)
(.stop 47 t33083 t32942)))
(.left false 812500000000000000000000000
(.stop 31 t33084 t32636)
(.stop 47 t33085 t32636)))
(.left true 1814453125000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33082 t32949)
(.stop 63 t33083 t32949))
(.left false 812500000000000000000000000
(.stop 47 t33082 t32950)
(.left true 1655175781250000000000000000
(.stop 47 t33107 t32950)
(.stop 47 t33108 t32950))))
(.left false 812500000000000000000000000
(.stop 47 t33084 t32641)
(.right false 875000000000000000000000000
(.stop 47 t33085 t32949)
(.stop 47 t33085 t32950)))))
(.right false 750000000000000000000000000
(.left true 1814453125000000000000000000
(.left false 937500000000000000000000000
(.right false 625000000000000000000000000
(.left true 1655175781250000000000000000
(.stop 63 t33086 t32941)
(.stop 47 t33087 t32941))
(.left true 1655175781250000000000000000
(.stop 127 t33086 t32942)
(.stop 47 t33087 t32942)))
(.right false 625000000000000000000000000
(.left true 1655175781250000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t33088 t33001)
(.right true 148750000000000000000000000
(.stop 63 t33089 t33059)
(.stop 47 t33089 t33058)))
(.stop 47 t33093 t32649))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33091 t33001)
(.stop 63 t33092 t33001))
(.stop 47 t33090 t32649)))
(.left true 1655175781250000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33088 t33056)
(.stop 63 t33089 t33056))
(.stop 47 t33093 t33055))
(.stop 47 t33093 t32650))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33091 t33002)
(.stop 95 t33092 t33002))
(.stop 47 t33090 t32650)))))
(.left false 937500000000000000000000000
(.left true 1982832031250000000000000000
(.right false 625000000000000000000000000
(.stop 47 t33097 t32941)
(.stop 47 t33097 t32942))
(.stop 47 t33098 t32636))
(.left true 1982832031250000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33095 t33001)
(.stop 31 t33095 t32649))
(.right true 255000000000000000000000000
(.stop 63 t33095 t33002)
(.stop 31 t33095 t32650)))
(.right false 625000000000000000000000000
(.stop 47 t33096 t32941)
(.stop 47 t33096 t32942)))))
(.left true 1814453125000000000000000000
(.left false 937500000000000000000000000
(.right false 875000000000000000000000000
(.left true 1655175781250000000000000000
(.right true 255000000000000000000000000
(.stop 63 t33086 t33013)
(.stop 47 t33086 t32957))
(.stop 63 t33087 t32949))
(.right true 255000000000000000000000000
(.left true 1655175781250000000000000000
(.stop 63 t33086 t33014)
(.stop 47 t33087 t33014))
(.stop 47 t33109 t32958)))
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 1655175781250000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33088 t33065)
(.stop 63 t33089 t33065))
(.stop 47 t33093 t33062))
(.left false 968750000000000000000000000
(.stop 47 t33091 t33013)
(.right true 148750000000000000000000000
(.stop 63 t33092 t33065)
(.stop 47 t33092 t33062))))
(.stop 63 t33110 t32957))
(.right true 255000000000000000000000000
(.left true 1655175781250000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33088 t33066)
(.stop 63 t33089 t33066))
(.stop 47 t33093 t33063))
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33091 t33066)
(.stop 63 t33092 t33066))
(.stop 47 t33090 t33063)))
(.stop 47 t33110 t32958))))
(.left false 937500000000000000000000000
(.right false 875000000000000000000000000
(.left true 1982832031250000000000000000
(.stop 47 t33097 t32949)
(.stop 31 t33098 t32949))
(.left true 1982832031250000000000000000
(.stop 47 t33097 t32950)
(.stop 47 t33098 t32950)))
(.right false 875000000000000000000000000
(.left true 1982832031250000000000000000
(.right true 255000000000000000000000000
(.stop 127 t33095 t33013)
(.stop 31 t33095 t32957))
(.stop 63 t33096 t32949))
(.left true 1982832031250000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33111 t33014)
(.stop 63 t33112 t33014))
(.stop 31 t33095 t32958))
(.stop 159 t33096 t32950)))))))
(.left false 875000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2542578125000000000000000000
(.left false 812500000000000000000000000
(.stop 23 t33113 t32636)
(.stop 31 t33114 t32636))
(.stop 23 t33100 t32636))
(.left true 2542578125000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t33113 t32641)
(.stop 31 t33114 t32641))
(.stop 31 t33100 t32641)))
(.right false 750000000000000000000000000
(.left true 2542578125000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t33101 t32636)
(.left true 2346894531250000000000000000
(.stop 47 t33103 t32636)
(.stop 31 t33104 t32636)))
(.left false 937500000000000000000000000
(.stop 23 t33105 t32636)
(.stop 31 t33106 t32636)))
(.left true 2542578125000000000000000000
(.left false 937500000000000000000000000
(.right false 875000000000000000000000000
(.stop 31 t33101 t32949)
(.stop 31 t33101 t32950))
(.right false 875000000000000000000000000
(.left true 2346894531250000000000000000
(.stop 31 t33103 t32949)
(.stop 31 t33104 t32949))
(.left true 2346894531250000000000000000
(.stop 47 t33103 t32950)
(.stop 31 t33104 t32950))))
(.left false 937500000000000000000000000
(.stop 31 t33105 t32641)
(.stop 47 t33106 t32641)))))))
(.left true 3907812500000000000000000000
(.right false 500000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 23 t33115 t32970)
(.stop 23 t33116 t32970))
(.left true 3416328125000000000000000000
(.left false 937500000000000000000000000
(.stop 23 t33117 t32970)
(.stop 23 t33118 t32970))
(.stop 23 t33119 t32970)))
(.left false 875000000000000000000000000
(.right false 750000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 23 t33115 t32636)
(.stop 15 t33116 t32636))
(.left true 3416328125000000000000000000
(.stop 23 t33115 t32641)
(.stop 23 t33116 t32641)))
(.right false 750000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 47 t33120 t32636)
(.stop 23 t33119 t32636))
(.left true 3416328125000000000000000000
(.left false 937500000000000000000000000
(.stop 23 t33117 t32641)
(.stop 23 t33118 t32641))
(.stop 23 t33119 t32641)))))
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.left true 4435703125000000000000000000
(.stop 15 t33121 t32970)
(.stop 15 t33122 t32970))
(.left true 4435703125000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t33121 t32636)
(.stop 15 t33121 t32641))
(.stop 23 t33122 t32986)))
(.right false 500000000000000000000000000
(.left true 4435703125000000000000000000
(.stop 23 t33123 t32970)
(.stop 15 t33124 t32970))
(.left true 4435703125000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t33123 t32636)
(.stop 23 t33123 t32641))
(.right false 750000000000000000000000000
(.stop 15 t33124 t32636)
(.stop 15 t33124 t32641))))))))))

theorem tree01_ok : Route.test 92 359 57646148583545 tree01 x0 y1 = true := by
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
(.stop 47 t32930 t32658)
(.left true 995312500000000000000000000
(.stop 31 t32933 t32658)
(.stop 31 t32934 t32658)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t32930 t32659)
(.stop 31 t32930 t32661))
(.right true 995312500000000000000000000
(.stop 31 t33125 t32659)
(.stop 23 t33125 t32661))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32935 t32658)
(.stop 63 t32936 t32658))
(.right true 995312500000000000000000000
(.stop 47 t33126 t32659)
(.stop 31 t33126 t32661)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t32937 t32658)
(.stop 47 t32938 t32658))
(.left false 375000000000000000000000000
(.stop 31 t32939 t32658)
(.stop 31 t32940 t32658)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t33127 t32659)
(.stop 23 t33127 t32661))
(.stop 31 t33128 t33129)))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t32930 t32662)
(.stop 47 t32930 t32663))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t32933 t32662)
(.stop 47 t32933 t32663))
(.left false 125000000000000000000000000
(.stop 31 t32947 t33130)
(.stop 31 t32948 t33130))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t32930 t32664)
(.stop 47 t32930 t32665))
(.right false 375000000000000000000000000
(.stop 31 t32930 t32666)
(.stop 31 t32930 t32667)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t32933 t33131)
(.stop 23 t32934 t33131))
(.stop 31 t33125 t33132))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32935 t32662)
(.stop 47 t32936 t32662))
(.left false 375000000000000000000000000
(.stop 47 t32935 t32663)
(.stop 63 t32936 t32663)))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t32937 t32662)
(.stop 47 t32937 t32663))
(.right false 375000000000000000000000000
(.stop 47 t32938 t32662)
(.stop 47 t32938 t32663)))
(.left false 375000000000000000000000000
(.stop 47 t32939 t33130)
(.left true 1231953125000000000000000000
(.stop 47 t32965 t33130)
(.stop 31 t32966 t33130)))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t33126 t32664)
(.left false 375000000000000000000000000
(.stop 47 t32935 t32665)
(.stop 47 t32936 t32665)))
(.right false 375000000000000000000000000
(.stop 31 t33126 t32666)
(.stop 31 t33126 t32667)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t33127 t32664)
(.stop 31 t33127 t32665))
(.stop 23 t33128 t33131))
(.left true 995312500000000000000000000
(.stop 23 t33127 t33132)
(.stop 23 t33128 t33132)))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32930 t32680)
(.stop 23 t33125 t32680))
(.stop 31 t33133 t32681))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33126 t32680)
(.stop 23 t33134 t32680))
(.left true 631250000000000000000000000
(.stop 23 t33126 t32681)
(.stop 15 t33134 t32681))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 47 t32930 t33135)
(.stop 23 t33125 t33135))
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t33126 t32682)
(.stop 23 t33126 t32683))
(.stop 23 t33134 t33135)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32930 t32684)
(.stop 15 t33125 t32684))
(.left true 631250000000000000000000000
(.stop 23 t33126 t32684)
(.stop 15 t33134 t32684)))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t33133 t32685)
(.stop 23 t33136 t32685))
(.left false 250000000000000000000000000
(.stop 23 t33133 t32686)
(.stop 23 t33136 t32686)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t33133 t33137)
(.stop 23 t33133 t33138))
(.left true 631250000000000000000000000
(.stop 23 t33126 t32688)
(.stop 15 t33134 t32688)))
(.right false 375000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t33133 t32690)
(.stop 15 t33136 t32690))
(.left false 250000000000000000000000000
(.stop 15 t33133 t32691)
(.stop 15 t33136 t32691)))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t32969 t32658)
(.stop 23 t32969 t33129))
(.right true 631250000000000000000000000
(.stop 23 t32971 t32658)
(.stop 23 t32971 t33129)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t32969 t33130)
(.stop 23 t32969 t33139))
(.right true 631250000000000000000000000
(.stop 23 t32971 t33130)
(.stop 15 t32971 t33139))))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32972 t32658)
(.stop 31 t32973 t32658))
(.stop 23 t33140 t33129))
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32972 t33130)
(.stop 31 t32973 t33130))
(.stop 23 t33140 t33139)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32974 t32658)
(.stop 23 t32975 t32658))
(.stop 23 t33141 t33129))
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32974 t33130)
(.stop 23 t32975 t33130))
(.stop 15 t33141 t33139)))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32980 t32658)
(.stop 15 t32980 t33129))
(.right true 631250000000000000000000000
(.stop 23 t32980 t33130)
(.stop 15 t32980 t33139)))
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 23 t33142 t33143)
(.stop 23 t33144 t33143))
(.right true 631250000000000000000000000
(.stop 15 t32981 t33130)
(.stop 15 t32981 t33139))))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32982 t33143)
(.right true 631250000000000000000000000
(.stop 23 t32983 t32658)
(.stop 15 t32983 t33129)))
(.right true 631250000000000000000000000
(.stop 23 t33145 t33130)
(.stop 15 t33145 t33139)))
(.left false 375000000000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t32984 t33143)
(.stop 23 t32984 t33146))
(.right false 250000000000000000000000000
(.stop 23 t32985 t33143)
(.stop 23 t32985 t33146))))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t33147 t33148)
(.stop 15 t33147 t33149))
(.right false 250000000000000000000000000
(.stop 15 t33150 t33148)
(.stop 15 t33150 t33149)))
(.right false 250000000000000000000000000
(.stop 15 t33151 t33152)
(.stop 15 t33151 t33153)))
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t33154 t33155)
(.stop 23 t33156 t33155))
(.left false 250000000000000000000000000
(.stop 11 t33154 t33157)
(.stop 15 t33156 t33157))))))
(.right true 1505000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t32931 t32692)
(.stop 47 t32932 t32692))
(.left false 125000000000000000000000000
(.stop 63 t32931 t32693)
(.left true 412812500000000000000000000
(.stop 47 t32943 t32693)
(.stop 47 t32944 t32693))))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32933 t32692)
(.left false 125000000000000000000000000
(.stop 47 t32945 t32693)
(.stop 47 t32946 t32693)))
(.left false 125000000000000000000000000
(.stop 47 t32947 t33158)
(.right false 625000000000000000000000000
(.stop 31 t32948 t32692)
(.stop 31 t32948 t32693)))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t32930 t32696)
(.left false 125000000000000000000000000
(.stop 95 t32931 t32697)
(.right true 795078125000000000000000000
(.stop 47 t32932 t32698)
(.stop 47 t32932 t32699))))
(.right false 625000000000000000000000000
(.stop 47 t32930 t32700)
(.right true 1231953125000000000000000000
(.stop 47 t32930 t32701)
(.stop 47 t32930 t32702))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t32933 t32696)
(.stop 31 t32933 t32697))
(.stop 31 t32934 t33159))
(.right false 625000000000000000000000000
(.stop 31 t33125 t32700)
(.stop 31 t33125 t33160)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t32935 t32692)
(.left true 412812500000000000000000000
(.stop 63 t32955 t32693)
(.stop 47 t32956 t32693)))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32959 t32692)
(.stop 63 t32960 t32692))
(.left true 412812500000000000000000000
(.stop 63 t32959 t32693)
(.stop 63 t32960 t32693))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32935 t32696)
(.stop 47 t32936 t32696))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t32935 t32698)
(.stop 47 t32935 t32699))
(.right true 795078125000000000000000000
(.stop 63 t32936 t32698)
(.stop 47 t32936 t32699))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33126 t32720)
(.stop 31 t33126 t32721))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32935 t32701)
(.stop 31 t32935 t32702))
(.right true 1231953125000000000000000000
(.stop 47 t32936 t32701)
(.stop 31 t32936 t32702))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t32937 t32692)
(.stop 47 t32937 t32693))
(.right false 625000000000000000000000000
(.stop 63 t32938 t32692)
(.left true 795078125000000000000000000
(.stop 47 t32963 t32693)
(.stop 47 t32964 t32693))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t32939 t32692)
(.stop 47 t32939 t32693))
(.right false 625000000000000000000000000
(.stop 47 t32940 t32692)
(.left true 1231953125000000000000000000
(.stop 47 t32965 t32693)
(.stop 31 t32966 t32693)))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t33127 t32696)
(.stop 95 t33127 t32697))
(.stop 31 t33128 t33159))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33127 t32700)
(.stop 23 t33127 t33160))
(.stop 23 t33128 t33161))))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33162 t32725)
(.stop 47 t33163 t32725))
(.left true 412812500000000000000000000
(.stop 63 t33162 t32727)
(.stop 63 t33163 t32727)))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32943 t32725)
(.stop 63 t32944 t32725))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32943 t32728)
(.stop 63 t32943 t32729))
(.right true 412812500000000000000000000
(.stop 47 t32944 t32728)
(.stop 63 t32944 t32729)))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32945 t32725)
(.stop 47 t32945 t32727))
(.right false 875000000000000000000000000
(.stop 47 t32946 t32725)
(.stop 47 t32946 t32727)))
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.stop 31 t32947 t32725)
(.stop 47 t32947 t32727))
(.right false 875000000000000000000000000
(.stop 47 t32948 t32725)
(.stop 47 t32948 t32727)))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t33162 t32732)
(.stop 47 t33163 t32732))
(.left true 412812500000000000000000000
(.stop 47 t33162 t32733)
(.stop 47 t33163 t32733)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32943 t32732)
(.stop 47 t32944 t32732))
(.left true 412812500000000000000000000
(.stop 63 t32943 t32733)
(.stop 47 t32944 t32733))))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t33162 t32735)
(.stop 63 t33162 t32736))
(.stop 47 t33163 t32734))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t33162 t32737)
(.right true 890644531250000000000000000
(.stop 63 t33162 t32738)
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t33164 t32742)
(.stop 63 t33164 t32743))
(.stop 95 t33165 t32740))))
(.stop 47 t33163 t33166)))
(.left true 412812500000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32943 t32735)
(.stop 63 t32943 t32736))
(.right false 937500000000000000000000000
(.stop 63 t32943 t32737)
(.left false 187500000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t33167 t32738)
(.stop 95 t33167 t32740))
(.right true 890644531250000000000000000
(.stop 63 t33168 t32738)
(.stop 95 t33168 t32740)))))
(.right true 795078125000000000000000000
(.stop 63 t32944 t32734)
(.stop 63 t32944 t33166)))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32931 t32764)
(.stop 63 t32931 t32765))
(.left true 412812500000000000000000000
(.stop 63 t32943 t32768)
(.stop 47 t32944 t32768)))
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t32931 t32766)
(.stop 47 t32931 t32767))
(.right false 812500000000000000000000000
(.stop 47 t32932 t32766)
(.stop 47 t32932 t32767))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33162 t32770)
(.stop 47 t33163 t32770))
(.left true 412812500000000000000000000
(.right true 1109082031250000000000000000
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t33164 t32771)
(.right true 1051059570312500000000000000
(.stop 95 t33164 t32772)
(.left true 358203125000000000000000000
(.stop 95 t33169 t32776)
(.stop 47 t33170 t32776))))
(.right false 968750000000000000000000000
(.stop 63 t33165 t32771)
(.right true 1051059570312500000000000000
(.stop 63 t33165 t32772)
(.stop 95 t33165 t32776))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t33164 t32778)
(.right true 1169379882812500000000000000
(.left true 358203125000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t33169 t32779)
(.left false 31250000000000000000000000
(.stop 95 t33171 t32781)
(.stop 63 t33172 t32781)))
(.stop 47 t33170 t32799))
(.left true 358203125000000000000000000
(.right false 984375000000000000000000000
(.stop 63 t33169 t32783)
(.left false 31250000000000000000000000
(.stop 95 t33171 t32825)
(.stop 63 t33172 t32825)))
(.stop 47 t33170 t32800))))
(.right false 968750000000000000000000000
(.stop 47 t33165 t32778)
(.right true 1169379882812500000000000000
(.left true 358203125000000000000000000
(.stop 95 t33173 t32799)
(.stop 47 t33174 t32799))
(.left true 358203125000000000000000000
(.stop 95 t33173 t32800)
(.stop 47 t33174 t32800))))))
(.stop 47 t33163 t33175)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32943 t32770)
(.right true 1109082031250000000000000000
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t33167 t32771)
(.right true 1051059570312500000000000000
(.stop 63 t33167 t32772)
(.stop 63 t33167 t32776)))
(.right false 968750000000000000000000000
(.stop 63 t33168 t32771)
(.stop 95 t33168 t32796)))
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t33167 t32778)
(.right true 1169379882812500000000000000
(.stop 63 t33167 t32799)
(.stop 63 t33167 t32800)))
(.right false 968750000000000000000000000
(.stop 47 t33168 t32778)
(.stop 95 t33168 t32801)))))
(.stop 47 t32944 t33176)))
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33162 t32802)
(.stop 31 t33163 t32802))
(.left true 412812500000000000000000000
(.right true 1363925781250000000000000000
(.right false 968750000000000000000000000
(.stop 63 t33162 t32805)
(.left false 62500000000000000000000000
(.right true 1296801757812500000000000000
(.right false 984375000000000000000000000
(.stop 63 t33164 t32806)
(.left true 358203125000000000000000000
(.right true 1264093017578125000000000000
(.stop 95 t33169 t32807)
(.stop 95 t33169 t32808))
(.stop 47 t33170 t32815)))
(.right false 984375000000000000000000000
(.stop 63 t33164 t32809)
(.left true 358203125000000000000000000
(.stop 63 t33169 t32810)
(.stop 47 t33170 t32810))))
(.right true 1296801757812500000000000000
(.left true 358203125000000000000000000
(.stop 63 t33173 t32814)
(.stop 47 t33174 t32814))
(.stop 63 t33165 t32816))))
(.right false 968750000000000000000000000
(.stop 47 t33162 t32811)
(.right true 1433325195312500000000000000
(.left false 62500000000000000000000000
(.stop 63 t33164 t32812)
(.stop 63 t33165 t32812))
(.stop 63 t33162 t32813))))
(.stop 47 t33163 t33177)))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32943 t32802)
(.stop 31 t32944 t32802))
(.left true 412812500000000000000000000
(.right true 1363925781250000000000000000
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t33167 t32805)
(.right true 1296801757812500000000000000
(.stop 63 t33167 t32814)
(.stop 63 t33167 t32816)))
(.right false 968750000000000000000000000
(.stop 47 t33168 t32805)
(.stop 63 t33168 t32830)))
(.right false 968750000000000000000000000
(.stop 47 t32943 t32811)
(.stop 95 t32943 t32833)))
(.stop 47 t32944 t33177)))))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32933 t33178)
(.left false 125000000000000000000000000
(.stop 47 t32945 t33179)
(.stop 47 t32946 t33179)))
(.stop 47 t32934 t33180))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t32933 t33181)
(.stop 23 t32934 t33181))
(.left true 995312500000000000000000000
(.stop 31 t32933 t33182)
(.stop 23 t32934 t33182))))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32955 t32725)
(.stop 95 t32956 t32725))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t32955 t32728)
(.stop 95 t32955 t32729))
(.left false 312500000000000000000000000
(.stop 63 t33183 t32727)
(.stop 63 t33184 t32727))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32959 t32725)
(.right true 412812500000000000000000000
(.stop 63 t32960 t32834)
(.stop 63 t32960 t32835)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32959 t32728)
(.stop 95 t32959 t32729))
(.left true 503828125000000000000000000
(.stop 95 t33185 t32727)
(.stop 63 t33186 t32727)))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32955 t32732)
(.stop 47 t32956 t32732))
(.left true 412812500000000000000000000
(.stop 63 t32955 t32733)
(.stop 47 t32956 t32733)))
(.left true 412812500000000000000000000
(.right true 795078125000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t33187 t32734)
(.stop 95 t33188 t32734))
(.right false 937500000000000000000000000
(.stop 95 t32955 t32737)
(.left false 312500000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t33187 t32738)
(.stop 95 t33187 t32740))
(.right true 890644531250000000000000000
(.stop 63 t33188 t32738)
(.stop 95 t33188 t32740)))))
(.right true 795078125000000000000000000
(.stop 63 t32956 t32734)
(.stop 63 t32956 t33166))))
(.right false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32959 t32732)
(.stop 47 t32960 t32732))
(.left true 412812500000000000000000000
(.stop 95 t32959 t32733)
(.stop 47 t32960 t32733)))
(.left true 412812500000000000000000000
(.right true 795078125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t33189 t32734)
(.stop 95 t33190 t32734))
(.right false 937500000000000000000000000
(.stop 95 t32959 t32737)
(.left false 437500000000000000000000000
(.stop 127 t33189 t32866)
(.stop 127 t33190 t32866))))
(.right true 795078125000000000000000000
(.stop 63 t32960 t32734)
(.stop 63 t32960 t33166)))))
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32955 t32768)
(.stop 47 t32956 t32768))
(.right false 812500000000000000000000000
(.stop 47 t32935 t32766)
(.stop 47 t32935 t32767)))
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32959 t32768)
(.stop 47 t32960 t32768))
(.right false 812500000000000000000000000
(.stop 47 t32936 t32766)
(.stop 47 t32936 t32767))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32955 t32770)
(.right true 1109082031250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t33187 t32817)
(.stop 95 t33188 t32817))
(.left false 312500000000000000000000000
(.stop 95 t33187 t32818)
(.stop 95 t33188 t32818))))
(.stop 63 t32956 t33176))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32955 t32802)
(.stop 31 t32956 t32802))
(.left true 412812500000000000000000000
(.right true 1363925781250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t33187 t32831)
(.stop 63 t33188 t32831))
(.stop 95 t32955 t32832))
(.stop 47 t32956 t33177))))
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32959 t32770)
(.right true 1109082031250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t33189 t32817)
(.stop 95 t33190 t32817))
(.left false 437500000000000000000000000
(.stop 95 t33189 t32818)
(.stop 63 t33190 t32818))))
(.stop 63 t32960 t33176))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32959 t32802)
(.stop 31 t32960 t32802))
(.left true 412812500000000000000000000
(.right true 1363925781250000000000000000
(.stop 95 t32959 t32831)
(.stop 63 t32959 t32832))
(.stop 47 t32960 t33177))))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32961 t32725)
(.stop 47 t32962 t32725))
(.left true 795078125000000000000000000
(.stop 47 t32961 t32727)
(.stop 47 t32962 t32727)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32963 t32725)
(.stop 47 t32964 t32725))
(.left true 795078125000000000000000000
(.stop 63 t32963 t32727)
(.stop 63 t32964 t32727))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 31 t32967 t32725)
(.stop 31 t32968 t32725))
(.left true 1231953125000000000000000000
(.stop 47 t32967 t32727)
(.stop 31 t32968 t32727)))
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32965 t32725)
(.stop 31 t32966 t32725))
(.left true 1231953125000000000000000000
(.stop 47 t32965 t32727)
(.stop 47 t32966 t32727)))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.stop 31 t32937 t33178)
(.stop 47 t32937 t33179))
(.right false 875000000000000000000000000
(.stop 47 t32938 t33178)
(.stop 47 t32938 t33179)))
(.right false 875000000000000000000000000
(.stop 31 t33127 t33181)
(.stop 47 t33127 t33182)))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t32939 t33180)
(.stop 31 t32940 t33180))
(.stop 23 t33128 t33191)))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t32976 t33158)
(.stop 31 t32977 t33158))
(.stop 23 t32969 t33192))
(.right true 631250000000000000000000000
(.stop 23 t32971 t33158)
(.stop 23 t32971 t33192)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t32972 t33158)
(.left true 1814453125000000000000000000
(.stop 31 t32978 t33158)
(.stop 23 t32979 t33158)))
(.stop 23 t33140 t33192))
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32974 t33158)
(.stop 23 t32975 t33158))
(.stop 23 t33141 t33192))))
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t32976 t33193)
(.stop 31 t32977 t33193))
(.right false 875000000000000000000000000
(.stop 23 t32969 t33194)
(.stop 23 t32969 t33195)))
(.right true 631250000000000000000000000
(.stop 23 t32971 t33193)
(.stop 23 t32971 t33196)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t33197 t33193)
(.stop 23 t33198 t33193))
(.left true 1814453125000000000000000000
(.stop 31 t32978 t33193)
(.stop 23 t32979 t33193)))
(.right false 875000000000000000000000000
(.stop 23 t33140 t33194)
(.stop 23 t33140 t33195)))
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t32974 t33193)
(.stop 23 t32975 t33193))
(.stop 23 t33141 t33196)))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32980 t33158)
(.stop 15 t32980 t33192))
(.right true 631250000000000000000000000
(.stop 15 t32981 t33158)
(.stop 15 t32981 t33192)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33145 t33158)
(.stop 15 t33145 t33192))
(.left false 375000000000000000000000000
(.stop 23 t32984 t33199)
(.right true 631250000000000000000000000
(.stop 15 t32985 t33158)
(.stop 11 t32985 t33192)))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t32980 t33193)
(.stop 15 t32980 t33196))
(.right true 631250000000000000000000000
(.stop 15 t32981 t33193)
(.stop 15 t32981 t33196)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33145 t33193)
(.stop 15 t33145 t33196))
(.right true 631250000000000000000000000
(.stop 15 t33200 t33193)
(.stop 15 t33200 t33196)))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t32930 t32885)
(.stop 23 t33125 t32885))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t32930 t32886)
(.stop 23 t32930 t32887))
(.stop 23 t33125 t33201)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t33126 t32885)
(.right true 1814453125000000000000000000
(.stop 31 t33126 t32886)
(.stop 23 t33126 t32887)))
(.stop 47 t33134 t33202)))
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32930 t32888)
(.stop 15 t33125 t32888))
(.left true 631250000000000000000000000
(.stop 23 t32930 t32889)
(.stop 15 t33125 t32889)))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33126 t32888)
(.stop 15 t33134 t32888))
(.left true 631250000000000000000000000
(.stop 23 t33126 t32889)
(.stop 15 t33134 t32889)))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t33133 t32890)
(.left true 631250000000000000000000000
(.stop 15 t33126 t32890)
(.stop 15 t33134 t32890)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32930 t32891)
(.stop 15 t33125 t32891))
(.left true 631250000000000000000000000
(.stop 15 t33126 t32891)
(.stop 15 t33134 t32891))))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t33133 t32892)
(.stop 23 t33136 t32892))
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 15 t33133 t33203)
(.stop 15 t33133 t33204))
(.right true 4435703125000000000000000000
(.stop 15 t33136 t33203)
(.stop 15 t33136 t33204))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t33147 t33205)
(.stop 15 t33150 t33205))
(.left false 250000000000000000000000000
(.stop 11 t33154 t33205)
(.stop 11 t33156 t33205)))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33151 t33206)
(.stop 11 t33151 t33207))
(.left false 250000000000000000000000000
(.stop 11 t33154 t33208)
(.stop 11 t33156 t33208)))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.right false 812500000000000000000000000
(.stop 31 t32930 t32895)
(.stop 47 t32930 t32896))
(.stop 47 t32930 t32897))
(.stop 23 t33125 t33209))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.right false 937500000000000000000000000
(.left false 125000000000000000000000000
(.right true 1655175781250000000000000000
(.stop 47 t32931 t32916)
(.stop 47 t32931 t32917))
(.stop 63 t32932 t32898))
(.left false 125000000000000000000000000
(.right true 1655175781250000000000000000
(.left true 412812500000000000000000000
(.right false 968750000000000000000000000
(.stop 47 t33162 t32900)
(.stop 63 t33162 t32901))
(.stop 31 t33163 t32899))
(.left true 412812500000000000000000000
(.stop 47 t33162 t32902)
(.stop 31 t33163 t32902)))
(.right true 1655175781250000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32943 t32899)
(.stop 31 t32944 t32899))
(.stop 47 t32932 t32902))))
(.right false 937500000000000000000000000
(.stop 47 t32930 t32903)
(.right true 1982832031250000000000000000
(.left false 125000000000000000000000000
(.stop 47 t32931 t32905)
(.stop 31 t32932 t32905))
(.stop 31 t32930 t32906))))
(.stop 31 t33125 t33210)))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 1814453125000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t32935 t32894)
(.stop 47 t32936 t32894))
(.stop 31 t33126 t32897))
(.right true 1814453125000000000000000000
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t32935 t32898)
(.right true 1655175781250000000000000000
(.left true 412812500000000000000000000
(.stop 47 t32955 t32899)
(.stop 31 t32956 t32899))
(.stop 47 t32935 t32902)))
(.right false 937500000000000000000000000
(.stop 47 t32936 t32898)
(.right true 1655175781250000000000000000
(.stop 95 t32936 t32899)
(.stop 47 t32936 t32902))))
(.right false 937500000000000000000000000
(.stop 47 t33126 t32903)
(.left false 375000000000000000000000000
(.stop 47 t32935 t32904)
(.stop 31 t32936 t32904)))))
(.right false 875000000000000000000000000
(.stop 23 t33134 t33209)
(.stop 47 t33134 t33210))))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t32930 t32907)
(.stop 23 t32930 t32908))
(.stop 15 t33125 t33211))
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t33126 t32907)
(.stop 23 t33126 t32908))
(.stop 15 t33134 t33211)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.right false 937500000000000000000000000
(.stop 23 t32930 t32910)
(.stop 31 t32930 t32911))
(.stop 31 t32930 t32919))
(.stop 23 t33125 t33212))
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.right false 937500000000000000000000000
(.stop 23 t33126 t32910)
(.stop 31 t33126 t32911))
(.stop 23 t33126 t32919))
(.stop 23 t33134 t33212)))))
(.right true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32930 t32920)
(.stop 15 t33125 t32920))
(.stop 23 t33133 t32921))
(.left true 631250000000000000000000000
(.stop 23 t33126 t32924)
(.stop 15 t33134 t32924)))
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t32930 t32922)
(.stop 15 t33125 t32922))
(.left true 631250000000000000000000000
(.stop 23 t32930 t32923)
(.stop 11 t33125 t32923)))
(.left true 631250000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t33126 t32922)
(.stop 15 t33126 t32923))
(.stop 15 t33134 t33213))))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.right true 4435703125000000000000000000
(.stop 23 t33133 t32928)
(.stop 15 t33133 t32929))
(.right true 4435703125000000000000000000
(.stop 23 t33136 t32928)
(.stop 15 t33136 t32929)))
(.right true 4435703125000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32930 t32926)
(.stop 11 t33125 t32926))
(.left true 631250000000000000000000000
(.stop 15 t33126 t32926)
(.stop 11 t33134 t32926)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t32930 t32927)
(.stop 11 t33125 t32927))
(.left true 631250000000000000000000000
(.stop 15 t33126 t32927)
(.stop 11 t33134 t32927)))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 15 t33147 t33214)
(.stop 11 t33147 t33215))
(.right true 2160312500000000000000000000
(.stop 15 t33150 t33214)
(.stop 11 t33150 t33215)))
(.left false 250000000000000000000000000
(.stop 15 t33154 t33216)
(.stop 15 t33156 t33216)))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t33151 t33217)
(.right false 875000000000000000000000000
(.stop 11 t33151 t32925)
(.stop 11 t33151 t33218)))
(.left false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33154 t33217)
(.stop 11 t33154 t33219))
(.right true 3907812500000000000000000000
(.stop 11 t33156 t33217)
(.stop 11 t33156 t33219)))))))))
(.right false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32987 t32668)
(.stop 47 t32987 t32669))
(.right false 125000000000000000000000000
(.stop 47 t32988 t32668)
(.stop 47 t32988 t32669)))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33220 t32670)
(.stop 47 t33220 t32671))
(.stop 47 t33220 t32661)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32991 t32668)
(.stop 47 t32991 t32669))
(.right false 125000000000000000000000000
(.stop 63 t33221 t32668)
(.left true 795078125000000000000000000
(.stop 47 t32992 t32669)
(.stop 47 t32993 t32669))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32995 t32658)
(.stop 31 t32996 t32658))
(.left true 1231953125000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t32997 t32668)
(.stop 47 t32997 t32669))
(.stop 47 t32998 t32658))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t33222 t32659)
(.stop 23 t33222 t32661))
(.left false 625000000000000000000000000
(.stop 31 t32994 t33129)
(.stop 31 t33223 t33129)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t32987 t32662)
(.right true 412812500000000000000000000
(.stop 47 t32988 t32672)
(.stop 47 t32988 t32673)))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32987 t32674)
(.stop 47 t32987 t32675))
(.right true 412812500000000000000000000
(.stop 63 t32988 t32674)
(.stop 47 t32988 t32675))))
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t32991 t32662)
(.left true 795078125000000000000000000
(.stop 47 t33011 t32663)
(.stop 47 t33012 t32663)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t32992 t32662)
(.stop 47 t32993 t32662))
(.left true 795078125000000000000000000
(.stop 63 t32992 t32663)
(.stop 63 t32993 t32663))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t32995 t32662)
(.stop 47 t32995 t32663))
(.stop 47 t32996 t33130))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32997 t32662)
(.stop 47 t32998 t32662))
(.left true 1231953125000000000000000000
(.stop 47 t32997 t32663)
(.stop 47 t32998 t32663))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t33220 t32664)
(.left false 625000000000000000000000000
(.stop 47 t32987 t32665)
(.stop 47 t32988 t32665)))
(.right false 375000000000000000000000000
(.stop 31 t33220 t32666)
(.left false 625000000000000000000000000
(.stop 31 t32987 t32667)
(.stop 31 t32988 t32667))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t32991 t33131)
(.stop 47 t33221 t33131))
(.stop 31 t33222 t33132))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t32994 t33131)
(.stop 23 t33223 t33131))
(.stop 23 t33224 t33132))))))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33019 t32668)
(.stop 47 t33020 t32668))
(.left false 875000000000000000000000000
(.stop 63 t33019 t32669)
(.stop 95 t33020 t32669)))
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33021 t32668)
(.stop 63 t33022 t32668))
(.left true 795078125000000000000000000
(.stop 47 t33021 t32669)
(.right true 412812500000000000000000000
(.stop 47 t33022 t33225)
(.stop 47 t33022 t33226))))
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33023 t32668)
(.right true 412812500000000000000000000
(.stop 63 t33024 t33227)
(.stop 47 t33024 t33228)))
(.right true 412812500000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33023 t33225)
(.stop 63 t33024 t33225))
(.stop 47 t33229 t33226))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 125000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33029 t32668)
(.stop 47 t33030 t32668))
(.right true 412812500000000000000000000
(.stop 47 t33033 t33225)
(.stop 31 t33033 t33226)))
(.right false 125000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33031 t32668)
(.stop 47 t33032 t32668))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32669)
(.stop 47 t33032 t32669))))
(.left true 1231953125000000000000000000
(.right false 125000000000000000000000000
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t33034 t33227)
(.stop 31 t33034 t33228))
(.right true 412812500000000000000000000
(.left true 1109082031250000000000000000
(.stop 47 t33036 t33227)
(.stop 47 t33037 t33227))
(.stop 47 t33035 t33228)))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t33034 t33225)
(.left true 1109082031250000000000000000
(.stop 47 t33036 t33225)
(.stop 63 t33037 t33225)))
(.stop 47 t33230 t33226)))
(.right false 125000000000000000000000000
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33038 t33227)
(.stop 31 t33038 t33228))
(.right true 412812500000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33039 t33227)
(.left false 968750000000000000000000000
(.stop 47 t33043 t33227)
(.stop 63 t33044 t33227)))
(.stop 31 t33057 t33228)))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t33038 t33225)
(.stop 31 t33038 t33226))
(.right true 412812500000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33039 t33225)
(.stop 63 t33040 t33225))
(.stop 31 t33057 t33226))))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33231 t32670)
(.stop 47 t33231 t32671))
(.right false 125000000000000000000000000
(.stop 31 t33231 t33232)
(.stop 31 t33231 t33233)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t33234 t32659)
(.stop 47 t33229 t32659))
(.stop 31 t33235 t32661))
(.left false 875000000000000000000000000
(.stop 47 t33236 t33129)
(.right true 995312500000000000000000000
(.stop 31 t33237 t32659)
(.stop 23 t33237 t32661))))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33019 t32672)
(.stop 47 t33019 t32673))
(.right true 412812500000000000000000000
(.stop 63 t33020 t32672)
(.stop 47 t33020 t32673)))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33019 t32674)
(.stop 63 t33019 t32675))
(.right true 412812500000000000000000000
(.stop 63 t33020 t32674)
(.stop 63 t33020 t32675))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33021 t32672)
(.stop 47 t33022 t32672))
(.stop 47 t33234 t32673))
(.right true 412812500000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33023 t32672)
(.stop 95 t33024 t32672))
(.stop 95 t33229 t32673)))
(.left false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t33021 t32663)
(.right true 412812500000000000000000000
(.stop 63 t33022 t32674)
(.stop 47 t33022 t32675)))
(.right true 412812500000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t33023 t32674)
(.stop 95 t33024 t32674))
(.left true 795078125000000000000000000
(.stop 47 t33023 t32675)
(.stop 47 t33024 t32675)))))
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33033 t32672)
(.stop 47 t33033 t32673))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32662)
(.stop 63 t33032 t32662)))
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33033 t32674)
(.stop 47 t33033 t32675))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32663)
(.stop 63 t33032 t32663))))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32672)
(.left true 1109082031250000000000000000
(.stop 63 t33036 t32672)
(.stop 63 t33037 t32672)))
(.stop 47 t33230 t32673))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t33038 t32672)
(.stop 31 t33038 t32673))
(.right true 412812500000000000000000000
(.left true 1363925781250000000000000000
(.stop 63 t33039 t32672)
(.stop 63 t33040 t32672))
(.stop 31 t33057 t32673))))
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32674)
(.stop 95 t33035 t32674))
(.stop 47 t33230 t32675))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t33038 t32674)
(.stop 31 t33038 t32675))
(.right true 412812500000000000000000000
(.stop 95 t33057 t32674)
(.stop 47 t33057 t32675))))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33019 t32664)
(.stop 47 t33020 t32664))
(.left false 875000000000000000000000000
(.stop 47 t33019 t32665)
(.stop 47 t33020 t32665)))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t33019 t32666)
(.stop 31 t33020 t32666))
(.left false 875000000000000000000000000
(.stop 47 t33019 t32667)
(.stop 47 t33020 t32667))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t33234 t32664)
(.stop 31 t33229 t32664))
(.left false 875000000000000000000000000
(.stop 31 t33234 t32665)
(.stop 47 t33229 t32665)))
(.left false 875000000000000000000000000
(.stop 31 t33236 t33131)
(.stop 31 t33237 t33131)))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.stop 23 t33234 t33132)
(.stop 23 t33236 t33132))
(.left true 995312500000000000000000000
(.stop 31 t33229 t33132)
(.stop 23 t33237 t33132))))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33220 t32680)
(.stop 23 t33238 t32680))
(.left true 631250000000000000000000000
(.stop 23 t33220 t32681)
(.stop 15 t33238 t32681)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t33220 t32682)
(.stop 23 t33220 t32683))
(.stop 23 t33238 t33135))
(.left true 631250000000000000000000000
(.stop 23 t33220 t32684)
(.stop 15 t33238 t32684))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t33231 t32680)
(.stop 23 t33231 t32681))
(.right true 2160312500000000000000000000
(.stop 31 t33239 t32680)
(.stop 23 t33239 t32681)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t33231 t32682)
(.stop 31 t33231 t32683))
(.left false 875000000000000000000000000
(.stop 23 t33240 t33135)
(.stop 23 t33241 t33135)))
(.left true 631250000000000000000000000
(.stop 23 t33231 t32684)
(.stop 23 t33239 t32684)))))
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33220 t32685)
(.stop 15 t33238 t32685))
(.stop 23 t33242 t32686))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33220 t32688)
(.stop 15 t33238 t32688))
(.left true 631250000000000000000000000
(.stop 15 t33220 t32689)
(.stop 11 t33238 t32689))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33231 t32685)
(.stop 15 t33239 t32685))
(.left true 631250000000000000000000000
(.stop 15 t33231 t32686)
(.stop 11 t33239 t32686)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33231 t32688)
(.stop 15 t33239 t32688))
(.left true 631250000000000000000000000
(.stop 15 t33231 t32689)
(.stop 11 t33239 t32689)))))))
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t33067 t32658)
(.stop 23 t33068 t32658))
(.stop 23 t33243 t33129))
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 47 t33069 t32658)
(.stop 31 t33070 t32658))
(.stop 23 t33244 t33129)))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t33067 t33130)
(.stop 23 t33068 t33130))
(.left true 1814453125000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t33069 t32662)
(.stop 31 t33069 t32663))
(.stop 31 t33070 t33130)))
(.left false 625000000000000000000000000
(.stop 23 t33243 t33139)
(.stop 23 t33244 t33139))))
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t33071 t32658)
(.stop 15 t33071 t33129))
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.stop 23 t33072 t32658)
(.stop 23 t33073 t32658))
(.stop 15 t33245 t33129)))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33071 t33130)
(.stop 15 t33071 t33139))
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.stop 23 t33072 t33130)
(.stop 23 t33073 t33130))
(.stop 15 t33245 t33139)))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33074 t32658)
(.stop 15 t33074 t33129))
(.right true 631250000000000000000000000
(.stop 23 t33074 t33130)
(.stop 15 t33074 t33139)))
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33075 t32658)
(.stop 15 t33075 t33129))
(.stop 23 t33076 t33143))
(.right true 631250000000000000000000000
(.stop 23 t33079 t33130)
(.stop 15 t33079 t33139))))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.left true 4435703125000000000000000000
(.stop 15 t33246 t33143)
(.stop 15 t33247 t33143))
(.right true 631250000000000000000000000
(.stop 15 t33077 t33130)
(.stop 11 t33077 t33139)))
(.right false 250000000000000000000000000
(.left true 4435703125000000000000000000
(.stop 23 t33080 t33143)
(.stop 15 t33081 t33143))
(.left true 4435703125000000000000000000
(.stop 15 t33080 t33146)
(.stop 15 t33081 t33146))))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t33248 t33148)
(.stop 15 t33248 t33149))
(.right false 250000000000000000000000000
(.stop 11 t33248 t33152)
(.stop 11 t33248 t33153)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33249 t33155)
(.stop 11 t33250 t33155))
(.right false 250000000000000000000000000
(.stop 11 t33251 t33152)
(.stop 11 t33251 t33153)))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33082 t32658)
(.right false 125000000000000000000000000
(.stop 47 t33083 t32668)
(.stop 47 t33083 t32669)))
(.left false 812500000000000000000000000
(.stop 31 t33084 t32658)
(.stop 47 t33085 t32658)))
(.stop 23 t33252 t33129))
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.left false 937500000000000000000000000
(.right false 125000000000000000000000000
(.left true 1655175781250000000000000000
(.stop 63 t33086 t32668)
(.stop 47 t33087 t32668))
(.left true 1655175781250000000000000000
(.stop 47 t33086 t32669)
(.stop 47 t33087 t32669)))
(.right false 125000000000000000000000000
(.left true 1655175781250000000000000000
(.right true 412812500000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33088 t33227)
(.stop 63 t33089 t33227))
(.stop 31 t33093 t33228))
(.right true 412812500000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t33091 t33227)
(.stop 47 t33092 t33227))
(.stop 31 t33090 t33228)))
(.left true 1655175781250000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33093 t33225)
(.stop 31 t33093 t33226))
(.right true 412812500000000000000000000
(.stop 47 t33090 t33225)
(.stop 31 t33090 t33226)))))
(.left false 937500000000000000000000000
(.left true 1982832031250000000000000000
(.right false 125000000000000000000000000
(.stop 47 t33097 t32668)
(.stop 31 t33097 t32669))
(.stop 47 t33098 t32658))
(.left true 1982832031250000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t33095 t33227)
(.stop 23 t33095 t33228))
(.stop 63 t33095 t32669))
(.right false 125000000000000000000000000
(.stop 47 t33096 t32668)
(.stop 47 t33096 t32669)))))
(.stop 31 t33253 t33129)))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.right false 375000000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t33082 t32662)
(.stop 47 t33083 t32662))
(.left false 812500000000000000000000000
(.stop 31 t33082 t32663)
(.stop 47 t33083 t32663)))
(.left false 812500000000000000000000000
(.stop 31 t33084 t33130)
(.stop 47 t33085 t33130)))
(.stop 23 t33252 t33139))
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.right false 375000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1655175781250000000000000000
(.stop 47 t33086 t32662)
(.stop 47 t33087 t32662))
(.left true 1655175781250000000000000000
(.right true 412812500000000000000000000
(.stop 47 t33093 t32672)
(.stop 31 t33093 t32673))
(.right true 412812500000000000000000000
(.stop 47 t33090 t32672)
(.stop 31 t33090 t32673))))
(.left false 937500000000000000000000000
(.left true 1655175781250000000000000000
(.stop 47 t33086 t32663)
(.stop 47 t33087 t32663))
(.left true 1655175781250000000000000000
(.right true 412812500000000000000000000
(.stop 47 t33093 t32674)
(.stop 31 t33093 t32675))
(.stop 47 t33090 t32663))))
(.left false 937500000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t33094 t32662)
(.stop 47 t33094 t32663))
(.right false 375000000000000000000000000
(.left true 1982832031250000000000000000
(.stop 47 t33095 t32662)
(.stop 31 t33096 t32662))
(.stop 63 t33254 t32663))))
(.stop 47 t33253 t33139))))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.left false 812500000000000000000000000
(.stop 23 t33113 t32658)
(.stop 31 t33114 t32658))
(.stop 23 t33100 t32658))
(.stop 23 t33255 t33129))
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.stop 31 t33099 t33130)
(.stop 23 t33100 t33130))
(.stop 23 t33255 t33139)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t33101 t32658)
(.left true 2346894531250000000000000000
(.stop 47 t33103 t32658)
(.stop 31 t33104 t32658)))
(.left false 937500000000000000000000000
(.stop 23 t33105 t32658)
(.stop 31 t33106 t32658)))
(.stop 23 t33256 t33129))
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t33101 t33130)
(.right false 375000000000000000000000000
(.stop 31 t33102 t32662)
(.stop 31 t33102 t32663)))
(.left false 937500000000000000000000000
(.stop 23 t33105 t33130)
(.stop 23 t33106 t33130)))
(.stop 23 t33256 t33139)))))
(.left true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33115 t32658)
(.stop 15 t33115 t33129))
(.right true 631250000000000000000000000
(.stop 15 t33116 t32658)
(.stop 11 t33116 t33129)))
(.right true 631250000000000000000000000
(.left true 3416328125000000000000000000
(.stop 23 t33115 t33130)
(.stop 15 t33116 t33130))
(.stop 15 t33257 t33139)))
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.right true 631250000000000000000000000
(.left false 937500000000000000000000000
(.stop 23 t33117 t32658)
(.stop 23 t33118 t32658))
(.stop 15 t33120 t33129))
(.right true 631250000000000000000000000
(.stop 23 t33119 t32658)
(.stop 15 t33119 t33129)))
(.left true 3416328125000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33120 t33130)
(.stop 15 t33120 t33139))
(.right true 631250000000000000000000000
(.stop 23 t33119 t33130)
(.stop 11 t33119 t33139)))))
(.left false 875000000000000000000000000
(.left true 4435703125000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33121 t32658)
(.stop 11 t33121 t33129))
(.right true 631250000000000000000000000
(.stop 15 t33121 t33130)
(.stop 11 t33121 t33139)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33122 t32658)
(.stop 11 t33122 t33129))
(.stop 23 t33122 t33146)))
(.left true 4435703125000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33123 t32658)
(.stop 11 t33123 t33129))
(.right true 631250000000000000000000000
(.stop 15 t33123 t33130)
(.stop 11 t33123 t33139)))
(.right false 250000000000000000000000000
(.left false 937500000000000000000000000
(.stop 15 t33258 t33143)
(.stop 23 t33259 t33143))
(.right true 631250000000000000000000000
(.stop 15 t33124 t33130)
(.stop 11 t33124 t33139)))))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t33260 t33148)
(.stop 15 t33261 t33148))
(.left true 2160312500000000000000000000
(.stop 15 t33260 t33149)
(.stop 11 t33261 t33149)))
(.right false 250000000000000000000000000
(.stop 15 t33262 t33152)
(.stop 15 t33262 t33153)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.stop 11 t33257 t33155)
(.stop 11 t33263 t33155))
(.left false 875000000000000000000000000
(.stop 11 t33264 t33155)
(.stop 11 t33265 t33155)))
(.left true 3907812500000000000000000000
(.stop 11 t33266 t33157)
(.left false 875000000000000000000000000
(.stop 11 t33264 t33157)
(.stop 11 t33265 t33157))))))))
(.left true 1505000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32987 t32703)
(.stop 63 t32987 t32704))
(.right true 412812500000000000000000000
(.stop 63 t32988 t32703)
(.stop 63 t32988 t32704)))
(.left false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t32999 t32693)
(.right true 412812500000000000000000000
(.stop 63 t33000 t32705)
(.stop 63 t33000 t32706)))
(.right true 412812500000000000000000000
(.stop 95 t32988 t32705)
(.left true 412812500000000000000000000
(.stop 63 t33003 t32706)
(.stop 63 t33004 t32706)))))
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t33011 t32692)
(.stop 47 t33012 t32692))
(.left true 795078125000000000000000000
(.stop 63 t33011 t32693)
(.stop 63 t33012 t32693)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t32992 t32692)
(.stop 95 t32993 t32692))
(.left true 795078125000000000000000000
(.stop 95 t32992 t32693)
(.right true 412812500000000000000000000
(.stop 63 t32993 t32705)
(.stop 47 t32993 t32706)))))
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t32995 t32692)
(.stop 31 t32996 t32692))
(.left true 1231953125000000000000000000
(.stop 47 t32995 t32693)
(.stop 47 t32996 t32693)))
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 63 t32997 t32692)
(.stop 47 t32998 t32692))
(.left true 1231953125000000000000000000
(.stop 95 t32997 t32693)
(.stop 63 t32998 t32693))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t32987 t32696)
(.right true 795078125000000000000000000
(.stop 47 t32988 t32717)
(.stop 47 t32988 t32719)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t32987 t32698)
(.stop 63 t32987 t32699))
(.right true 795078125000000000000000000
(.stop 95 t32988 t32698)
(.stop 63 t32988 t32699))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32987 t32700)
(.stop 95 t32988 t32700))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t32987 t32701)
(.stop 47 t32987 t32702))
(.right true 1231953125000000000000000000
(.stop 47 t32988 t32701)
(.stop 47 t32988 t32702)))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t32991 t32696)
(.stop 31 t33221 t32696))
(.left false 625000000000000000000000000
(.stop 47 t32991 t32697)
(.stop 47 t33221 t32697)))
(.left false 625000000000000000000000000
(.stop 31 t32994 t33159)
(.stop 31 t33223 t33159)))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33222 t32700)
(.stop 31 t33222 t33160))
(.stop 23 t33224 t33161)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32999 t32834)
(.stop 63 t32999 t32835))
(.right true 412812500000000000000000000
(.stop 63 t33000 t32834)
(.stop 63 t33000 t32835)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32999 t32728)
(.stop 95 t32999 t32729))
(.right true 412812500000000000000000000
(.stop 95 t33000 t32728)
(.stop 95 t33000 t32729))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33003 t32834)
(.stop 95 t33003 t32835))
(.right true 412812500000000000000000000
(.stop 63 t33004 t32834)
(.stop 63 t33004 t32835)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33003 t32728)
(.stop 95 t33003 t32729))
(.right true 412812500000000000000000000
(.stop 95 t33004 t32728)
(.stop 95 t33004 t32729)))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32999 t32732)
(.stop 47 t33000 t32732))
(.left true 412812500000000000000000000
(.stop 95 t32999 t32733)
(.stop 47 t33000 t32733)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33003 t32732)
(.stop 63 t33004 t32732))
(.left true 412812500000000000000000000
(.stop 95 t33003 t32733)
(.stop 47 t33004 t32733))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t32999 t32734)
(.stop 63 t33000 t32734))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t32999 t32737)
(.right true 890644531250000000000000000
(.stop 95 t32999 t32738)
(.stop 95 t32999 t32740)))
(.stop 63 t33000 t33166)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33003 t32734)
(.stop 63 t33004 t32734))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33003 t32737)
(.right true 890644531250000000000000000
(.stop 95 t33003 t32738)
(.stop 95 t33003 t32740)))
(.stop 63 t33004 t33166)))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32999 t32768)
(.stop 47 t33000 t32768))
(.right false 812500000000000000000000000
(.stop 47 t32987 t32766)
(.stop 47 t32987 t32767)))
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33003 t32768)
(.stop 47 t33004 t32768))
(.right false 812500000000000000000000000
(.stop 47 t32988 t32766)
(.stop 47 t32988 t32767))))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t32999 t32770)
(.right true 1109082031250000000000000000
(.stop 95 t32999 t32817)
(.stop 95 t32999 t32818)))
(.stop 63 t33000 t33176))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t32999 t32802)
(.stop 31 t33000 t32802))
(.left true 412812500000000000000000000
(.right true 1363925781250000000000000000
(.stop 95 t32999 t32831)
(.stop 47 t32999 t32832))
(.stop 47 t33000 t33177))))
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33003 t32770)
(.right true 1109082031250000000000000000
(.stop 95 t33003 t32817)
(.stop 95 t33003 t32818)))
(.stop 63 t33004 t33176))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33003 t32802)
(.stop 31 t33004 t32802))
(.left true 412812500000000000000000000
(.right true 1363925781250000000000000000
(.stop 63 t33003 t32831)
(.stop 47 t33003 t32832))
(.stop 47 t33004 t33177))))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t33011 t32725)
(.stop 95 t33012 t32725))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33011 t32728)
(.stop 47 t33011 t32729))
(.right true 412812500000000000000000000
(.stop 63 t33012 t32728)
(.stop 47 t33012 t32729))))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32992 t32834)
(.stop 47 t32992 t32835))
(.right true 412812500000000000000000000
(.stop 63 t32993 t32834)
(.stop 47 t32993 t32835)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t32992 t32728)
(.stop 63 t32992 t32729))
(.right true 412812500000000000000000000
(.stop 63 t32993 t32728)
(.stop 47 t32993 t32729)))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 63 t32995 t32725)
(.stop 47 t32996 t32725))
(.left true 1231953125000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t33015 t32727)
(.stop 47 t33016 t32727))
(.stop 47 t32996 t32727)))
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t33267 t32725)
(.stop 63 t33268 t32725))
(.left false 687500000000000000000000000
(.stop 63 t33267 t32727)
(.stop 63 t33268 t32727)))
(.right false 875000000000000000000000000
(.stop 95 t32998 t32725)
(.left false 687500000000000000000000000
(.stop 47 t33017 t32727)
(.stop 47 t33018 t32727))))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t32991 t33178)
(.stop 47 t32991 t33179))
(.right false 875000000000000000000000000
(.stop 47 t33221 t33178)
(.stop 47 t33221 t33179)))
(.right false 875000000000000000000000000
(.stop 31 t33222 t33181)
(.left false 625000000000000000000000000
(.stop 31 t32991 t33182)
(.stop 31 t33221 t33182))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t32994 t33180)
(.stop 47 t33223 t33180))
(.stop 31 t33224 t33191))))))
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33019 t32703)
(.left true 412812500000000000000000000
(.stop 63 t33051 t32704)
(.stop 63 t33052 t32704)))
(.right true 412812500000000000000000000
(.stop 95 t33020 t32703)
(.left true 412812500000000000000000000
(.stop 63 t33053 t32704)
(.stop 63 t33054 t32704))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33019 t32705)
(.left true 412812500000000000000000000
(.stop 63 t33051 t32706)
(.stop 63 t33052 t32706)))
(.right true 412812500000000000000000000
(.stop 95 t33020 t32705)
(.left true 412812500000000000000000000
(.stop 95 t33053 t32706)
(.stop 63 t33054 t32706)))))
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t33021 t32692)
(.right true 412812500000000000000000000
(.stop 63 t33022 t32703)
(.stop 47 t33022 t32704)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33021 t32705)
(.stop 47 t33021 t32706))
(.right true 412812500000000000000000000
(.stop 63 t33022 t32705)
(.stop 47 t33022 t32706))))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33023 t32703)
(.stop 47 t33023 t32704))
(.right true 412812500000000000000000000
(.stop 95 t33024 t32703)
(.stop 47 t33024 t32704)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33023 t32705)
(.stop 63 t33023 t32706))
(.right true 412812500000000000000000000
(.stop 95 t33024 t32705)
(.stop 63 t33024 t32706)))))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33033 t32703)
(.stop 47 t33033 t32704))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32692)
(.stop 63 t33032 t32692)))
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33033 t32705)
(.stop 47 t33033 t32706))
(.left false 812500000000000000000000000
(.stop 47 t33031 t32693)
(.stop 63 t33032 t32693))))
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32703)
(.stop 95 t33035 t32703))
(.stop 47 t33230 t32704))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33038 t32703)
(.stop 31 t33038 t32704))
(.right true 412812500000000000000000000
(.stop 63 t33057 t32703)
(.stop 47 t33057 t32704))))
(.left true 1231953125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32705)
(.stop 95 t33035 t32705))
(.stop 47 t33230 t32706))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33038 t32705)
(.stop 31 t33038 t32706))
(.right true 412812500000000000000000000
(.stop 63 t33057 t32705)
(.stop 47 t33057 t32706))))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t33019 t32717)
(.stop 47 t33019 t32719))
(.right true 795078125000000000000000000
(.stop 63 t33020 t32717)
(.stop 47 t33020 t32719)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t33019 t32698)
(.stop 95 t33019 t32699))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t33053 t32698)
(.stop 47 t33054 t32698))
(.stop 95 t33020 t32699))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t33019 t32720)
(.stop 31 t33019 t32721))
(.right true 1231953125000000000000000000
(.stop 47 t33020 t32720)
(.stop 31 t33020 t32721)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t33019 t32701)
(.stop 47 t33019 t32702))
(.right true 1231953125000000000000000000
(.stop 63 t33020 t32701)
(.stop 47 t33020 t32702)))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33234 t32696)
(.stop 47 t33229 t32696))
(.left false 875000000000000000000000000
(.stop 47 t33234 t32697)
(.stop 47 t33229 t32697)))
(.left false 875000000000000000000000000
(.stop 31 t33236 t33159)
(.stop 47 t33237 t33159)))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t33235 t32700)
(.stop 47 t33235 t33160))
(.stop 23 t33269 t33161)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33019 t32834)
(.left true 412812500000000000000000000
(.stop 95 t33051 t32835)
(.stop 95 t33052 t32835)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33051 t32728)
(.stop 95 t33051 t32729))
(.right true 412812500000000000000000000
(.stop 95 t33052 t32728)
(.stop 95 t33052 t32729))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33020 t32834)
(.left true 412812500000000000000000000
(.stop 95 t33053 t32835)
(.stop 95 t33054 t32835)))
(.right true 412812500000000000000000000
(.stop 95 t33020 t32728)
(.left true 412812500000000000000000000
(.stop 95 t33053 t32729)
(.stop 95 t33054 t32729)))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33051 t32732)
(.stop 63 t33052 t32732))
(.left true 412812500000000000000000000
(.stop 95 t33051 t32733)
(.stop 47 t33052 t32733)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33053 t32732)
(.stop 63 t33054 t32732))
(.left true 412812500000000000000000000
(.stop 95 t33053 t32733)
(.stop 47 t33054 t32733))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33051 t32734)
(.stop 63 t33052 t32734))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33051 t32737)
(.stop 159 t33051 t32866))
(.stop 63 t33052 t33166)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t33053 t32734)
(.stop 95 t33054 t32734))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33053 t32737)
(.stop 127 t33053 t32866))
(.stop 63 t33054 t33166)))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33051 t32768)
(.stop 47 t33052 t32768))
(.right false 812500000000000000000000000
(.stop 47 t33019 t32766)
(.stop 47 t33019 t32767)))
(.right true 1231953125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t33053 t32768)
(.stop 47 t33054 t32768))
(.right false 812500000000000000000000000
(.stop 47 t33020 t32766)
(.stop 63 t33020 t32767))))
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33051 t32770)
(.stop 127 t33051 t33175))
(.stop 63 t33052 t33176))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t33053 t32770)
(.stop 127 t33053 t33175))
(.stop 63 t33054 t33176)))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t33051 t32802)
(.stop 31 t33052 t32802))
(.left true 412812500000000000000000000
(.stop 95 t33051 t33177)
(.stop 47 t33052 t33177)))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t33053 t32802)
(.stop 31 t33054 t32802))
(.left true 412812500000000000000000000
(.stop 95 t33053 t33177)
(.stop 47 t33054 t33177))))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33021 t32834)
(.stop 63 t33021 t32835))
(.right true 412812500000000000000000000
(.stop 95 t33022 t32834)
(.stop 47 t33022 t32835)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33021 t32728)
(.stop 63 t33021 t32729))
(.right true 412812500000000000000000000
(.stop 95 t33022 t32728)
(.stop 63 t33022 t32729))))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33023 t32834)
(.stop 63 t33023 t32835))
(.right true 412812500000000000000000000
(.stop 95 t33024 t32834)
(.stop 63 t33024 t32835)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33023 t32728)
(.stop 63 t33023 t32729))
(.right true 412812500000000000000000000
(.stop 127 t33024 t32728)
(.stop 63 t33024 t32729)))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t33033 t32834)
(.stop 47 t33033 t32835))
(.right true 412812500000000000000000000
(.stop 95 t33033 t32728)
(.stop 47 t33033 t32729)))
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33031 t32725)
(.stop 95 t33032 t32725))
(.left false 812500000000000000000000000
(.stop 63 t33031 t32727)
(.stop 95 t33032 t32727))))
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32834)
(.stop 95 t33035 t32834))
(.stop 47 t33230 t32835))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33034 t32728)
(.stop 95 t33035 t32728))
(.stop 47 t33230 t32729)))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33038 t32834)
(.stop 47 t33038 t32835))
(.right true 412812500000000000000000000
(.stop 63 t33057 t32834)
(.stop 47 t33057 t32835)))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t33038 t32728)
(.stop 47 t33038 t32729))
(.right true 412812500000000000000000000
(.stop 63 t33057 t32728)
(.stop 47 t33057 t32729)))))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t33234 t33178)
(.stop 63 t33234 t33179))
(.right false 875000000000000000000000000
(.stop 47 t33229 t33178)
(.stop 63 t33229 t33179)))
(.right false 875000000000000000000000000
(.stop 47 t33235 t33181)
(.left false 875000000000000000000000000
(.stop 31 t33234 t33182)
(.stop 31 t33229 t33182))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33236 t33180)
(.stop 63 t33237 t33180))
(.stop 47 t33269 t33191)))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t33220 t32885)
(.right true 1814453125000000000000000000
(.stop 31 t33220 t32886)
(.stop 23 t33220 t32887)))
(.right false 625000000000000000000000000
(.stop 23 t33238 t32885)
(.stop 23 t33238 t33201)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33220 t32888)
(.stop 23 t33220 t32889))
(.stop 23 t33238 t33270)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t33231 t33271)
(.stop 23 t33231 t33272))
(.right true 1814453125000000000000000000
(.stop 47 t33231 t32886)
(.stop 23 t33231 t32887)))
(.left false 875000000000000000000000000
(.stop 23 t33240 t33202)
(.stop 31 t33241 t33202)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t33231 t32888)
(.stop 23 t33231 t32889))
(.stop 23 t33239 t33270))))
(.left false 750000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33220 t32890)
(.stop 15 t33238 t32890))
(.left true 631250000000000000000000000
(.stop 15 t33220 t32891)
(.stop 15 t33238 t32891)))
(.right false 625000000000000000000000000
(.stop 23 t33242 t32892)
(.left true 631250000000000000000000000
(.stop 15 t33220 t32893)
(.stop 11 t33238 t32893))))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 15 t33231 t32890)
(.stop 15 t33231 t32891))
(.stop 15 t33239 t33206))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33231 t32892)
(.stop 11 t33239 t32892))
(.left true 631250000000000000000000000
(.stop 15 t33231 t32893)
(.stop 11 t33239 t32893))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 1814453125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t32987 t32894)
(.stop 47 t32988 t32894))
(.stop 31 t33220 t32897))
(.right true 1814453125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t32987 t32898)
(.right true 1655175781250000000000000000
(.stop 47 t32987 t32899)
(.stop 47 t32987 t32902)))
(.right false 937500000000000000000000000
(.stop 47 t32988 t32898)
(.stop 95 t32988 t32918)))
(.left false 625000000000000000000000000
(.stop 63 t32987 t33273)
(.stop 47 t32988 t33273))))
(.right false 875000000000000000000000000
(.stop 31 t33238 t33209)
(.left true 995312500000000000000000000
(.stop 23 t33222 t33210)
(.stop 15 t33224 t33210))))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t33220 t32907)
(.stop 23 t33220 t32908))
(.stop 15 t33238 t33211))
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 31 t33220 t32909)
(.stop 23 t33220 t32919))
(.stop 23 t33238 t33212))))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 1814453125000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t33019 t32894)
(.stop 47 t33020 t32894))
(.stop 47 t33231 t32897))
(.right true 1814453125000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t33019 t32898)
(.stop 63 t33019 t32918))
(.right false 937500000000000000000000000
(.stop 47 t33020 t32898)
(.stop 47 t33020 t32918)))
(.left false 875000000000000000000000000
(.stop 47 t33019 t33273)
(.stop 31 t33020 t33273))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.stop 23 t33240 t33209)
(.stop 23 t33241 t33209))
(.left false 875000000000000000000000000
(.stop 23 t33240 t33210)
(.stop 31 t33241 t33210))))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 23 t33231 t32907)
(.stop 23 t33231 t32908))
(.stop 23 t33239 t33211))
(.left true 631250000000000000000000000
(.right true 2542578125000000000000000000
(.stop 31 t33231 t32909)
(.stop 23 t33231 t32919))
(.stop 23 t33239 t33212)))))
(.left false 750000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33220 t32924)
(.stop 15 t33238 t32924))
(.left true 631250000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t33220 t32922)
(.stop 15 t33220 t32923))
(.stop 15 t33238 t33213)))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33220 t32925)
(.stop 11 t33238 t32925))
(.right true 4435703125000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33220 t32926)
(.stop 11 t33238 t32926))
(.left true 631250000000000000000000000
(.stop 11 t33220 t32927)
(.stop 11 t33238 t32927)))))
(.right true 3907812500000000000000000000
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t33231 t32924)
(.stop 15 t33239 t32924))
(.left true 631250000000000000000000000
(.right true 3416328125000000000000000000
(.stop 15 t33231 t32922)
(.stop 15 t33231 t32923))
(.stop 15 t33239 t33213)))
(.right false 875000000000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t33231 t32925)
(.stop 11 t33239 t32925))
(.left true 631250000000000000000000000
(.stop 23 t33231 t33218)
(.stop 11 t33239 t33218))))))))
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t33067 t33158)
(.stop 23 t33068 t33158))
(.left true 1814453125000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t33069 t32692)
(.stop 47 t33069 t32693))
(.stop 31 t33070 t33158)))
(.left false 625000000000000000000000000
(.stop 23 t33243 t33192)
(.stop 23 t33244 t33192)))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33071 t33158)
(.stop 15 t33071 t33192))
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.stop 23 t33072 t33158)
(.stop 23 t33073 t33158))
(.stop 15 t33245 t33192))))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.left true 1814453125000000000000000000
(.right false 875000000000000000000000000
(.stop 31 t33067 t32725)
(.stop 31 t33067 t32727))
(.stop 31 t33068 t33193))
(.left true 1814453125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t33069 t32725)
(.stop 47 t33069 t32727))
(.stop 47 t33070 t33193)))
(.left false 625000000000000000000000000
(.stop 31 t33243 t33196)
(.right true 995312500000000000000000000
(.stop 23 t33244 t33180)
(.stop 15 t33244 t33191))))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t33071 t33193)
(.left true 2542578125000000000000000000
(.stop 23 t33072 t33193)
(.stop 23 t33073 t33193)))
(.left false 625000000000000000000000000
(.stop 15 t33071 t33196)
(.stop 23 t33245 t33196)))))
(.right false 750000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33074 t33158)
(.stop 15 t33074 t33192))
(.right true 631250000000000000000000000
(.stop 23 t33079 t33158)
(.stop 15 t33079 t33192)))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33077 t33158)
(.stop 11 t33077 t33192))
(.right true 631250000000000000000000000
(.stop 15 t33078 t33158)
(.stop 11 t33078 t33192))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33074 t33193)
(.stop 15 t33074 t33196))
(.right true 631250000000000000000000000
(.stop 23 t33079 t33193)
(.stop 15 t33079 t33196)))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33077 t33193)
(.stop 11 t33077 t33196))
(.right true 631250000000000000000000000
(.stop 15 t33078 t33193)
(.stop 11 t33078 t33196))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 1814453125000000000000000000
(.right false 625000000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t33082 t32692)
(.stop 47 t33083 t32692))
(.left false 812500000000000000000000000
(.stop 47 t33082 t32693)
(.stop 47 t33083 t32693)))
(.right false 625000000000000000000000000
(.stop 31 t33274 t32692)
(.stop 31 t33274 t32693)))
(.left true 1814453125000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t33109 t32692)
(.left true 1655175781250000000000000000
(.stop 63 t33093 t32692)
(.stop 47 t33090 t32692)))
(.left false 937500000000000000000000000
(.stop 63 t33109 t32693)
(.left true 1655175781250000000000000000
(.stop 63 t33093 t32693)
(.stop 47 t33090 t32693))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t33094 t32692)
(.stop 47 t33254 t32692))
(.left false 937500000000000000000000000
(.stop 31 t33094 t32693)
(.stop 47 t33254 t32693)))))
(.left false 875000000000000000000000000
(.stop 31 t33252 t33192)
(.right true 995312500000000000000000000
(.stop 23 t33253 t33159)
(.stop 15 t33253 t33161))))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.stop 31 t33099 t33158)
(.stop 23 t33100 t33158))
(.stop 23 t33255 t33192))
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t33101 t33158)
(.stop 31 t33102 t33158))
(.stop 31 t33275 t33158))
(.stop 23 t33256 t33192))))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 1814453125000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t33082 t32725)
(.stop 47 t33083 t32725))
(.left false 812500000000000000000000000
(.stop 47 t33082 t32727)
(.stop 47 t33083 t32727)))
(.right false 875000000000000000000000000
(.stop 31 t33274 t32725)
(.stop 31 t33274 t32727)))
(.left true 1814453125000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t33109 t32725)
(.stop 95 t33110 t32725))
(.left false 937500000000000000000000000
(.stop 47 t33109 t32727)
(.stop 63 t33110 t32727)))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t33094 t32725)
(.stop 47 t33254 t32725))
(.stop 47 t33276 t32727))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.stop 23 t33252 t33180)
(.stop 15 t33252 t33191))
(.right true 995312500000000000000000000
(.stop 23 t33253 t33180)
(.stop 15 t33253 t33191))))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.stop 31 t33099 t33193)
(.stop 23 t33100 t33193))
(.stop 23 t33255 t33196))
(.right true 631250000000000000000000000
(.left true 2542578125000000000000000000
(.right false 875000000000000000000000000
(.stop 31 t33277 t32725)
(.stop 31 t33277 t32727))
(.stop 23 t33275 t33193))
(.stop 23 t33256 t33196)))))
(.right false 750000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.left true 3416328125000000000000000000
(.stop 23 t33115 t33158)
(.stop 15 t33116 t33158))
(.stop 15 t33257 t33192))
(.right true 631250000000000000000000000
(.left true 3416328125000000000000000000
(.stop 23 t33120 t33158)
(.stop 15 t33119 t33158))
(.stop 15 t33263 t33192)))
(.left false 875000000000000000000000000
(.left true 4435703125000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33121 t33158)
(.stop 11 t33121 t33192))
(.right true 631250000000000000000000000
(.stop 11 t33122 t33158)
(.stop 11 t33122 t33192)))
(.left true 4435703125000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33123 t33158)
(.stop 11 t33123 t33192))
(.right true 631250000000000000000000000
(.stop 15 t33124 t33158)
(.stop 11 t33124 t33192)))))
(.left true 3907812500000000000000000000
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t33257 t33193)
(.stop 15 t33257 t33196))
(.right true 631250000000000000000000000
(.left true 3416328125000000000000000000
(.stop 23 t33120 t33193)
(.stop 15 t33119 t33193))
(.stop 15 t33263 t33196)))
(.left false 875000000000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t33264 t33193)
(.stop 11 t33264 t33196))
(.right true 631250000000000000000000000
(.left true 4435703125000000000000000000
(.stop 15 t33123 t33193)
(.stop 11 t33124 t33193))
(.stop 15 t33265 t33196)))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t33278 t33205)
(.stop 11 t33279 t33205))
(.stop 15 t33248 t33208))
(.right true 2961250000000000000000000000
(.stop 23 t33251 t33205)
(.stop 11 t33251 t33208)))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 15 t33248 t33214)
(.stop 11 t33248 t33215))
(.left true 3907812500000000000000000000
(.stop 11 t33249 t33216)
(.stop 11 t33250 t33216)))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t33248 t33217)
(.stop 11 t33248 t33219))
(.right true 3907812500000000000000000000
(.stop 11 t33251 t33217)
(.stop 11 t33251 t33219)))))
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t33260 t33205)
(.stop 11 t33261 t33205))
(.right true 3907812500000000000000000000
(.stop 11 t33262 t33206)
(.stop 11 t33262 t33207)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t33266 t33205)
(.stop 11 t33280 t33205))
(.left true 3907812500000000000000000000
(.stop 11 t33266 t33208)
(.stop 11 t33280 t33208))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right true 2160312500000000000000000000
(.stop 15 t33260 t33214)
(.stop 11 t33260 t33215))
(.stop 15 t33261 t33216))
(.right true 3907812500000000000000000000
(.stop 15 t33262 t33217)
(.right false 875000000000000000000000000
(.stop 11 t33262 t32925)
(.stop 11 t33262 t33218))))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t33266 t33216)
(.left false 875000000000000000000000000
(.stop 11 t33264 t33216)
(.stop 11 t33265 t33216)))
(.left true 3907812500000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t33266 t33217)
(.stop 7 t33266 t33219))
(.right true 3907812500000000000000000000
(.stop 7 t33280 t33217)
(.stop 7 t33280 t33219)))))))))))

theorem tree00_ok : Route.test 92 359 57646148583545 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R063
