import Subthree.CheckedTree
import Subthree.Sides.Part122
import Subthree.Sides.Part123
import Subthree.Sides.Part124
import Subthree.Sides.Part125
import Subthree.Sides.Part127
import Subthree.Sides.Part128
import Subthree.Sides.Part146
import Subthree.Sides.Part147
import Subthree.Sides.Part148
import Subthree.Sides.Part149
import Subthree.Sides.Part150
import Subthree.Sides.Part151
import Subthree.Sides.Part152

/-! All 2638 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R027
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,15,10,-9,88488427,62268201848147⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨300,92,0,90⟩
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

def t11699 : Card gx false := ⟨Group146.side11699,Group146.side11699_sound⟩
def t09380 : Card gy true := ⟨Group122.side09380,Group122.side09380_sound⟩
def t11700 : Card gx false := ⟨Group146.side11700,Group146.side11700_sound⟩
def t09382 : Card gy true := ⟨Group122.side09382,Group122.side09382_sound⟩
def t11701 : Card gx false := ⟨Group146.side11701,Group146.side11701_sound⟩
def t09383 : Card gy true := ⟨Group122.side09383,Group122.side09383_sound⟩
def t11702 : Card gx false := ⟨Group146.side11702,Group146.side11702_sound⟩
def t11703 : Card gx false := ⟨Group146.side11703,Group146.side11703_sound⟩
def t09385 : Card gy true := ⟨Group122.side09385,Group122.side09385_sound⟩
def t11704 : Card gx false := ⟨Group146.side11704,Group146.side11704_sound⟩
def t09388 : Card gy true := ⟨Group122.side09388,Group122.side09388_sound⟩
def t09390 : Card gy true := ⟨Group122.side09390,Group122.side09390_sound⟩
def t09396 : Card gy true := ⟨Group122.side09396,Group122.side09396_sound⟩
def t09397 : Card gy true := ⟨Group122.side09397,Group122.side09397_sound⟩
def t11705 : Card gx false := ⟨Group146.side11705,Group146.side11705_sound⟩
def t11706 : Card gx false := ⟨Group146.side11706,Group146.side11706_sound⟩
def t11707 : Card gx false := ⟨Group146.side11707,Group146.side11707_sound⟩
def t09394 : Card gy true := ⟨Group122.side09394,Group122.side09394_sound⟩
def t09395 : Card gy true := ⟨Group122.side09395,Group122.side09395_sound⟩
def t09398 : Card gy true := ⟨Group122.side09398,Group122.side09398_sound⟩
def t09399 : Card gy true := ⟨Group122.side09399,Group122.side09399_sound⟩
def t09400 : Card gy true := ⟨Group123.side09400,Group123.side09400_sound⟩
def t09411 : Card gy true := ⟨Group123.side09411,Group123.side09411_sound⟩
def t09412 : Card gy true := ⟨Group123.side09412,Group123.side09412_sound⟩
def t09895 : Card gy true := ⟨Group127.side09895,Group127.side09895_sound⟩
def t09933 : Card gy true := ⟨Group128.side09933,Group128.side09933_sound⟩
def t09934 : Card gy true := ⟨Group128.side09934,Group128.side09934_sound⟩
def t09897 : Card gy true := ⟨Group127.side09897,Group127.side09897_sound⟩
def t09898 : Card gy true := ⟨Group127.side09898,Group127.side09898_sound⟩
def t09402 : Card gy true := ⟨Group123.side09402,Group123.side09402_sound⟩
def t09403 : Card gy true := ⟨Group123.side09403,Group123.side09403_sound⟩
def t09413 : Card gy true := ⟨Group123.side09413,Group123.side09413_sound⟩
def t09414 : Card gy true := ⟨Group123.side09414,Group123.side09414_sound⟩
def t11708 : Card gx false := ⟨Group146.side11708,Group146.side11708_sound⟩
def t11709 : Card gx false := ⟨Group146.side11709,Group146.side11709_sound⟩
def t09404 : Card gy true := ⟨Group123.side09404,Group123.side09404_sound⟩
def t09419 : Card gy true := ⟨Group123.side09419,Group123.side09419_sound⟩
def t09420 : Card gy true := ⟨Group123.side09420,Group123.side09420_sound⟩
def t11710 : Card gx false := ⟨Group146.side11710,Group146.side11710_sound⟩
def t09880 : Card gy true := ⟨Group127.side09880,Group127.side09880_sound⟩
def t09881 : Card gy true := ⟨Group127.side09881,Group127.side09881_sound⟩
def t11711 : Card gx false := ⟨Group146.side11711,Group146.side11711_sound⟩
def t11712 : Card gx false := ⟨Group146.side11712,Group146.side11712_sound⟩
def t11713 : Card gx false := ⟨Group146.side11713,Group146.side11713_sound⟩
def t09954 : Card gy true := ⟨Group128.side09954,Group128.side09954_sound⟩
def t09955 : Card gy true := ⟨Group128.side09955,Group128.side09955_sound⟩
def t09896 : Card gy true := ⟨Group127.side09896,Group127.side09896_sound⟩
def t11714 : Card gy true := ⟨Group146.side11714,Group146.side11714_sound⟩
def t11715 : Card gy true := ⟨Group146.side11715,Group146.side11715_sound⟩
def t11716 : Card gx false := ⟨Group146.side11716,Group146.side11716_sound⟩
def t11717 : Card gx false := ⟨Group146.side11717,Group146.side11717_sound⟩
def t11718 : Card gx false := ⟨Group146.side11718,Group146.side11718_sound⟩
def t11719 : Card gx false := ⟨Group146.side11719,Group146.side11719_sound⟩
def t11720 : Card gx false := ⟨Group146.side11720,Group146.side11720_sound⟩
def t11721 : Card gx false := ⟨Group146.side11721,Group146.side11721_sound⟩
def t11722 : Card gx false := ⟨Group146.side11722,Group146.side11722_sound⟩
def t11723 : Card gx false := ⟨Group146.side11723,Group146.side11723_sound⟩
def t11724 : Card gx false := ⟨Group146.side11724,Group146.side11724_sound⟩
def t11725 : Card gx false := ⟨Group146.side11725,Group146.side11725_sound⟩
def t11726 : Card gx false := ⟨Group146.side11726,Group146.side11726_sound⟩
def t11727 : Card gx false := ⟨Group146.side11727,Group146.side11727_sound⟩
def t11728 : Card gx false := ⟨Group146.side11728,Group146.side11728_sound⟩
def t11729 : Card gx false := ⟨Group146.side11729,Group146.side11729_sound⟩
def t11730 : Card gx false := ⟨Group146.side11730,Group146.side11730_sound⟩
def t11731 : Card gx false := ⟨Group146.side11731,Group146.side11731_sound⟩
def t11732 : Card gx false := ⟨Group146.side11732,Group146.side11732_sound⟩
def t11733 : Card gx false := ⟨Group146.side11733,Group146.side11733_sound⟩
def t11734 : Card gx false := ⟨Group146.side11734,Group146.side11734_sound⟩
def t11735 : Card gx false := ⟨Group146.side11735,Group146.side11735_sound⟩
def t11736 : Card gx false := ⟨Group146.side11736,Group146.side11736_sound⟩
def t11737 : Card gx false := ⟨Group146.side11737,Group146.side11737_sound⟩
def t11738 : Card gx false := ⟨Group146.side11738,Group146.side11738_sound⟩
def t11739 : Card gx false := ⟨Group146.side11739,Group146.side11739_sound⟩
def t11740 : Card gx false := ⟨Group146.side11740,Group146.side11740_sound⟩
def t11741 : Card gx false := ⟨Group146.side11741,Group146.side11741_sound⟩
def t11742 : Card gx false := ⟨Group146.side11742,Group146.side11742_sound⟩
def t11743 : Card gx false := ⟨Group146.side11743,Group146.side11743_sound⟩
def t11744 : Card gx false := ⟨Group146.side11744,Group146.side11744_sound⟩
def t11745 : Card gx false := ⟨Group146.side11745,Group146.side11745_sound⟩
def t11746 : Card gx false := ⟨Group146.side11746,Group146.side11746_sound⟩
def t11747 : Card gx false := ⟨Group146.side11747,Group146.side11747_sound⟩
def t11748 : Card gx false := ⟨Group146.side11748,Group146.side11748_sound⟩
def t11749 : Card gx false := ⟨Group146.side11749,Group146.side11749_sound⟩
def t11750 : Card gx false := ⟨Group146.side11750,Group146.side11750_sound⟩
def t09617 : Card gy true := ⟨Group124.side09617,Group124.side09617_sound⟩
def t11751 : Card gx false := ⟨Group146.side11751,Group146.side11751_sound⟩
def t11752 : Card gx false := ⟨Group146.side11752,Group146.side11752_sound⟩
def t11753 : Card gx false := ⟨Group146.side11753,Group146.side11753_sound⟩
def t11754 : Card gx false := ⟨Group146.side11754,Group146.side11754_sound⟩
def t11755 : Card gx false := ⟨Group146.side11755,Group146.side11755_sound⟩
def t11756 : Card gx false := ⟨Group146.side11756,Group146.side11756_sound⟩
def t11757 : Card gx false := ⟨Group146.side11757,Group146.side11757_sound⟩
def t11758 : Card gx false := ⟨Group146.side11758,Group146.side11758_sound⟩
def t11759 : Card gx false := ⟨Group146.side11759,Group146.side11759_sound⟩
def t11760 : Card gx false := ⟨Group146.side11760,Group146.side11760_sound⟩
def t11761 : Card gx false := ⟨Group146.side11761,Group146.side11761_sound⟩
def t11762 : Card gx false := ⟨Group146.side11762,Group146.side11762_sound⟩
def t11763 : Card gx false := ⟨Group146.side11763,Group146.side11763_sound⟩
def t11764 : Card gx false := ⟨Group146.side11764,Group146.side11764_sound⟩
def t11765 : Card gx false := ⟨Group146.side11765,Group146.side11765_sound⟩
def t11766 : Card gx false := ⟨Group146.side11766,Group146.side11766_sound⟩
def t11767 : Card gx false := ⟨Group146.side11767,Group146.side11767_sound⟩
def t11768 : Card gx false := ⟨Group146.side11768,Group146.side11768_sound⟩
def t11769 : Card gx false := ⟨Group146.side11769,Group146.side11769_sound⟩
def t11770 : Card gx false := ⟨Group146.side11770,Group146.side11770_sound⟩
def t09652 : Card gy true := ⟨Group125.side09652,Group125.side09652_sound⟩
def t09653 : Card gy true := ⟨Group125.side09653,Group125.side09653_sound⟩
def t11771 : Card gx false := ⟨Group146.side11771,Group146.side11771_sound⟩
def t11772 : Card gx false := ⟨Group146.side11772,Group146.side11772_sound⟩
def t11773 : Card gx false := ⟨Group146.side11773,Group146.side11773_sound⟩
def t11774 : Card gx false := ⟨Group146.side11774,Group146.side11774_sound⟩
def t11775 : Card gx false := ⟨Group146.side11775,Group146.side11775_sound⟩
def t11776 : Card gx false := ⟨Group146.side11776,Group146.side11776_sound⟩
def t11777 : Card gx false := ⟨Group146.side11777,Group146.side11777_sound⟩
def t11778 : Card gx false := ⟨Group146.side11778,Group146.side11778_sound⟩
def t11779 : Card gx false := ⟨Group146.side11779,Group146.side11779_sound⟩
def t11780 : Card gx false := ⟨Group146.side11780,Group146.side11780_sound⟩
def t11781 : Card gx false := ⟨Group146.side11781,Group146.side11781_sound⟩
def t11782 : Card gx false := ⟨Group146.side11782,Group146.side11782_sound⟩
def t11783 : Card gx false := ⟨Group146.side11783,Group146.side11783_sound⟩
def t11784 : Card gx false := ⟨Group146.side11784,Group146.side11784_sound⟩
def t11785 : Card gx false := ⟨Group146.side11785,Group146.side11785_sound⟩
def t11786 : Card gx false := ⟨Group146.side11786,Group146.side11786_sound⟩
def t11787 : Card gx false := ⟨Group146.side11787,Group146.side11787_sound⟩
def t11788 : Card gx false := ⟨Group147.side11788,Group147.side11788_sound⟩
def t11789 : Card gx false := ⟨Group147.side11789,Group147.side11789_sound⟩
def t11790 : Card gx false := ⟨Group147.side11790,Group147.side11790_sound⟩
def t11791 : Card gx false := ⟨Group147.side11791,Group147.side11791_sound⟩
def t11792 : Card gx false := ⟨Group147.side11792,Group147.side11792_sound⟩
def t11793 : Card gx false := ⟨Group147.side11793,Group147.side11793_sound⟩
def t11794 : Card gx false := ⟨Group147.side11794,Group147.side11794_sound⟩
def t11795 : Card gx false := ⟨Group147.side11795,Group147.side11795_sound⟩
def t11796 : Card gx false := ⟨Group147.side11796,Group147.side11796_sound⟩
def t09551 : Card gy true := ⟨Group124.side09551,Group124.side09551_sound⟩
def t09553 : Card gy true := ⟨Group124.side09553,Group124.side09553_sound⟩
def t11797 : Card gx false := ⟨Group147.side11797,Group147.side11797_sound⟩
def t11798 : Card gx false := ⟨Group147.side11798,Group147.side11798_sound⟩
def t11799 : Card gx false := ⟨Group147.side11799,Group147.side11799_sound⟩
def t11800 : Card gx false := ⟨Group147.side11800,Group147.side11800_sound⟩
def t11801 : Card gx false := ⟨Group147.side11801,Group147.side11801_sound⟩
def t11802 : Card gx false := ⟨Group147.side11802,Group147.side11802_sound⟩
def t11803 : Card gx false := ⟨Group147.side11803,Group147.side11803_sound⟩
def t11804 : Card gx false := ⟨Group147.side11804,Group147.side11804_sound⟩
def t11805 : Card gx false := ⟨Group147.side11805,Group147.side11805_sound⟩
def t11806 : Card gx false := ⟨Group147.side11806,Group147.side11806_sound⟩
def t11807 : Card gx false := ⟨Group147.side11807,Group147.side11807_sound⟩
def t11808 : Card gx false := ⟨Group147.side11808,Group147.side11808_sound⟩
def t11809 : Card gx false := ⟨Group147.side11809,Group147.side11809_sound⟩
def t11810 : Card gx false := ⟨Group147.side11810,Group147.side11810_sound⟩
def t11811 : Card gx false := ⟨Group147.side11811,Group147.side11811_sound⟩
def t11812 : Card gx false := ⟨Group147.side11812,Group147.side11812_sound⟩
def t11813 : Card gx false := ⟨Group147.side11813,Group147.side11813_sound⟩
def t11814 : Card gx false := ⟨Group147.side11814,Group147.side11814_sound⟩
def t11815 : Card gx false := ⟨Group147.side11815,Group147.side11815_sound⟩
def t11816 : Card gx false := ⟨Group147.side11816,Group147.side11816_sound⟩
def t11817 : Card gx false := ⟨Group147.side11817,Group147.side11817_sound⟩
def t11818 : Card gx false := ⟨Group147.side11818,Group147.side11818_sound⟩
def t11819 : Card gx false := ⟨Group147.side11819,Group147.side11819_sound⟩
def t11820 : Card gx false := ⟨Group147.side11820,Group147.side11820_sound⟩
def t11821 : Card gx false := ⟨Group147.side11821,Group147.side11821_sound⟩
def t11822 : Card gx false := ⟨Group147.side11822,Group147.side11822_sound⟩
def t11823 : Card gx false := ⟨Group147.side11823,Group147.side11823_sound⟩
def t11824 : Card gx false := ⟨Group147.side11824,Group147.side11824_sound⟩
def t11825 : Card gx false := ⟨Group147.side11825,Group147.side11825_sound⟩
def t11826 : Card gx false := ⟨Group147.side11826,Group147.side11826_sound⟩
def t11827 : Card gx false := ⟨Group147.side11827,Group147.side11827_sound⟩
def t11828 : Card gx false := ⟨Group147.side11828,Group147.side11828_sound⟩
def t11829 : Card gx false := ⟨Group147.side11829,Group147.side11829_sound⟩
def t11830 : Card gx false := ⟨Group147.side11830,Group147.side11830_sound⟩
def t09573 : Card gy true := ⟨Group124.side09573,Group124.side09573_sound⟩
def t09574 : Card gy true := ⟨Group124.side09574,Group124.side09574_sound⟩
def t09579 : Card gy true := ⟨Group124.side09579,Group124.side09579_sound⟩
def t09580 : Card gy true := ⟨Group124.side09580,Group124.side09580_sound⟩
def t09692 : Card gy true := ⟨Group125.side09692,Group125.side09692_sound⟩
def t11831 : Card gx false := ⟨Group147.side11831,Group147.side11831_sound⟩
def t11832 : Card gx false := ⟨Group147.side11832,Group147.side11832_sound⟩
def t11833 : Card gx false := ⟨Group147.side11833,Group147.side11833_sound⟩
def t11834 : Card gx false := ⟨Group147.side11834,Group147.side11834_sound⟩
def t11835 : Card gx false := ⟨Group147.side11835,Group147.side11835_sound⟩
def t11836 : Card gx false := ⟨Group147.side11836,Group147.side11836_sound⟩
def t11837 : Card gx false := ⟨Group147.side11837,Group147.side11837_sound⟩
def t11838 : Card gx false := ⟨Group147.side11838,Group147.side11838_sound⟩
def t11839 : Card gx false := ⟨Group147.side11839,Group147.side11839_sound⟩
def t11840 : Card gx false := ⟨Group147.side11840,Group147.side11840_sound⟩
def t11841 : Card gx false := ⟨Group147.side11841,Group147.side11841_sound⟩
def t11842 : Card gx false := ⟨Group147.side11842,Group147.side11842_sound⟩
def t11843 : Card gx false := ⟨Group147.side11843,Group147.side11843_sound⟩
def t11844 : Card gx false := ⟨Group147.side11844,Group147.side11844_sound⟩
def t11845 : Card gx false := ⟨Group147.side11845,Group147.side11845_sound⟩
def t11846 : Card gx false := ⟨Group147.side11846,Group147.side11846_sound⟩
def t11847 : Card gx false := ⟨Group147.side11847,Group147.side11847_sound⟩
def t11848 : Card gx false := ⟨Group147.side11848,Group147.side11848_sound⟩
def t11849 : Card gx false := ⟨Group147.side11849,Group147.side11849_sound⟩
def t11850 : Card gx false := ⟨Group147.side11850,Group147.side11850_sound⟩
def t11851 : Card gx false := ⟨Group147.side11851,Group147.side11851_sound⟩
def t11852 : Card gx false := ⟨Group147.side11852,Group147.side11852_sound⟩
def t11853 : Card gy true := ⟨Group147.side11853,Group147.side11853_sound⟩
def t11854 : Card gy true := ⟨Group147.side11854,Group147.side11854_sound⟩
def t11855 : Card gx false := ⟨Group147.side11855,Group147.side11855_sound⟩
def t11856 : Card gx false := ⟨Group147.side11856,Group147.side11856_sound⟩
def t11857 : Card gx false := ⟨Group147.side11857,Group147.side11857_sound⟩
def t11858 : Card gx false := ⟨Group147.side11858,Group147.side11858_sound⟩
def t11859 : Card gx false := ⟨Group147.side11859,Group147.side11859_sound⟩
def t11860 : Card gx false := ⟨Group147.side11860,Group147.side11860_sound⟩
def t11861 : Card gx false := ⟨Group147.side11861,Group147.side11861_sound⟩
def t11862 : Card gx false := ⟨Group147.side11862,Group147.side11862_sound⟩
def t11863 : Card gx false := ⟨Group147.side11863,Group147.side11863_sound⟩
def t11864 : Card gx false := ⟨Group147.side11864,Group147.side11864_sound⟩
def t11865 : Card gy true := ⟨Group148.side11865,Group148.side11865_sound⟩
def t11866 : Card gx false := ⟨Group148.side11866,Group148.side11866_sound⟩
def t11867 : Card gx false := ⟨Group148.side11867,Group148.side11867_sound⟩
def t11868 : Card gx false := ⟨Group148.side11868,Group148.side11868_sound⟩
def t11869 : Card gx false := ⟨Group148.side11869,Group148.side11869_sound⟩
def t11870 : Card gx false := ⟨Group148.side11870,Group148.side11870_sound⟩
def t11871 : Card gx false := ⟨Group148.side11871,Group148.side11871_sound⟩
def t11872 : Card gx false := ⟨Group148.side11872,Group148.side11872_sound⟩
def t11873 : Card gx false := ⟨Group148.side11873,Group148.side11873_sound⟩
def t11874 : Card gx false := ⟨Group148.side11874,Group148.side11874_sound⟩
def t11875 : Card gx false := ⟨Group148.side11875,Group148.side11875_sound⟩
def t11876 : Card gx false := ⟨Group148.side11876,Group148.side11876_sound⟩
def t11877 : Card gx false := ⟨Group148.side11877,Group148.side11877_sound⟩
def t11878 : Card gx false := ⟨Group148.side11878,Group148.side11878_sound⟩
def t11879 : Card gx false := ⟨Group148.side11879,Group148.side11879_sound⟩
def t11880 : Card gx false := ⟨Group148.side11880,Group148.side11880_sound⟩
def t11881 : Card gx false := ⟨Group148.side11881,Group148.side11881_sound⟩
def t11882 : Card gx false := ⟨Group148.side11882,Group148.side11882_sound⟩
def t11883 : Card gx false := ⟨Group148.side11883,Group148.side11883_sound⟩
def t11884 : Card gx false := ⟨Group148.side11884,Group148.side11884_sound⟩
def t11885 : Card gx false := ⟨Group148.side11885,Group148.side11885_sound⟩
def t11886 : Card gx false := ⟨Group148.side11886,Group148.side11886_sound⟩
def t11887 : Card gx false := ⟨Group148.side11887,Group148.side11887_sound⟩
def t11888 : Card gx false := ⟨Group148.side11888,Group148.side11888_sound⟩
def t11889 : Card gx false := ⟨Group148.side11889,Group148.side11889_sound⟩
def t11890 : Card gx false := ⟨Group148.side11890,Group148.side11890_sound⟩
def t11891 : Card gx false := ⟨Group148.side11891,Group148.side11891_sound⟩
def t11892 : Card gx false := ⟨Group148.side11892,Group148.side11892_sound⟩
def t11893 : Card gx false := ⟨Group148.side11893,Group148.side11893_sound⟩
def t11894 : Card gx false := ⟨Group148.side11894,Group148.side11894_sound⟩
def t11895 : Card gx false := ⟨Group148.side11895,Group148.side11895_sound⟩
def t11896 : Card gx false := ⟨Group148.side11896,Group148.side11896_sound⟩
def t11897 : Card gx false := ⟨Group148.side11897,Group148.side11897_sound⟩
def t11898 : Card gx false := ⟨Group148.side11898,Group148.side11898_sound⟩
def t11899 : Card gx false := ⟨Group148.side11899,Group148.side11899_sound⟩
def t11900 : Card gx false := ⟨Group148.side11900,Group148.side11900_sound⟩
def t11901 : Card gx false := ⟨Group148.side11901,Group148.side11901_sound⟩
def t11902 : Card gx false := ⟨Group148.side11902,Group148.side11902_sound⟩
def t11903 : Card gx false := ⟨Group148.side11903,Group148.side11903_sound⟩
def t11904 : Card gx false := ⟨Group148.side11904,Group148.side11904_sound⟩
def t11905 : Card gx false := ⟨Group148.side11905,Group148.side11905_sound⟩
def t11906 : Card gx false := ⟨Group148.side11906,Group148.side11906_sound⟩
def t11907 : Card gx false := ⟨Group148.side11907,Group148.side11907_sound⟩
def t11908 : Card gx false := ⟨Group148.side11908,Group148.side11908_sound⟩
def t11909 : Card gx false := ⟨Group148.side11909,Group148.side11909_sound⟩
def t11910 : Card gx false := ⟨Group148.side11910,Group148.side11910_sound⟩
def t11911 : Card gx false := ⟨Group148.side11911,Group148.side11911_sound⟩
def t11912 : Card gx false := ⟨Group148.side11912,Group148.side11912_sound⟩
def t11913 : Card gx false := ⟨Group148.side11913,Group148.side11913_sound⟩
def t11914 : Card gx false := ⟨Group148.side11914,Group148.side11914_sound⟩
def t11915 : Card gx false := ⟨Group148.side11915,Group148.side11915_sound⟩
def t11916 : Card gx false := ⟨Group148.side11916,Group148.side11916_sound⟩
def t11917 : Card gx false := ⟨Group148.side11917,Group148.side11917_sound⟩
def t11918 : Card gx false := ⟨Group148.side11918,Group148.side11918_sound⟩
def t11919 : Card gx false := ⟨Group148.side11919,Group148.side11919_sound⟩
def t11920 : Card gx false := ⟨Group148.side11920,Group148.side11920_sound⟩
def t11921 : Card gx false := ⟨Group148.side11921,Group148.side11921_sound⟩
def t11922 : Card gx false := ⟨Group148.side11922,Group148.side11922_sound⟩
def t11923 : Card gx false := ⟨Group148.side11923,Group148.side11923_sound⟩
def t11924 : Card gx false := ⟨Group148.side11924,Group148.side11924_sound⟩
def t11925 : Card gx false := ⟨Group148.side11925,Group148.side11925_sound⟩
def t11926 : Card gx false := ⟨Group148.side11926,Group148.side11926_sound⟩
def t11927 : Card gx false := ⟨Group148.side11927,Group148.side11927_sound⟩
def t11928 : Card gx false := ⟨Group148.side11928,Group148.side11928_sound⟩
def t11929 : Card gx false := ⟨Group148.side11929,Group148.side11929_sound⟩
def t11930 : Card gx false := ⟨Group148.side11930,Group148.side11930_sound⟩
def t11931 : Card gy true := ⟨Group148.side11931,Group148.side11931_sound⟩
def t11932 : Card gy true := ⟨Group148.side11932,Group148.side11932_sound⟩
def t11933 : Card gx false := ⟨Group148.side11933,Group148.side11933_sound⟩
def t11934 : Card gx false := ⟨Group148.side11934,Group148.side11934_sound⟩
def t11935 : Card gx false := ⟨Group148.side11935,Group148.side11935_sound⟩
def t11936 : Card gx false := ⟨Group148.side11936,Group148.side11936_sound⟩
def t11937 : Card gy true := ⟨Group148.side11937,Group148.side11937_sound⟩
def t11938 : Card gy true := ⟨Group148.side11938,Group148.side11938_sound⟩
def t11939 : Card gx false := ⟨Group148.side11939,Group148.side11939_sound⟩
def t11940 : Card gx false := ⟨Group148.side11940,Group148.side11940_sound⟩
def t11941 : Card gx false := ⟨Group148.side11941,Group148.side11941_sound⟩
def t11942 : Card gx false := ⟨Group148.side11942,Group148.side11942_sound⟩
def t11943 : Card gx false := ⟨Group148.side11943,Group148.side11943_sound⟩
def t11944 : Card gx false := ⟨Group148.side11944,Group148.side11944_sound⟩
def t11945 : Card gx false := ⟨Group148.side11945,Group148.side11945_sound⟩
def t11946 : Card gx false := ⟨Group148.side11946,Group148.side11946_sound⟩
def t11947 : Card gx false := ⟨Group148.side11947,Group148.side11947_sound⟩
def t11948 : Card gy true := ⟨Group148.side11948,Group148.side11948_sound⟩
def t11949 : Card gx false := ⟨Group148.side11949,Group148.side11949_sound⟩
def t11950 : Card gx false := ⟨Group148.side11950,Group148.side11950_sound⟩
def t11951 : Card gx false := ⟨Group148.side11951,Group148.side11951_sound⟩
def t11952 : Card gx false := ⟨Group148.side11952,Group148.side11952_sound⟩
def t11953 : Card gx false := ⟨Group149.side11953,Group149.side11953_sound⟩
def t11954 : Card gx false := ⟨Group149.side11954,Group149.side11954_sound⟩
def t11955 : Card gx false := ⟨Group149.side11955,Group149.side11955_sound⟩
def t11956 : Card gx false := ⟨Group149.side11956,Group149.side11956_sound⟩
def t11957 : Card gx false := ⟨Group149.side11957,Group149.side11957_sound⟩
def t11958 : Card gx false := ⟨Group149.side11958,Group149.side11958_sound⟩
def t11959 : Card gx false := ⟨Group149.side11959,Group149.side11959_sound⟩
def t11960 : Card gx false := ⟨Group149.side11960,Group149.side11960_sound⟩
def t11961 : Card gx false := ⟨Group149.side11961,Group149.side11961_sound⟩
def t11962 : Card gx false := ⟨Group149.side11962,Group149.side11962_sound⟩
def t11963 : Card gx false := ⟨Group149.side11963,Group149.side11963_sound⟩
def t11964 : Card gx false := ⟨Group149.side11964,Group149.side11964_sound⟩
def t11965 : Card gx false := ⟨Group149.side11965,Group149.side11965_sound⟩
def t11966 : Card gx false := ⟨Group149.side11966,Group149.side11966_sound⟩
def t11967 : Card gx false := ⟨Group149.side11967,Group149.side11967_sound⟩
def t11968 : Card gx false := ⟨Group149.side11968,Group149.side11968_sound⟩
def t11969 : Card gx false := ⟨Group149.side11969,Group149.side11969_sound⟩
def t11970 : Card gx false := ⟨Group149.side11970,Group149.side11970_sound⟩
def t11971 : Card gx false := ⟨Group149.side11971,Group149.side11971_sound⟩
def t11972 : Card gx false := ⟨Group149.side11972,Group149.side11972_sound⟩
def t11973 : Card gx false := ⟨Group149.side11973,Group149.side11973_sound⟩
def t11974 : Card gx false := ⟨Group149.side11974,Group149.side11974_sound⟩
def t11975 : Card gx false := ⟨Group149.side11975,Group149.side11975_sound⟩
def t11976 : Card gx false := ⟨Group149.side11976,Group149.side11976_sound⟩
def t11977 : Card gx false := ⟨Group149.side11977,Group149.side11977_sound⟩
def t11978 : Card gx false := ⟨Group149.side11978,Group149.side11978_sound⟩
def t11979 : Card gx false := ⟨Group149.side11979,Group149.side11979_sound⟩
def t11980 : Card gx false := ⟨Group149.side11980,Group149.side11980_sound⟩
def t11981 : Card gx false := ⟨Group149.side11981,Group149.side11981_sound⟩
def t11982 : Card gx false := ⟨Group149.side11982,Group149.side11982_sound⟩
def t11983 : Card gx false := ⟨Group149.side11983,Group149.side11983_sound⟩
def t11984 : Card gx false := ⟨Group149.side11984,Group149.side11984_sound⟩
def t11985 : Card gx false := ⟨Group149.side11985,Group149.side11985_sound⟩
def t11986 : Card gx false := ⟨Group149.side11986,Group149.side11986_sound⟩
def t11987 : Card gx false := ⟨Group149.side11987,Group149.side11987_sound⟩
def t11988 : Card gx false := ⟨Group149.side11988,Group149.side11988_sound⟩
def t11989 : Card gx false := ⟨Group149.side11989,Group149.side11989_sound⟩
def t11990 : Card gx false := ⟨Group149.side11990,Group149.side11990_sound⟩
def t11991 : Card gx false := ⟨Group149.side11991,Group149.side11991_sound⟩
def t11992 : Card gx false := ⟨Group149.side11992,Group149.side11992_sound⟩
def t11993 : Card gx false := ⟨Group149.side11993,Group149.side11993_sound⟩
def t11994 : Card gx false := ⟨Group149.side11994,Group149.side11994_sound⟩
def t11995 : Card gx false := ⟨Group149.side11995,Group149.side11995_sound⟩
def t11996 : Card gx false := ⟨Group149.side11996,Group149.side11996_sound⟩
def t11997 : Card gx false := ⟨Group149.side11997,Group149.side11997_sound⟩
def t11998 : Card gx false := ⟨Group149.side11998,Group149.side11998_sound⟩
def t11999 : Card gx false := ⟨Group149.side11999,Group149.side11999_sound⟩
def t12000 : Card gx false := ⟨Group149.side12000,Group149.side12000_sound⟩
def t12001 : Card gx false := ⟨Group149.side12001,Group149.side12001_sound⟩
def t12002 : Card gx false := ⟨Group149.side12002,Group149.side12002_sound⟩
def t12003 : Card gx false := ⟨Group149.side12003,Group149.side12003_sound⟩
def t12004 : Card gx false := ⟨Group149.side12004,Group149.side12004_sound⟩
def t12005 : Card gx false := ⟨Group149.side12005,Group149.side12005_sound⟩
def t12006 : Card gx false := ⟨Group149.side12006,Group149.side12006_sound⟩
def t12007 : Card gx false := ⟨Group149.side12007,Group149.side12007_sound⟩
def t12008 : Card gx false := ⟨Group149.side12008,Group149.side12008_sound⟩
def t12009 : Card gx false := ⟨Group149.side12009,Group149.side12009_sound⟩
def t12010 : Card gx false := ⟨Group149.side12010,Group149.side12010_sound⟩
def t12011 : Card gx false := ⟨Group149.side12011,Group149.side12011_sound⟩
def t12012 : Card gx false := ⟨Group150.side12012,Group150.side12012_sound⟩
def t12013 : Card gx false := ⟨Group150.side12013,Group150.side12013_sound⟩
def t12014 : Card gx false := ⟨Group150.side12014,Group150.side12014_sound⟩
def t12015 : Card gx false := ⟨Group150.side12015,Group150.side12015_sound⟩
def t12016 : Card gx false := ⟨Group150.side12016,Group150.side12016_sound⟩
def t12017 : Card gx false := ⟨Group150.side12017,Group150.side12017_sound⟩
def t12018 : Card gx false := ⟨Group150.side12018,Group150.side12018_sound⟩
def t12019 : Card gx false := ⟨Group150.side12019,Group150.side12019_sound⟩
def t12020 : Card gx false := ⟨Group150.side12020,Group150.side12020_sound⟩
def t12021 : Card gx false := ⟨Group150.side12021,Group150.side12021_sound⟩
def t12022 : Card gx false := ⟨Group150.side12022,Group150.side12022_sound⟩
def t12023 : Card gx false := ⟨Group150.side12023,Group150.side12023_sound⟩
def t12024 : Card gx false := ⟨Group150.side12024,Group150.side12024_sound⟩
def t12025 : Card gx false := ⟨Group150.side12025,Group150.side12025_sound⟩
def t12026 : Card gx false := ⟨Group150.side12026,Group150.side12026_sound⟩
def t12027 : Card gx false := ⟨Group150.side12027,Group150.side12027_sound⟩
def t12028 : Card gx false := ⟨Group150.side12028,Group150.side12028_sound⟩
def t12029 : Card gx false := ⟨Group150.side12029,Group150.side12029_sound⟩
def t12030 : Card gx false := ⟨Group150.side12030,Group150.side12030_sound⟩
def t12031 : Card gx false := ⟨Group150.side12031,Group150.side12031_sound⟩
def t12032 : Card gx false := ⟨Group150.side12032,Group150.side12032_sound⟩
def t12033 : Card gx false := ⟨Group150.side12033,Group150.side12033_sound⟩
def t12034 : Card gx false := ⟨Group150.side12034,Group150.side12034_sound⟩
def t12035 : Card gx false := ⟨Group150.side12035,Group150.side12035_sound⟩
def t12036 : Card gx false := ⟨Group150.side12036,Group150.side12036_sound⟩
def t12037 : Card gx false := ⟨Group150.side12037,Group150.side12037_sound⟩
def t12038 : Card gx false := ⟨Group150.side12038,Group150.side12038_sound⟩
def t12039 : Card gx false := ⟨Group150.side12039,Group150.side12039_sound⟩
def t12040 : Card gx false := ⟨Group150.side12040,Group150.side12040_sound⟩
def t12041 : Card gx false := ⟨Group150.side12041,Group150.side12041_sound⟩
def t12042 : Card gx false := ⟨Group150.side12042,Group150.side12042_sound⟩
def t12043 : Card gx false := ⟨Group150.side12043,Group150.side12043_sound⟩
def t12044 : Card gx false := ⟨Group150.side12044,Group150.side12044_sound⟩
def t12045 : Card gx false := ⟨Group150.side12045,Group150.side12045_sound⟩
def t12046 : Card gx false := ⟨Group150.side12046,Group150.side12046_sound⟩
def t12047 : Card gx false := ⟨Group150.side12047,Group150.side12047_sound⟩
def t12048 : Card gx false := ⟨Group150.side12048,Group150.side12048_sound⟩
def t12049 : Card gx false := ⟨Group150.side12049,Group150.side12049_sound⟩
def t12050 : Card gx false := ⟨Group150.side12050,Group150.side12050_sound⟩
def t12051 : Card gx false := ⟨Group150.side12051,Group150.side12051_sound⟩
def t12052 : Card gx false := ⟨Group150.side12052,Group150.side12052_sound⟩
def t12053 : Card gx false := ⟨Group150.side12053,Group150.side12053_sound⟩
def t12054 : Card gx false := ⟨Group150.side12054,Group150.side12054_sound⟩
def t12055 : Card gx false := ⟨Group150.side12055,Group150.side12055_sound⟩
def t12056 : Card gx false := ⟨Group150.side12056,Group150.side12056_sound⟩
def t12057 : Card gx false := ⟨Group150.side12057,Group150.side12057_sound⟩
def t12058 : Card gx false := ⟨Group150.side12058,Group150.side12058_sound⟩
def t12059 : Card gx false := ⟨Group150.side12059,Group150.side12059_sound⟩
def t12060 : Card gx false := ⟨Group150.side12060,Group150.side12060_sound⟩
def t12061 : Card gx false := ⟨Group150.side12061,Group150.side12061_sound⟩
def t12062 : Card gx false := ⟨Group150.side12062,Group150.side12062_sound⟩
def t12063 : Card gx false := ⟨Group150.side12063,Group150.side12063_sound⟩
def t12064 : Card gx false := ⟨Group150.side12064,Group150.side12064_sound⟩
def t12065 : Card gx false := ⟨Group150.side12065,Group150.side12065_sound⟩
def t12066 : Card gx false := ⟨Group150.side12066,Group150.side12066_sound⟩
def t12067 : Card gx false := ⟨Group150.side12067,Group150.side12067_sound⟩
def t12068 : Card gx false := ⟨Group150.side12068,Group150.side12068_sound⟩
def t12069 : Card gx false := ⟨Group150.side12069,Group150.side12069_sound⟩
def t12070 : Card gx false := ⟨Group150.side12070,Group150.side12070_sound⟩
def t12071 : Card gx false := ⟨Group150.side12071,Group150.side12071_sound⟩
def t12072 : Card gx false := ⟨Group150.side12072,Group150.side12072_sound⟩
def t12073 : Card gx false := ⟨Group150.side12073,Group150.side12073_sound⟩
def t12074 : Card gx false := ⟨Group150.side12074,Group150.side12074_sound⟩
def t12075 : Card gx false := ⟨Group150.side12075,Group150.side12075_sound⟩
def t12076 : Card gx false := ⟨Group150.side12076,Group150.side12076_sound⟩
def t12077 : Card gx false := ⟨Group150.side12077,Group150.side12077_sound⟩
def t12078 : Card gx false := ⟨Group150.side12078,Group150.side12078_sound⟩
def t12079 : Card gx false := ⟨Group150.side12079,Group150.side12079_sound⟩
def t12080 : Card gx false := ⟨Group150.side12080,Group150.side12080_sound⟩
def t12081 : Card gx false := ⟨Group150.side12081,Group150.side12081_sound⟩
def t12082 : Card gx false := ⟨Group150.side12082,Group150.side12082_sound⟩
def t12083 : Card gx false := ⟨Group150.side12083,Group150.side12083_sound⟩
def t12084 : Card gx false := ⟨Group150.side12084,Group150.side12084_sound⟩
def t12085 : Card gx false := ⟨Group150.side12085,Group150.side12085_sound⟩
def t12086 : Card gx false := ⟨Group150.side12086,Group150.side12086_sound⟩
def t12087 : Card gx false := ⟨Group150.side12087,Group150.side12087_sound⟩
def t12088 : Card gx false := ⟨Group150.side12088,Group150.side12088_sound⟩
def t12089 : Card gx false := ⟨Group150.side12089,Group150.side12089_sound⟩
def t12090 : Card gx false := ⟨Group150.side12090,Group150.side12090_sound⟩
def t12091 : Card gx false := ⟨Group150.side12091,Group150.side12091_sound⟩
def t12092 : Card gx false := ⟨Group150.side12092,Group150.side12092_sound⟩
def t12093 : Card gx false := ⟨Group150.side12093,Group150.side12093_sound⟩
def t12094 : Card gx false := ⟨Group150.side12094,Group150.side12094_sound⟩
def t12095 : Card gx false := ⟨Group150.side12095,Group150.side12095_sound⟩
def t12096 : Card gx false := ⟨Group150.side12096,Group150.side12096_sound⟩
def t12097 : Card gx false := ⟨Group150.side12097,Group150.side12097_sound⟩
def t12098 : Card gx false := ⟨Group150.side12098,Group150.side12098_sound⟩
def t12099 : Card gx false := ⟨Group150.side12099,Group150.side12099_sound⟩
def t12100 : Card gx false := ⟨Group150.side12100,Group150.side12100_sound⟩
def t12101 : Card gx false := ⟨Group150.side12101,Group150.side12101_sound⟩
def t12102 : Card gx false := ⟨Group150.side12102,Group150.side12102_sound⟩
def t12103 : Card gx false := ⟨Group150.side12103,Group150.side12103_sound⟩
def t12104 : Card gx false := ⟨Group150.side12104,Group150.side12104_sound⟩
def t12105 : Card gx false := ⟨Group150.side12105,Group150.side12105_sound⟩
def t12106 : Card gx false := ⟨Group150.side12106,Group150.side12106_sound⟩
def t12107 : Card gx false := ⟨Group150.side12107,Group150.side12107_sound⟩
def t12108 : Card gx false := ⟨Group150.side12108,Group150.side12108_sound⟩
def t12109 : Card gx false := ⟨Group150.side12109,Group150.side12109_sound⟩
def t12110 : Card gx false := ⟨Group150.side12110,Group150.side12110_sound⟩
def t12111 : Card gx false := ⟨Group150.side12111,Group150.side12111_sound⟩
def t12112 : Card gx false := ⟨Group150.side12112,Group150.side12112_sound⟩
def t12113 : Card gx false := ⟨Group150.side12113,Group150.side12113_sound⟩
def t12114 : Card gx false := ⟨Group150.side12114,Group150.side12114_sound⟩
def t12115 : Card gx false := ⟨Group150.side12115,Group150.side12115_sound⟩
def t12116 : Card gx false := ⟨Group150.side12116,Group150.side12116_sound⟩
def t12117 : Card gx false := ⟨Group150.side12117,Group150.side12117_sound⟩
def t09858 : Card gy true := ⟨Group127.side09858,Group127.side09858_sound⟩
def t12118 : Card gx false := ⟨Group151.side12118,Group151.side12118_sound⟩
def t12119 : Card gx false := ⟨Group151.side12119,Group151.side12119_sound⟩
def t12120 : Card gx false := ⟨Group151.side12120,Group151.side12120_sound⟩
def t12121 : Card gx false := ⟨Group151.side12121,Group151.side12121_sound⟩
def t12122 : Card gx false := ⟨Group151.side12122,Group151.side12122_sound⟩
def t12123 : Card gx false := ⟨Group151.side12123,Group151.side12123_sound⟩
def t12124 : Card gx false := ⟨Group151.side12124,Group151.side12124_sound⟩
def t09401 : Card gy true := ⟨Group123.side09401,Group123.side09401_sound⟩
def t12125 : Card gx false := ⟨Group151.side12125,Group151.side12125_sound⟩
def t12126 : Card gx false := ⟨Group151.side12126,Group151.side12126_sound⟩
def t12127 : Card gx false := ⟨Group151.side12127,Group151.side12127_sound⟩
def t12128 : Card gx false := ⟨Group151.side12128,Group151.side12128_sound⟩
def t12129 : Card gx false := ⟨Group151.side12129,Group151.side12129_sound⟩
def t12130 : Card gx false := ⟨Group151.side12130,Group151.side12130_sound⟩
def t12131 : Card gx false := ⟨Group151.side12131,Group151.side12131_sound⟩
def t12132 : Card gx false := ⟨Group151.side12132,Group151.side12132_sound⟩
def t12133 : Card gx false := ⟨Group151.side12133,Group151.side12133_sound⟩
def t12134 : Card gx false := ⟨Group151.side12134,Group151.side12134_sound⟩
def t12135 : Card gx false := ⟨Group151.side12135,Group151.side12135_sound⟩
def t12136 : Card gx false := ⟨Group151.side12136,Group151.side12136_sound⟩
def t12137 : Card gx false := ⟨Group151.side12137,Group151.side12137_sound⟩
def t12138 : Card gx false := ⟨Group151.side12138,Group151.side12138_sound⟩
def t12139 : Card gx false := ⟨Group151.side12139,Group151.side12139_sound⟩
def t12140 : Card gx false := ⟨Group151.side12140,Group151.side12140_sound⟩
def t12141 : Card gx false := ⟨Group151.side12141,Group151.side12141_sound⟩
def t12142 : Card gx false := ⟨Group151.side12142,Group151.side12142_sound⟩
def t12143 : Card gx false := ⟨Group151.side12143,Group151.side12143_sound⟩
def t12144 : Card gx false := ⟨Group151.side12144,Group151.side12144_sound⟩
def t12145 : Card gx false := ⟨Group151.side12145,Group151.side12145_sound⟩
def t12146 : Card gx false := ⟨Group151.side12146,Group151.side12146_sound⟩
def t12147 : Card gx false := ⟨Group151.side12147,Group151.side12147_sound⟩
def t12148 : Card gx false := ⟨Group151.side12148,Group151.side12148_sound⟩
def t12149 : Card gx false := ⟨Group151.side12149,Group151.side12149_sound⟩
def t12150 : Card gx false := ⟨Group151.side12150,Group151.side12150_sound⟩
def t12151 : Card gx false := ⟨Group151.side12151,Group151.side12151_sound⟩
def t12152 : Card gx false := ⟨Group151.side12152,Group151.side12152_sound⟩
def t12153 : Card gx false := ⟨Group151.side12153,Group151.side12153_sound⟩
def t12154 : Card gx false := ⟨Group151.side12154,Group151.side12154_sound⟩
def t09889 : Card gy true := ⟨Group127.side09889,Group127.side09889_sound⟩
def t09890 : Card gy true := ⟨Group127.side09890,Group127.side09890_sound⟩
def t12155 : Card gx false := ⟨Group151.side12155,Group151.side12155_sound⟩
def t12156 : Card gx false := ⟨Group151.side12156,Group151.side12156_sound⟩
def t09863 : Card gy true := ⟨Group127.side09863,Group127.side09863_sound⟩
def t09870 : Card gy true := ⟨Group127.side09870,Group127.side09870_sound⟩
def t12157 : Card gx false := ⟨Group151.side12157,Group151.side12157_sound⟩
def t12158 : Card gx false := ⟨Group151.side12158,Group151.side12158_sound⟩
def t12159 : Card gx false := ⟨Group151.side12159,Group151.side12159_sound⟩
def t12160 : Card gx false := ⟨Group151.side12160,Group151.side12160_sound⟩
def t12161 : Card gx false := ⟨Group151.side12161,Group151.side12161_sound⟩
def t12162 : Card gx false := ⟨Group151.side12162,Group151.side12162_sound⟩
def t09917 : Card gy true := ⟨Group127.side09917,Group127.side09917_sound⟩
def t09904 : Card gy true := ⟨Group127.side09904,Group127.side09904_sound⟩
def t12163 : Card gx false := ⟨Group151.side12163,Group151.side12163_sound⟩
def t12164 : Card gx false := ⟨Group151.side12164,Group151.side12164_sound⟩
def t12165 : Card gx false := ⟨Group151.side12165,Group151.side12165_sound⟩
def t12166 : Card gx false := ⟨Group151.side12166,Group151.side12166_sound⟩
def t12167 : Card gx false := ⟨Group151.side12167,Group151.side12167_sound⟩
def t12168 : Card gx false := ⟨Group151.side12168,Group151.side12168_sound⟩
def t12169 : Card gy true := ⟨Group151.side12169,Group151.side12169_sound⟩
def t12170 : Card gy true := ⟨Group151.side12170,Group151.side12170_sound⟩
def t12171 : Card gy true := ⟨Group151.side12171,Group151.side12171_sound⟩
def t12172 : Card gy true := ⟨Group151.side12172,Group151.side12172_sound⟩
def t12173 : Card gx false := ⟨Group151.side12173,Group151.side12173_sound⟩
def t12174 : Card gx false := ⟨Group151.side12174,Group151.side12174_sound⟩
def t12175 : Card gx false := ⟨Group151.side12175,Group151.side12175_sound⟩
def t12176 : Card gx false := ⟨Group151.side12176,Group151.side12176_sound⟩
def t12177 : Card gx false := ⟨Group151.side12177,Group151.side12177_sound⟩
def t12178 : Card gx false := ⟨Group151.side12178,Group151.side12178_sound⟩
def t12179 : Card gx false := ⟨Group151.side12179,Group151.side12179_sound⟩
def t12180 : Card gx false := ⟨Group151.side12180,Group151.side12180_sound⟩
def t12181 : Card gx false := ⟨Group151.side12181,Group151.side12181_sound⟩
def t12182 : Card gx false := ⟨Group151.side12182,Group151.side12182_sound⟩
def t12183 : Card gx false := ⟨Group151.side12183,Group151.side12183_sound⟩
def t12184 : Card gx false := ⟨Group151.side12184,Group151.side12184_sound⟩
def t12185 : Card gx false := ⟨Group151.side12185,Group151.side12185_sound⟩
def t12186 : Card gx false := ⟨Group151.side12186,Group151.side12186_sound⟩
def t12187 : Card gx false := ⟨Group151.side12187,Group151.side12187_sound⟩
def t12188 : Card gx false := ⟨Group151.side12188,Group151.side12188_sound⟩
def t12189 : Card gx false := ⟨Group151.side12189,Group151.side12189_sound⟩
def t09903 : Card gy true := ⟨Group127.side09903,Group127.side09903_sound⟩
def t09916 : Card gy true := ⟨Group127.side09916,Group127.side09916_sound⟩
def t09944 : Card gy true := ⟨Group128.side09944,Group128.side09944_sound⟩
def t09945 : Card gy true := ⟨Group128.side09945,Group128.side09945_sound⟩
def t12190 : Card gx false := ⟨Group151.side12190,Group151.side12190_sound⟩
def t12191 : Card gx false := ⟨Group151.side12191,Group151.side12191_sound⟩
def t12192 : Card gx false := ⟨Group151.side12192,Group151.side12192_sound⟩
def t12193 : Card gx false := ⟨Group151.side12193,Group151.side12193_sound⟩
def t12194 : Card gx false := ⟨Group151.side12194,Group151.side12194_sound⟩
def t12195 : Card gx false := ⟨Group151.side12195,Group151.side12195_sound⟩
def t12196 : Card gx false := ⟨Group151.side12196,Group151.side12196_sound⟩
def t12197 : Card gx false := ⟨Group151.side12197,Group151.side12197_sound⟩
def t12198 : Card gx false := ⟨Group151.side12198,Group151.side12198_sound⟩
def t12199 : Card gx false := ⟨Group151.side12199,Group151.side12199_sound⟩
def t12200 : Card gx false := ⟨Group151.side12200,Group151.side12200_sound⟩
def t12201 : Card gx false := ⟨Group151.side12201,Group151.side12201_sound⟩
def t12202 : Card gx false := ⟨Group151.side12202,Group151.side12202_sound⟩
def t12203 : Card gx false := ⟨Group151.side12203,Group151.side12203_sound⟩
def t12204 : Card gx false := ⟨Group151.side12204,Group151.side12204_sound⟩
def t12205 : Card gx false := ⟨Group151.side12205,Group151.side12205_sound⟩
def t12206 : Card gx false := ⟨Group151.side12206,Group151.side12206_sound⟩
def t12207 : Card gx false := ⟨Group151.side12207,Group151.side12207_sound⟩
def t12208 : Card gx false := ⟨Group151.side12208,Group151.side12208_sound⟩
def t12209 : Card gx false := ⟨Group151.side12209,Group151.side12209_sound⟩
def t12210 : Card gx false := ⟨Group151.side12210,Group151.side12210_sound⟩
def t09925 : Card gy true := ⟨Group128.side09925,Group128.side09925_sound⟩
def t12211 : Card gx false := ⟨Group151.side12211,Group151.side12211_sound⟩
def t12212 : Card gx false := ⟨Group151.side12212,Group151.side12212_sound⟩
def t12213 : Card gx false := ⟨Group151.side12213,Group151.side12213_sound⟩
def t12214 : Card gy true := ⟨Group151.side12214,Group151.side12214_sound⟩
def t12215 : Card gy true := ⟨Group151.side12215,Group151.side12215_sound⟩
def t12216 : Card gy true := ⟨Group151.side12216,Group151.side12216_sound⟩
def t12217 : Card gy true := ⟨Group151.side12217,Group151.side12217_sound⟩
def t12218 : Card gx false := ⟨Group151.side12218,Group151.side12218_sound⟩
def t12219 : Card gx false := ⟨Group151.side12219,Group151.side12219_sound⟩
def t12220 : Card gx false := ⟨Group151.side12220,Group151.side12220_sound⟩
def t12221 : Card gx false := ⟨Group151.side12221,Group151.side12221_sound⟩
def t12222 : Card gx false := ⟨Group151.side12222,Group151.side12222_sound⟩
def t12223 : Card gx false := ⟨Group151.side12223,Group151.side12223_sound⟩
def t12224 : Card gx false := ⟨Group151.side12224,Group151.side12224_sound⟩
def t12225 : Card gx false := ⟨Group151.side12225,Group151.side12225_sound⟩
def t12226 : Card gx false := ⟨Group151.side12226,Group151.side12226_sound⟩
def t12227 : Card gx false := ⟨Group152.side12227,Group152.side12227_sound⟩
def t12228 : Card gx false := ⟨Group152.side12228,Group152.side12228_sound⟩
def t12229 : Card gx false := ⟨Group152.side12229,Group152.side12229_sound⟩
def t12230 : Card gx false := ⟨Group152.side12230,Group152.side12230_sound⟩
def t12231 : Card gx false := ⟨Group152.side12231,Group152.side12231_sound⟩
def t12232 : Card gx false := ⟨Group152.side12232,Group152.side12232_sound⟩
def t12233 : Card gx false := ⟨Group152.side12233,Group152.side12233_sound⟩
def t12234 : Card gx false := ⟨Group152.side12234,Group152.side12234_sound⟩
def t12235 : Card gx false := ⟨Group152.side12235,Group152.side12235_sound⟩
def t12236 : Card gx false := ⟨Group152.side12236,Group152.side12236_sound⟩
def t12237 : Card gx false := ⟨Group152.side12237,Group152.side12237_sound⟩
def t12238 : Card gx false := ⟨Group152.side12238,Group152.side12238_sound⟩
def t12239 : Card gx false := ⟨Group152.side12239,Group152.side12239_sound⟩
def t12240 : Card gx false := ⟨Group152.side12240,Group152.side12240_sound⟩
def t12241 : Card gx false := ⟨Group152.side12241,Group152.side12241_sound⟩
def t12242 : Card gx false := ⟨Group152.side12242,Group152.side12242_sound⟩
def t12243 : Card gx false := ⟨Group152.side12243,Group152.side12243_sound⟩
def t12244 : Card gx false := ⟨Group152.side12244,Group152.side12244_sound⟩
def t12245 : Card gx false := ⟨Group152.side12245,Group152.side12245_sound⟩
def t12246 : Card gx false := ⟨Group152.side12246,Group152.side12246_sound⟩
def t12247 : Card gx false := ⟨Group152.side12247,Group152.side12247_sound⟩
def t12248 : Card gx false := ⟨Group152.side12248,Group152.side12248_sound⟩
def t12249 : Card gx false := ⟨Group152.side12249,Group152.side12249_sound⟩
def t12250 : Card gx false := ⟨Group152.side12250,Group152.side12250_sound⟩
def t12251 : Card gx false := ⟨Group152.side12251,Group152.side12251_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t11699 t09380)
(.right false 132500000000000000000000000
(.stop 63 t11700 t09382)
(.left false 375000000000000000000000000
(.stop 63 t11701 t09383)
(.stop 95 t11702 t09383))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t11703 t09385)
(.right false 397500000000000000000000000
(.stop 63 t11704 t09388)
(.stop 95 t11704 t09390)))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t11701 t09388)
(.stop 95 t11702 t09388))
(.left false 375000000000000000000000000
(.stop 95 t11701 t09390)
(.right true 41250000000000000000000000
(.stop 95 t11702 t09397)
(.stop 95 t11702 t09396))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11705 t09382)
(.left false 750000000000000000000000000
(.stop 95 t11706 t09383)
(.stop 95 t11707 t09383)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11706 t09395)
(.stop 95 t11706 t09394))
(.right true 41250000000000000000000000
(.stop 95 t11707 t09395)
(.stop 95 t11707 t09394)))
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11706 t09397)
(.stop 95 t11706 t09396))
(.right true 41250000000000000000000000
(.stop 95 t11707 t09397)
(.stop 95 t11707 t09396))))))

theorem tree11_ok : Route.test 92 359 62268201848147 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11699 t09398)
(.right false 198750000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t11703 t09399)
(.stop 95 t11704 t09399))
(.left false 125000000000000000000000000
(.stop 95 t11703 t09400)
(.right true 76250000000000000000000000
(.stop 95 t11704 t09411)
(.stop 95 t11704 t09412)))))
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11700 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11700 t09933)
(.stop 95 t11700 t09934)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11700 t09897)
(.stop 95 t11700 t09898))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11701 t09411)
(.stop 95 t11701 t09412))
(.right true 76250000000000000000000000
(.stop 95 t11702 t09411)
(.stop 95 t11702 t09412))))))
(.left false 250000000000000000000000000
(.right false 397500000000000000000000000
(.left false 125000000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t11703 t09402)
(.stop 95 t11703 t09403))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11704 t09413)
(.stop 95 t11704 t09414))
(.left false 187500000000000000000000000
(.stop 127 t11708 t09403)
(.stop 127 t11709 t09403))))
(.left false 125000000000000000000000000
(.stop 127 t11703 t09404)
(.left false 187500000000000000000000000
(.stop 127 t11708 t09404)
(.right true 76250000000000000000000000
(.stop 95 t11709 t09419)
(.stop 127 t11709 t09420)))))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11701 t09413)
(.stop 127 t11701 t09414))
(.left true 41250000000000000000000000
(.stop 127 t11711 t09403)
(.right true 76250000000000000000000000
(.stop 95 t11710 t09880)
(.stop 127 t11710 t09881))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11702 t09413)
(.left true 41250000000000000000000000
(.stop 95 t11713 t09414)
(.stop 127 t11712 t09414)))
(.left true 41250000000000000000000000
(.stop 127 t11713 t09403)
(.right true 76250000000000000000000000
(.stop 95 t11712 t09880)
(.stop 127 t11712 t09881)))))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.stop 191 t11711 t09404)
(.right true 76250000000000000000000000
(.stop 95 t11710 t09419)
(.right true 102812500000000000000000000
(.stop 95 t11710 t09954)
(.stop 127 t11710 t09955))))
(.left true 41250000000000000000000000
(.stop 255 t11713 t09404)
(.right true 76250000000000000000000000
(.stop 95 t11712 t09419)
(.right true 102812500000000000000000000
(.stop 95 t11712 t09954)
(.stop 127 t11712 t09955))))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11706 t09895)
(.stop 95 t11706 t09896))
(.right false 66250000000000000000000000
(.stop 95 t11707 t09895)
(.stop 127 t11707 t09896)))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11706 t09897)
(.stop 95 t11706 t09898))
(.right true 76250000000000000000000000
(.stop 95 t11707 t09897)
(.stop 95 t11707 t09898)))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11706 t09411)
(.right true 102812500000000000000000000
(.stop 95 t11706 t11714)
(.stop 95 t11706 t11715)))
(.right true 76250000000000000000000000
(.stop 95 t11707 t09411)
(.right true 102812500000000000000000000
(.stop 95 t11707 t11714)
(.stop 95 t11707 t11715))))))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11706 t09413)
(.left true 41250000000000000000000000
(.stop 127 t11717 t09414)
(.stop 127 t11716 t09414)))
(.left true 41250000000000000000000000
(.stop 191 t11717 t09403)
(.right true 76250000000000000000000000
(.stop 95 t11716 t09880)
(.stop 159 t11716 t09881))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11707 t09413)
(.left true 41250000000000000000000000
(.stop 127 t11719 t09414)
(.stop 127 t11718 t09414)))
(.left true 41250000000000000000000000
(.stop 191 t11719 t09403)
(.right true 76250000000000000000000000
(.stop 95 t11718 t09880)
(.stop 159 t11718 t09881)))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11717 t09419)
(.stop 191 t11717 t09420))
(.right true 76250000000000000000000000
(.stop 95 t11716 t09419)
(.right true 102812500000000000000000000
(.stop 95 t11716 t09954)
(.stop 191 t11716 t09955))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11719 t09419)
(.stop 191 t11719 t09420))
(.right true 76250000000000000000000000
(.stop 95 t11718 t09419)
(.right true 102812500000000000000000000
(.stop 95 t11718 t09954)
(.stop 159 t11718 t09955))))))))

theorem tree10_ok : Route.test 92 359 62268201848147 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t11720 t09380)
(.left true 228847656250000000000000000
(.stop 95 t11721 t09380)
(.stop 95 t11722 t09380)))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11723 t09382)
(.stop 95 t11723 t09383))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11724 t09382)
(.stop 95 t11724 t09383))
(.left false 187500000000000000000000000
(.stop 95 t11725 t09380)
(.stop 95 t11726 t09380)))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11720 t09388)
(.stop 95 t11720 t09390))
(.left true 228847656250000000000000000
(.stop 127 t11721 t09385)
(.right false 397500000000000000000000000
(.stop 95 t11722 t09388)
(.stop 95 t11722 t09390))))
(.left true 132265625000000000000000000
(.left false 187500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11727 t09388)
(.stop 95 t11727 t09390))
(.right false 397500000000000000000000000
(.stop 95 t11728 t09388)
(.stop 95 t11728 t09390)))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t11729 t09385)
(.right false 397500000000000000000000000
(.stop 95 t11730 t09388)
(.stop 95 t11730 t09390)))
(.left false 187500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11725 t09388)
(.stop 95 t11725 t09390))
(.right false 397500000000000000000000000
(.stop 95 t11726 t09388)
(.stop 95 t11726 t09390)))))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t11731 t09380)
(.stop 95 t11732 t09380))
(.left false 62500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11731 t09388)
(.stop 95 t11731 t09390))
(.right false 397500000000000000000000000
(.stop 95 t11732 t09388)
(.stop 95 t11732 t09390))))
(.right false 265000000000000000000000000
(.stop 95 t11733 t09380)
(.left false 62500000000000000000000000
(.stop 95 t11734 t09385)
(.left true 639321289062500000000000000
(.stop 63 t11735 t09385)
(.stop 63 t11736 t09385)))))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t11737 t09380)
(.left true 446157226562500000000000000
(.stop 95 t11738 t09380)
(.stop 95 t11739 t09380)))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11740 t09385)
(.right false 397500000000000000000000000
(.stop 63 t11741 t09388)
(.stop 95 t11741 t09390)))
(.left true 446157226562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t11738 t09388)
(.stop 95 t11738 t09390))
(.right false 397500000000000000000000000
(.stop 95 t11739 t09388)
(.stop 95 t11739 t09390)))))
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t11742 t09380)
(.left true 639321289062500000000000000
(.stop 63 t11743 t09380)
(.stop 63 t11744 t09380)))
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 63 t11745 t09388)
(.stop 63 t11745 t09390))
(.stop 95 t11746 t09385))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t11743 t09388)
(.stop 95 t11743 t09390))
(.right false 397500000000000000000000000
(.stop 63 t11744 t09388)
(.stop 95 t11744 t09390)))))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t11747 t09380)
(.left true 871118164062500000000000000
(.stop 63 t11748 t09385)
(.stop 47 t11749 t09385)))
(.stop 47 t11750 t09617))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t11751 t09380)
(.stop 63 t11752 t09380))
(.left false 187500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t11753 t09385)
(.stop 47 t11754 t09385))
(.left true 871118164062500000000000000
(.stop 63 t11755 t09385)
(.stop 47 t11756 t09385))))
(.right false 265000000000000000000000000
(.stop 47 t11757 t09380)
(.stop 47 t11757 t09385))))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11758 t09382)
(.stop 95 t11758 t09383))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11759 t09382)
(.left false 312500000000000000000000000
(.stop 95 t11760 t09383)
(.stop 95 t11761 t09383)))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11762 t09382)
(.stop 95 t11762 t09383))
(.right false 132500000000000000000000000
(.stop 95 t11763 t09382)
(.stop 95 t11763 t09383)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11758 t09395)
(.stop 95 t11758 t09394))
(.right true 41250000000000000000000000
(.stop 95 t11758 t09397)
(.stop 95 t11758 t09396)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t11760 t09388)
(.stop 95 t11761 t09388))
(.left false 312500000000000000000000000
(.stop 95 t11760 t09390)
(.stop 95 t11761 t09390)))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11762 t09388)
(.stop 127 t11762 t09390))
(.right false 397500000000000000000000000
(.stop 127 t11763 t09388)
(.left true 291625976562500000000000000
(.stop 95 t11764 t09390)
(.stop 95 t11765 t09390)))))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11766 t09382)
(.stop 95 t11766 t09383))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11767 t09382)
(.stop 95 t11767 t09383))
(.right false 132500000000000000000000000
(.stop 127 t11768 t09382)
(.left false 437500000000000000000000000
(.stop 127 t11769 t09383)
(.right false 198750000000000000000000000
(.stop 95 t11770 t09652)
(.stop 95 t11770 t09653))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11766 t09388)
(.right true 41250000000000000000000000
(.stop 95 t11766 t09397)
(.stop 95 t11766 t09396)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11767 t09395)
(.stop 95 t11767 t09394))
(.right true 41250000000000000000000000
(.stop 95 t11767 t09397)
(.stop 127 t11767 t09396)))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t11771 t09388)
(.stop 95 t11772 t09388))
(.left true 291625976562500000000000000
(.stop 95 t11773 t09388)
(.stop 95 t11774 t09388)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t11771 t09390)
(.stop 95 t11772 t09390))
(.left true 291625976562500000000000000
(.stop 95 t11773 t09390)
(.stop 95 t11774 t09390))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11775 t09380)
(.stop 95 t11776 t09380))
(.left true 446157226562500000000000000
(.stop 95 t11777 t09380)
(.right false 132500000000000000000000000
(.stop 95 t11778 t09382)
(.stop 95 t11778 t09383))))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t11775 t09388)
(.stop 95 t11775 t09390))
(.right false 397500000000000000000000000
(.stop 95 t11776 t09388)
(.left false 281250000000000000000000000
(.stop 95 t11779 t09390)
(.stop 95 t11780 t09390))))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11777 t09388)
(.stop 191 t11778 t09388))
(.left true 446157226562500000000000000
(.stop 95 t11777 t09390)
(.left true 490826416015625000000000000
(.stop 95 t11781 t09390)
(.stop 127 t11782 t09390))))))
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t11783 t09380)
(.stop 95 t11784 t09380))
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t11785 t09382)
(.stop 127 t11785 t09383))
(.right false 132500000000000000000000000
(.stop 63 t11786 t09382)
(.stop 95 t11786 t09383))))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 127 t11783 t09388)
(.left false 281250000000000000000000000
(.stop 95 t11787 t09390)
(.left true 587408447265625000000000000
(.stop 95 t11788 t09390)
(.stop 95 t11789 t09390))))
(.right false 397500000000000000000000000
(.stop 95 t11784 t09388)
(.left true 693648681640625000000000000
(.stop 127 t11790 t09390)
(.stop 95 t11791 t09390))))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11792 t09388)
(.left false 343750000000000000000000000
(.stop 95 t11793 t09388)
(.stop 95 t11794 t09388)))
(.left true 587408447265625000000000000
(.left false 343750000000000000000000000
(.stop 95 t11795 t09390)
(.stop 127 t11796 t09390))
(.left false 343750000000000000000000000
(.stop 127 t11793 t09390)
(.right false 463750000000000000000000000
(.stop 95 t11794 t09551)
(.stop 127 t11794 t09553)))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t11797 t09388)
(.stop 95 t11798 t09388))
(.left true 693648681640625000000000000
(.left false 343750000000000000000000000
(.stop 95 t11799 t09390)
(.right false 463750000000000000000000000
(.stop 95 t11800 t09551)
(.stop 127 t11800 t09553)))
(.left false 343750000000000000000000000
(.stop 95 t11801 t09390)
(.stop 127 t11802 t09390))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11803 t09382)
(.stop 95 t11804 t09382))
(.left true 446157226562500000000000000
(.stop 95 t11803 t09383)
(.stop 127 t11804 t09383)))
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11805 t09382)
(.stop 95 t11806 t09382))
(.left true 446157226562500000000000000
(.stop 95 t11805 t09383)
(.right false 198750000000000000000000000
(.stop 95 t11806 t09652)
(.stop 127 t11806 t09653)))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t11807 t09382)
(.left true 587408447265625000000000000
(.stop 95 t11808 t09383)
(.stop 127 t11809 t09383)))
(.right false 132500000000000000000000000
(.stop 95 t11810 t09382)
(.left true 693648681640625000000000000
(.stop 95 t11811 t09383)
(.stop 95 t11812 t09383))))
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 127 t11813 t09382)
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t11814 t09652)
(.stop 95 t11815 t09652))
(.left true 587408447265625000000000000
(.stop 127 t11814 t09653)
(.stop 127 t11815 t09653))))
(.right false 132500000000000000000000000
(.stop 95 t11816 t09382)
(.left true 693648681640625000000000000
(.left false 468750000000000000000000000
(.stop 95 t11817 t09383)
(.stop 127 t11818 t09383))
(.left false 468750000000000000000000000
(.stop 95 t11819 t09383)
(.stop 95 t11820 t09383)))))))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11803 t09388)
(.left true 490826416015625000000000000
(.stop 95 t11821 t09388)
(.stop 127 t11822 t09388)))
(.left true 446157226562500000000000000
(.stop 127 t11803 t09390)
(.left true 490826416015625000000000000
(.stop 127 t11821 t09390)
(.left false 406250000000000000000000000
(.stop 127 t11823 t09390)
(.stop 127 t11824 t09390)))))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t11805 t09388)
(.right true 41250000000000000000000000
(.stop 127 t11806 t09395)
(.left true 490826416015625000000000000
(.stop 95 t11825 t09394)
(.stop 127 t11826 t09394))))
(.left true 446157226562500000000000000
(.stop 127 t11805 t09390)
(.right true 41250000000000000000000000
(.stop 159 t11806 t09397)
(.left true 490826416015625000000000000
(.stop 127 t11825 t09396)
(.stop 159 t11826 t09396))))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.left true 587408447265625000000000000
(.left false 406250000000000000000000000
(.stop 127 t11827 t09388)
(.stop 127 t11828 t09388))
(.left false 406250000000000000000000000
(.stop 127 t11829 t09388)
(.right false 331250000000000000000000000
(.stop 95 t11830 t09573)
(.stop 127 t11830 t09574))))
(.left true 587408447265625000000000000
(.left false 406250000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11827 t09397)
(.stop 127 t11827 t09396))
(.right true 41250000000000000000000000
(.stop 95 t11828 t09397)
(.stop 159 t11828 t09396)))
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t11829 t09551)
(.right true 41250000000000000000000000
(.stop 95 t11829 t09580)
(.stop 159 t11829 t09579)))
(.right true 41250000000000000000000000
(.stop 127 t11830 t09397)
(.right false 463750000000000000000000000
(.stop 127 t11830 t09692)
(.left true 613063049316406250000000000
(.stop 127 t11831 t09579)
(.stop 159 t11832 t09579)))))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.left false 406250000000000000000000000
(.stop 95 t11833 t09388)
(.stop 159 t11834 t09388))
(.left false 406250000000000000000000000
(.stop 95 t11835 t09388)
(.stop 127 t11836 t09388)))
(.left true 693648681640625000000000000
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 127 t11833 t09551)
(.left true 666183166503906250000000000
(.stop 191 t11837 t09553)
(.stop 159 t11838 t09553)))
(.right false 463750000000000000000000000
(.stop 191 t11834 t09551)
(.right true 41250000000000000000000000
(.stop 95 t11834 t09580)
(.left true 666183166503906250000000000
(.stop 191 t11839 t09579)
(.stop 191 t11840 t09579)))))
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t11835 t09551)
(.left true 721717834472656250000000000
(.stop 127 t11841 t09553)
(.stop 95 t11842 t09553)))
(.right false 463750000000000000000000000
(.stop 127 t11836 t09551)
(.left true 721717834472656250000000000
(.right true 41250000000000000000000000
(.stop 95 t11843 t09580)
(.stop 159 t11843 t09579))
(.stop 127 t11844 t09553)))))))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.left true 587408447265625000000000000
(.left false 468750000000000000000000000
(.stop 159 t11845 t09388)
(.stop 359 t11846 t09388))
(.left false 468750000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t11847 t09573)
(.stop 159 t11847 t09574))
(.right true 41250000000000000000000000
(.stop 127 t11848 t09395)
(.stop 255 t11848 t09394))))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.stop 127 t11814 t09397)
(.left false 468750000000000000000000000
(.stop 159 t11845 t09396)
(.stop 159 t11846 t09396)))
(.left false 468750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11847 t09397)
(.right false 463750000000000000000000000
(.stop 159 t11847 t09692)
(.left true 613063049316406250000000000
(.stop 159 t11849 t09579)
(.stop 191 t11850 t09579))))
(.right true 41250000000000000000000000
(.stop 127 t11848 t09397)
(.right false 463750000000000000000000000
(.stop 191 t11848 t09692)
(.left true 613063049316406250000000000
(.stop 159 t11851 t09579)
(.stop 191 t11852 t09579)))))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.left false 468750000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t11817 t09573)
(.stop 159 t11817 t09574))
(.right false 331250000000000000000000000
(.stop 127 t11818 t09573)
(.right true 41250000000000000000000000
(.stop 95 t11818 t11854)
(.stop 159 t11818 t11853))))
(.left false 468750000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t11819 t09573)
(.stop 127 t11819 t09574))
(.right false 331250000000000000000000000
(.stop 127 t11820 t09573)
(.stop 159 t11820 t09574))))
(.left true 693648681640625000000000000
(.left false 468750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11817 t09397)
(.right false 463750000000000000000000000
(.stop 191 t11817 t09692)
(.left true 666183166503906250000000000
(.left false 453125000000000000000000000
(.stop 159 t11855 t09579)
(.stop 191 t11856 t09579))
(.left false 453125000000000000000000000
(.stop 159 t11857 t09579)
(.stop 159 t11858 t09579)))))
(.right true 41250000000000000000000000
(.stop 159 t11818 t09397)
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 159 t11859 t09692)
(.stop 159 t11860 t09692))
(.left true 666183166503906250000000000
(.left false 484375000000000000000000000
(.stop 191 t11861 t09579)
(.stop 191 t11862 t09579))
(.left false 484375000000000000000000000
(.stop 191 t11863 t09579)
(.stop 255 t11864 t09579))))))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11819 t11865)
(.stop 159 t11819 t09692))
(.right true 41250000000000000000000000
(.stop 95 t11819 t09580)
(.left true 721717834472656250000000000
(.left false 453125000000000000000000000
(.stop 159 t11866 t09579)
(.stop 159 t11867 t09579))
(.stop 159 t11868 t09579))))
(.right true 41250000000000000000000000
(.stop 127 t11820 t09397)
(.right false 463750000000000000000000000
(.stop 255 t11820 t09692)
(.left true 721717834472656250000000000
(.left false 484375000000000000000000000
(.stop 191 t11869 t09579)
(.stop 191 t11870 t09579))
(.stop 255 t11871 t09579))))))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t11872 t09380)
(.stop 47 t11873 t09380))
(.left true 871118164062500000000000000
(.stop 95 t11874 t09380)
(.stop 47 t11875 t09380)))
(.left false 312500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 63 t11872 t09388)
(.stop 95 t11872 t09390))
(.stop 63 t11873 t09385))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t11874 t09388)
(.left true 809547119140625000000000000
(.stop 95 t11876 t09390)
(.stop 63 t11877 t09390)))
(.stop 63 t11875 t09385))))
(.left false 312500000000000000000000000
(.stop 47 t11878 t09617)
(.stop 95 t11879 t09617)))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t11880 t09382)
(.stop 95 t11880 t09383))
(.stop 63 t11881 t09380))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t11882 t09382)
(.left true 809547119140625000000000000
(.stop 127 t11883 t09383)
(.stop 95 t11884 t09383)))
(.stop 63 t11885 t09380)))
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t11886 t09388)
(.stop 63 t11887 t09388))
(.left true 809547119140625000000000000
(.left false 406250000000000000000000000
(.stop 95 t11888 t09390)
(.stop 127 t11889 t09390))
(.stop 95 t11887 t09390)))
(.stop 95 t11881 t09385))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.stop 95 t11890 t09388)
(.stop 127 t11891 t09388))
(.stop 95 t11884 t09388))
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t11890 t09551)
(.stop 159 t11890 t09553))
(.right true 41250000000000000000000000
(.stop 95 t11891 t09397)
(.right false 463750000000000000000000000
(.stop 127 t11891 t09692)
(.stop 159 t11891 t09579))))
(.stop 159 t11884 t09390)))
(.right false 397500000000000000000000000
(.stop 63 t11885 t09388)
(.stop 95 t11885 t09390)))))
(.left false 437500000000000000000000000
(.right false 265000000000000000000000000
(.stop 47 t11892 t09380)
(.stop 63 t11892 t09385))
(.right false 265000000000000000000000000
(.stop 63 t11893 t09380)
(.stop 63 t11893 t09385))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t11894 t09617)
(.left true 1619628906250000000000000000
(.stop 31 t11895 t09617)
(.stop 31 t11896 t09617)))
(.stop 31 t11897 t09617))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t11898 t09617)
(.stop 31 t11899 t09617))
(.left true 1619628906250000000000000000
(.stop 47 t11900 t09617)
(.stop 31 t11901 t09617)))
(.left false 375000000000000000000000000
(.stop 23 t11902 t09617)
(.stop 23 t11903 t09617))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t11904 t09617)
(.stop 23 t11905 t09617))
(.left true 3841015625000000000000000000
(.stop 23 t11906 t09617)
(.stop 23 t11907 t09617)))))
(.left false 750000000000000000000000000
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t11908 t09382)
(.right false 198750000000000000000000000
(.stop 95 t11908 t09652)
(.stop 95 t11908 t09653)))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t11909 t09382)
(.stop 95 t11910 t09382))
(.left true 228847656250000000000000000
(.stop 95 t11909 t09383)
(.right false 198750000000000000000000000
(.stop 127 t11910 t09652)
(.left true 291625976562500000000000000
(.stop 95 t11911 t09653)
(.stop 95 t11912 t09653)))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t11913 t09382)
(.stop 95 t11914 t09382))
(.left true 228847656250000000000000000
(.stop 95 t11913 t09383)
(.right false 198750000000000000000000000
(.stop 95 t11914 t09652)
(.stop 127 t11914 t09653))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11908 t09395)
(.stop 95 t11908 t09394))
(.right true 41250000000000000000000000
(.stop 95 t11908 t09397)
(.stop 127 t11908 t09396)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11909 t09388)
(.right true 41250000000000000000000000
(.stop 95 t11909 t09397)
(.stop 95 t11909 t09396)))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11910 t09395)
(.left true 291625976562500000000000000
(.stop 95 t11911 t09394)
(.stop 127 t11912 t09394)))
(.right true 41250000000000000000000000
(.stop 159 t11910 t09397)
(.left true 291625976562500000000000000
(.stop 95 t11911 t09396)
(.stop 127 t11912 t09396)))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t11913 t09388)
(.right true 41250000000000000000000000
(.stop 127 t11914 t09395)
(.left true 291625976562500000000000000
(.stop 95 t11915 t09394)
(.stop 95 t11916 t09394))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t11913 t09397)
(.stop 95 t11913 t09396))
(.right true 41250000000000000000000000
(.stop 127 t11914 t09397)
(.left true 291625976562500000000000000
(.stop 95 t11915 t09396)
(.stop 127 t11916 t09396))))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t11917 t09382)
(.left false 562500000000000000000000000
(.stop 95 t11918 t09382)
(.stop 95 t11919 t09382)))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 127 t11917 t09652)
(.left false 562500000000000000000000000
(.stop 95 t11920 t09653)
(.stop 95 t11921 t09653)))
(.left false 562500000000000000000000000
(.right false 198750000000000000000000000
(.stop 127 t11918 t09652)
(.stop 127 t11918 t09653))
(.right false 198750000000000000000000000
(.stop 127 t11919 t09652)
(.stop 127 t11919 t09653)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t11922 t09382)
(.stop 95 t11923 t09382))
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t11922 t09652)
(.stop 127 t11923 t09652))
(.left true 587408447265625000000000000
(.stop 127 t11922 t09653)
(.stop 191 t11923 t09653))))
(.right false 132500000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t11924 t09382)
(.stop 95 t11925 t09382))
(.left true 693648681640625000000000000
(.right false 198750000000000000000000000
(.stop 127 t11924 t09652)
(.left false 531250000000000000000000000
(.stop 127 t11926 t09653)
(.stop 127 t11927 t09653)))
(.left false 531250000000000000000000000
(.stop 127 t11928 t09383)
(.right false 198750000000000000000000000
(.stop 95 t11929 t09652)
(.stop 127 t11929 t09653))))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t11930 t11931)
(.stop 159 t11930 t11932))
(.left true 693648681640625000000000000
(.stop 127 t11933 t09382)
(.stop 127 t11934 t09382)))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11935 t09652)
(.stop 127 t11936 t09652))
(.left true 587408447265625000000000000
(.stop 127 t11935 t09653)
(.right true 41250000000000000000000000
(.stop 127 t11936 t11938)
(.stop 159 t11936 t11937))))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11933 t09652)
(.stop 159 t11934 t09652))
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 127 t11939 t09653)
(.stop 159 t11940 t09653))
(.left false 593750000000000000000000000
(.stop 127 t11941 t09653)
(.stop 127 t11942 t09653))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.stop 127 t11920 t09388)
(.stop 127 t11921 t09388))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11918 t09395)
(.left true 490826416015625000000000000
(.stop 127 t11943 t09394)
(.stop 127 t11944 t09394)))
(.right true 41250000000000000000000000
(.stop 127 t11919 t09395)
(.stop 191 t11919 t09394))))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.stop 127 t11920 t09390)
(.stop 127 t11921 t09390))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t11918 t09397)
(.left true 490826416015625000000000000
(.stop 127 t11943 t09396)
(.stop 159 t11944 t09396)))
(.right true 41250000000000000000000000
(.stop 159 t11919 t09397)
(.stop 255 t11919 t09396)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11922 t09395)
(.left false 531250000000000000000000000
(.stop 127 t11947 t09395)
(.stop 127 t11949 t09395)))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t11945 t09394)
(.stop 159 t11946 t09394))
(.left false 531250000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t11947 t11948)
(.stop 159 t11947 t11853))
(.right false 331250000000000000000000000
(.stop 127 t11949 t11948)
(.stop 159 t11949 t11853)))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11922 t09397)
(.left false 531250000000000000000000000
(.stop 159 t11947 t09397)
(.stop 159 t11949 t09397)))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t11945 t09396)
(.stop 159 t11946 t09396))
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t11947 t09692)
(.left true 613063049316406250000000000
(.stop 159 t11950 t09579)
(.stop 191 t11951 t09579)))
(.right false 463750000000000000000000000
(.stop 191 t11949 t09692)
(.stop 255 t11949 t09579))))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.left false 531250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11926 t09395)
(.right false 331250000000000000000000000
(.stop 127 t11926 t11948)
(.stop 159 t11926 t11853)))
(.right true 41250000000000000000000000
(.stop 159 t11927 t09395)
(.right false 331250000000000000000000000
(.stop 159 t11927 t11948)
(.stop 191 t11927 t11853))))
(.left false 531250000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t11928 t09573)
(.right true 41250000000000000000000000
(.stop 95 t11928 t11854)
(.stop 159 t11928 t11853)))
(.right true 41250000000000000000000000
(.stop 127 t11929 t09395)
(.right false 331250000000000000000000000
(.stop 127 t11929 t11948)
(.stop 159 t11929 t11853)))))
(.left true 693648681640625000000000000
(.left false 531250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t11926 t09397)
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 159 t11952 t09692)
(.stop 159 t11953 t09692))
(.left true 666183166503906250000000000
(.left false 515625000000000000000000000
(.stop 191 t11954 t09579)
(.stop 191 t11955 t09579))
(.left false 515625000000000000000000000
(.stop 255 t11956 t09579)
(.stop 255 t11957 t09579)))))
(.right true 41250000000000000000000000
(.stop 191 t11927 t09397)
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 159 t11958 t09692)
(.stop 191 t11959 t09692))
(.left true 666183166503906250000000000
(.stop 255 t11958 t09579)
(.left false 546875000000000000000000000
(.stop 255 t11960 t09579)
(.stop 191 t11961 t09579))))))
(.left false 531250000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t11928 t09397)
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 159 t11962 t09692)
(.stop 159 t11963 t09692))
(.left true 721717834472656250000000000
(.left false 515625000000000000000000000
(.stop 255 t11964 t09579)
(.stop 191 t11965 t09579))
(.stop 255 t11963 t09579))))
(.right true 41250000000000000000000000
(.stop 159 t11929 t09397)
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 159 t11966 t09692)
(.stop 159 t11967 t09692))
(.left true 721717834472656250000000000
(.left false 546875000000000000000000000
(.stop 191 t11968 t09579)
(.stop 191 t11969 t09579))
(.stop 255 t11967 t09579))))))))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11935 t09395)
(.left false 593750000000000000000000000
(.stop 127 t11970 t09395)
(.stop 127 t11971 t09395)))
(.left true 587408447265625000000000000
(.stop 191 t11935 t09394)
(.right false 331250000000000000000000000
(.stop 191 t11936 t11948)
(.left false 593750000000000000000000000
(.stop 159 t11970 t11853)
(.stop 159 t11971 t11853)))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11935 t09397)
(.left false 593750000000000000000000000
(.stop 159 t11970 t09397)
(.stop 159 t11971 t09397)))
(.left true 587408447265625000000000000
(.stop 255 t11935 t09396)
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t11970 t09692)
(.stop 191 t11970 t09579))
(.stop 255 t11971 t09396)))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t11939 t09395)
(.stop 159 t11940 t09395))
(.left false 593750000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t11939 t11948)
(.stop 191 t11939 t11853))
(.right false 331250000000000000000000000
(.stop 159 t11940 t11948)
(.stop 159 t11940 t11853))))
(.left false 593750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t11941 t09395)
(.right false 331250000000000000000000000
(.stop 127 t11941 t11948)
(.stop 159 t11941 t11853)))
(.right true 41250000000000000000000000
(.stop 127 t11942 t09395)
(.right false 331250000000000000000000000
(.stop 127 t11942 t11948)
(.stop 159 t11942 t11853)))))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t11939 t09397)
(.stop 191 t11940 t09397))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t11939 t09692)
(.left true 666183166503906250000000000
(.stop 191 t11972 t09579)
(.stop 255 t11973 t09579)))
(.right false 463750000000000000000000000
(.stop 191 t11940 t09692)
(.stop 255 t11940 t09579))))
(.right true 41250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t11941 t09397)
(.stop 159 t11942 t09397))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t11941 t09692)
(.left true 721717834472656250000000000
(.stop 255 t11974 t09579)
(.stop 255 t11975 t09579)))
(.right false 463750000000000000000000000
(.stop 191 t11942 t09692)
(.stop 255 t11942 t09579))))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11976 t09382)
(.left false 687500000000000000000000000
(.stop 95 t11977 t09382)
(.stop 95 t11978 t09382)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11976 t09652)
(.left false 687500000000000000000000000
(.stop 127 t11977 t09652)
(.stop 95 t11978 t09652)))
(.left true 446157226562500000000000000
(.stop 127 t11976 t09653)
(.left false 687500000000000000000000000
(.stop 127 t11977 t09653)
(.stop 127 t11978 t09653)))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t11979 t11931)
(.stop 127 t11979 t11932))
(.stop 159 t11980 t09382))
(.left false 687500000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11981 t09382)
(.stop 127 t11982 t09382))
(.right false 66250000000000000000000000
(.stop 127 t11983 t11931)
(.stop 191 t11983 t11932))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11984 t09652)
(.stop 127 t11985 t09652))
(.right true 41250000000000000000000000
(.stop 159 t11979 t11938)
(.left true 587408447265625000000000000
(.stop 127 t11984 t11937)
(.stop 159 t11985 t11937))))
(.right false 198750000000000000000000000
(.stop 191 t11980 t09652)
(.right true 41250000000000000000000000
(.stop 159 t11980 t11938)
(.stop 159 t11980 t11937))))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11981 t09652)
(.stop 159 t11982 t09652))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 127 t11981 t11938)
(.stop 159 t11981 t11937))
(.left false 656250000000000000000000000
(.stop 127 t11986 t09653)
(.stop 127 t11987 t09653))))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t11988 t09652)
(.stop 159 t11989 t09652))
(.left true 693648681640625000000000000
(.stop 255 t11988 t09653)
(.right true 41250000000000000000000000
(.stop 127 t11989 t11938)
(.stop 159 t11989 t11937))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 127 t11976 t09395)
(.stop 159 t11976 t09394))
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t11977 t09395)
(.stop 127 t11978 t09395))
(.left false 687500000000000000000000000
(.stop 159 t11977 t09394)
(.stop 127 t11978 t09394))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 127 t11976 t09397)
(.stop 159 t11976 t09396))
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t11977 t09397)
(.stop 127 t11978 t09397))
(.left false 687500000000000000000000000
(.stop 159 t11977 t09396)
(.stop 159 t11978 t09396)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11984 t09395)
(.stop 159 t11985 t09395))
(.left true 587408447265625000000000000
(.stop 159 t11984 t09394)
(.right false 331250000000000000000000000
(.stop 159 t11985 t11948)
(.stop 191 t11985 t11853))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11990 t09395)
(.stop 159 t11991 t09395))
(.left true 587408447265625000000000000
(.stop 127 t11990 t09394)
(.stop 191 t11991 t09394))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t11992 t09395)
(.stop 159 t11993 t09395))
(.left false 656250000000000000000000000
(.stop 127 t11986 t09395)
(.stop 127 t11987 t09395)))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.stop 255 t11981 t11948)
(.left false 656250000000000000000000000
(.stop 159 t11992 t11853)
(.stop 159 t11993 t11853)))
(.left false 656250000000000000000000000
(.stop 255 t11986 t09394)
(.stop 191 t11987 t09394))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t11988 t09395)
(.stop 255 t11989 t09395))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.stop 159 t11988 t11948)
(.stop 191 t11988 t11853))
(.right false 331250000000000000000000000
(.stop 159 t11989 t11948)
(.stop 191 t11989 t11853))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11984 t09397)
(.stop 191 t11985 t09397))
(.left true 587408447265625000000000000
(.stop 191 t11984 t09396)
(.left false 656250000000000000000000000
(.stop 191 t11994 t09396)
(.stop 159 t11995 t09396))))
(.right true 41250000000000000000000000
(.stop 319 t11980 t09397)
(.left true 587408447265625000000000000
(.stop 159 t11990 t09396)
(.stop 191 t11991 t09396))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t11992 t09397)
(.stop 159 t11993 t09397))
(.left false 656250000000000000000000000
(.stop 159 t11986 t09397)
(.stop 159 t11987 t09397)))
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t11992 t09692)
(.stop 191 t11992 t09579))
(.stop 191 t11993 t09396))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t11986 t09692)
(.stop 191 t11986 t09579))
(.stop 191 t11987 t09396))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t11988 t09397)
(.stop 255 t11989 t09397))
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 191 t11996 t09396)
(.stop 159 t11997 t09396))
(.left false 718750000000000000000000000
(.stop 191 t11998 t09396)
(.stop 159 t11999 t09396))))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t12000 t09382)
(.stop 95 t12001 t09382))
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.stop 95 t12002 t09383)
(.stop 127 t12003 t09383))
(.stop 95 t12001 t09383)))
(.stop 95 t12004 t09380))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t12005 t09382)
(.stop 95 t12006 t09382))
(.left true 809547119140625000000000000
(.right false 198750000000000000000000000
(.stop 127 t12005 t09652)
(.stop 159 t12005 t09653))
(.stop 127 t12006 t09383)))
(.right false 132500000000000000000000000
(.stop 95 t12007 t09382)
(.stop 95 t12007 t09383))))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t12002 t09573)
(.stop 127 t12002 t09574))
(.right false 331250000000000000000000000
(.stop 127 t12003 t09573)
(.stop 127 t12003 t09574)))
(.stop 127 t12001 t09388))
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12002 t09397)
(.right false 463750000000000000000000000
(.stop 127 t12002 t09692)
(.stop 191 t12002 t09579)))
(.right true 41250000000000000000000000
(.stop 127 t12003 t09397)
(.right false 463750000000000000000000000
(.stop 159 t12003 t09692)
(.stop 255 t12003 t09579))))
(.left false 531250000000000000000000000
(.stop 127 t12008 t09390)
(.stop 127 t12009 t09390))))
(.right false 397500000000000000000000000
(.stop 95 t12004 t09388)
(.stop 127 t12004 t09390)))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.left false 593750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12010 t09395)
(.stop 191 t12010 t09394))
(.right true 41250000000000000000000000
(.stop 127 t12011 t09395)
(.stop 191 t12011 t09394)))
(.left false 593750000000000000000000000
(.stop 127 t12012 t09388)
(.stop 127 t12013 t09388)))
(.left true 809547119140625000000000000
(.left false 593750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12010 t09397)
(.right false 463750000000000000000000000
(.stop 159 t12010 t09692)
(.stop 255 t12010 t09579)))
(.right true 41250000000000000000000000
(.stop 127 t12011 t09397)
(.right false 463750000000000000000000000
(.stop 159 t12011 t09692)
(.stop 191 t12011 t09579))))
(.left false 593750000000000000000000000
(.stop 127 t12012 t09390)
(.stop 159 t12013 t09390))))
(.right false 397500000000000000000000000
(.stop 127 t12007 t09388)
(.left true 935103759765625000000000000
(.stop 95 t12014 t09390)
(.stop 63 t12015 t09390))))))
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t12016 t09380)
(.stop 95 t12017 t09380))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12018 t09385)
(.stop 47 t12019 t09385))
(.left true 1141547851562500000000000000
(.stop 63 t12020 t09385)
(.stop 47 t12021 t09385)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12022 t09382)
(.stop 95 t12023 t09382))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12022 t09652)
(.stop 95 t12023 t09652))
(.left true 809547119140625000000000000
(.left false 656250000000000000000000000
(.stop 127 t12024 t09653)
(.stop 127 t12025 t09653))
(.stop 127 t12023 t09653))))
(.right false 132500000000000000000000000
(.stop 95 t12026 t09382)
(.stop 127 t12026 t09383)))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12027 t09382)
(.stop 95 t12028 t09382))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12027 t09652)
(.stop 127 t12028 t09652))
(.left true 809547119140625000000000000
(.stop 159 t12027 t09653)
(.stop 127 t12028 t09653))))
(.right false 132500000000000000000000000
(.stop 95 t12029 t09382)
(.left true 935103759765625000000000000
(.stop 95 t12030 t09383)
(.stop 95 t12031 t09383)))))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t12024 t09395)
(.stop 127 t12025 t09395))
(.left false 656250000000000000000000000
(.stop 159 t12024 t09394)
(.stop 159 t12025 t09394)))
(.left false 656250000000000000000000000
(.stop 127 t12032 t09388)
(.stop 127 t12033 t09388)))
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t12024 t09397)
(.stop 127 t12025 t09397))
(.left false 656250000000000000000000000
(.stop 255 t12024 t09396)
(.stop 191 t12025 t09396)))
(.left false 656250000000000000000000000
(.stop 159 t12032 t09390)
(.stop 159 t12033 t09390))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t12034 t09388)
(.stop 95 t12035 t09388))
(.left true 935103759765625000000000000
(.stop 127 t12034 t09390)
(.stop 95 t12035 t09390))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12027 t09395)
(.stop 127 t12028 t09395))
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 159 t12036 t09394)
(.stop 159 t12037 t09394))
(.stop 191 t12028 t09394)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t12027 t09397)
(.stop 159 t12028 t09397))
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 159 t12036 t09396)
(.stop 159 t12037 t09396))
(.stop 191 t12028 t09396))))
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12030 t09388)
(.stop 95 t12031 t09388))
(.left true 935103759765625000000000000
(.stop 127 t12030 t09390)
(.stop 95 t12031 t09390))))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12038 t09380)
(.stop 47 t12039 t09380))
(.left true 1141547851562500000000000000
(.stop 63 t12040 t09380)
(.stop 47 t12041 t09380)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12038 t09385)
(.stop 47 t12039 t09385))
(.left true 1141547851562500000000000000
(.stop 95 t12040 t09385)
(.stop 47 t12041 t09385))))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t12042 t09617)
(.stop 31 t12043 t09617))
(.left true 1619628906250000000000000000
(.stop 63 t12044 t09617)
(.stop 31 t12045 t09617)))
(.left false 625000000000000000000000000
(.stop 23 t12046 t09617)
(.stop 31 t12047 t09617)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t12048 t09617)
(.stop 23 t12049 t09617))
(.left false 625000000000000000000000000
(.stop 15 t12050 t09617)
(.stop 15 t12051 t09617)))))
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t12052 t09382)
(.left false 875000000000000000000000000
(.stop 127 t12053 t09382)
(.stop 95 t12054 t09382)))
(.left true 132265625000000000000000000
(.stop 95 t12052 t09383)
(.left false 875000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12055 t09652)
(.stop 95 t12056 t09652))
(.left true 228847656250000000000000000
(.stop 95 t12055 t09653)
(.stop 95 t12056 t09653)))
(.right false 198750000000000000000000000
(.stop 127 t12054 t09652)
(.left true 228847656250000000000000000
(.stop 95 t12057 t09653)
(.stop 95 t12058 t09653))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t12052 t09388)
(.stop 95 t12052 t09390))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12055 t09388)
(.right true 41250000000000000000000000
(.stop 127 t12056 t09395)
(.stop 127 t12056 t09394)))
(.right true 41250000000000000000000000
(.stop 159 t12054 t09395)
(.left true 228847656250000000000000000
(.stop 95 t12057 t09394)
(.stop 127 t12058 t09394))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12059 t09397)
(.stop 127 t12059 t09396))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12056 t09397)
(.stop 127 t12056 t09396))
(.right true 41250000000000000000000000
(.stop 95 t12058 t09397)
(.stop 127 t12058 t09396)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12060 t09382)
(.stop 127 t12061 t09382))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12060 t09652)
(.stop 127 t12061 t09652))
(.left true 446157226562500000000000000
(.stop 95 t12060 t09653)
(.left false 812500000000000000000000000
(.stop 127 t12062 t09653)
(.stop 95 t12063 t09653)))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t12064 t09382)
(.stop 127 t12065 t09382))
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12066 t11931)
(.stop 127 t12066 t11932))
(.stop 127 t12067 t09382)))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12064 t09652)
(.stop 127 t12065 t09652))
(.left false 812500000000000000000000000
(.stop 159 t12064 t09653)
(.stop 127 t12065 t09653)))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12068 t09652)
(.stop 127 t12069 t09652))
(.right true 41250000000000000000000000
(.stop 159 t12066 t11938)
(.stop 191 t12066 t11937)))
(.right false 198750000000000000000000000
(.stop 159 t12067 t09652)
(.right true 41250000000000000000000000
(.stop 127 t12067 t11938)
(.stop 159 t12067 t11937)))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12070 t11931)
(.stop 127 t12070 t11932))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12071 t09652)
(.stop 127 t12072 t09652))
(.right true 41250000000000000000000000
(.stop 159 t12070 t11938)
(.stop 159 t12070 t11937))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12073 t09382)
(.stop 127 t12074 t09382))
(.left true 639321289062500000000000000
(.stop 95 t12075 t09382)
(.stop 95 t12076 t09382)))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t12073 t09652)
(.stop 127 t12074 t09652))
(.left true 639321289062500000000000000
(.stop 95 t12075 t09652)
(.stop 127 t12076 t09652)))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 127 t12073 t09653)
(.stop 127 t12075 t09653))
(.left false 937500000000000000000000000
(.stop 159 t12074 t09653)
(.stop 127 t12076 t09653)))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12060 t09395)
(.stop 159 t12061 t09395))
(.left true 446157226562500000000000000
(.stop 127 t12060 t09394)
(.left false 812500000000000000000000000
(.stop 127 t12062 t09394)
(.stop 127 t12063 t09394))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12060 t09397)
(.stop 159 t12061 t09397))
(.left true 446157226562500000000000000
(.stop 127 t12060 t09396)
(.left false 812500000000000000000000000
(.stop 127 t12062 t09396)
(.stop 127 t12063 t09396)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t12064 t09395)
(.stop 127 t12065 t09395))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t12064 t11948)
(.stop 159 t12064 t11853))
(.stop 159 t12065 t09394)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12068 t09395)
(.stop 159 t12069 t09395))
(.left true 693648681640625000000000000
(.stop 191 t12068 t09394)
(.stop 191 t12069 t09394)))
(.right true 41250000000000000000000000
(.stop 191 t12067 t09395)
(.left true 693648681640625000000000000
(.stop 159 t12077 t09394)
(.stop 159 t12078 t09394)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t12064 t09397)
(.stop 127 t12065 t09397))
(.left false 812500000000000000000000000
(.stop 255 t12064 t09396)
(.stop 159 t12065 t09396)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12068 t09397)
(.stop 159 t12069 t09397))
(.left true 693648681640625000000000000
(.stop 191 t12068 t09396)
(.stop 191 t12069 t09396)))
(.right true 41250000000000000000000000
(.stop 159 t12067 t09397)
(.left true 693648681640625000000000000
(.stop 159 t12077 t09396)
(.stop 159 t12078 t09396)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12071 t09395)
(.stop 127 t12072 t09395))
(.left true 446157226562500000000000000
(.stop 127 t12071 t09394)
(.stop 159 t12072 t09394)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12071 t09397)
(.stop 127 t12072 t09397))
(.left true 446157226562500000000000000
(.stop 127 t12071 t09396)
(.stop 159 t12072 t09396))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12073 t09395)
(.stop 127 t12075 t09395))
(.left false 937500000000000000000000000
(.stop 127 t12073 t09394)
(.stop 127 t12075 t09394)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t12074 t09395)
(.stop 191 t12074 t09394))
(.right true 41250000000000000000000000
(.stop 127 t12076 t09395)
(.stop 159 t12076 t09394))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12073 t09397)
(.stop 127 t12075 t09397))
(.left false 937500000000000000000000000
(.stop 159 t12073 t09396)
(.stop 127 t12075 t09396)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t12074 t09397)
(.stop 191 t12074 t09396))
(.right true 41250000000000000000000000
(.stop 127 t12076 t09397)
(.stop 159 t12076 t09396))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 159 t12079 t09382)
(.right false 198750000000000000000000000
(.stop 159 t12079 t09652)
(.left true 809547119140625000000000000
(.stop 127 t12080 t09653)
(.stop 127 t12081 t09653))))
(.right false 132500000000000000000000000
(.stop 95 t12082 t09382)
(.right false 198750000000000000000000000
(.stop 95 t12082 t09652)
(.stop 127 t12082 t09653))))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t12083 t09382)
(.stop 95 t12084 t09382))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 127 t12083 t09652)
(.stop 159 t12083 t09653))
(.right false 198750000000000000000000000
(.stop 95 t12084 t09652)
(.stop 127 t12084 t09653)))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12080 t09395)
(.stop 127 t12081 t09395))
(.left true 809547119140625000000000000
(.stop 191 t12080 t09394)
(.stop 159 t12081 t09394)))
(.right true 41250000000000000000000000
(.stop 159 t12083 t09395)
(.stop 191 t12083 t09394)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12080 t09397)
(.stop 127 t12081 t09397))
(.left true 809547119140625000000000000
(.stop 191 t12080 t09396)
(.stop 159 t12081 t09396)))
(.right true 41250000000000000000000000
(.stop 159 t12083 t09397)
(.stop 191 t12083 t09396))))
(.left false 812500000000000000000000000
(.right false 397500000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12085 t09388)
(.stop 95 t12086 t09388))
(.left true 935103759765625000000000000
(.stop 127 t12085 t09390)
(.stop 95 t12086 t09390)))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t12084 t09395)
(.stop 127 t12084 t09394))
(.right true 41250000000000000000000000
(.stop 127 t12084 t09397)
(.stop 159 t12084 t09396))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12087 t09380)
(.stop 47 t12088 t09380))
(.left true 1141547851562500000000000000
(.stop 95 t12089 t09380)
(.stop 47 t12090 t09380)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12087 t09385)
(.stop 47 t12088 t09385))
(.left true 1141547851562500000000000000
(.stop 127 t12089 t09385)
(.stop 63 t12090 t09385)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t12091 t09382)
(.stop 95 t12092 t09382))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 127 t12091 t09652)
(.stop 127 t12091 t09653))
(.stop 159 t12092 t09383)))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t12093 t09382)
(.stop 95 t12094 t09382))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t12093 t09652)
(.stop 127 t12093 t09653))
(.stop 127 t12094 t09383))))
(.left false 937500000000000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t12091 t09395)
(.stop 159 t12091 t09394))
(.right true 41250000000000000000000000
(.stop 127 t12092 t09395)
(.stop 127 t12092 t09394)))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t12091 t09397)
(.stop 159 t12091 t09396))
(.right true 41250000000000000000000000
(.stop 127 t12092 t09397)
(.stop 127 t12092 t09396))))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t12093 t09395)
(.stop 127 t12093 t09394))
(.stop 127 t12094 t09388))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t12093 t09397)
(.stop 127 t12093 t09396))
(.right true 41250000000000000000000000
(.stop 127 t12094 t09397)
(.stop 127 t12094 t09396))))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12095 t09380)
(.stop 63 t12096 t09380))
(.left true 1141547851562500000000000000
(.stop 95 t12097 t09380)
(.stop 63 t12098 t09380)))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t12095 t09388)
(.stop 95 t12095 t09390))
(.stop 63 t12096 t09385))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t12097 t09388)
(.stop 95 t12097 t09390))
(.stop 63 t12098 t09385))))))))
(.left true 2836562500000000000000000000
(.left false 875000000000000000000000000
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.left false 812500000000000000000000000
(.stop 47 t12099 t09617)
(.stop 47 t12100 t09617))
(.stop 31 t12101 t09617))
(.left true 2392285156250000000000000000
(.stop 23 t12102 t09617)
(.stop 23 t12103 t09617)))
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.left false 937500000000000000000000000
(.stop 63 t12104 t09617)
(.right false 265000000000000000000000000
(.stop 47 t12105 t09380)
(.stop 47 t12105 t09385)))
(.stop 47 t12106 t09617))
(.left true 2392285156250000000000000000
(.stop 31 t12107 t09617)
(.stop 23 t12108 t09617))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12109 t09617)
(.stop 23 t12110 t09617))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t12111 t09617)
(.stop 15 t12112 t09617))
(.left true 4401191406250000000000000000
(.stop 15 t12113 t09617)
(.stop 11 t12114 t09617))))))))

theorem tree01_ok : Route.test 92 359 62268201848147 tree01 x0 y1 = true := by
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
(.stop 127 t11720 t09398)
(.right false 198750000000000000000000000
(.stop 159 t11720 t09399)
(.left false 62500000000000000000000000
(.stop 127 t12115 t09400)
(.stop 127 t12116 t09400))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t11721 t09398)
(.stop 95 t11722 t09398))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t11721 t09399)
(.stop 95 t11721 t09400))
(.left false 62500000000000000000000000
(.stop 95 t12117 t09858)
(.stop 95 t12118 t09858)))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11723 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11723 t09933)
(.stop 95 t11723 t09934)))
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t11727 t09399)
(.right true 76250000000000000000000000
(.stop 95 t11728 t09897)
(.stop 95 t11728 t09898)))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11727 t09411)
(.stop 95 t11727 t09412))
(.right true 76250000000000000000000000
(.stop 95 t11728 t09411)
(.stop 127 t11728 t09412)))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t11729 t09398)
(.stop 95 t11730 t09398))
(.left false 187500000000000000000000000
(.stop 95 t11725 t09398)
(.stop 95 t11726 t09398)))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t11729 t09399)
(.stop 95 t11729 t09400))
(.right false 198750000000000000000000000
(.stop 95 t11730 t09399)
(.stop 127 t11730 t09400)))
(.left false 187500000000000000000000000
(.stop 127 t11725 t09858)
(.right false 198750000000000000000000000
(.stop 95 t11726 t09399)
(.stop 95 t11726 t09400)))))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t12115 t09402)
(.stop 127 t12115 t09403))
(.right false 331250000000000000000000000
(.left true 74316406250000000000000000
(.stop 95 t12119 t09402)
(.stop 127 t12120 t09402))
(.left true 74316406250000000000000000
(.stop 127 t12119 t09403)
(.stop 127 t12120 t09403))))
(.left false 62500000000000000000000000
(.left true 74316406250000000000000000
(.stop 127 t12121 t09404)
(.stop 127 t12122 t09404))
(.left true 74316406250000000000000000
(.stop 127 t12119 t09404)
(.stop 159 t12120 t09404))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t12123 t09402)
(.stop 95 t12123 t09403))
(.right false 331250000000000000000000000
(.stop 95 t12124 t09402)
(.stop 127 t12124 t09403)))
(.left false 62500000000000000000000000
(.stop 95 t12117 t09401)
(.left true 291625976562500000000000000
(.stop 95 t12125 t09401)
(.stop 95 t12126 t09401))))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.left true 175727539062500000000000000
(.stop 95 t12127 t09404)
(.stop 95 t12128 t09404))
(.left true 175727539062500000000000000
(.stop 95 t12129 t09404)
(.stop 95 t12130 t09404)))
(.left false 62500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12131 t09404)
(.stop 95 t12132 t09404))
(.left true 291625976562500000000000000
(.stop 95 t12125 t09404)
(.stop 95 t12126 t09404))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.left true 74316406250000000000000000
(.stop 127 t12133 t09402)
(.stop 127 t12134 t09402))
(.left true 74316406250000000000000000
(.stop 127 t12133 t09403)
(.stop 127 t12134 t09403)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11728 t09413)
(.stop 127 t11728 t09414))
(.left true 74316406250000000000000000
(.stop 127 t12135 t09403)
(.stop 159 t12136 t09403))))
(.left false 187500000000000000000000000
(.left true 74316406250000000000000000
(.stop 127 t12133 t09404)
(.right true 76250000000000000000000000
(.stop 95 t12134 t09419)
(.stop 127 t12134 t09420)))
(.left true 74316406250000000000000000
(.stop 159 t12135 t09404)
(.right true 76250000000000000000000000
(.stop 95 t12136 t09419)
(.stop 159 t12136 t09420)))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t11729 t09402)
(.stop 159 t11729 t09403))
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.stop 95 t12137 t09402)
(.stop 95 t12138 t09402))
(.left true 175727539062500000000000000
(.stop 95 t12137 t09403)
(.stop 95 t12138 t09403))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t12139 t09401)
(.stop 95 t12140 t09401))
(.left true 291625976562500000000000000
(.stop 127 t12141 t09401)
(.stop 95 t12142 t09401))))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t12143 t09404)
(.stop 127 t12144 t09404))
(.left true 175727539062500000000000000
(.stop 127 t12137 t09404)
(.stop 127 t12138 t09404)))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t12139 t09404)
(.stop 95 t12140 t09404))
(.left true 291625976562500000000000000
(.stop 127 t12141 t09404)
(.stop 127 t12142 t09404))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t12145 t09398)
(.left false 62500000000000000000000000
(.stop 63 t11731 t09858)
(.stop 95 t11732 t09858)))
(.right false 132500000000000000000000000
(.stop 63 t11733 t09398)
(.left true 639321289062500000000000000
(.stop 63 t12146 t09858)
(.stop 63 t12147 t09858))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t11737 t09398)
(.stop 95 t12148 t09398))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 63 t11740 t09858)
(.stop 63 t11741 t09858))
(.left true 446157226562500000000000000
(.stop 95 t11738 t09858)
(.stop 95 t11739 t09858))))
(.left false 187500000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t11742 t09398)
(.stop 63 t11742 t09858))
(.right false 132500000000000000000000000
(.stop 63 t12149 t09398)
(.left true 639321289062500000000000000
(.stop 63 t11743 t09858)
(.stop 63 t11744 t09858))))))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t11731 t09401)
(.left true 446157226562500000000000000
(.stop 63 t12150 t09401)
(.stop 63 t12151 t09401)))
(.left false 62500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12152 t09404)
(.stop 63 t12153 t09404))
(.left true 446157226562500000000000000
(.stop 95 t12150 t09404)
(.stop 63 t12151 t09404))))
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t11734 t09401)
(.stop 63 t12154 t09401))
(.left false 62500000000000000000000000
(.stop 63 t11734 t09404)
(.left true 639321289062500000000000000
(.stop 63 t11735 t09404)
(.stop 63 t11736 t09404)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11740 t09401)
(.stop 95 t11741 t09401))
(.left true 446157226562500000000000000
(.stop 95 t11738 t09401)
(.stop 95 t11739 t09401)))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11740 t09404)
(.stop 95 t11741 t09404))
(.left true 446157226562500000000000000
(.stop 95 t11738 t09404)
(.right false 463750000000000000000000000
(.stop 95 t11739 t09889)
(.stop 95 t11739 t09890)))))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t11745 t09401)
(.stop 63 t11746 t09401))
(.left true 639321289062500000000000000
(.stop 95 t11743 t09401)
(.stop 95 t11744 t09401)))
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t11745 t09404)
(.stop 63 t11746 t09404))
(.left true 639321289062500000000000000
(.right false 463750000000000000000000000
(.stop 95 t11743 t09889)
(.stop 127 t11743 t09890))
(.left true 693648681640625000000000000
(.stop 95 t12155 t09404)
(.stop 63 t12156 t09404))))))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left true 871118164062500000000000000
(.stop 63 t11748 t09863)
(.stop 47 t11749 t09863))
(.stop 47 t11750 t09863))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t11747 t09401)
(.left true 871118164062500000000000000
(.stop 63 t11748 t09404)
(.stop 47 t11749 t09404)))
(.stop 47 t11750 t09870)))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t11751 t09863)
(.left true 871118164062500000000000000
(.stop 63 t11755 t09863)
(.stop 47 t11756 t09863)))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t11751 t09401)
(.left true 871118164062500000000000000
(.stop 63 t11755 t09401)
(.stop 47 t11756 t09401)))
(.left false 187500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t11753 t09404)
(.stop 47 t11754 t09404))
(.left true 871118164062500000000000000
(.stop 63 t11755 t09404)
(.stop 47 t11756 t09404)))))
(.right false 265000000000000000000000000
(.stop 47 t11757 t09863)
(.stop 63 t11757 t09870))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11758 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11758 t09933)
(.stop 95 t11758 t09934)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11758 t09897)
(.stop 127 t11758 t09898))
(.right true 76250000000000000000000000
(.stop 95 t11758 t09411)
(.left false 312500000000000000000000000
(.stop 127 t12157 t09412)
(.stop 127 t12158 t09412)))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11759 t09895)
(.left false 312500000000000000000000000
(.stop 95 t11760 t09896)
(.stop 95 t11761 t09896)))
(.left false 312500000000000000000000000
(.stop 95 t11762 t09398)
(.stop 127 t11763 t09398)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t11760 t09399)
(.stop 159 t11761 t09399))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11760 t09411)
(.stop 95 t11760 t09412))
(.right true 76250000000000000000000000
(.stop 95 t11761 t09411)
(.stop 127 t11761 t09412))))
(.left false 312500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t11762 t09399)
(.stop 127 t11762 t09400))
(.right false 198750000000000000000000000
(.stop 127 t11763 t09399)
(.left true 291625976562500000000000000
(.stop 95 t11764 t09400)
(.stop 95 t11765 t09400)))))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11766 t09895)
(.stop 127 t11766 t09896))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11767 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11767 t09933)
(.stop 95 t11767 t09934)))
(.right false 66250000000000000000000000
(.stop 159 t11768 t09895)
(.right true 76250000000000000000000000
(.stop 127 t11768 t09933)
(.stop 127 t11768 t09934)))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11766 t09897)
(.stop 127 t11766 t09898))
(.right true 76250000000000000000000000
(.stop 95 t11766 t09411)
(.stop 127 t11766 t09412)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11767 t09897)
(.stop 127 t11767 t09898))
(.right true 76250000000000000000000000
(.stop 95 t11767 t09411)
(.right true 102812500000000000000000000
(.stop 95 t11767 t11714)
(.stop 127 t11767 t11715))))
(.right false 198750000000000000000000000
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11769 t09897)
(.stop 95 t11769 t09898))
(.right true 76250000000000000000000000
(.stop 95 t11770 t09897)
(.stop 127 t11770 t09898)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t11771 t09400)
(.stop 95 t11772 t09400))
(.right true 76250000000000000000000000
(.stop 127 t11770 t09411)
(.stop 127 t11770 t09412))))))))
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11758 t09413)
(.left false 312500000000000000000000000
(.stop 127 t12157 t09414)
(.stop 127 t12158 t09414)))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12157 t09880)
(.left true 74316406250000000000000000
(.stop 127 t12159 t09881)
(.stop 127 t12160 t09881)))
(.right true 76250000000000000000000000
(.stop 95 t12158 t09880)
(.stop 159 t12158 t09881))))
(.left false 312500000000000000000000000
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12159 t09419)
(.stop 127 t12159 t09420))
(.right true 76250000000000000000000000
(.stop 95 t12160 t09419)
(.stop 159 t12160 t09420)))
(.right true 76250000000000000000000000
(.stop 95 t12158 t09419)
(.left true 74316406250000000000000000
(.stop 127 t12161 t09420)
(.right false 463750000000000000000000000
(.stop 127 t12162 t09917)
(.stop 127 t12162 t09904))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11760 t09413)
(.stop 127 t11760 t09414))
(.left true 175727539062500000000000000
(.stop 127 t12163 t09403)
(.stop 127 t12164 t09403)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11761 t09413)
(.stop 127 t11761 t09414))
(.right true 76250000000000000000000000
(.stop 95 t11761 t09880)
(.stop 159 t11761 t09881))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t12165 t09402)
(.stop 95 t12165 t09403))
(.stop 191 t12166 t09401))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t11764 t09402)
(.stop 127 t11764 t09403))
(.right false 331250000000000000000000000
(.stop 95 t11765 t09402)
(.stop 127 t11765 t09403)))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t12163 t09404)
(.stop 127 t12164 t09404))
(.left true 175727539062500000000000000
(.stop 159 t12167 t09404)
(.stop 159 t12168 t09404)))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t12165 t09404)
(.right true 76250000000000000000000000
(.stop 95 t12166 t09419)
(.stop 127 t12166 t09420)))
(.left true 291625976562500000000000000
(.stop 191 t11764 t09404)
(.right true 76250000000000000000000000
(.stop 95 t11765 t09419)
(.stop 159 t11765 t09420)))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11766 t09413)
(.right true 102812500000000000000000000
(.stop 95 t11766 t12169)
(.stop 127 t11766 t12170)))
(.right true 76250000000000000000000000
(.stop 95 t11766 t09880)
(.right true 102812500000000000000000000
(.stop 127 t11766 t12171)
(.stop 127 t11766 t12172))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11767 t09413)
(.left false 437500000000000000000000000
(.stop 127 t12173 t09414)
(.stop 127 t12174 t09414)))
(.right true 76250000000000000000000000
(.stop 127 t11767 t09880)
(.left false 437500000000000000000000000
(.stop 159 t12173 t09881)
(.stop 159 t12174 t09881))))
(.left false 437500000000000000000000000
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t11771 t09402)
(.stop 127 t11772 t09402))
(.left true 291625976562500000000000000
(.stop 127 t11771 t09403)
(.stop 127 t11772 t09403)))
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t11773 t09402)
(.stop 127 t11774 t09402))
(.left true 291625976562500000000000000
(.stop 127 t11773 t09403)
(.stop 127 t11774 t09403))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11766 t09419)
(.left true 74316406250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12175 t09954)
(.stop 127 t12175 t09955))
(.right true 102812500000000000000000000
(.stop 127 t12176 t09954)
(.stop 159 t12176 t09955))))
(.left true 228847656250000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12177 t09419)
(.left false 437500000000000000000000000
(.stop 127 t12178 t09420)
(.stop 127 t12179 t09420)))
(.left false 437500000000000000000000000
(.stop 159 t12180 t09404)
(.stop 159 t12181 t09404)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t11771 t09419)
(.stop 127 t11771 t09420))
(.right true 76250000000000000000000000
(.stop 95 t11772 t09419)
(.stop 159 t11772 t09420)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t11773 t09419)
(.stop 127 t11773 t09420))
(.right true 76250000000000000000000000
(.stop 95 t11774 t09419)
(.stop 159 t11774 t09420)))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11775 t09398)
(.stop 95 t11776 t09398))
(.left true 446157226562500000000000000
(.stop 95 t11777 t09398)
(.stop 95 t11778 t09398)))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11775 t09858)
(.right false 198750000000000000000000000
(.stop 95 t11776 t09399)
(.stop 95 t11776 t09400)))
(.left true 446157226562500000000000000
(.stop 127 t11777 t09858)
(.right false 198750000000000000000000000
(.stop 95 t11778 t09399)
(.stop 127 t11778 t09400)))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t11783 t09398)
(.stop 63 t11784 t09398))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t11783 t09399)
(.stop 95 t11783 t09400))
(.stop 95 t11784 t09858)))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t11785 t09398)
(.stop 95 t11786 t09398))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t11785 t09399)
(.right true 76250000000000000000000000
(.stop 95 t11785 t09411)
(.stop 63 t11785 t09412)))
(.right false 198750000000000000000000000
(.stop 95 t11786 t09399)
(.stop 127 t11786 t09400))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11775 t09401)
(.right false 331250000000000000000000000
(.stop 95 t11776 t09402)
(.stop 127 t11776 t09403)))
(.left true 446157226562500000000000000
(.stop 191 t11777 t09401)
(.right false 331250000000000000000000000
(.stop 159 t11778 t09402)
(.right true 76250000000000000000000000
(.stop 127 t11778 t09880)
(.stop 95 t11778 t09881)))))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t11775 t09404)
(.right false 463750000000000000000000000
(.stop 159 t11776 t09889)
(.left false 281250000000000000000000000
(.stop 95 t11779 t09890)
(.stop 127 t11780 t09890))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t11777 t09419)
(.stop 127 t11777 t09420))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.stop 95 t11781 t09889)
(.stop 127 t11782 t09889))
(.left true 490826416015625000000000000
(.stop 95 t11781 t09890)
(.stop 127 t11782 t09890))))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t11783 t09402)
(.left true 587408447265625000000000000
(.stop 95 t12182 t09403)
(.stop 95 t12183 t09403)))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.stop 95 t11790 t09402)
(.stop 95 t11790 t09403))
(.stop 95 t11791 t09401)))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11792 t09402)
(.stop 127 t12184 t09402))
(.left true 587408447265625000000000000
(.right true 76250000000000000000000000
(.stop 95 t11792 t09880)
(.stop 95 t11792 t09881))
(.left false 343750000000000000000000000
(.stop 95 t11793 t09403)
(.stop 127 t11794 t09403))))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t11797 t09402)
(.stop 95 t11798 t09402))
(.left true 693648681640625000000000000
(.left false 343750000000000000000000000
(.stop 95 t11799 t09403)
(.stop 95 t11800 t09403))
(.stop 127 t11798 t09403)))))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.left false 281250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t11787 t09889)
(.stop 127 t11787 t09890))
(.right false 463750000000000000000000000
(.stop 127 t12185 t09889)
(.left true 587408447265625000000000000
(.stop 95 t11788 t09890)
(.stop 95 t11789 t09890))))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 95 t11790 t09889)
(.left false 281250000000000000000000000
(.stop 95 t12186 t09890)
(.stop 95 t12187 t09890)))
(.left false 281250000000000000000000000
(.stop 95 t12188 t09404)
(.stop 95 t12189 t09404))))
(.left true 639321289062500000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.left false 343750000000000000000000000
(.stop 95 t11795 t09889)
(.stop 127 t11796 t09889))
(.left false 343750000000000000000000000
(.stop 127 t11795 t09890)
(.right true 76250000000000000000000000
(.stop 95 t11796 t09903)
(.stop 95 t11796 t09904))))
(.right false 463750000000000000000000000
(.left false 343750000000000000000000000
(.stop 95 t11793 t09889)
(.right true 76250000000000000000000000
(.stop 95 t11794 t09916)
(.stop 95 t11794 t09917)))
(.left false 343750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11793 t09903)
(.stop 95 t11793 t09904))
(.right true 76250000000000000000000000
(.stop 127 t11794 t09903)
(.stop 95 t11794 t09904)))))
(.left true 693648681640625000000000000
(.left false 343750000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t11799 t09889)
(.right true 76250000000000000000000000
(.stop 95 t11799 t09903)
(.stop 63 t11799 t09904)))
(.right false 463750000000000000000000000
(.stop 255 t11800 t09889)
(.right true 76250000000000000000000000
(.stop 127 t11800 t09903)
(.stop 95 t11800 t09904))))
(.left false 343750000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t11801 t09889)
(.stop 95 t11801 t09890))
(.right false 463750000000000000000000000
(.stop 95 t11802 t09889)
(.right true 76250000000000000000000000
(.stop 95 t11802 t09903)
(.stop 63 t11802 t09904))))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11803 t09398)
(.right false 66250000000000000000000000
(.stop 95 t11804 t09895)
(.stop 95 t11804 t09896)))
(.left true 446157226562500000000000000
(.stop 95 t11805 t09398)
(.right false 66250000000000000000000000
(.stop 95 t11806 t09895)
(.stop 127 t11806 t09896))))
(.left false 437500000000000000000000000
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11803 t09399)
(.stop 127 t11804 t09399))
(.left true 446157226562500000000000000
(.stop 95 t11803 t09400)
(.right true 76250000000000000000000000
(.stop 95 t11804 t09411)
(.stop 95 t11804 t09412))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11805 t09399)
(.right true 76250000000000000000000000
(.stop 95 t11806 t09897)
(.stop 95 t11806 t09898)))
(.left true 446157226562500000000000000
(.stop 95 t11805 t09400)
(.right true 76250000000000000000000000
(.stop 127 t11806 t09411)
(.stop 95 t11806 t09412))))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t11807 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11807 t09933)
(.stop 63 t11807 t09934)))
(.left true 693648681640625000000000000
(.stop 95 t11811 t09398)
(.stop 95 t11812 t09398)))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11813 t09944)
(.stop 95 t11813 t09945))
(.right true 76250000000000000000000000
(.stop 127 t11813 t09933)
(.stop 95 t11813 t09934)))
(.right false 66250000000000000000000000
(.stop 127 t11816 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11816 t09933)
(.stop 63 t11816 t09934)))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11807 t09897)
(.stop 95 t11807 t09898))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t11808 t09411)
(.stop 95 t11809 t09411))
(.stop 95 t11807 t09412)))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t11811 t09399)
(.stop 95 t11812 t09399))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 95 t11811 t09411)
(.stop 63 t11811 t09412))
(.stop 127 t11812 t09400))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t11814 t09897)
(.stop 95 t11815 t09897))
(.stop 95 t11813 t09898))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11814 t09411)
(.stop 127 t11815 t09411))
(.stop 95 t11813 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t11816 t09897)
(.stop 95 t11816 t09898))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t12190 t09411)
(.stop 127 t12191 t09411))
(.stop 95 t11816 t09412)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t11803 t09402)
(.stop 127 t11803 t09403))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11804 t09413)
(.stop 95 t11804 t09414))
(.right true 76250000000000000000000000
(.stop 127 t11804 t09880)
(.stop 127 t11804 t09881))))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t11805 t09402)
(.stop 127 t11805 t09403))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11806 t09413)
(.stop 127 t11806 t09414))
(.right true 76250000000000000000000000
(.stop 159 t11806 t09880)
(.stop 127 t11806 t09881)))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t11803 t09419)
(.stop 159 t11803 t09420))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t11821 t09419)
(.stop 159 t11822 t09419))
(.right false 463750000000000000000000000
(.stop 127 t11804 t09917)
(.stop 159 t11804 t09904))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t11805 t09419)
(.stop 159 t11805 t09420))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t11825 t09419)
(.stop 159 t11826 t09419))
(.right false 463750000000000000000000000
(.stop 159 t11806 t09917)
(.stop 191 t11806 t09904))))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t11808 t09413)
(.stop 127 t11809 t09413))
(.stop 95 t11807 t09414))
(.left true 587408447265625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11808 t09880)
(.stop 95 t11808 t09881))
(.right true 76250000000000000000000000
(.left false 406250000000000000000000000
(.stop 95 t11829 t09880)
(.stop 127 t11830 t09880))
(.stop 95 t11809 t09881))))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 127 t11811 t09413)
(.stop 95 t11811 t09414))
(.left false 406250000000000000000000000
(.stop 95 t11835 t09402)
(.stop 127 t11836 t09402)))
(.left true 693648681640625000000000000
(.left false 406250000000000000000000000
(.stop 159 t11833 t09403)
(.right true 76250000000000000000000000
(.stop 127 t11834 t09880)
(.stop 95 t11834 t09881)))
(.left false 406250000000000000000000000
(.stop 127 t11835 t09403)
(.right true 76250000000000000000000000
(.stop 95 t11836 t09880)
(.stop 63 t11836 t09881))))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11814 t09413)
(.stop 159 t11815 t09413))
(.stop 127 t11813 t09414))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11814 t09880)
(.left false 468750000000000000000000000
(.stop 127 t11847 t09880)
(.stop 159 t11848 t09880)))
(.stop 127 t11813 t09881)))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t11817 t09413)
(.stop 127 t11818 t09413))
(.stop 95 t12190 t09414))
(.right true 76250000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t11819 t09413)
(.stop 127 t11820 t09413))
(.stop 95 t12191 t09414)))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t11817 t09880)
(.stop 159 t11818 t09880))
(.stop 95 t12190 t09881))
(.left false 468750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11819 t09880)
(.stop 63 t11819 t09881))
(.right true 76250000000000000000000000
(.stop 127 t11820 t09880)
(.stop 95 t11820 t09881)))))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t11808 t09916)
(.stop 95 t11808 t09917))
(.left false 406250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11827 t09903)
(.stop 95 t11827 t09904))
(.right true 76250000000000000000000000
(.stop 127 t11828 t09903)
(.stop 95 t11828 t09904))))
(.right false 463750000000000000000000000
(.left false 406250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11829 t09916)
(.stop 95 t11829 t09917))
(.right true 76250000000000000000000000
(.stop 159 t11830 t09916)
(.stop 95 t11830 t09917)))
(.left false 406250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t11829 t09903)
(.stop 95 t11829 t09904))
(.right true 76250000000000000000000000
(.left true 613063049316406250000000000
(.stop 127 t11831 t09903)
(.stop 159 t11832 t09903))
(.stop 95 t11830 t09904)))))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.left false 406250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11833 t09916)
(.stop 95 t11833 t09917))
(.right true 76250000000000000000000000
(.stop 127 t11834 t09916)
(.stop 95 t11834 t09917)))
(.left false 406250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t11833 t09903)
(.stop 95 t11833 t09904))
(.right true 76250000000000000000000000
(.left true 666183166503906250000000000
(.left false 421875000000000000000000000
(.stop 127 t12192 t09903)
(.stop 159 t12193 t09903))
(.left false 421875000000000000000000000
(.stop 127 t12194 t09903)
(.stop 159 t12195 t09903)))
(.stop 95 t11834 t09904))))
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11835 t09916)
(.stop 63 t11835 t09917))
(.right true 76250000000000000000000000
(.stop 127 t11835 t09903)
(.stop 63 t11835 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11836 t09916)
(.stop 63 t11836 t09917))
(.right true 76250000000000000000000000
(.left true 721717834472656250000000000
(.stop 159 t11843 t09903)
(.stop 127 t11844 t09903))
(.stop 95 t11836 t09904))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 468750000000000000000000000
(.stop 255 t11845 t09419)
(.stop 255 t11846 t09419))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t11847 t09916)
(.left true 613063049316406250000000000
(.stop 159 t11849 t09903)
(.stop 191 t11850 t09903)))
(.right false 463750000000000000000000000
(.stop 191 t11848 t09916)
(.left true 613063049316406250000000000
(.stop 159 t11851 t09903)
(.stop 255 t11852 t09903)))))
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.stop 127 t11814 t09917)
(.stop 127 t11814 t09904))
(.right false 463750000000000000000000000
(.stop 127 t11815 t09917)
(.stop 127 t11815 t09904))))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.left false 468750000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t11817 t09916)
(.stop 95 t11817 t09917))
(.right true 76250000000000000000000000
(.left true 666183166503906250000000000
(.stop 159 t11859 t09916)
(.stop 159 t11860 t09916))
(.stop 95 t11818 t09917)))
(.left false 468750000000000000000000000
(.right true 76250000000000000000000000
(.left true 666183166503906250000000000
(.left false 453125000000000000000000000
(.stop 191 t11855 t09903)
(.stop 255 t11856 t09903))
(.left false 453125000000000000000000000
(.stop 159 t11857 t09903)
(.stop 191 t11858 t09903)))
(.stop 95 t11817 t09904))
(.right true 76250000000000000000000000
(.left true 666183166503906250000000000
(.left false 484375000000000000000000000
(.stop 255 t11861 t09903)
(.stop 255 t11862 t09903))
(.left false 484375000000000000000000000
(.stop 255 t11863 t09903)
(.stop 319 t11864 t09903)))
(.stop 95 t11818 t09904))))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t11819 t09916)
(.stop 95 t11819 t09917))
(.right true 76250000000000000000000000
(.left true 721717834472656250000000000
(.left false 453125000000000000000000000
(.stop 159 t11866 t09903)
(.stop 191 t11867 t09903))
(.stop 159 t11868 t09903))
(.stop 95 t11819 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.left true 721717834472656250000000000
(.stop 159 t12196 t09916)
(.stop 127 t11871 t09916))
(.stop 95 t11820 t09917))
(.right true 76250000000000000000000000
(.left true 721717834472656250000000000
(.left false 484375000000000000000000000
(.stop 255 t11869 t09903)
(.stop 255 t11870 t09903))
(.stop 359 t11871 t09903))
(.stop 95 t11820 t09904)))))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t11872 t09863)
(.stop 47 t11873 t09863))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t11874 t09398)
(.stop 95 t11874 t09858))
(.stop 63 t11875 t09863)))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t11872 t09401)
(.stop 47 t11873 t09401))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.stop 95 t12197 t09404)
(.stop 63 t12198 t09404))
(.stop 47 t11873 t09404)))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.stop 95 t11876 t09401)
(.stop 63 t11877 t09401))
(.stop 63 t11875 t09401))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 343750000000000000000000000
(.stop 95 t12199 t09404)
(.stop 127 t12200 t09404))
(.stop 95 t11877 t09404))
(.stop 63 t11875 t09404)))))
(.right false 265000000000000000000000000
(.stop 63 t12201 t09863)
(.left false 312500000000000000000000000
(.stop 47 t11878 t09870)
(.stop 63 t11879 t09870))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t11880 t09398)
(.left true 809547119140625000000000000
(.right false 198750000000000000000000000
(.stop 95 t11886 t09399)
(.stop 95 t11886 t09400))
(.stop 63 t11887 t09858)))
(.stop 63 t11881 t09863))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t11883 t09398)
(.stop 95 t11884 t09398))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t11883 t09399)
(.stop 95 t11884 t09399))
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.stop 95 t11890 t09400)
(.stop 95 t11891 t09400))
(.stop 95 t11884 t09400))))
(.right false 132500000000000000000000000
(.stop 63 t11885 t09398)
(.stop 63 t11885 t09858))))
(.left false 437500000000000000000000000
(.stop 47 t11892 t09863)
(.stop 63 t11893 t09863)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 95 t11886 t09402)
(.left false 406250000000000000000000000
(.stop 95 t11888 t09403)
(.stop 95 t11889 t09403)))
(.stop 95 t11887 t09401))
(.stop 63 t11881 t09401))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t11890 t09402)
(.stop 127 t11891 t09402))
(.left false 468750000000000000000000000
(.stop 127 t11890 t09403)
(.right true 76250000000000000000000000
(.stop 95 t11891 t09880)
(.stop 63 t11891 t09881))))
(.right false 331250000000000000000000000
(.stop 95 t11884 t09402)
(.stop 95 t11884 t09403)))
(.stop 95 t11885 t09401)))
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 406250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t11888 t09889)
(.stop 95 t11888 t09890))
(.right false 463750000000000000000000000
(.stop 127 t11889 t09889)
(.right true 76250000000000000000000000
(.stop 95 t11889 t09903)
(.stop 63 t11889 t09904))))
(.left false 406250000000000000000000000
(.stop 95 t12202 t09404)
(.stop 95 t12203 t09404)))
(.stop 95 t11881 t09404))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11890 t09916)
(.stop 63 t11890 t09917))
(.right true 76250000000000000000000000
(.stop 127 t11890 t09903)
(.stop 63 t11890 t09904)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11891 t09916)
(.stop 63 t11891 t09917))
(.right true 76250000000000000000000000
(.stop 159 t11891 t09903)
(.stop 63 t11891 t09904))))
(.left false 468750000000000000000000000
(.stop 127 t12204 t09404)
(.right false 463750000000000000000000000
(.stop 95 t12205 t09889)
(.stop 95 t12205 t09890))))
(.stop 127 t11885 t09404))))
(.left false 437500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 47 t12206 t09870)
(.stop 47 t12207 t09870))
(.left true 1141547851562500000000000000
(.stop 63 t12208 t09870)
(.stop 47 t12209 t09870)))))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t12210 t09925)
(.stop 31 t12211 t09925))
(.left true 1619628906250000000000000000
(.stop 47 t11895 t09925)
(.stop 31 t11896 t09925)))
(.stop 31 t11897 t09925))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t11898 t09925)
(.stop 31 t11899 t09925))
(.left true 1619628906250000000000000000
(.stop 47 t11900 t09925)
(.stop 31 t11901 t09925)))
(.left false 375000000000000000000000000
(.stop 23 t11902 t09925)
(.stop 23 t11903 t09925))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t11904 t09925)
(.stop 23 t11905 t09925))
(.left true 3841015625000000000000000000
(.stop 23 t11906 t09925)
(.stop 23 t11907 t09925)))))
(.left false 750000000000000000000000000
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t11908 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11908 t09933)
(.stop 127 t11908 t09934)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t11909 t09895)
(.right true 76250000000000000000000000
(.stop 95 t11909 t09933)
(.stop 95 t11909 t09934)))
(.right false 66250000000000000000000000
(.stop 159 t11910 t09895)
(.right true 76250000000000000000000000
(.stop 127 t11910 t09933)
(.stop 127 t11910 t09934))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t11913 t09895)
(.stop 159 t11914 t09895))
(.left true 228847656250000000000000000
(.stop 159 t11913 t09896)
(.right true 76250000000000000000000000
(.stop 95 t11914 t09933)
(.stop 127 t11914 t09934))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11908 t09897)
(.left false 625000000000000000000000000
(.stop 95 t12212 t09898)
(.stop 95 t12213 t09898)))
(.right true 76250000000000000000000000
(.stop 95 t11908 t09411)
(.left false 625000000000000000000000000
(.stop 127 t12212 t09412)
(.stop 127 t12213 t09412))))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11909 t09897)
(.stop 127 t11909 t09898))
(.right true 76250000000000000000000000
(.stop 127 t11910 t09897)
(.left true 291625976562500000000000000
(.stop 95 t11911 t09898)
(.stop 127 t11912 t09898))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11909 t09411)
(.stop 159 t11909 t09412))
(.right true 76250000000000000000000000
(.stop 159 t11910 t09411)
(.left true 291625976562500000000000000
(.stop 127 t11911 t09412)
(.stop 127 t11912 t09412)))))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11913 t09897)
(.stop 127 t11913 t09898))
(.right true 76250000000000000000000000
(.stop 127 t11914 t09897)
(.right true 102812500000000000000000000
(.stop 95 t11914 t12214)
(.stop 95 t11914 t12215))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11913 t09411)
(.stop 127 t11913 t09412))
(.right true 76250000000000000000000000
(.stop 127 t11914 t09411)
(.right true 102812500000000000000000000
(.stop 127 t11914 t11714)
(.stop 127 t11914 t11715))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11908 t09413)
(.left false 625000000000000000000000000
(.stop 159 t12212 t09414)
(.stop 127 t12213 t09414)))
(.right true 76250000000000000000000000
(.stop 127 t11908 t09880)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t12212 t12171)
(.stop 127 t12212 t12172))
(.stop 159 t12213 t09881))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11909 t09413)
(.right true 102812500000000000000000000
(.stop 95 t11909 t12169)
(.stop 127 t11909 t12170)))
(.right true 76250000000000000000000000
(.stop 95 t11909 t09880)
(.right true 102812500000000000000000000
(.stop 127 t11909 t12171)
(.stop 127 t11909 t12172))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t11911 t09413)
(.stop 127 t11912 t09413))
(.left true 291625976562500000000000000
(.stop 127 t11911 t09414)
(.stop 159 t11912 t09414)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t11911 t09880)
(.stop 127 t11911 t09881))
(.right true 76250000000000000000000000
(.stop 127 t11912 t09880)
(.stop 159 t11912 t09881)))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11913 t09413)
(.stop 159 t11913 t09414))
(.right true 76250000000000000000000000
(.stop 95 t11913 t09880)
(.stop 159 t11913 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11914 t09413)
(.left true 291625976562500000000000000
(.stop 127 t11915 t09414)
(.stop 127 t11916 t09414)))
(.right true 76250000000000000000000000
(.stop 127 t11914 t09880)
(.left true 291625976562500000000000000
(.stop 127 t11915 t09881)
(.stop 127 t11916 t09881)))))))
(.left true 132265625000000000000000000
(.left false 625000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12212 t09419)
(.right true 102812500000000000000000000
(.stop 127 t12212 t09954)
(.right false 463750000000000000000000000
(.stop 127 t12212 t12216)
(.stop 127 t12212 t12217))))
(.right true 76250000000000000000000000
(.stop 95 t12213 t09419)
(.right true 102812500000000000000000000
(.stop 127 t12213 t09954)
(.stop 159 t12213 t09955))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11909 t09419)
(.left true 175727539062500000000000000
(.stop 159 t12218 t09420)
(.right false 463750000000000000000000000
(.stop 127 t12219 t09917)
(.stop 127 t12219 t09904))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t11911 t09419)
(.left false 562500000000000000000000000
(.stop 127 t12220 t09420)
(.stop 127 t12221 t09420)))
(.right true 76250000000000000000000000
(.stop 127 t11912 t09419)
(.left false 562500000000000000000000000
(.stop 127 t12222 t09420)
(.stop 127 t12223 t09420)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11913 t09419)
(.right true 102812500000000000000000000
(.stop 127 t11913 t09954)
(.stop 159 t11913 t09955)))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t11915 t09419)
(.stop 127 t11916 t09419))
(.left true 291625976562500000000000000
(.stop 159 t11915 t09420)
(.right false 463750000000000000000000000
(.stop 159 t11916 t09917)
(.stop 159 t11916 t09904)))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11920 t09895)
(.stop 127 t11918 t09895))
(.left true 446157226562500000000000000
(.stop 95 t11921 t09895)
(.stop 127 t11919 t09895)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t11917 t09933)
(.stop 95 t11917 t09934))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t11918 t09933)
(.stop 95 t11918 t09934))
(.right true 76250000000000000000000000
(.stop 95 t11919 t09933)
(.stop 95 t11919 t09934)))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t11917 t09897)
(.stop 127 t11917 t09898))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11918 t09897)
(.stop 95 t11918 t09898))
(.right true 76250000000000000000000000
(.stop 127 t11919 t09897)
(.stop 95 t11919 t09898))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t11917 t09411)
(.stop 127 t11917 t09412))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11918 t09411)
(.stop 127 t11918 t09412))
(.right true 76250000000000000000000000
(.stop 127 t11919 t09411)
(.stop 127 t11919 t09412))))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12224 t09944)
(.stop 95 t12224 t09945))
(.right true 76250000000000000000000000
(.stop 127 t12224 t09933)
(.stop 95 t12224 t09934)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12225 t09944)
(.stop 95 t12225 t09945))
(.right true 76250000000000000000000000
(.stop 127 t12225 t09933)
(.stop 95 t12225 t09934))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11930 t09944)
(.stop 95 t11930 t09945))
(.right true 76250000000000000000000000
(.stop 159 t11930 t09933)
(.stop 95 t11930 t09934)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12226 t09944)
(.stop 95 t12226 t09945))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t11933 t09933)
(.stop 127 t11934 t09933))
(.stop 95 t12226 t09934)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11922 t09897)
(.stop 127 t11923 t09897))
(.stop 95 t12224 t09898))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11922 t09411)
(.stop 159 t11923 t09411))
(.stop 127 t12224 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t11924 t09897)
(.stop 127 t11925 t09897))
(.stop 95 t12225 t09898))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11924 t09411)
(.stop 159 t11925 t09411))
(.stop 95 t12225 t09412))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11935 t09897)
(.stop 127 t11936 t09897))
(.stop 95 t11930 t09898))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11935 t09411)
(.stop 159 t11936 t09411))
(.stop 127 t11930 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11933 t09897)
(.stop 127 t11934 t09897))
(.stop 95 t12226 t09898))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t11933 t09411)
(.stop 191 t11934 t09411))
(.stop 95 t12226 t09412)))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11976 t09895)
(.left false 687500000000000000000000000
(.stop 127 t11977 t09895)
(.stop 95 t11978 t09895)))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t11976 t09933)
(.stop 159 t12227 t09933))
(.left true 446157226562500000000000000
(.stop 95 t11976 t09934)
(.stop 127 t12227 t09934))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11979 t09944)
(.stop 95 t11979 t09945))
(.right true 76250000000000000000000000
(.stop 127 t11980 t09944)
(.stop 95 t11980 t09945)))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t11979 t09933)
(.stop 95 t11979 t09934))
(.right true 76250000000000000000000000
(.stop 127 t11980 t09933)
(.stop 95 t11980 t09934))))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12228 t09944)
(.stop 95 t12228 t09945))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t11981 t09933)
(.stop 127 t11982 t09933))
(.stop 95 t12228 t09934)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11983 t09944)
(.stop 95 t11983 t09945))
(.right true 76250000000000000000000000
(.stop 255 t11983 t09933)
(.stop 95 t11983 t09934))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t11976 t09897)
(.left false 687500000000000000000000000
(.stop 127 t11977 t09897)
(.stop 95 t11978 t09897)))
(.left true 446157226562500000000000000
(.stop 127 t11976 t09898)
(.left false 687500000000000000000000000
(.stop 95 t11977 t09898)
(.stop 95 t11978 t09898))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t11976 t09411)
(.left false 687500000000000000000000000
(.stop 127 t11977 t09411)
(.stop 127 t11978 t09411)))
(.left true 446157226562500000000000000
(.stop 127 t11976 t09412)
(.left false 687500000000000000000000000
(.stop 127 t11977 t09412)
(.stop 95 t11978 t09412)))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11984 t09897)
(.stop 127 t11985 t09897))
(.stop 127 t11979 t09898))
(.right true 76250000000000000000000000
(.stop 159 t11980 t09897)
(.stop 95 t11980 t09898)))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11981 t09897)
(.stop 159 t11982 t09897))
(.stop 95 t12228 t09898))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t11988 t09897)
(.stop 127 t11989 t09897))
(.stop 95 t11983 t09898))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11984 t09411)
(.stop 159 t11985 t09411))
(.stop 127 t11979 t09412))
(.right true 76250000000000000000000000
(.stop 191 t11980 t09411)
(.stop 127 t11980 t09412)))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t11981 t09411)
(.stop 191 t11982 t09411))
(.stop 95 t12228 t09412))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11988 t09411)
(.stop 159 t11989 t09411))
(.stop 127 t11983 t09412))))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t11920 t09402)
(.stop 127 t11921 t09402))
(.left false 562500000000000000000000000
(.stop 127 t11920 t09403)
(.stop 127 t11921 t09403)))
(.left false 562500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t11918 t09413)
(.stop 127 t11918 t09414))
(.right true 76250000000000000000000000
(.stop 159 t11918 t09880)
(.stop 127 t11918 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11919 t09413)
(.stop 127 t11919 t09414))
(.right true 76250000000000000000000000
(.stop 159 t11919 t09880)
(.stop 127 t11919 t09881)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11922 t09413)
(.stop 255 t11923 t09413))
(.stop 127 t12224 t09414))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11922 t09880)
(.left false 531250000000000000000000000
(.stop 159 t11947 t09880)
(.stop 159 t11949 t09880)))
(.stop 191 t12224 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 531250000000000000000000000
(.stop 127 t11926 t09413)
(.stop 159 t11927 t09413))
(.left false 531250000000000000000000000
(.stop 127 t11928 t09413)
(.stop 127 t11929 t09413)))
(.stop 95 t12225 t09414))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t11926 t09880)
(.stop 191 t11927 t09880))
(.stop 95 t11924 t09881))
(.right true 76250000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t11928 t09880)
(.stop 159 t11929 t09880))
(.stop 95 t11925 t09881)))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11935 t09413)
(.stop 191 t11936 t09413))
(.stop 159 t11930 t09414))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11935 t09880)
(.left false 593750000000000000000000000
(.stop 159 t11970 t09880)
(.stop 159 t11971 t09880)))
(.stop 255 t11930 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 159 t11939 t09413)
(.stop 159 t11940 t09413))
(.left false 593750000000000000000000000
(.stop 159 t11941 t09413)
(.stop 159 t11942 t09413)))
(.stop 127 t12226 t09414))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 191 t11939 t09880)
(.stop 191 t11940 t09880))
(.left false 593750000000000000000000000
(.stop 159 t11941 t09880)
(.stop 159 t11942 t09880)))
(.stop 159 t12226 t09881))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11920 t09419)
(.stop 159 t11920 t09420))
(.right true 76250000000000000000000000
(.stop 127 t11921 t09419)
(.stop 127 t11921 t09420)))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t11943 t09419)
(.stop 159 t11944 t09419))
(.right false 463750000000000000000000000
(.stop 159 t11918 t09917)
(.stop 191 t11918 t09904)))
(.right true 76250000000000000000000000
(.stop 255 t11919 t09419)
(.right false 463750000000000000000000000
(.stop 159 t11919 t09917)
(.stop 159 t11919 t09904)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 191 t11945 t09419)
(.stop 191 t11946 t09419))
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t11947 t09916)
(.left true 613063049316406250000000000
(.stop 159 t11950 t09903)
(.stop 191 t11951 t09903)))
(.right false 463750000000000000000000000
(.stop 191 t11949 t09916)
(.stop 255 t11949 t09903))))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11922 t09917)
(.stop 127 t11923 t09917))
(.left true 587408447265625000000000000
(.stop 159 t11922 t09904)
(.stop 159 t11923 t09904))))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 191 t11952 t09916)
(.stop 191 t11953 t09916))
(.left true 666183166503906250000000000
(.left false 515625000000000000000000000
(.stop 255 t11954 t09903)
(.stop 191 t11955 t09903))
(.left false 515625000000000000000000000
(.stop 319 t11956 t09903)
(.stop 255 t11957 t09903))))
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 191 t11958 t09916)
(.stop 191 t11959 t09916))
(.left true 666183166503906250000000000
(.stop 255 t11958 t09903)
(.left false 546875000000000000000000000
(.stop 255 t11960 t09903)
(.stop 191 t11961 t09903)))))
(.right false 463750000000000000000000000
(.stop 127 t11924 t09917)
(.stop 127 t11924 t09904)))
(.right true 76250000000000000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t11962 t09916)
(.stop 159 t11963 t09916))
(.left true 721717834472656250000000000
(.left false 515625000000000000000000000
(.stop 255 t11964 t09903)
(.stop 255 t11965 t09903))
(.left false 515625000000000000000000000
(.stop 159 t12229 t09903)
(.stop 191 t12230 t09903))))
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 191 t11966 t09916)
(.stop 159 t11967 t09916))
(.left true 721717834472656250000000000
(.left false 546875000000000000000000000
(.stop 255 t11968 t09903)
(.stop 191 t11969 t09903))
(.left false 546875000000000000000000000
(.stop 191 t12231 t09903)
(.stop 191 t12232 t09903)))))
(.stop 159 t11925 t09420))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 319 t11935 t09419)
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t11970 t09916)
(.stop 191 t11970 t09903))
(.stop 255 t11971 t09419)))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11935 t09917)
(.stop 127 t11936 t09917))
(.left true 587408447265625000000000000
(.stop 127 t11935 t09904)
(.stop 159 t11936 t09904))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t11939 t09916)
(.left true 666183166503906250000000000
(.stop 191 t11972 t09903)
(.stop 255 t11973 t09903)))
(.right false 463750000000000000000000000
(.stop 191 t11940 t09916)
(.stop 255 t11940 t09903)))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t11941 t09916)
(.left true 721717834472656250000000000
(.stop 255 t11974 t09903)
(.stop 255 t11975 t09903)))
(.right false 463750000000000000000000000
(.stop 191 t11942 t09916)
(.stop 255 t11942 t09903))))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 127 t11933 t09917)
(.stop 127 t11933 t09904))
(.stop 191 t11934 t09420)))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t11976 t09413)
(.stop 127 t11976 t09414))
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t11977 t09413)
(.stop 127 t11978 t09413))
(.left false 687500000000000000000000000
(.stop 127 t11977 t09414)
(.stop 127 t11978 t09414))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t11976 t09880)
(.stop 159 t11976 t09881))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t11977 t09880)
(.stop 127 t11977 t09881))
(.stop 191 t11978 t09403))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11984 t09413)
(.stop 159 t11985 t09413))
(.stop 159 t11979 t09414))
(.right true 76250000000000000000000000
(.stop 191 t11980 t09413)
(.stop 127 t11980 t09414)))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t11984 t09880)
(.stop 191 t11985 t09880))
(.stop 191 t11979 t09881))
(.right true 76250000000000000000000000
(.stop 255 t11980 t09880)
(.stop 159 t11980 t09881))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t11981 t09413)
(.stop 255 t11982 t09413))
(.stop 127 t12228 t09414))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t11992 t09880)
(.stop 159 t11993 t09880))
(.left false 656250000000000000000000000
(.stop 159 t11986 t09880)
(.stop 159 t11987 t09880)))
(.stop 127 t12228 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t11988 t09413)
(.stop 191 t11989 t09413))
(.stop 127 t11983 t09414))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t11988 t09880)
(.stop 191 t11989 t09880))
(.stop 127 t11983 t09881))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t11976 t09419)
(.left false 687500000000000000000000000
(.stop 127 t12233 t09420)
(.stop 127 t12234 t09420)))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t11977 t09419)
(.right false 463750000000000000000000000
(.stop 127 t11977 t09917)
(.stop 127 t11977 t09904)))
(.right true 76250000000000000000000000
(.stop 159 t11978 t09419)
(.stop 159 t11978 t09420))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t11984 t09419)
(.left false 656250000000000000000000000
(.stop 191 t11994 t09419)
(.stop 191 t11995 t09419)))
(.right false 463750000000000000000000000
(.stop 191 t11979 t09917)
(.stop 255 t11979 t09904)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t11990 t09419)
(.stop 191 t11991 t09419))
(.right false 463750000000000000000000000
(.stop 159 t11980 t09917)
(.stop 159 t11980 t09904))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t11992 t09916)
(.stop 191 t11992 t09903))
(.stop 255 t11993 t09419))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t11986 t09916)
(.stop 191 t11986 t09903))
(.stop 255 t11987 t09419)))
(.left true 693648681640625000000000000
(.stop 191 t11981 t09420)
(.stop 159 t11982 t09420)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 191 t11996 t09419)
(.stop 159 t11997 t09419))
(.left false 718750000000000000000000000
(.stop 191 t11998 t09419)
(.stop 159 t11999 t09419)))
(.right false 463750000000000000000000000
(.stop 159 t11983 t09917)
(.stop 159 t11983 t09904)))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 562500000000000000000000000
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 95 t12000 t09895)
(.stop 95 t12001 t09895))
(.left true 809547119140625000000000000
(.stop 159 t12000 t09896)
(.stop 95 t12001 t09896)))
(.stop 95 t12004 t09398))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 95 t12000 t09897)
(.stop 63 t12000 t09898))
(.stop 95 t12001 t09399))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12000 t09411)
(.stop 63 t12000 t09412))
(.stop 127 t12001 t09400)))
(.stop 159 t12004 t09858)))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12005 t09895)
(.stop 95 t12006 t09895))
(.right true 76250000000000000000000000
(.stop 159 t12235 t09933)
(.stop 63 t12235 t09934)))
(.stop 95 t12007 t09398))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12005 t09897)
(.stop 95 t12006 t09897))
(.stop 95 t12235 t09898))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12005 t09411)
(.stop 95 t12006 t09411))
(.stop 95 t12235 t09412)))
(.right false 198750000000000000000000000
(.stop 95 t12007 t09399)
(.stop 127 t12007 t09400)))))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12018 t09863)
(.stop 47 t12019 t09863))
(.left true 1141547851562500000000000000
(.stop 63 t12020 t09863)
(.stop 47 t12021 t09863))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 159 t12000 t09413)
(.stop 63 t12000 t09414))
(.stop 127 t12001 t09402))
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12002 t09880)
(.stop 63 t12002 t09881))
(.right true 76250000000000000000000000
(.stop 127 t12003 t09880)
(.stop 95 t12003 t09881)))
(.left false 531250000000000000000000000
(.stop 95 t12008 t09403)
(.stop 127 t12009 t09403))))
(.left true 935103759765625000000000000
(.stop 95 t12236 t09401)
(.stop 63 t12237 t09401)))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t12010 t09413)
(.stop 127 t12011 t09413))
(.stop 95 t12005 t09414))
(.right true 76250000000000000000000000
(.stop 127 t12006 t09413)
(.stop 63 t12006 t09414)))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t12010 t09880)
(.stop 159 t12011 t09880))
(.stop 95 t12005 t09881))
(.left false 593750000000000000000000000
(.stop 127 t12012 t09403)
(.stop 127 t12013 t09403))))
(.left true 935103759765625000000000000
(.stop 255 t12014 t09401)
(.stop 63 t12015 t09401))))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12002 t09916)
(.stop 95 t12002 t09917))
(.right true 76250000000000000000000000
(.stop 255 t12002 t09903)
(.stop 95 t12002 t09904)))
(.right true 76250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t12003 t09916)
(.stop 359 t12003 t09903))
(.stop 95 t12003 t09420)))
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 95 t12008 t09889)
(.stop 127 t12008 t09890))
(.right false 463750000000000000000000000
(.stop 127 t12009 t09889)
(.stop 127 t12009 t09890))))
(.left true 935103759765625000000000000
(.stop 127 t12236 t09404)
(.stop 63 t12237 t09404)))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t12010 t09916)
(.stop 255 t12010 t09903))
(.right false 463750000000000000000000000
(.stop 159 t12011 t09916)
(.stop 191 t12011 t09903)))
(.stop 127 t12005 t09420))
(.left false 593750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12012 t09419)
(.stop 95 t12012 t09420))
(.right true 76250000000000000000000000
(.stop 127 t12013 t09419)
(.stop 95 t12013 t09420))))
(.left true 935103759765625000000000000
(.stop 159 t12014 t09404)
(.stop 95 t12015 t09404)))))
(.left false 562500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12018 t09870)
(.stop 47 t12019 t09870))
(.right false 397500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12020 t09401)
(.stop 47 t12021 t09401))
(.left true 1141547851562500000000000000
(.stop 63 t12020 t09404)
(.stop 47 t12021 t09404))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12238 t09944)
(.stop 95 t12238 t09945))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12022 t09933)
(.stop 95 t12023 t09933))
(.stop 95 t12238 t09934)))
(.right false 66250000000000000000000000
(.stop 95 t12026 t09895)
(.stop 95 t12026 t09896)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12239 t09944)
(.stop 95 t12239 t09945))
(.right true 76250000000000000000000000
(.stop 159 t12239 t09933)
(.stop 95 t12239 t09934)))
(.right false 66250000000000000000000000
(.stop 95 t12029 t09895)
(.stop 127 t12029 t09896))))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12022 t09897)
(.stop 95 t12023 t09897))
(.stop 95 t12238 t09898))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12022 t09411)
(.stop 127 t12023 t09411))
(.stop 95 t12238 t09412)))
(.right false 198750000000000000000000000
(.stop 127 t12026 t09399)
(.stop 159 t12026 t09400)))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t12027 t09897)
(.stop 127 t12028 t09897))
(.stop 95 t12239 t09898))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12027 t09411)
(.stop 127 t12028 t09411))
(.stop 95 t12239 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12029 t09897)
(.stop 63 t12029 t09898))
(.right true 76250000000000000000000000
(.stop 127 t12029 t09411)
(.stop 63 t12029 t09412))))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12038 t09863)
(.stop 47 t12039 t09863))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t12040 t09398)
(.stop 63 t12040 t09858))
(.stop 47 t12041 t09863))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t12022 t09413)
(.stop 127 t12023 t09413))
(.stop 95 t12238 t09414))
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t12024 t09880)
(.stop 127 t12025 t09880))
(.stop 95 t12022 t09881))
(.right true 76250000000000000000000000
(.stop 159 t12023 t09880)
(.stop 95 t12023 t09881))))
(.right false 331250000000000000000000000
(.left true 935103759765625000000000000
(.stop 95 t12034 t09402)
(.stop 95 t12035 t09402))
(.left true 935103759765625000000000000
(.stop 127 t12034 t09403)
(.stop 95 t12035 t09403))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t12027 t09413)
(.stop 127 t12028 t09413))
(.stop 95 t12239 t09414))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t12027 t09880)
(.stop 159 t12028 t09880))
(.stop 95 t12239 t09881)))
(.right false 331250000000000000000000000
(.left true 935103759765625000000000000
(.stop 127 t12030 t09402)
(.stop 95 t12031 t09402))
(.left true 935103759765625000000000000
(.stop 127 t12030 t09403)
(.stop 95 t12031 t09403)))))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t12024 t09916)
(.stop 159 t12024 t09903))
(.stop 191 t12025 t09419))
(.stop 127 t12022 t09420))
(.right true 76250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t12032 t09419)
(.stop 159 t12033 t09419))
(.stop 95 t12023 t09420)))
(.left true 935103759765625000000000000
(.left false 656250000000000000000000000
(.stop 127 t12240 t09404)
(.stop 127 t12241 t09404))
(.stop 95 t12035 t09404)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 159 t12036 t09419)
(.stop 159 t12037 t09419))
(.stop 255 t12028 t09419))
(.stop 159 t12239 t09420))
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12030 t09419)
(.stop 95 t12030 t09420))
(.stop 95 t12031 t09404)))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12038 t09401)
(.stop 47 t12039 t09401))
(.left true 1141547851562500000000000000
(.stop 95 t12040 t09401)
(.stop 47 t12041 t09401)))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12038 t09404)
(.stop 47 t12039 t09404))
(.left true 1141547851562500000000000000
(.stop 95 t12040 t09404)
(.stop 47 t12041 t09404)))))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t12042 t09863)
(.stop 47 t12042 t09870))
(.stop 31 t12043 t09925))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t12044 t09863)
(.stop 47 t12044 t09870))
(.stop 31 t12045 t09925)))
(.left false 625000000000000000000000000
(.stop 23 t12046 t09925)
(.stop 31 t12047 t09925)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t12048 t09925)
(.stop 23 t12049 t09925))
(.left false 625000000000000000000000000
(.stop 15 t12050 t09925)
(.stop 15 t12051 t09925)))))
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t12052 t09895)
(.right true 76250000000000000000000000
(.stop 95 t12052 t09933)
(.stop 95 t12052 t09934)))
(.left false 875000000000000000000000000
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12055 t09895)
(.stop 127 t12056 t09895))
(.right true 76250000000000000000000000
(.stop 127 t12053 t09933)
(.left true 228847656250000000000000000
(.stop 95 t12055 t09934)
(.stop 127 t12056 t09934))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12057 t09895)
(.stop 127 t12058 t09895))
(.right true 76250000000000000000000000
(.stop 127 t12054 t09933)
(.left true 228847656250000000000000000
(.stop 95 t12057 t09934)
(.stop 95 t12058 t09934))))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12052 t09897)
(.stop 127 t12052 t09898))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t12055 t09897)
(.stop 95 t12056 t09897))
(.left true 228847656250000000000000000
(.stop 95 t12055 t09898)
(.stop 127 t12056 t09898)))
(.right true 76250000000000000000000000
(.stop 127 t12054 t09897)
(.left true 228847656250000000000000000
(.stop 95 t12057 t09898)
(.stop 127 t12058 t09898)))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12052 t09411)
(.right true 102812500000000000000000000
(.stop 95 t12052 t11714)
(.stop 95 t12052 t11715)))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12055 t09411)
(.stop 127 t12055 t09412))
(.right true 76250000000000000000000000
(.stop 127 t12056 t09411)
(.right true 102812500000000000000000000
(.stop 127 t12056 t11714)
(.stop 127 t12056 t11715))))
(.right true 76250000000000000000000000
(.stop 159 t12054 t09411)
(.left true 228847656250000000000000000
(.stop 127 t12057 t09412)
(.stop 127 t12058 t09412)))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12052 t09413)
(.right true 102812500000000000000000000
(.stop 95 t12052 t12169)
(.stop 127 t12052 t12170)))
(.right true 76250000000000000000000000
(.stop 95 t12052 t09880)
(.right true 102812500000000000000000000
(.stop 127 t12052 t12171)
(.stop 127 t12052 t12172))))
(.left false 875000000000000000000000000
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12055 t09413)
(.stop 127 t12055 t09414))
(.right true 76250000000000000000000000
(.stop 127 t12056 t09413)
(.right true 102812500000000000000000000
(.stop 127 t12056 t12169)
(.stop 127 t12056 t12170))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12055 t09880)
(.stop 159 t12055 t09881))
(.right true 76250000000000000000000000
(.stop 127 t12056 t09880)
(.left true 291625976562500000000000000
(.stop 127 t12242 t09881)
(.stop 127 t12243 t09881)))))
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12057 t09413)
(.stop 127 t12057 t09414))
(.right true 76250000000000000000000000
(.stop 95 t12058 t09413)
(.stop 159 t12058 t09414)))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12057 t09880)
(.stop 127 t12057 t09881))
(.right true 76250000000000000000000000
(.stop 127 t12058 t09880)
(.stop 159 t12058 t09881))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12052 t09419)
(.right true 102812500000000000000000000
(.stop 127 t12052 t09954)
(.right false 463750000000000000000000000
(.stop 159 t12052 t12216)
(.stop 159 t12052 t12217))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12059 t09419)
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t12055 t09954)
(.stop 159 t12055 t09955))
(.right true 102812500000000000000000000
(.stop 127 t12057 t09954)
(.stop 127 t12057 t09955))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12056 t09419)
(.left true 291625976562500000000000000
(.stop 159 t12242 t09420)
(.stop 159 t12243 t09420)))
(.right true 76250000000000000000000000
(.stop 127 t12058 t09419)
(.right true 102812500000000000000000000
(.stop 127 t12058 t09954)
(.stop 159 t12058 t09955))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12244 t09944)
(.stop 159 t12244 t09945))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12060 t09933)
(.stop 127 t12061 t09933))
(.left true 446157226562500000000000000
(.stop 95 t12060 t09934)
(.stop 95 t12061 t09934))))
(.right false 66250000000000000000000000
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.stop 191 t12064 t09895)
(.right true 76250000000000000000000000
(.stop 127 t12066 t09944)
(.stop 95 t12066 t09945)))
(.left true 639321289062500000000000000
(.stop 127 t12065 t09895)
(.right true 76250000000000000000000000
(.stop 127 t12067 t09944)
(.stop 95 t12067 t09945))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12064 t09933)
(.stop 95 t12065 t09933))
(.left false 812500000000000000000000000
(.stop 95 t12064 t09934)
(.stop 95 t12065 t09934)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12066 t09933)
(.stop 95 t12066 t09934))
(.right true 76250000000000000000000000
(.stop 127 t12067 t09933)
(.stop 95 t12067 t09934))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12060 t09897)
(.stop 127 t12061 t09897))
(.left true 446157226562500000000000000
(.stop 127 t12060 t09898)
(.stop 127 t12061 t09898)))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12060 t09411)
(.stop 159 t12061 t09411))
(.left true 446157226562500000000000000
(.stop 127 t12060 t09412)
(.stop 127 t12061 t09412))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12064 t09897)
(.stop 127 t12065 t09897))
(.left false 812500000000000000000000000
(.stop 95 t12064 t09898)
(.stop 95 t12065 t09898)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t12066 t09897)
(.stop 95 t12066 t09898))
(.right true 76250000000000000000000000
(.stop 127 t12067 t09897)
(.stop 95 t12067 t09898))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12064 t09411)
(.stop 127 t12065 t09411))
(.left false 812500000000000000000000000
(.stop 127 t12064 t09412)
(.stop 95 t12065 t09412)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t12066 t09411)
(.stop 95 t12066 t09412))
(.right true 76250000000000000000000000
(.stop 159 t12067 t09411)
(.stop 95 t12067 t09412)))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12070 t09944)
(.stop 127 t12070 t09945))
(.right true 76250000000000000000000000
(.stop 127 t12070 t09933)
(.stop 127 t12070 t09934)))
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12073 t09895)
(.stop 127 t12074 t09895))
(.left true 639321289062500000000000000
(.stop 95 t12075 t09895)
(.stop 127 t12076 t09895)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12073 t09933)
(.stop 127 t12074 t09933))
(.stop 127 t12245 t09934))
(.right true 76250000000000000000000000
(.stop 159 t12246 t09933)
(.stop 127 t12246 t09934)))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12070 t09897)
(.left false 937500000000000000000000000
(.stop 95 t12247 t09898)
(.stop 95 t12248 t09898)))
(.right true 76250000000000000000000000
(.stop 159 t12070 t09411)
(.left true 446157226562500000000000000
(.stop 127 t12071 t09412)
(.stop 127 t12072 t09412))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12073 t09897)
(.stop 127 t12074 t09897))
(.left true 639321289062500000000000000
(.stop 95 t12073 t09898)
(.stop 95 t12074 t09898)))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t12075 t09897)
(.stop 95 t12076 t09897))
(.stop 127 t12246 t09898)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 255 t12249 t09411)
(.left false 937500000000000000000000000
(.stop 95 t12073 t09412)
(.stop 95 t12075 t09412)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12074 t09411)
(.stop 95 t12074 t09412))
(.right true 76250000000000000000000000
(.stop 127 t12076 t09411)
(.stop 95 t12076 t09412))))))))
(.left false 875000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12060 t09413)
(.stop 159 t12061 t09413))
(.left true 446157226562500000000000000
(.stop 127 t12060 t09414)
(.stop 159 t12061 t09414)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12060 t09880)
(.stop 127 t12060 t09881))
(.right true 76250000000000000000000000
(.stop 159 t12061 t09880)
(.stop 159 t12061 t09881))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12064 t09413)
(.stop 127 t12064 t09414))
(.right true 76250000000000000000000000
(.stop 127 t12065 t09413)
(.stop 127 t12065 t09414)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12064 t09880)
(.stop 127 t12064 t09881))
(.right true 76250000000000000000000000
(.stop 127 t12065 t09880)
(.stop 127 t12065 t09881))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t12066 t09413)
(.stop 127 t12066 t09414))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t12068 t09880)
(.stop 159 t12069 t09880))
(.stop 127 t12066 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12067 t09413)
(.stop 127 t12067 t09414))
(.right true 76250000000000000000000000
(.stop 191 t12067 t09880)
(.stop 127 t12067 t09881))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12060 t09419)
(.stop 191 t12060 t09420))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t12062 t09419)
(.stop 127 t12063 t09419))
(.left false 812500000000000000000000000
(.stop 127 t12062 t09420)
(.stop 127 t12063 t09420))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t12064 t09419)
(.right false 463750000000000000000000000
(.stop 127 t12064 t09917)
(.stop 159 t12064 t09904)))
(.right true 76250000000000000000000000
(.stop 191 t12065 t09419)
(.stop 159 t12065 t09420)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t12068 t09419)
(.stop 255 t12069 t09419))
(.stop 191 t12066 t09420))
(.right true 76250000000000000000000000
(.stop 359 t12067 t09419)
(.stop 159 t12067 t09420))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t12070 t09413)
(.left true 446157226562500000000000000
(.stop 127 t12071 t09414)
(.stop 127 t12072 t09414)))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t12071 t09880)
(.stop 127 t12072 t09880))
(.left true 446157226562500000000000000
(.stop 127 t12071 t09881)
(.stop 127 t12072 t09881))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 255 t12249 t09413)
(.left false 937500000000000000000000000
(.stop 95 t12073 t09414)
(.stop 95 t12075 t09414)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12074 t09413)
(.stop 95 t12074 t09414))
(.right true 76250000000000000000000000
(.stop 127 t12076 t09413)
(.stop 95 t12076 t09414))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 319 t12249 t09880)
(.left false 937500000000000000000000000
(.stop 95 t12073 t09881)
(.stop 95 t12075 t09881)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12074 t09880)
(.stop 95 t12074 t09881))
(.right true 76250000000000000000000000
(.stop 127 t12076 t09880)
(.stop 95 t12076 t09881))))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t12071 t09419)
(.stop 127 t12072 t09419))
(.left true 446157226562500000000000000
(.stop 159 t12071 t09420)
(.stop 159 t12072 t09420)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t12073 t09419)
(.stop 127 t12075 t09419))
(.left false 937500000000000000000000000
(.stop 127 t12073 t09420)
(.stop 127 t12075 t09420)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t12074 t09419)
(.stop 127 t12074 t09420))
(.right true 76250000000000000000000000
(.stop 159 t12076 t09419)
(.stop 127 t12076 t09420))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12079 t09944)
(.stop 95 t12079 t09945))
(.right true 76250000000000000000000000
(.stop 127 t12079 t09933)
(.stop 95 t12079 t09934)))
(.right false 66250000000000000000000000
(.stop 127 t12082 t09895)
(.stop 159 t12082 t09896)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 159 t12083 t09895)
(.right true 76250000000000000000000000
(.stop 127 t12083 t09933)
(.stop 95 t12083 t09934)))
(.right false 66250000000000000000000000
(.stop 127 t12084 t09895)
(.stop 159 t12084 t09896))))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12079 t09897)
(.stop 95 t12079 t09898))
(.right true 76250000000000000000000000
(.stop 191 t12079 t09411)
(.stop 95 t12079 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12082 t09897)
(.stop 63 t12082 t09898))
(.right true 76250000000000000000000000
(.stop 127 t12082 t09411)
(.stop 63 t12082 t09412))))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12083 t09897)
(.stop 95 t12083 t09898))
(.right true 76250000000000000000000000
(.stop 127 t12083 t09411)
(.stop 95 t12083 t09412)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12084 t09897)
(.stop 63 t12084 t09898))
(.right true 76250000000000000000000000
(.stop 127 t12084 t09411)
(.stop 95 t12084 t09412))))))
(.left false 812500000000000000000000000
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t12087 t09398)
(.stop 47 t12088 t09398))
(.left true 1141547851562500000000000000
(.stop 95 t12087 t09858)
(.stop 47 t12088 t09858)))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12089 t09398)
(.stop 47 t12090 t09398))
(.left true 1141547851562500000000000000
(.stop 95 t12089 t09858)
(.stop 47 t12090 t09858)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t12079 t09413)
(.stop 95 t12079 t09414))
(.right true 76250000000000000000000000
(.stop 255 t12079 t09880)
(.stop 95 t12079 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12082 t09413)
(.stop 95 t12082 t09414))
(.left true 935103759765625000000000000
(.stop 127 t12085 t09403)
(.stop 95 t12086 t09403))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t12083 t09413)
(.stop 95 t12083 t09414))
(.right true 76250000000000000000000000
(.stop 159 t12083 t09880)
(.stop 95 t12083 t09881)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12084 t09413)
(.stop 95 t12084 t09414))
(.stop 191 t12084 t09403))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t12080 t09419)
(.stop 159 t12081 t09419))
(.stop 159 t12079 t09420))
(.right true 76250000000000000000000000
(.stop 191 t12083 t09419)
(.stop 127 t12083 t09420)))
(.left false 812500000000000000000000000
(.left true 935103759765625000000000000
(.right true 76250000000000000000000000
(.stop 127 t12085 t09419)
(.stop 95 t12085 t09420))
(.stop 127 t12086 t09404))
(.right true 76250000000000000000000000
(.stop 159 t12084 t09419)
(.stop 95 t12084 t09420)))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12087 t09401)
(.stop 47 t12088 t09401))
(.left true 1141547851562500000000000000
(.stop 95 t12089 t09401)
(.stop 47 t12090 t09401)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12087 t09404)
(.stop 47 t12088 t09404))
(.left true 1141547851562500000000000000
(.stop 95 t12089 t09404)
(.stop 47 t12090 t09404))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t12091 t09895)
(.stop 191 t12091 t09896))
(.right false 66250000000000000000000000
(.stop 95 t12092 t09895)
(.stop 127 t12092 t09896)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t12093 t09895)
(.stop 127 t12093 t09896))
(.right false 66250000000000000000000000
(.stop 95 t12094 t09895)
(.stop 95 t12094 t09896))))
(.left false 937500000000000000000000000
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12091 t09897)
(.stop 95 t12091 t09898))
(.stop 159 t12092 t09399))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12091 t09411)
(.stop 95 t12091 t09412))
(.stop 159 t12092 t09400)))
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t12093 t09897)
(.stop 95 t12093 t09898))
(.stop 127 t12094 t09399))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t12093 t09411)
(.stop 95 t12093 t09412))
(.stop 127 t12094 t09400)))))
(.left false 937500000000000000000000000
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12095 t09398)
(.stop 47 t12096 t09398))
(.left true 1141547851562500000000000000
(.stop 95 t12095 t09858)
(.stop 63 t12096 t09858)))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12097 t09398)
(.stop 63 t12098 t09398))
(.left true 1141547851562500000000000000
(.stop 95 t12097 t09858)
(.stop 63 t12098 t09858)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t12091 t09413)
(.stop 95 t12091 t09414))
(.right true 76250000000000000000000000
(.stop 127 t12091 t09880)
(.stop 95 t12091 t09881)))
(.right false 331250000000000000000000000
(.stop 159 t12092 t09402)
(.stop 159 t12092 t09403)))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 159 t12093 t09402)
(.stop 159 t12093 t09403))
(.right false 331250000000000000000000000
(.stop 127 t12094 t09402)
(.stop 127 t12094 t09403))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t12091 t09419)
(.stop 95 t12091 t09420))
(.right true 76250000000000000000000000
(.stop 127 t12092 t09419)
(.stop 95 t12092 t09420)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t12093 t09419)
(.stop 95 t12093 t09420))
(.stop 191 t12094 t09404))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12095 t09401)
(.stop 63 t12096 t09401))
(.left true 1141547851562500000000000000
(.stop 95 t12097 t09401)
(.stop 63 t12098 t09401)))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t12095 t09404)
(.stop 63 t12096 t09404))
(.left true 1141547851562500000000000000
(.stop 95 t12097 t09404)
(.stop 63 t12098 t09404)))))))))
(.left true 2836562500000000000000000000
(.left false 875000000000000000000000000
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t12099 t09863)
(.stop 47 t12100 t09863))
(.left false 812500000000000000000000000
(.stop 47 t12099 t09870)
(.stop 47 t12100 t09870)))
(.stop 47 t12101 t09925))
(.left true 2392285156250000000000000000
(.stop 23 t12102 t09925)
(.stop 23 t12103 t09925)))
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t12104 t09863)
(.stop 47 t12105 t09863))
(.left false 937500000000000000000000000
(.stop 47 t12104 t09870)
(.stop 63 t12105 t09870)))
(.left false 937500000000000000000000000
(.stop 31 t12250 t09925)
(.stop 31 t12251 t09925)))
(.left true 2392285156250000000000000000
(.stop 31 t12107 t09925)
(.stop 23 t12108 t09925))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t12109 t09925)
(.stop 23 t12110 t09925))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t12111 t09925)
(.stop 15 t12112 t09925))
(.left true 4401191406250000000000000000
(.stop 15 t12113 t09925)
(.stop 15 t12114 t09925))))))))

theorem tree00_ok : Route.test 92 359 62268201848147 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R027
