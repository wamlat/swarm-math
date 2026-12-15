import Subthree.CheckedTree
import Subthree.Sides.Part406
import Subthree.Sides.Part407
import Subthree.Sides.Part408
import Subthree.Sides.Part409
import Subthree.Sides.Part410
import Subthree.Sides.Part411
import Subthree.Sides.Part412
import Subthree.Sides.Part413
import Subthree.Sides.Part414
import Subthree.Sides.Part415

/-! All 6438 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R066
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b5,11,11,0,87075665,61274057879493⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨220,92,0,0⟩
def gy : Grid := ⟨220,92,0,0⟩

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

def t34682 : Card gx false := ⟨Group406.side34682,Group406.side34682_sound⟩
def t34683 : Card gy true := ⟨Group406.side34683,Group406.side34683_sound⟩
def t34684 : Card gy true := ⟨Group406.side34684,Group406.side34684_sound⟩
def t34685 : Card gx false := ⟨Group406.side34685,Group406.side34685_sound⟩
def t34686 : Card gy true := ⟨Group406.side34686,Group406.side34686_sound⟩
def t34687 : Card gx false := ⟨Group406.side34687,Group406.side34687_sound⟩
def t34688 : Card gy true := ⟨Group406.side34688,Group406.side34688_sound⟩
def t34689 : Card gy true := ⟨Group406.side34689,Group406.side34689_sound⟩
def t34690 : Card gx false := ⟨Group406.side34690,Group406.side34690_sound⟩
def t34691 : Card gx false := ⟨Group406.side34691,Group406.side34691_sound⟩
def t34692 : Card gy true := ⟨Group406.side34692,Group406.side34692_sound⟩
def t34693 : Card gx false := ⟨Group406.side34693,Group406.side34693_sound⟩
def t34694 : Card gy true := ⟨Group406.side34694,Group406.side34694_sound⟩
def t34695 : Card gx false := ⟨Group406.side34695,Group406.side34695_sound⟩
def t34696 : Card gx false := ⟨Group406.side34696,Group406.side34696_sound⟩
def t34697 : Card gx false := ⟨Group406.side34697,Group406.side34697_sound⟩
def t34698 : Card gy true := ⟨Group406.side34698,Group406.side34698_sound⟩
def t34699 : Card gy true := ⟨Group406.side34699,Group406.side34699_sound⟩
def t34700 : Card gy true := ⟨Group406.side34700,Group406.side34700_sound⟩
def t34701 : Card gy true := ⟨Group406.side34701,Group406.side34701_sound⟩
def t34702 : Card gy true := ⟨Group406.side34702,Group406.side34702_sound⟩
def t34703 : Card gy true := ⟨Group406.side34703,Group406.side34703_sound⟩
def t34704 : Card gy true := ⟨Group406.side34704,Group406.side34704_sound⟩
def t34705 : Card gx false := ⟨Group406.side34705,Group406.side34705_sound⟩
def t34706 : Card gx false := ⟨Group406.side34706,Group406.side34706_sound⟩
def t34707 : Card gx false := ⟨Group406.side34707,Group406.side34707_sound⟩
def t34708 : Card gx false := ⟨Group406.side34708,Group406.side34708_sound⟩
def t34709 : Card gx false := ⟨Group406.side34709,Group406.side34709_sound⟩
def t34710 : Card gx false := ⟨Group406.side34710,Group406.side34710_sound⟩
def t34711 : Card gx false := ⟨Group407.side34711,Group407.side34711_sound⟩
def t34712 : Card gx false := ⟨Group407.side34712,Group407.side34712_sound⟩
def t34713 : Card gy true := ⟨Group407.side34713,Group407.side34713_sound⟩
def t34714 : Card gy true := ⟨Group407.side34714,Group407.side34714_sound⟩
def t34715 : Card gx false := ⟨Group407.side34715,Group407.side34715_sound⟩
def t34716 : Card gx false := ⟨Group407.side34716,Group407.side34716_sound⟩
def t34717 : Card gy true := ⟨Group407.side34717,Group407.side34717_sound⟩
def t34718 : Card gy true := ⟨Group407.side34718,Group407.side34718_sound⟩
def t34719 : Card gx false := ⟨Group407.side34719,Group407.side34719_sound⟩
def t34720 : Card gx false := ⟨Group407.side34720,Group407.side34720_sound⟩
def t34721 : Card gx false := ⟨Group407.side34721,Group407.side34721_sound⟩
def t34722 : Card gy true := ⟨Group407.side34722,Group407.side34722_sound⟩
def t34723 : Card gx false := ⟨Group407.side34723,Group407.side34723_sound⟩
def t34724 : Card gy true := ⟨Group407.side34724,Group407.side34724_sound⟩
def t34725 : Card gy true := ⟨Group407.side34725,Group407.side34725_sound⟩
def t34726 : Card gy true := ⟨Group407.side34726,Group407.side34726_sound⟩
def t34727 : Card gx false := ⟨Group407.side34727,Group407.side34727_sound⟩
def t34728 : Card gx false := ⟨Group407.side34728,Group407.side34728_sound⟩
def t34729 : Card gy true := ⟨Group407.side34729,Group407.side34729_sound⟩
def t34730 : Card gy true := ⟨Group407.side34730,Group407.side34730_sound⟩
def t34731 : Card gy true := ⟨Group407.side34731,Group407.side34731_sound⟩
def t34732 : Card gy true := ⟨Group407.side34732,Group407.side34732_sound⟩
def t34733 : Card gy true := ⟨Group407.side34733,Group407.side34733_sound⟩
def t34734 : Card gy true := ⟨Group407.side34734,Group407.side34734_sound⟩
def t34735 : Card gy true := ⟨Group407.side34735,Group407.side34735_sound⟩
def t34736 : Card gy true := ⟨Group407.side34736,Group407.side34736_sound⟩
def t34737 : Card gx false := ⟨Group407.side34737,Group407.side34737_sound⟩
def t34738 : Card gx false := ⟨Group407.side34738,Group407.side34738_sound⟩
def t34739 : Card gx false := ⟨Group407.side34739,Group407.side34739_sound⟩
def t34740 : Card gx false := ⟨Group407.side34740,Group407.side34740_sound⟩
def t34741 : Card gx false := ⟨Group407.side34741,Group407.side34741_sound⟩
def t34742 : Card gy true := ⟨Group407.side34742,Group407.side34742_sound⟩
def t34743 : Card gy true := ⟨Group407.side34743,Group407.side34743_sound⟩
def t34744 : Card gy true := ⟨Group407.side34744,Group407.side34744_sound⟩
def t34745 : Card gy true := ⟨Group407.side34745,Group407.side34745_sound⟩
def t34746 : Card gy true := ⟨Group407.side34746,Group407.side34746_sound⟩
def t34747 : Card gy true := ⟨Group407.side34747,Group407.side34747_sound⟩
def t34748 : Card gy true := ⟨Group407.side34748,Group407.side34748_sound⟩
def t34749 : Card gy true := ⟨Group407.side34749,Group407.side34749_sound⟩
def t34750 : Card gx false := ⟨Group407.side34750,Group407.side34750_sound⟩
def t34751 : Card gx false := ⟨Group407.side34751,Group407.side34751_sound⟩
def t34752 : Card gy true := ⟨Group407.side34752,Group407.side34752_sound⟩
def t34753 : Card gy true := ⟨Group407.side34753,Group407.side34753_sound⟩
def t34754 : Card gx false := ⟨Group407.side34754,Group407.side34754_sound⟩
def t34755 : Card gx false := ⟨Group407.side34755,Group407.side34755_sound⟩
def t34756 : Card gy true := ⟨Group407.side34756,Group407.side34756_sound⟩
def t34757 : Card gy true := ⟨Group407.side34757,Group407.side34757_sound⟩
def t34758 : Card gx false := ⟨Group407.side34758,Group407.side34758_sound⟩
def t34759 : Card gy true := ⟨Group407.side34759,Group407.side34759_sound⟩
def t34760 : Card gy true := ⟨Group407.side34760,Group407.side34760_sound⟩
def t34761 : Card gx false := ⟨Group407.side34761,Group407.side34761_sound⟩
def t34762 : Card gx false := ⟨Group407.side34762,Group407.side34762_sound⟩
def t34763 : Card gx false := ⟨Group407.side34763,Group407.side34763_sound⟩
def t34764 : Card gy true := ⟨Group407.side34764,Group407.side34764_sound⟩
def t34765 : Card gy true := ⟨Group407.side34765,Group407.side34765_sound⟩
def t34766 : Card gx false := ⟨Group407.side34766,Group407.side34766_sound⟩
def t34767 : Card gx false := ⟨Group407.side34767,Group407.side34767_sound⟩
def t34768 : Card gx false := ⟨Group407.side34768,Group407.side34768_sound⟩
def t34769 : Card gx false := ⟨Group407.side34769,Group407.side34769_sound⟩
def t34770 : Card gx false := ⟨Group407.side34770,Group407.side34770_sound⟩
def t34771 : Card gx false := ⟨Group407.side34771,Group407.side34771_sound⟩
def t34772 : Card gx false := ⟨Group407.side34772,Group407.side34772_sound⟩
def t34773 : Card gx false := ⟨Group407.side34773,Group407.side34773_sound⟩
def t34774 : Card gx false := ⟨Group407.side34774,Group407.side34774_sound⟩
def t34775 : Card gy true := ⟨Group407.side34775,Group407.side34775_sound⟩
def t34776 : Card gy true := ⟨Group407.side34776,Group407.side34776_sound⟩
def t34777 : Card gx false := ⟨Group407.side34777,Group407.side34777_sound⟩
def t34778 : Card gy true := ⟨Group407.side34778,Group407.side34778_sound⟩
def t34779 : Card gy true := ⟨Group407.side34779,Group407.side34779_sound⟩
def t34780 : Card gy true := ⟨Group407.side34780,Group407.side34780_sound⟩
def t34781 : Card gy true := ⟨Group407.side34781,Group407.side34781_sound⟩
def t34782 : Card gx false := ⟨Group407.side34782,Group407.side34782_sound⟩
def t34783 : Card gx false := ⟨Group407.side34783,Group407.side34783_sound⟩
def t34784 : Card gx false := ⟨Group407.side34784,Group407.side34784_sound⟩
def t34785 : Card gx false := ⟨Group407.side34785,Group407.side34785_sound⟩
def t34786 : Card gy true := ⟨Group407.side34786,Group407.side34786_sound⟩
def t34787 : Card gx false := ⟨Group407.side34787,Group407.side34787_sound⟩
def t34788 : Card gy true := ⟨Group407.side34788,Group407.side34788_sound⟩
def t34789 : Card gy true := ⟨Group407.side34789,Group407.side34789_sound⟩
def t34790 : Card gy true := ⟨Group407.side34790,Group407.side34790_sound⟩
def t34791 : Card gy true := ⟨Group407.side34791,Group407.side34791_sound⟩
def t34792 : Card gy true := ⟨Group407.side34792,Group407.side34792_sound⟩
def t34793 : Card gy true := ⟨Group407.side34793,Group407.side34793_sound⟩
def t34794 : Card gy true := ⟨Group407.side34794,Group407.side34794_sound⟩
def t34795 : Card gy true := ⟨Group407.side34795,Group407.side34795_sound⟩
def t34796 : Card gy true := ⟨Group407.side34796,Group407.side34796_sound⟩
def t34797 : Card gx false := ⟨Group407.side34797,Group407.side34797_sound⟩
def t34798 : Card gy true := ⟨Group407.side34798,Group407.side34798_sound⟩
def t34799 : Card gy true := ⟨Group407.side34799,Group407.side34799_sound⟩
def t34800 : Card gy true := ⟨Group408.side34800,Group408.side34800_sound⟩
def t34801 : Card gy true := ⟨Group408.side34801,Group408.side34801_sound⟩
def t34802 : Card gy true := ⟨Group408.side34802,Group408.side34802_sound⟩
def t34803 : Card gy true := ⟨Group408.side34803,Group408.side34803_sound⟩
def t34804 : Card gy true := ⟨Group408.side34804,Group408.side34804_sound⟩
def t34805 : Card gy true := ⟨Group408.side34805,Group408.side34805_sound⟩
def t34806 : Card gy true := ⟨Group408.side34806,Group408.side34806_sound⟩
def t34807 : Card gy true := ⟨Group408.side34807,Group408.side34807_sound⟩
def t34808 : Card gy true := ⟨Group408.side34808,Group408.side34808_sound⟩
def t34809 : Card gy true := ⟨Group408.side34809,Group408.side34809_sound⟩
def t34810 : Card gy true := ⟨Group408.side34810,Group408.side34810_sound⟩
def t34811 : Card gy true := ⟨Group408.side34811,Group408.side34811_sound⟩
def t34812 : Card gy true := ⟨Group408.side34812,Group408.side34812_sound⟩
def t34813 : Card gy true := ⟨Group408.side34813,Group408.side34813_sound⟩
def t34814 : Card gy true := ⟨Group408.side34814,Group408.side34814_sound⟩
def t34815 : Card gy true := ⟨Group408.side34815,Group408.side34815_sound⟩
def t34816 : Card gy true := ⟨Group408.side34816,Group408.side34816_sound⟩
def t34817 : Card gy true := ⟨Group408.side34817,Group408.side34817_sound⟩
def t34818 : Card gy true := ⟨Group408.side34818,Group408.side34818_sound⟩
def t34819 : Card gy true := ⟨Group408.side34819,Group408.side34819_sound⟩
def t34820 : Card gy true := ⟨Group408.side34820,Group408.side34820_sound⟩
def t34821 : Card gx false := ⟨Group408.side34821,Group408.side34821_sound⟩
def t34822 : Card gy true := ⟨Group408.side34822,Group408.side34822_sound⟩
def t34823 : Card gy true := ⟨Group408.side34823,Group408.side34823_sound⟩
def t34824 : Card gy true := ⟨Group408.side34824,Group408.side34824_sound⟩
def t34825 : Card gy true := ⟨Group408.side34825,Group408.side34825_sound⟩
def t34826 : Card gy true := ⟨Group408.side34826,Group408.side34826_sound⟩
def t34827 : Card gy true := ⟨Group408.side34827,Group408.side34827_sound⟩
def t34828 : Card gy true := ⟨Group408.side34828,Group408.side34828_sound⟩
def t34829 : Card gy true := ⟨Group408.side34829,Group408.side34829_sound⟩
def t34830 : Card gx false := ⟨Group408.side34830,Group408.side34830_sound⟩
def t34831 : Card gy true := ⟨Group408.side34831,Group408.side34831_sound⟩
def t34832 : Card gy true := ⟨Group408.side34832,Group408.side34832_sound⟩
def t34833 : Card gx false := ⟨Group408.side34833,Group408.side34833_sound⟩
def t34834 : Card gy true := ⟨Group408.side34834,Group408.side34834_sound⟩
def t34835 : Card gy true := ⟨Group408.side34835,Group408.side34835_sound⟩
def t34836 : Card gy true := ⟨Group408.side34836,Group408.side34836_sound⟩
def t34837 : Card gy true := ⟨Group408.side34837,Group408.side34837_sound⟩
def t34838 : Card gy true := ⟨Group408.side34838,Group408.side34838_sound⟩
def t34839 : Card gy true := ⟨Group408.side34839,Group408.side34839_sound⟩
def t34840 : Card gy true := ⟨Group408.side34840,Group408.side34840_sound⟩
def t34841 : Card gy true := ⟨Group408.side34841,Group408.side34841_sound⟩
def t34842 : Card gx false := ⟨Group408.side34842,Group408.side34842_sound⟩
def t34843 : Card gy true := ⟨Group408.side34843,Group408.side34843_sound⟩
def t34844 : Card gy true := ⟨Group408.side34844,Group408.side34844_sound⟩
def t34845 : Card gx false := ⟨Group408.side34845,Group408.side34845_sound⟩
def t34846 : Card gx false := ⟨Group408.side34846,Group408.side34846_sound⟩
def t34847 : Card gy true := ⟨Group408.side34847,Group408.side34847_sound⟩
def t34848 : Card gy true := ⟨Group408.side34848,Group408.side34848_sound⟩
def t34849 : Card gy true := ⟨Group408.side34849,Group408.side34849_sound⟩
def t34850 : Card gy true := ⟨Group408.side34850,Group408.side34850_sound⟩
def t34851 : Card gy true := ⟨Group408.side34851,Group408.side34851_sound⟩
def t34852 : Card gy true := ⟨Group408.side34852,Group408.side34852_sound⟩
def t34853 : Card gy true := ⟨Group408.side34853,Group408.side34853_sound⟩
def t34854 : Card gx false := ⟨Group408.side34854,Group408.side34854_sound⟩
def t34855 : Card gx false := ⟨Group408.side34855,Group408.side34855_sound⟩
def t34856 : Card gx false := ⟨Group408.side34856,Group408.side34856_sound⟩
def t34857 : Card gx false := ⟨Group408.side34857,Group408.side34857_sound⟩
def t34858 : Card gx false := ⟨Group408.side34858,Group408.side34858_sound⟩
def t34859 : Card gx false := ⟨Group408.side34859,Group408.side34859_sound⟩
def t34860 : Card gx false := ⟨Group408.side34860,Group408.side34860_sound⟩
def t34861 : Card gy true := ⟨Group408.side34861,Group408.side34861_sound⟩
def t34862 : Card gy true := ⟨Group408.side34862,Group408.side34862_sound⟩
def t34863 : Card gy true := ⟨Group408.side34863,Group408.side34863_sound⟩
def t34864 : Card gy true := ⟨Group408.side34864,Group408.side34864_sound⟩
def t34865 : Card gy true := ⟨Group408.side34865,Group408.side34865_sound⟩
def t34866 : Card gy true := ⟨Group408.side34866,Group408.side34866_sound⟩
def t34867 : Card gy true := ⟨Group408.side34867,Group408.side34867_sound⟩
def t34868 : Card gy true := ⟨Group408.side34868,Group408.side34868_sound⟩
def t34869 : Card gy true := ⟨Group408.side34869,Group408.side34869_sound⟩
def t34870 : Card gy true := ⟨Group408.side34870,Group408.side34870_sound⟩
def t34871 : Card gy true := ⟨Group408.side34871,Group408.side34871_sound⟩
def t34872 : Card gy true := ⟨Group408.side34872,Group408.side34872_sound⟩
def t34873 : Card gy true := ⟨Group408.side34873,Group408.side34873_sound⟩
def t34874 : Card gy true := ⟨Group408.side34874,Group408.side34874_sound⟩
def t34875 : Card gy true := ⟨Group408.side34875,Group408.side34875_sound⟩
def t34876 : Card gy true := ⟨Group408.side34876,Group408.side34876_sound⟩
def t34877 : Card gy true := ⟨Group408.side34877,Group408.side34877_sound⟩
def t34878 : Card gy true := ⟨Group408.side34878,Group408.side34878_sound⟩
def t34879 : Card gy true := ⟨Group408.side34879,Group408.side34879_sound⟩
def t34880 : Card gx false := ⟨Group408.side34880,Group408.side34880_sound⟩
def t34881 : Card gy true := ⟨Group408.side34881,Group408.side34881_sound⟩
def t34882 : Card gy true := ⟨Group408.side34882,Group408.side34882_sound⟩
def t34883 : Card gy true := ⟨Group408.side34883,Group408.side34883_sound⟩
def t34884 : Card gy true := ⟨Group408.side34884,Group408.side34884_sound⟩
def t34885 : Card gy true := ⟨Group408.side34885,Group408.side34885_sound⟩
def t34886 : Card gy true := ⟨Group408.side34886,Group408.side34886_sound⟩
def t34887 : Card gy true := ⟨Group408.side34887,Group408.side34887_sound⟩
def t34888 : Card gy true := ⟨Group408.side34888,Group408.side34888_sound⟩
def t34889 : Card gy true := ⟨Group408.side34889,Group408.side34889_sound⟩
def t34890 : Card gy true := ⟨Group408.side34890,Group408.side34890_sound⟩
def t34891 : Card gy true := ⟨Group408.side34891,Group408.side34891_sound⟩
def t34892 : Card gy true := ⟨Group408.side34892,Group408.side34892_sound⟩
def t34893 : Card gy true := ⟨Group408.side34893,Group408.side34893_sound⟩
def t34894 : Card gy true := ⟨Group408.side34894,Group408.side34894_sound⟩
def t34895 : Card gy true := ⟨Group408.side34895,Group408.side34895_sound⟩
def t34896 : Card gy true := ⟨Group408.side34896,Group408.side34896_sound⟩
def t34897 : Card gy true := ⟨Group408.side34897,Group408.side34897_sound⟩
def t34898 : Card gy true := ⟨Group408.side34898,Group408.side34898_sound⟩
def t34899 : Card gy true := ⟨Group408.side34899,Group408.side34899_sound⟩
def t34900 : Card gy true := ⟨Group408.side34900,Group408.side34900_sound⟩
def t34901 : Card gy true := ⟨Group408.side34901,Group408.side34901_sound⟩
def t34902 : Card gy true := ⟨Group408.side34902,Group408.side34902_sound⟩
def t34903 : Card gy true := ⟨Group408.side34903,Group408.side34903_sound⟩
def t34904 : Card gy true := ⟨Group408.side34904,Group408.side34904_sound⟩
def t34905 : Card gy true := ⟨Group408.side34905,Group408.side34905_sound⟩
def t34906 : Card gy true := ⟨Group408.side34906,Group408.side34906_sound⟩
def t34907 : Card gy true := ⟨Group408.side34907,Group408.side34907_sound⟩
def t34908 : Card gy true := ⟨Group408.side34908,Group408.side34908_sound⟩
def t34909 : Card gy true := ⟨Group408.side34909,Group408.side34909_sound⟩
def t34910 : Card gy true := ⟨Group408.side34910,Group408.side34910_sound⟩
def t34911 : Card gy true := ⟨Group408.side34911,Group408.side34911_sound⟩
def t34912 : Card gy true := ⟨Group408.side34912,Group408.side34912_sound⟩
def t34913 : Card gy true := ⟨Group409.side34913,Group409.side34913_sound⟩
def t34914 : Card gy true := ⟨Group409.side34914,Group409.side34914_sound⟩
def t34915 : Card gx false := ⟨Group409.side34915,Group409.side34915_sound⟩
def t34916 : Card gy true := ⟨Group409.side34916,Group409.side34916_sound⟩
def t34917 : Card gx false := ⟨Group409.side34917,Group409.side34917_sound⟩
def t34918 : Card gy true := ⟨Group409.side34918,Group409.side34918_sound⟩
def t34919 : Card gy true := ⟨Group409.side34919,Group409.side34919_sound⟩
def t34920 : Card gy true := ⟨Group409.side34920,Group409.side34920_sound⟩
def t34921 : Card gy true := ⟨Group409.side34921,Group409.side34921_sound⟩
def t34922 : Card gy true := ⟨Group409.side34922,Group409.side34922_sound⟩
def t34923 : Card gx false := ⟨Group409.side34923,Group409.side34923_sound⟩
def t34924 : Card gx false := ⟨Group409.side34924,Group409.side34924_sound⟩
def t34925 : Card gy true := ⟨Group409.side34925,Group409.side34925_sound⟩
def t34926 : Card gy true := ⟨Group409.side34926,Group409.side34926_sound⟩
def t34927 : Card gy true := ⟨Group409.side34927,Group409.side34927_sound⟩
def t34928 : Card gy true := ⟨Group409.side34928,Group409.side34928_sound⟩
def t34929 : Card gy true := ⟨Group409.side34929,Group409.side34929_sound⟩
def t34930 : Card gy true := ⟨Group409.side34930,Group409.side34930_sound⟩
def t34931 : Card gy true := ⟨Group409.side34931,Group409.side34931_sound⟩
def t34932 : Card gy true := ⟨Group409.side34932,Group409.side34932_sound⟩
def t34933 : Card gy true := ⟨Group409.side34933,Group409.side34933_sound⟩
def t34934 : Card gy true := ⟨Group409.side34934,Group409.side34934_sound⟩
def t34935 : Card gy true := ⟨Group409.side34935,Group409.side34935_sound⟩
def t34936 : Card gy true := ⟨Group409.side34936,Group409.side34936_sound⟩
def t34937 : Card gx false := ⟨Group409.side34937,Group409.side34937_sound⟩
def t34938 : Card gx false := ⟨Group409.side34938,Group409.side34938_sound⟩
def t34939 : Card gy true := ⟨Group409.side34939,Group409.side34939_sound⟩
def t34940 : Card gy true := ⟨Group409.side34940,Group409.side34940_sound⟩
def t34941 : Card gy true := ⟨Group409.side34941,Group409.side34941_sound⟩
def t34942 : Card gy true := ⟨Group409.side34942,Group409.side34942_sound⟩
def t34943 : Card gy true := ⟨Group409.side34943,Group409.side34943_sound⟩
def t34944 : Card gy true := ⟨Group409.side34944,Group409.side34944_sound⟩
def t34945 : Card gy true := ⟨Group409.side34945,Group409.side34945_sound⟩
def t34946 : Card gy true := ⟨Group409.side34946,Group409.side34946_sound⟩
def t34947 : Card gy true := ⟨Group409.side34947,Group409.side34947_sound⟩
def t34948 : Card gy true := ⟨Group409.side34948,Group409.side34948_sound⟩
def t34949 : Card gy true := ⟨Group409.side34949,Group409.side34949_sound⟩
def t34950 : Card gx false := ⟨Group409.side34950,Group409.side34950_sound⟩
def t34951 : Card gx false := ⟨Group409.side34951,Group409.side34951_sound⟩
def t34952 : Card gy true := ⟨Group409.side34952,Group409.side34952_sound⟩
def t34953 : Card gy true := ⟨Group409.side34953,Group409.side34953_sound⟩
def t34954 : Card gy true := ⟨Group409.side34954,Group409.side34954_sound⟩
def t34955 : Card gy true := ⟨Group409.side34955,Group409.side34955_sound⟩
def t34956 : Card gy true := ⟨Group409.side34956,Group409.side34956_sound⟩
def t34957 : Card gy true := ⟨Group409.side34957,Group409.side34957_sound⟩
def t34958 : Card gy true := ⟨Group409.side34958,Group409.side34958_sound⟩
def t34959 : Card gx false := ⟨Group409.side34959,Group409.side34959_sound⟩
def t34960 : Card gy true := ⟨Group409.side34960,Group409.side34960_sound⟩
def t34961 : Card gx false := ⟨Group409.side34961,Group409.side34961_sound⟩
def t34962 : Card gy true := ⟨Group409.side34962,Group409.side34962_sound⟩
def t34963 : Card gy true := ⟨Group409.side34963,Group409.side34963_sound⟩
def t34964 : Card gy true := ⟨Group409.side34964,Group409.side34964_sound⟩
def t34965 : Card gy true := ⟨Group409.side34965,Group409.side34965_sound⟩
def t34966 : Card gy true := ⟨Group409.side34966,Group409.side34966_sound⟩
def t34967 : Card gy true := ⟨Group409.side34967,Group409.side34967_sound⟩
def t34968 : Card gx false := ⟨Group409.side34968,Group409.side34968_sound⟩
def t34969 : Card gy true := ⟨Group409.side34969,Group409.side34969_sound⟩
def t34970 : Card gx false := ⟨Group409.side34970,Group409.side34970_sound⟩
def t34971 : Card gy true := ⟨Group409.side34971,Group409.side34971_sound⟩
def t34972 : Card gy true := ⟨Group409.side34972,Group409.side34972_sound⟩
def t34973 : Card gx false := ⟨Group409.side34973,Group409.side34973_sound⟩
def t34974 : Card gx false := ⟨Group409.side34974,Group409.side34974_sound⟩
def t34975 : Card gx false := ⟨Group409.side34975,Group409.side34975_sound⟩
def t34976 : Card gx false := ⟨Group409.side34976,Group409.side34976_sound⟩
def t34977 : Card gx false := ⟨Group409.side34977,Group409.side34977_sound⟩
def t34978 : Card gy true := ⟨Group409.side34978,Group409.side34978_sound⟩
def t34979 : Card gx false := ⟨Group409.side34979,Group409.side34979_sound⟩
def t34980 : Card gx false := ⟨Group409.side34980,Group409.side34980_sound⟩
def t34981 : Card gx false := ⟨Group409.side34981,Group409.side34981_sound⟩
def t34982 : Card gx false := ⟨Group409.side34982,Group409.side34982_sound⟩
def t34983 : Card gy true := ⟨Group409.side34983,Group409.side34983_sound⟩
def t34984 : Card gx false := ⟨Group409.side34984,Group409.side34984_sound⟩
def t34985 : Card gx false := ⟨Group409.side34985,Group409.side34985_sound⟩
def t34986 : Card gx false := ⟨Group409.side34986,Group409.side34986_sound⟩
def t34987 : Card gx false := ⟨Group409.side34987,Group409.side34987_sound⟩
def t34988 : Card gy true := ⟨Group409.side34988,Group409.side34988_sound⟩
def t34989 : Card gy true := ⟨Group409.side34989,Group409.side34989_sound⟩
def t34990 : Card gx false := ⟨Group409.side34990,Group409.side34990_sound⟩
def t34991 : Card gx false := ⟨Group409.side34991,Group409.side34991_sound⟩
def t34992 : Card gx false := ⟨Group409.side34992,Group409.side34992_sound⟩
def t34993 : Card gx false := ⟨Group409.side34993,Group409.side34993_sound⟩
def t34994 : Card gy true := ⟨Group409.side34994,Group409.side34994_sound⟩
def t34995 : Card gx false := ⟨Group409.side34995,Group409.side34995_sound⟩
def t34996 : Card gx false := ⟨Group409.side34996,Group409.side34996_sound⟩
def t34997 : Card gx false := ⟨Group409.side34997,Group409.side34997_sound⟩
def t34998 : Card gx false := ⟨Group409.side34998,Group409.side34998_sound⟩
def t34999 : Card gy true := ⟨Group409.side34999,Group409.side34999_sound⟩
def t35000 : Card gx false := ⟨Group409.side35000,Group409.side35000_sound⟩
def t35001 : Card gx false := ⟨Group409.side35001,Group409.side35001_sound⟩
def t35002 : Card gy true := ⟨Group409.side35002,Group409.side35002_sound⟩
def t35003 : Card gx false := ⟨Group409.side35003,Group409.side35003_sound⟩
def t35004 : Card gx false := ⟨Group409.side35004,Group409.side35004_sound⟩
def t35005 : Card gy true := ⟨Group409.side35005,Group409.side35005_sound⟩
def t35006 : Card gy true := ⟨Group409.side35006,Group409.side35006_sound⟩
def t35007 : Card gx false := ⟨Group409.side35007,Group409.side35007_sound⟩
def t35008 : Card gx false := ⟨Group409.side35008,Group409.side35008_sound⟩
def t35009 : Card gx false := ⟨Group409.side35009,Group409.side35009_sound⟩
def t35010 : Card gx false := ⟨Group409.side35010,Group409.side35010_sound⟩
def t35011 : Card gx false := ⟨Group409.side35011,Group409.side35011_sound⟩
def t35012 : Card gx false := ⟨Group409.side35012,Group409.side35012_sound⟩
def t35013 : Card gx false := ⟨Group409.side35013,Group409.side35013_sound⟩
def t35014 : Card gx false := ⟨Group409.side35014,Group409.side35014_sound⟩
def t35015 : Card gx false := ⟨Group409.side35015,Group409.side35015_sound⟩
def t35016 : Card gx false := ⟨Group409.side35016,Group409.side35016_sound⟩
def t35017 : Card gx false := ⟨Group410.side35017,Group410.side35017_sound⟩
def t35018 : Card gx false := ⟨Group410.side35018,Group410.side35018_sound⟩
def t35019 : Card gy true := ⟨Group410.side35019,Group410.side35019_sound⟩
def t35020 : Card gy true := ⟨Group410.side35020,Group410.side35020_sound⟩
def t35021 : Card gy true := ⟨Group410.side35021,Group410.side35021_sound⟩
def t35022 : Card gx false := ⟨Group410.side35022,Group410.side35022_sound⟩
def t35023 : Card gx false := ⟨Group410.side35023,Group410.side35023_sound⟩
def t35024 : Card gx false := ⟨Group410.side35024,Group410.side35024_sound⟩
def t35025 : Card gx false := ⟨Group410.side35025,Group410.side35025_sound⟩
def t35026 : Card gx false := ⟨Group410.side35026,Group410.side35026_sound⟩
def t35027 : Card gx false := ⟨Group410.side35027,Group410.side35027_sound⟩
def t35028 : Card gx false := ⟨Group410.side35028,Group410.side35028_sound⟩
def t35029 : Card gx false := ⟨Group410.side35029,Group410.side35029_sound⟩
def t35030 : Card gy true := ⟨Group410.side35030,Group410.side35030_sound⟩
def t35031 : Card gy true := ⟨Group410.side35031,Group410.side35031_sound⟩
def t35032 : Card gy true := ⟨Group410.side35032,Group410.side35032_sound⟩
def t35033 : Card gy true := ⟨Group410.side35033,Group410.side35033_sound⟩
def t35034 : Card gy true := ⟨Group410.side35034,Group410.side35034_sound⟩
def t35035 : Card gy true := ⟨Group410.side35035,Group410.side35035_sound⟩
def t35036 : Card gy true := ⟨Group410.side35036,Group410.side35036_sound⟩
def t35037 : Card gy true := ⟨Group410.side35037,Group410.side35037_sound⟩
def t35038 : Card gy true := ⟨Group410.side35038,Group410.side35038_sound⟩
def t35039 : Card gy true := ⟨Group410.side35039,Group410.side35039_sound⟩
def t35040 : Card gy true := ⟨Group410.side35040,Group410.side35040_sound⟩
def t35041 : Card gy true := ⟨Group410.side35041,Group410.side35041_sound⟩
def t35042 : Card gy true := ⟨Group410.side35042,Group410.side35042_sound⟩
def t35043 : Card gy true := ⟨Group410.side35043,Group410.side35043_sound⟩
def t35044 : Card gy true := ⟨Group410.side35044,Group410.side35044_sound⟩
def t35045 : Card gy true := ⟨Group410.side35045,Group410.side35045_sound⟩
def t35046 : Card gx false := ⟨Group410.side35046,Group410.side35046_sound⟩
def t35047 : Card gy true := ⟨Group410.side35047,Group410.side35047_sound⟩
def t35048 : Card gy true := ⟨Group410.side35048,Group410.side35048_sound⟩
def t35049 : Card gy true := ⟨Group410.side35049,Group410.side35049_sound⟩
def t35050 : Card gy true := ⟨Group410.side35050,Group410.side35050_sound⟩
def t35051 : Card gy true := ⟨Group410.side35051,Group410.side35051_sound⟩
def t35052 : Card gy true := ⟨Group410.side35052,Group410.side35052_sound⟩
def t35053 : Card gy true := ⟨Group410.side35053,Group410.side35053_sound⟩
def t35054 : Card gy true := ⟨Group410.side35054,Group410.side35054_sound⟩
def t35055 : Card gy true := ⟨Group410.side35055,Group410.side35055_sound⟩
def t35056 : Card gy true := ⟨Group410.side35056,Group410.side35056_sound⟩
def t35057 : Card gy true := ⟨Group410.side35057,Group410.side35057_sound⟩
def t35058 : Card gy true := ⟨Group410.side35058,Group410.side35058_sound⟩
def t35059 : Card gy true := ⟨Group410.side35059,Group410.side35059_sound⟩
def t35060 : Card gy true := ⟨Group410.side35060,Group410.side35060_sound⟩
def t35061 : Card gy true := ⟨Group410.side35061,Group410.side35061_sound⟩
def t35062 : Card gy true := ⟨Group410.side35062,Group410.side35062_sound⟩
def t35063 : Card gy true := ⟨Group410.side35063,Group410.side35063_sound⟩
def t35064 : Card gy true := ⟨Group410.side35064,Group410.side35064_sound⟩
def t35065 : Card gy true := ⟨Group410.side35065,Group410.side35065_sound⟩
def t35066 : Card gy true := ⟨Group410.side35066,Group410.side35066_sound⟩
def t35067 : Card gy true := ⟨Group410.side35067,Group410.side35067_sound⟩
def t35068 : Card gy true := ⟨Group410.side35068,Group410.side35068_sound⟩
def t35069 : Card gy true := ⟨Group410.side35069,Group410.side35069_sound⟩
def t35070 : Card gy true := ⟨Group410.side35070,Group410.side35070_sound⟩
def t35071 : Card gx false := ⟨Group410.side35071,Group410.side35071_sound⟩
def t35072 : Card gx false := ⟨Group410.side35072,Group410.side35072_sound⟩
def t35073 : Card gy true := ⟨Group410.side35073,Group410.side35073_sound⟩
def t35074 : Card gx false := ⟨Group410.side35074,Group410.side35074_sound⟩
def t35075 : Card gx false := ⟨Group410.side35075,Group410.side35075_sound⟩
def t35076 : Card gx false := ⟨Group410.side35076,Group410.side35076_sound⟩
def t35077 : Card gx false := ⟨Group410.side35077,Group410.side35077_sound⟩
def t35078 : Card gx false := ⟨Group410.side35078,Group410.side35078_sound⟩
def t35079 : Card gx false := ⟨Group410.side35079,Group410.side35079_sound⟩
def t35080 : Card gx false := ⟨Group410.side35080,Group410.side35080_sound⟩
def t35081 : Card gx false := ⟨Group410.side35081,Group410.side35081_sound⟩
def t35082 : Card gx false := ⟨Group410.side35082,Group410.side35082_sound⟩
def t35083 : Card gx false := ⟨Group410.side35083,Group410.side35083_sound⟩
def t35084 : Card gx false := ⟨Group410.side35084,Group410.side35084_sound⟩
def t35085 : Card gx false := ⟨Group410.side35085,Group410.side35085_sound⟩
def t35086 : Card gx false := ⟨Group410.side35086,Group410.side35086_sound⟩
def t35087 : Card gx false := ⟨Group410.side35087,Group410.side35087_sound⟩
def t35088 : Card gx false := ⟨Group410.side35088,Group410.side35088_sound⟩
def t35089 : Card gx false := ⟨Group410.side35089,Group410.side35089_sound⟩
def t35090 : Card gx false := ⟨Group410.side35090,Group410.side35090_sound⟩
def t35091 : Card gx false := ⟨Group410.side35091,Group410.side35091_sound⟩
def t35092 : Card gx false := ⟨Group410.side35092,Group410.side35092_sound⟩
def t35093 : Card gx false := ⟨Group410.side35093,Group410.side35093_sound⟩
def t35094 : Card gx false := ⟨Group410.side35094,Group410.side35094_sound⟩
def t35095 : Card gx false := ⟨Group410.side35095,Group410.side35095_sound⟩
def t35096 : Card gx false := ⟨Group410.side35096,Group410.side35096_sound⟩
def t35097 : Card gx false := ⟨Group410.side35097,Group410.side35097_sound⟩
def t35098 : Card gx false := ⟨Group410.side35098,Group410.side35098_sound⟩
def t35099 : Card gx false := ⟨Group410.side35099,Group410.side35099_sound⟩
def t35100 : Card gx false := ⟨Group410.side35100,Group410.side35100_sound⟩
def t35101 : Card gx false := ⟨Group410.side35101,Group410.side35101_sound⟩
def t35102 : Card gx false := ⟨Group410.side35102,Group410.side35102_sound⟩
def t35103 : Card gx false := ⟨Group410.side35103,Group410.side35103_sound⟩
def t35104 : Card gx false := ⟨Group410.side35104,Group410.side35104_sound⟩
def t35105 : Card gx false := ⟨Group410.side35105,Group410.side35105_sound⟩
def t35106 : Card gx false := ⟨Group410.side35106,Group410.side35106_sound⟩
def t35107 : Card gx false := ⟨Group410.side35107,Group410.side35107_sound⟩
def t35108 : Card gy true := ⟨Group410.side35108,Group410.side35108_sound⟩
def t35109 : Card gy true := ⟨Group410.side35109,Group410.side35109_sound⟩
def t35110 : Card gy true := ⟨Group410.side35110,Group410.side35110_sound⟩
def t35111 : Card gy true := ⟨Group410.side35111,Group410.side35111_sound⟩
def t35112 : Card gx false := ⟨Group410.side35112,Group410.side35112_sound⟩
def t35113 : Card gx false := ⟨Group410.side35113,Group410.side35113_sound⟩
def t35114 : Card gx false := ⟨Group410.side35114,Group410.side35114_sound⟩
def t35115 : Card gx false := ⟨Group410.side35115,Group410.side35115_sound⟩
def t35116 : Card gx false := ⟨Group410.side35116,Group410.side35116_sound⟩
def t35117 : Card gy true := ⟨Group410.side35117,Group410.side35117_sound⟩
def t35118 : Card gy true := ⟨Group410.side35118,Group410.side35118_sound⟩
def t35119 : Card gy true := ⟨Group410.side35119,Group410.side35119_sound⟩
def t35120 : Card gy true := ⟨Group410.side35120,Group410.side35120_sound⟩
def t35121 : Card gx false := ⟨Group410.side35121,Group410.side35121_sound⟩
def t35122 : Card gx false := ⟨Group410.side35122,Group410.side35122_sound⟩
def t35123 : Card gx false := ⟨Group410.side35123,Group410.side35123_sound⟩
def t35124 : Card gx false := ⟨Group410.side35124,Group410.side35124_sound⟩
def t35125 : Card gx false := ⟨Group410.side35125,Group410.side35125_sound⟩
def t35126 : Card gx false := ⟨Group410.side35126,Group410.side35126_sound⟩
def t35127 : Card gy true := ⟨Group410.side35127,Group410.side35127_sound⟩
def t35128 : Card gy true := ⟨Group410.side35128,Group410.side35128_sound⟩
def t35129 : Card gy true := ⟨Group410.side35129,Group410.side35129_sound⟩
def t35130 : Card gy true := ⟨Group410.side35130,Group410.side35130_sound⟩
def t35131 : Card gy true := ⟨Group411.side35131,Group411.side35131_sound⟩
def t35132 : Card gy true := ⟨Group411.side35132,Group411.side35132_sound⟩
def t35133 : Card gy true := ⟨Group411.side35133,Group411.side35133_sound⟩
def t35134 : Card gy true := ⟨Group411.side35134,Group411.side35134_sound⟩
def t35135 : Card gy true := ⟨Group411.side35135,Group411.side35135_sound⟩
def t35136 : Card gy true := ⟨Group411.side35136,Group411.side35136_sound⟩
def t35137 : Card gy true := ⟨Group411.side35137,Group411.side35137_sound⟩
def t35138 : Card gy true := ⟨Group411.side35138,Group411.side35138_sound⟩
def t35139 : Card gy true := ⟨Group411.side35139,Group411.side35139_sound⟩
def t35140 : Card gy true := ⟨Group411.side35140,Group411.side35140_sound⟩
def t35141 : Card gy true := ⟨Group411.side35141,Group411.side35141_sound⟩
def t35142 : Card gy true := ⟨Group411.side35142,Group411.side35142_sound⟩
def t35143 : Card gy true := ⟨Group411.side35143,Group411.side35143_sound⟩
def t35144 : Card gy true := ⟨Group411.side35144,Group411.side35144_sound⟩
def t35145 : Card gy true := ⟨Group411.side35145,Group411.side35145_sound⟩
def t35146 : Card gy true := ⟨Group411.side35146,Group411.side35146_sound⟩
def t35147 : Card gy true := ⟨Group411.side35147,Group411.side35147_sound⟩
def t35148 : Card gy true := ⟨Group411.side35148,Group411.side35148_sound⟩
def t35149 : Card gx false := ⟨Group411.side35149,Group411.side35149_sound⟩
def t35150 : Card gx false := ⟨Group411.side35150,Group411.side35150_sound⟩
def t35151 : Card gx false := ⟨Group411.side35151,Group411.side35151_sound⟩
def t35152 : Card gx false := ⟨Group411.side35152,Group411.side35152_sound⟩
def t35153 : Card gx false := ⟨Group411.side35153,Group411.side35153_sound⟩
def t35154 : Card gx false := ⟨Group411.side35154,Group411.side35154_sound⟩
def t35155 : Card gx false := ⟨Group411.side35155,Group411.side35155_sound⟩
def t35156 : Card gx false := ⟨Group411.side35156,Group411.side35156_sound⟩
def t35157 : Card gx false := ⟨Group411.side35157,Group411.side35157_sound⟩
def t35158 : Card gx false := ⟨Group411.side35158,Group411.side35158_sound⟩
def t35159 : Card gy true := ⟨Group411.side35159,Group411.side35159_sound⟩
def t35160 : Card gx false := ⟨Group411.side35160,Group411.side35160_sound⟩
def t35161 : Card gx false := ⟨Group411.side35161,Group411.side35161_sound⟩
def t35162 : Card gx false := ⟨Group411.side35162,Group411.side35162_sound⟩
def t35163 : Card gx false := ⟨Group411.side35163,Group411.side35163_sound⟩
def t35164 : Card gx false := ⟨Group411.side35164,Group411.side35164_sound⟩
def t35165 : Card gx false := ⟨Group411.side35165,Group411.side35165_sound⟩
def t35166 : Card gx false := ⟨Group411.side35166,Group411.side35166_sound⟩
def t35167 : Card gx false := ⟨Group411.side35167,Group411.side35167_sound⟩
def t35168 : Card gx false := ⟨Group411.side35168,Group411.side35168_sound⟩
def t35169 : Card gx false := ⟨Group411.side35169,Group411.side35169_sound⟩
def t35170 : Card gx false := ⟨Group411.side35170,Group411.side35170_sound⟩
def t35171 : Card gx false := ⟨Group411.side35171,Group411.side35171_sound⟩
def t35172 : Card gx false := ⟨Group411.side35172,Group411.side35172_sound⟩
def t35173 : Card gx false := ⟨Group411.side35173,Group411.side35173_sound⟩
def t35174 : Card gx false := ⟨Group411.side35174,Group411.side35174_sound⟩
def t35175 : Card gx false := ⟨Group411.side35175,Group411.side35175_sound⟩
def t35176 : Card gx false := ⟨Group411.side35176,Group411.side35176_sound⟩
def t35177 : Card gx false := ⟨Group411.side35177,Group411.side35177_sound⟩
def t35178 : Card gx false := ⟨Group411.side35178,Group411.side35178_sound⟩
def t35179 : Card gx false := ⟨Group411.side35179,Group411.side35179_sound⟩
def t35180 : Card gx false := ⟨Group411.side35180,Group411.side35180_sound⟩
def t35181 : Card gx false := ⟨Group411.side35181,Group411.side35181_sound⟩
def t35182 : Card gx false := ⟨Group411.side35182,Group411.side35182_sound⟩
def t35183 : Card gy true := ⟨Group411.side35183,Group411.side35183_sound⟩
def t35184 : Card gx false := ⟨Group411.side35184,Group411.side35184_sound⟩
def t35185 : Card gx false := ⟨Group411.side35185,Group411.side35185_sound⟩
def t35186 : Card gx false := ⟨Group411.side35186,Group411.side35186_sound⟩
def t35187 : Card gx false := ⟨Group411.side35187,Group411.side35187_sound⟩
def t35188 : Card gx false := ⟨Group411.side35188,Group411.side35188_sound⟩
def t35189 : Card gx false := ⟨Group411.side35189,Group411.side35189_sound⟩
def t35190 : Card gx false := ⟨Group411.side35190,Group411.side35190_sound⟩
def t35191 : Card gy true := ⟨Group411.side35191,Group411.side35191_sound⟩
def t35192 : Card gx false := ⟨Group411.side35192,Group411.side35192_sound⟩
def t35193 : Card gx false := ⟨Group411.side35193,Group411.side35193_sound⟩
def t35194 : Card gx false := ⟨Group411.side35194,Group411.side35194_sound⟩
def t35195 : Card gy true := ⟨Group411.side35195,Group411.side35195_sound⟩
def t35196 : Card gx false := ⟨Group411.side35196,Group411.side35196_sound⟩
def t35197 : Card gx false := ⟨Group411.side35197,Group411.side35197_sound⟩
def t35198 : Card gx false := ⟨Group411.side35198,Group411.side35198_sound⟩
def t35199 : Card gx false := ⟨Group411.side35199,Group411.side35199_sound⟩
def t35200 : Card gx false := ⟨Group411.side35200,Group411.side35200_sound⟩
def t35201 : Card gx false := ⟨Group411.side35201,Group411.side35201_sound⟩
def t35202 : Card gx false := ⟨Group411.side35202,Group411.side35202_sound⟩
def t35203 : Card gx false := ⟨Group411.side35203,Group411.side35203_sound⟩
def t35204 : Card gy true := ⟨Group411.side35204,Group411.side35204_sound⟩
def t35205 : Card gx false := ⟨Group411.side35205,Group411.side35205_sound⟩
def t35206 : Card gy true := ⟨Group411.side35206,Group411.side35206_sound⟩
def t35207 : Card gy true := ⟨Group411.side35207,Group411.side35207_sound⟩
def t35208 : Card gx false := ⟨Group411.side35208,Group411.side35208_sound⟩
def t35209 : Card gx false := ⟨Group411.side35209,Group411.side35209_sound⟩
def t35210 : Card gx false := ⟨Group411.side35210,Group411.side35210_sound⟩
def t35211 : Card gx false := ⟨Group411.side35211,Group411.side35211_sound⟩
def t35212 : Card gx false := ⟨Group411.side35212,Group411.side35212_sound⟩
def t35213 : Card gx false := ⟨Group411.side35213,Group411.side35213_sound⟩
def t35214 : Card gx false := ⟨Group411.side35214,Group411.side35214_sound⟩
def t35215 : Card gy true := ⟨Group411.side35215,Group411.side35215_sound⟩
def t35216 : Card gy true := ⟨Group411.side35216,Group411.side35216_sound⟩
def t35217 : Card gy true := ⟨Group411.side35217,Group411.side35217_sound⟩
def t35218 : Card gy true := ⟨Group411.side35218,Group411.side35218_sound⟩
def t35219 : Card gy true := ⟨Group411.side35219,Group411.side35219_sound⟩
def t35220 : Card gy true := ⟨Group411.side35220,Group411.side35220_sound⟩
def t35221 : Card gy true := ⟨Group411.side35221,Group411.side35221_sound⟩
def t35222 : Card gx false := ⟨Group411.side35222,Group411.side35222_sound⟩
def t35223 : Card gx false := ⟨Group411.side35223,Group411.side35223_sound⟩
def t35224 : Card gx false := ⟨Group411.side35224,Group411.side35224_sound⟩
def t35225 : Card gx false := ⟨Group411.side35225,Group411.side35225_sound⟩
def t35226 : Card gx false := ⟨Group411.side35226,Group411.side35226_sound⟩
def t35227 : Card gx false := ⟨Group411.side35227,Group411.side35227_sound⟩
def t35228 : Card gx false := ⟨Group411.side35228,Group411.side35228_sound⟩
def t35229 : Card gx false := ⟨Group411.side35229,Group411.side35229_sound⟩
def t35230 : Card gx false := ⟨Group411.side35230,Group411.side35230_sound⟩
def t35231 : Card gx false := ⟨Group411.side35231,Group411.side35231_sound⟩
def t35232 : Card gx false := ⟨Group411.side35232,Group411.side35232_sound⟩
def t35233 : Card gx false := ⟨Group411.side35233,Group411.side35233_sound⟩
def t35234 : Card gx false := ⟨Group411.side35234,Group411.side35234_sound⟩
def t35235 : Card gx false := ⟨Group411.side35235,Group411.side35235_sound⟩
def t35236 : Card gx false := ⟨Group411.side35236,Group411.side35236_sound⟩
def t35237 : Card gx false := ⟨Group411.side35237,Group411.side35237_sound⟩
def t35238 : Card gx false := ⟨Group411.side35238,Group411.side35238_sound⟩
def t35239 : Card gx false := ⟨Group411.side35239,Group411.side35239_sound⟩
def t35240 : Card gx false := ⟨Group411.side35240,Group411.side35240_sound⟩
def t35241 : Card gy true := ⟨Group411.side35241,Group411.side35241_sound⟩
def t35242 : Card gx false := ⟨Group411.side35242,Group411.side35242_sound⟩
def t35243 : Card gx false := ⟨Group411.side35243,Group411.side35243_sound⟩
def t35244 : Card gx false := ⟨Group411.side35244,Group411.side35244_sound⟩
def t35245 : Card gx false := ⟨Group411.side35245,Group411.side35245_sound⟩
def t35246 : Card gx false := ⟨Group411.side35246,Group411.side35246_sound⟩
def t35247 : Card gx false := ⟨Group411.side35247,Group411.side35247_sound⟩
def t35248 : Card gx false := ⟨Group411.side35248,Group411.side35248_sound⟩
def t35249 : Card gx false := ⟨Group411.side35249,Group411.side35249_sound⟩
def t35250 : Card gx false := ⟨Group411.side35250,Group411.side35250_sound⟩
def t35251 : Card gx false := ⟨Group411.side35251,Group411.side35251_sound⟩
def t35252 : Card gx false := ⟨Group411.side35252,Group411.side35252_sound⟩
def t35253 : Card gx false := ⟨Group411.side35253,Group411.side35253_sound⟩
def t35254 : Card gx false := ⟨Group411.side35254,Group411.side35254_sound⟩
def t35255 : Card gx false := ⟨Group411.side35255,Group411.side35255_sound⟩
def t35256 : Card gx false := ⟨Group411.side35256,Group411.side35256_sound⟩
def t35257 : Card gx false := ⟨Group411.side35257,Group411.side35257_sound⟩
def t35258 : Card gx false := ⟨Group411.side35258,Group411.side35258_sound⟩
def t35259 : Card gx false := ⟨Group411.side35259,Group411.side35259_sound⟩
def t35260 : Card gx false := ⟨Group411.side35260,Group411.side35260_sound⟩
def t35261 : Card gx false := ⟨Group411.side35261,Group411.side35261_sound⟩
def t35262 : Card gx false := ⟨Group411.side35262,Group411.side35262_sound⟩
def t35263 : Card gx false := ⟨Group411.side35263,Group411.side35263_sound⟩
def t35264 : Card gx false := ⟨Group412.side35264,Group412.side35264_sound⟩
def t35265 : Card gx false := ⟨Group412.side35265,Group412.side35265_sound⟩
def t35266 : Card gx false := ⟨Group412.side35266,Group412.side35266_sound⟩
def t35267 : Card gx false := ⟨Group412.side35267,Group412.side35267_sound⟩
def t35268 : Card gx false := ⟨Group412.side35268,Group412.side35268_sound⟩
def t35269 : Card gx false := ⟨Group412.side35269,Group412.side35269_sound⟩
def t35270 : Card gx false := ⟨Group412.side35270,Group412.side35270_sound⟩
def t35271 : Card gx false := ⟨Group412.side35271,Group412.side35271_sound⟩
def t35272 : Card gx false := ⟨Group412.side35272,Group412.side35272_sound⟩
def t35273 : Card gx false := ⟨Group412.side35273,Group412.side35273_sound⟩
def t35274 : Card gx false := ⟨Group412.side35274,Group412.side35274_sound⟩
def t35275 : Card gx false := ⟨Group412.side35275,Group412.side35275_sound⟩
def t35276 : Card gx false := ⟨Group412.side35276,Group412.side35276_sound⟩
def t35277 : Card gy true := ⟨Group412.side35277,Group412.side35277_sound⟩
def t35278 : Card gy true := ⟨Group412.side35278,Group412.side35278_sound⟩
def t35279 : Card gx false := ⟨Group412.side35279,Group412.side35279_sound⟩
def t35280 : Card gx false := ⟨Group412.side35280,Group412.side35280_sound⟩
def t35281 : Card gx false := ⟨Group412.side35281,Group412.side35281_sound⟩
def t35282 : Card gx false := ⟨Group412.side35282,Group412.side35282_sound⟩
def t35283 : Card gx false := ⟨Group412.side35283,Group412.side35283_sound⟩
def t35284 : Card gy true := ⟨Group412.side35284,Group412.side35284_sound⟩
def t35285 : Card gy true := ⟨Group412.side35285,Group412.side35285_sound⟩
def t35286 : Card gx false := ⟨Group412.side35286,Group412.side35286_sound⟩
def t35287 : Card gx false := ⟨Group412.side35287,Group412.side35287_sound⟩
def t35288 : Card gx false := ⟨Group412.side35288,Group412.side35288_sound⟩
def t35289 : Card gx false := ⟨Group412.side35289,Group412.side35289_sound⟩
def t35290 : Card gx false := ⟨Group412.side35290,Group412.side35290_sound⟩
def t35291 : Card gx false := ⟨Group412.side35291,Group412.side35291_sound⟩
def t35292 : Card gx false := ⟨Group412.side35292,Group412.side35292_sound⟩
def t35293 : Card gx false := ⟨Group412.side35293,Group412.side35293_sound⟩
def t35294 : Card gx false := ⟨Group412.side35294,Group412.side35294_sound⟩
def t35295 : Card gx false := ⟨Group412.side35295,Group412.side35295_sound⟩
def t35296 : Card gx false := ⟨Group412.side35296,Group412.side35296_sound⟩
def t35297 : Card gx false := ⟨Group412.side35297,Group412.side35297_sound⟩
def t35298 : Card gy true := ⟨Group412.side35298,Group412.side35298_sound⟩
def t35299 : Card gy true := ⟨Group412.side35299,Group412.side35299_sound⟩
def t35300 : Card gx false := ⟨Group412.side35300,Group412.side35300_sound⟩
def t35301 : Card gx false := ⟨Group412.side35301,Group412.side35301_sound⟩
def t35302 : Card gx false := ⟨Group412.side35302,Group412.side35302_sound⟩
def t35303 : Card gx false := ⟨Group412.side35303,Group412.side35303_sound⟩
def t35304 : Card gx false := ⟨Group412.side35304,Group412.side35304_sound⟩
def t35305 : Card gx false := ⟨Group412.side35305,Group412.side35305_sound⟩
def t35306 : Card gx false := ⟨Group412.side35306,Group412.side35306_sound⟩
def t35307 : Card gx false := ⟨Group412.side35307,Group412.side35307_sound⟩
def t35308 : Card gx false := ⟨Group412.side35308,Group412.side35308_sound⟩
def t35309 : Card gx false := ⟨Group412.side35309,Group412.side35309_sound⟩
def t35310 : Card gx false := ⟨Group412.side35310,Group412.side35310_sound⟩
def t35311 : Card gy true := ⟨Group412.side35311,Group412.side35311_sound⟩
def t35312 : Card gy true := ⟨Group412.side35312,Group412.side35312_sound⟩
def t35313 : Card gx false := ⟨Group412.side35313,Group412.side35313_sound⟩
def t35314 : Card gx false := ⟨Group412.side35314,Group412.side35314_sound⟩
def t35315 : Card gx false := ⟨Group412.side35315,Group412.side35315_sound⟩
def t35316 : Card gx false := ⟨Group412.side35316,Group412.side35316_sound⟩
def t35317 : Card gx false := ⟨Group412.side35317,Group412.side35317_sound⟩
def t35318 : Card gx false := ⟨Group412.side35318,Group412.side35318_sound⟩
def t35319 : Card gx false := ⟨Group412.side35319,Group412.side35319_sound⟩
def t35320 : Card gx false := ⟨Group412.side35320,Group412.side35320_sound⟩
def t35321 : Card gy true := ⟨Group412.side35321,Group412.side35321_sound⟩
def t35322 : Card gx false := ⟨Group412.side35322,Group412.side35322_sound⟩
def t35323 : Card gy true := ⟨Group412.side35323,Group412.side35323_sound⟩
def t35324 : Card gx false := ⟨Group412.side35324,Group412.side35324_sound⟩
def t35325 : Card gx false := ⟨Group412.side35325,Group412.side35325_sound⟩
def t35326 : Card gx false := ⟨Group412.side35326,Group412.side35326_sound⟩
def t35327 : Card gx false := ⟨Group412.side35327,Group412.side35327_sound⟩
def t35328 : Card gx false := ⟨Group412.side35328,Group412.side35328_sound⟩
def t35329 : Card gx false := ⟨Group412.side35329,Group412.side35329_sound⟩
def t35330 : Card gy true := ⟨Group412.side35330,Group412.side35330_sound⟩
def t35331 : Card gy true := ⟨Group412.side35331,Group412.side35331_sound⟩
def t35332 : Card gx false := ⟨Group412.side35332,Group412.side35332_sound⟩
def t35333 : Card gx false := ⟨Group412.side35333,Group412.side35333_sound⟩
def t35334 : Card gy true := ⟨Group412.side35334,Group412.side35334_sound⟩
def t35335 : Card gy true := ⟨Group412.side35335,Group412.side35335_sound⟩
def t35336 : Card gy true := ⟨Group412.side35336,Group412.side35336_sound⟩
def t35337 : Card gy true := ⟨Group412.side35337,Group412.side35337_sound⟩
def t35338 : Card gy true := ⟨Group412.side35338,Group412.side35338_sound⟩
def t35339 : Card gx false := ⟨Group412.side35339,Group412.side35339_sound⟩
def t35340 : Card gy true := ⟨Group412.side35340,Group412.side35340_sound⟩
def t35341 : Card gy true := ⟨Group412.side35341,Group412.side35341_sound⟩
def t35342 : Card gy true := ⟨Group412.side35342,Group412.side35342_sound⟩
def t35343 : Card gy true := ⟨Group412.side35343,Group412.side35343_sound⟩
def t35344 : Card gx false := ⟨Group412.side35344,Group412.side35344_sound⟩
def t35345 : Card gy true := ⟨Group412.side35345,Group412.side35345_sound⟩
def t35346 : Card gy true := ⟨Group412.side35346,Group412.side35346_sound⟩
def t35347 : Card gy true := ⟨Group412.side35347,Group412.side35347_sound⟩
def t35348 : Card gy true := ⟨Group412.side35348,Group412.side35348_sound⟩
def t35349 : Card gx false := ⟨Group412.side35349,Group412.side35349_sound⟩
def t35350 : Card gx false := ⟨Group412.side35350,Group412.side35350_sound⟩
def t35351 : Card gy true := ⟨Group412.side35351,Group412.side35351_sound⟩
def t35352 : Card gy true := ⟨Group412.side35352,Group412.side35352_sound⟩
def t35353 : Card gy true := ⟨Group412.side35353,Group412.side35353_sound⟩
def t35354 : Card gy true := ⟨Group412.side35354,Group412.side35354_sound⟩
def t35355 : Card gx false := ⟨Group412.side35355,Group412.side35355_sound⟩
def t35356 : Card gy true := ⟨Group412.side35356,Group412.side35356_sound⟩
def t35357 : Card gy true := ⟨Group412.side35357,Group412.side35357_sound⟩
def t35358 : Card gy true := ⟨Group412.side35358,Group412.side35358_sound⟩
def t35359 : Card gy true := ⟨Group412.side35359,Group412.side35359_sound⟩
def t35360 : Card gx false := ⟨Group412.side35360,Group412.side35360_sound⟩
def t35361 : Card gy true := ⟨Group412.side35361,Group412.side35361_sound⟩
def t35362 : Card gx false := ⟨Group412.side35362,Group412.side35362_sound⟩
def t35363 : Card gy true := ⟨Group412.side35363,Group412.side35363_sound⟩
def t35364 : Card gy true := ⟨Group412.side35364,Group412.side35364_sound⟩
def t35365 : Card gy true := ⟨Group412.side35365,Group412.side35365_sound⟩
def t35366 : Card gx false := ⟨Group412.side35366,Group412.side35366_sound⟩
def t35367 : Card gx false := ⟨Group412.side35367,Group412.side35367_sound⟩
def t35368 : Card gy true := ⟨Group412.side35368,Group412.side35368_sound⟩
def t35369 : Card gy true := ⟨Group412.side35369,Group412.side35369_sound⟩
def t35370 : Card gy true := ⟨Group413.side35370,Group413.side35370_sound⟩
def t35371 : Card gy true := ⟨Group413.side35371,Group413.side35371_sound⟩
def t35372 : Card gy true := ⟨Group413.side35372,Group413.side35372_sound⟩
def t35373 : Card gy true := ⟨Group413.side35373,Group413.side35373_sound⟩
def t35374 : Card gy true := ⟨Group413.side35374,Group413.side35374_sound⟩
def t35375 : Card gy true := ⟨Group413.side35375,Group413.side35375_sound⟩
def t35376 : Card gy true := ⟨Group413.side35376,Group413.side35376_sound⟩
def t35377 : Card gy true := ⟨Group413.side35377,Group413.side35377_sound⟩
def t35378 : Card gy true := ⟨Group413.side35378,Group413.side35378_sound⟩
def t35379 : Card gy true := ⟨Group413.side35379,Group413.side35379_sound⟩
def t35380 : Card gx false := ⟨Group413.side35380,Group413.side35380_sound⟩
def t35381 : Card gx false := ⟨Group413.side35381,Group413.side35381_sound⟩
def t35382 : Card gx false := ⟨Group413.side35382,Group413.side35382_sound⟩
def t35383 : Card gy true := ⟨Group413.side35383,Group413.side35383_sound⟩
def t35384 : Card gy true := ⟨Group413.side35384,Group413.side35384_sound⟩
def t35385 : Card gy true := ⟨Group413.side35385,Group413.side35385_sound⟩
def t35386 : Card gy true := ⟨Group413.side35386,Group413.side35386_sound⟩
def t35387 : Card gy true := ⟨Group413.side35387,Group413.side35387_sound⟩
def t35388 : Card gy true := ⟨Group413.side35388,Group413.side35388_sound⟩
def t35389 : Card gy true := ⟨Group413.side35389,Group413.side35389_sound⟩
def t35390 : Card gy true := ⟨Group413.side35390,Group413.side35390_sound⟩
def t35391 : Card gx false := ⟨Group413.side35391,Group413.side35391_sound⟩
def t35392 : Card gx false := ⟨Group413.side35392,Group413.side35392_sound⟩
def t35393 : Card gx false := ⟨Group413.side35393,Group413.side35393_sound⟩
def t35394 : Card gx false := ⟨Group413.side35394,Group413.side35394_sound⟩
def t35395 : Card gx false := ⟨Group413.side35395,Group413.side35395_sound⟩
def t35396 : Card gx false := ⟨Group413.side35396,Group413.side35396_sound⟩
def t35397 : Card gx false := ⟨Group413.side35397,Group413.side35397_sound⟩
def t35398 : Card gx false := ⟨Group413.side35398,Group413.side35398_sound⟩
def t35399 : Card gx false := ⟨Group413.side35399,Group413.side35399_sound⟩
def t35400 : Card gx false := ⟨Group413.side35400,Group413.side35400_sound⟩
def t35401 : Card gx false := ⟨Group413.side35401,Group413.side35401_sound⟩
def t35402 : Card gx false := ⟨Group413.side35402,Group413.side35402_sound⟩
def t35403 : Card gx false := ⟨Group413.side35403,Group413.side35403_sound⟩
def t35404 : Card gx false := ⟨Group413.side35404,Group413.side35404_sound⟩
def t35405 : Card gx false := ⟨Group413.side35405,Group413.side35405_sound⟩
def t35406 : Card gx false := ⟨Group413.side35406,Group413.side35406_sound⟩
def t35407 : Card gy true := ⟨Group413.side35407,Group413.side35407_sound⟩
def t35408 : Card gx false := ⟨Group413.side35408,Group413.side35408_sound⟩
def t35409 : Card gx false := ⟨Group413.side35409,Group413.side35409_sound⟩
def t35410 : Card gx false := ⟨Group413.side35410,Group413.side35410_sound⟩
def t35411 : Card gx false := ⟨Group413.side35411,Group413.side35411_sound⟩
def t35412 : Card gx false := ⟨Group413.side35412,Group413.side35412_sound⟩
def t35413 : Card gx false := ⟨Group413.side35413,Group413.side35413_sound⟩
def t35414 : Card gx false := ⟨Group413.side35414,Group413.side35414_sound⟩
def t35415 : Card gx false := ⟨Group413.side35415,Group413.side35415_sound⟩
def t35416 : Card gx false := ⟨Group413.side35416,Group413.side35416_sound⟩
def t35417 : Card gx false := ⟨Group413.side35417,Group413.side35417_sound⟩
def t35418 : Card gx false := ⟨Group413.side35418,Group413.side35418_sound⟩
def t35419 : Card gx false := ⟨Group413.side35419,Group413.side35419_sound⟩
def t35420 : Card gx false := ⟨Group413.side35420,Group413.side35420_sound⟩
def t35421 : Card gx false := ⟨Group413.side35421,Group413.side35421_sound⟩
def t35422 : Card gx false := ⟨Group413.side35422,Group413.side35422_sound⟩
def t35423 : Card gx false := ⟨Group413.side35423,Group413.side35423_sound⟩
def t35424 : Card gx false := ⟨Group413.side35424,Group413.side35424_sound⟩
def t35425 : Card gx false := ⟨Group413.side35425,Group413.side35425_sound⟩
def t35426 : Card gx false := ⟨Group413.side35426,Group413.side35426_sound⟩
def t35427 : Card gx false := ⟨Group413.side35427,Group413.side35427_sound⟩
def t35428 : Card gx false := ⟨Group413.side35428,Group413.side35428_sound⟩
def t35429 : Card gx false := ⟨Group413.side35429,Group413.side35429_sound⟩
def t35430 : Card gx false := ⟨Group413.side35430,Group413.side35430_sound⟩
def t35431 : Card gx false := ⟨Group413.side35431,Group413.side35431_sound⟩
def t35432 : Card gy true := ⟨Group413.side35432,Group413.side35432_sound⟩
def t35433 : Card gy true := ⟨Group413.side35433,Group413.side35433_sound⟩
def t35434 : Card gx false := ⟨Group413.side35434,Group413.side35434_sound⟩
def t35435 : Card gy true := ⟨Group413.side35435,Group413.side35435_sound⟩
def t35436 : Card gy true := ⟨Group413.side35436,Group413.side35436_sound⟩
def t35437 : Card gy true := ⟨Group413.side35437,Group413.side35437_sound⟩
def t35438 : Card gy true := ⟨Group413.side35438,Group413.side35438_sound⟩
def t35439 : Card gy true := ⟨Group413.side35439,Group413.side35439_sound⟩
def t35440 : Card gy true := ⟨Group413.side35440,Group413.side35440_sound⟩
def t35441 : Card gy true := ⟨Group413.side35441,Group413.side35441_sound⟩
def t35442 : Card gy true := ⟨Group413.side35442,Group413.side35442_sound⟩
def t35443 : Card gy true := ⟨Group413.side35443,Group413.side35443_sound⟩
def t35444 : Card gy true := ⟨Group413.side35444,Group413.side35444_sound⟩
def t35445 : Card gy true := ⟨Group413.side35445,Group413.side35445_sound⟩
def t35446 : Card gy true := ⟨Group413.side35446,Group413.side35446_sound⟩
def t35447 : Card gy true := ⟨Group413.side35447,Group413.side35447_sound⟩
def t35448 : Card gy true := ⟨Group413.side35448,Group413.side35448_sound⟩
def t35449 : Card gy true := ⟨Group413.side35449,Group413.side35449_sound⟩
def t35450 : Card gy true := ⟨Group413.side35450,Group413.side35450_sound⟩
def t35451 : Card gy true := ⟨Group413.side35451,Group413.side35451_sound⟩
def t35452 : Card gy true := ⟨Group413.side35452,Group413.side35452_sound⟩
def t35453 : Card gy true := ⟨Group413.side35453,Group413.side35453_sound⟩
def t35454 : Card gy true := ⟨Group413.side35454,Group413.side35454_sound⟩
def t35455 : Card gy true := ⟨Group413.side35455,Group413.side35455_sound⟩
def t35456 : Card gy true := ⟨Group413.side35456,Group413.side35456_sound⟩
def t35457 : Card gy true := ⟨Group413.side35457,Group413.side35457_sound⟩
def t35458 : Card gy true := ⟨Group413.side35458,Group413.side35458_sound⟩
def t35459 : Card gy true := ⟨Group413.side35459,Group413.side35459_sound⟩
def t35460 : Card gy true := ⟨Group413.side35460,Group413.side35460_sound⟩
def t35461 : Card gy true := ⟨Group413.side35461,Group413.side35461_sound⟩
def t35462 : Card gy true := ⟨Group413.side35462,Group413.side35462_sound⟩
def t35463 : Card gy true := ⟨Group413.side35463,Group413.side35463_sound⟩
def t35464 : Card gy true := ⟨Group413.side35464,Group413.side35464_sound⟩
def t35465 : Card gy true := ⟨Group413.side35465,Group413.side35465_sound⟩
def t35466 : Card gy true := ⟨Group413.side35466,Group413.side35466_sound⟩
def t35467 : Card gy true := ⟨Group413.side35467,Group413.side35467_sound⟩
def t35468 : Card gy true := ⟨Group413.side35468,Group413.side35468_sound⟩
def t35469 : Card gx false := ⟨Group413.side35469,Group413.side35469_sound⟩
def t35470 : Card gx false := ⟨Group413.side35470,Group413.side35470_sound⟩
def t35471 : Card gx false := ⟨Group413.side35471,Group413.side35471_sound⟩
def t35472 : Card gx false := ⟨Group413.side35472,Group413.side35472_sound⟩
def t35473 : Card gy true := ⟨Group413.side35473,Group413.side35473_sound⟩
def t35474 : Card gy true := ⟨Group413.side35474,Group413.side35474_sound⟩
def t35475 : Card gy true := ⟨Group413.side35475,Group413.side35475_sound⟩
def t35476 : Card gy true := ⟨Group413.side35476,Group413.side35476_sound⟩
def t35477 : Card gy true := ⟨Group413.side35477,Group413.side35477_sound⟩
def t35478 : Card gx false := ⟨Group413.side35478,Group413.side35478_sound⟩
def t35479 : Card gx false := ⟨Group413.side35479,Group413.side35479_sound⟩
def t35480 : Card gx false := ⟨Group413.side35480,Group413.side35480_sound⟩
def t35481 : Card gx false := ⟨Group413.side35481,Group413.side35481_sound⟩
def t35482 : Card gy true := ⟨Group413.side35482,Group413.side35482_sound⟩
def t35483 : Card gy true := ⟨Group413.side35483,Group413.side35483_sound⟩
def t35484 : Card gy true := ⟨Group413.side35484,Group413.side35484_sound⟩
def t35485 : Card gy true := ⟨Group413.side35485,Group413.side35485_sound⟩
def t35486 : Card gy true := ⟨Group413.side35486,Group413.side35486_sound⟩
def t35487 : Card gy true := ⟨Group414.side35487,Group414.side35487_sound⟩
def t35488 : Card gx false := ⟨Group414.side35488,Group414.side35488_sound⟩
def t35489 : Card gx false := ⟨Group414.side35489,Group414.side35489_sound⟩
def t35490 : Card gx false := ⟨Group414.side35490,Group414.side35490_sound⟩
def t35491 : Card gx false := ⟨Group414.side35491,Group414.side35491_sound⟩
def t35492 : Card gx false := ⟨Group414.side35492,Group414.side35492_sound⟩
def t35493 : Card gx false := ⟨Group414.side35493,Group414.side35493_sound⟩
def t35494 : Card gx false := ⟨Group414.side35494,Group414.side35494_sound⟩
def t35495 : Card gx false := ⟨Group414.side35495,Group414.side35495_sound⟩
def t35496 : Card gx false := ⟨Group414.side35496,Group414.side35496_sound⟩
def t35497 : Card gx false := ⟨Group414.side35497,Group414.side35497_sound⟩
def t35498 : Card gx false := ⟨Group414.side35498,Group414.side35498_sound⟩
def t35499 : Card gx false := ⟨Group414.side35499,Group414.side35499_sound⟩
def t35500 : Card gx false := ⟨Group414.side35500,Group414.side35500_sound⟩
def t35501 : Card gx false := ⟨Group414.side35501,Group414.side35501_sound⟩
def t35502 : Card gx false := ⟨Group414.side35502,Group414.side35502_sound⟩
def t35503 : Card gx false := ⟨Group414.side35503,Group414.side35503_sound⟩
def t35504 : Card gx false := ⟨Group414.side35504,Group414.side35504_sound⟩
def t35505 : Card gx false := ⟨Group414.side35505,Group414.side35505_sound⟩
def t35506 : Card gx false := ⟨Group414.side35506,Group414.side35506_sound⟩
def t35507 : Card gx false := ⟨Group414.side35507,Group414.side35507_sound⟩
def t35508 : Card gx false := ⟨Group414.side35508,Group414.side35508_sound⟩
def t35509 : Card gx false := ⟨Group414.side35509,Group414.side35509_sound⟩
def t35510 : Card gx false := ⟨Group414.side35510,Group414.side35510_sound⟩
def t35511 : Card gy true := ⟨Group414.side35511,Group414.side35511_sound⟩
def t35512 : Card gy true := ⟨Group414.side35512,Group414.side35512_sound⟩
def t35513 : Card gy true := ⟨Group414.side35513,Group414.side35513_sound⟩
def t35514 : Card gy true := ⟨Group414.side35514,Group414.side35514_sound⟩
def t35515 : Card gy true := ⟨Group414.side35515,Group414.side35515_sound⟩
def t35516 : Card gx false := ⟨Group414.side35516,Group414.side35516_sound⟩
def t35517 : Card gy true := ⟨Group414.side35517,Group414.side35517_sound⟩
def t35518 : Card gx false := ⟨Group414.side35518,Group414.side35518_sound⟩
def t35519 : Card gx false := ⟨Group414.side35519,Group414.side35519_sound⟩
def t35520 : Card gx false := ⟨Group414.side35520,Group414.side35520_sound⟩
def t35521 : Card gx false := ⟨Group414.side35521,Group414.side35521_sound⟩
def t35522 : Card gx false := ⟨Group414.side35522,Group414.side35522_sound⟩
def t35523 : Card gy true := ⟨Group414.side35523,Group414.side35523_sound⟩
def t35524 : Card gx false := ⟨Group414.side35524,Group414.side35524_sound⟩
def t35525 : Card gx false := ⟨Group414.side35525,Group414.side35525_sound⟩
def t35526 : Card gx false := ⟨Group414.side35526,Group414.side35526_sound⟩
def t35527 : Card gx false := ⟨Group414.side35527,Group414.side35527_sound⟩
def t35528 : Card gy true := ⟨Group414.side35528,Group414.side35528_sound⟩
def t35529 : Card gy true := ⟨Group414.side35529,Group414.side35529_sound⟩
def t35530 : Card gy true := ⟨Group414.side35530,Group414.side35530_sound⟩
def t35531 : Card gy true := ⟨Group414.side35531,Group414.side35531_sound⟩
def t35532 : Card gx false := ⟨Group414.side35532,Group414.side35532_sound⟩
def t35533 : Card gy true := ⟨Group414.side35533,Group414.side35533_sound⟩
def t35534 : Card gx false := ⟨Group414.side35534,Group414.side35534_sound⟩
def t35535 : Card gx false := ⟨Group414.side35535,Group414.side35535_sound⟩
def t35536 : Card gy true := ⟨Group414.side35536,Group414.side35536_sound⟩
def t35537 : Card gy true := ⟨Group414.side35537,Group414.side35537_sound⟩
def t35538 : Card gx false := ⟨Group414.side35538,Group414.side35538_sound⟩
def t35539 : Card gx false := ⟨Group414.side35539,Group414.side35539_sound⟩
def t35540 : Card gy true := ⟨Group414.side35540,Group414.side35540_sound⟩
def t35541 : Card gx false := ⟨Group414.side35541,Group414.side35541_sound⟩
def t35542 : Card gy true := ⟨Group414.side35542,Group414.side35542_sound⟩
def t35543 : Card gy true := ⟨Group414.side35543,Group414.side35543_sound⟩
def t35544 : Card gx false := ⟨Group414.side35544,Group414.side35544_sound⟩
def t35545 : Card gy true := ⟨Group414.side35545,Group414.side35545_sound⟩
def t35546 : Card gy true := ⟨Group414.side35546,Group414.side35546_sound⟩
def t35547 : Card gy true := ⟨Group414.side35547,Group414.side35547_sound⟩
def t35548 : Card gy true := ⟨Group414.side35548,Group414.side35548_sound⟩
def t35549 : Card gy true := ⟨Group414.side35549,Group414.side35549_sound⟩
def t35550 : Card gy true := ⟨Group414.side35550,Group414.side35550_sound⟩
def t35551 : Card gy true := ⟨Group414.side35551,Group414.side35551_sound⟩
def t35552 : Card gy true := ⟨Group414.side35552,Group414.side35552_sound⟩
def t35553 : Card gy true := ⟨Group414.side35553,Group414.side35553_sound⟩
def t35554 : Card gy true := ⟨Group414.side35554,Group414.side35554_sound⟩
def t35555 : Card gy true := ⟨Group414.side35555,Group414.side35555_sound⟩
def t35556 : Card gy true := ⟨Group414.side35556,Group414.side35556_sound⟩
def t35557 : Card gy true := ⟨Group414.side35557,Group414.side35557_sound⟩
def t35558 : Card gx false := ⟨Group414.side35558,Group414.side35558_sound⟩
def t35559 : Card gx false := ⟨Group414.side35559,Group414.side35559_sound⟩
def t35560 : Card gx false := ⟨Group414.side35560,Group414.side35560_sound⟩
def t35561 : Card gx false := ⟨Group414.side35561,Group414.side35561_sound⟩
def t35562 : Card gx false := ⟨Group414.side35562,Group414.side35562_sound⟩
def t35563 : Card gx false := ⟨Group414.side35563,Group414.side35563_sound⟩
def t35564 : Card gx false := ⟨Group414.side35564,Group414.side35564_sound⟩
def t35565 : Card gx false := ⟨Group414.side35565,Group414.side35565_sound⟩
def t35566 : Card gx false := ⟨Group414.side35566,Group414.side35566_sound⟩
def t35567 : Card gx false := ⟨Group414.side35567,Group414.side35567_sound⟩
def t35568 : Card gx false := ⟨Group414.side35568,Group414.side35568_sound⟩
def t35569 : Card gx false := ⟨Group414.side35569,Group414.side35569_sound⟩
def t35570 : Card gx false := ⟨Group414.side35570,Group414.side35570_sound⟩
def t35571 : Card gx false := ⟨Group414.side35571,Group414.side35571_sound⟩
def t35572 : Card gx false := ⟨Group414.side35572,Group414.side35572_sound⟩
def t35573 : Card gx false := ⟨Group414.side35573,Group414.side35573_sound⟩
def t35574 : Card gy true := ⟨Group414.side35574,Group414.side35574_sound⟩
def t35575 : Card gx false := ⟨Group414.side35575,Group414.side35575_sound⟩
def t35576 : Card gx false := ⟨Group414.side35576,Group414.side35576_sound⟩
def t35577 : Card gx false := ⟨Group414.side35577,Group414.side35577_sound⟩
def t35578 : Card gx false := ⟨Group414.side35578,Group414.side35578_sound⟩
def t35579 : Card gx false := ⟨Group414.side35579,Group414.side35579_sound⟩
def t35580 : Card gx false := ⟨Group414.side35580,Group414.side35580_sound⟩
def t35581 : Card gx false := ⟨Group414.side35581,Group414.side35581_sound⟩
def t35582 : Card gx false := ⟨Group414.side35582,Group414.side35582_sound⟩
def t35583 : Card gx false := ⟨Group414.side35583,Group414.side35583_sound⟩
def t35584 : Card gx false := ⟨Group414.side35584,Group414.side35584_sound⟩
def t35585 : Card gy true := ⟨Group414.side35585,Group414.side35585_sound⟩
def t35586 : Card gy true := ⟨Group414.side35586,Group414.side35586_sound⟩
def t35587 : Card gy true := ⟨Group414.side35587,Group414.side35587_sound⟩
def t35588 : Card gy true := ⟨Group414.side35588,Group414.side35588_sound⟩
def t35589 : Card gy true := ⟨Group414.side35589,Group414.side35589_sound⟩
def t35590 : Card gy true := ⟨Group414.side35590,Group414.side35590_sound⟩
def t35591 : Card gy true := ⟨Group414.side35591,Group414.side35591_sound⟩
def t35592 : Card gy true := ⟨Group414.side35592,Group414.side35592_sound⟩
def t35593 : Card gy true := ⟨Group414.side35593,Group414.side35593_sound⟩
def t35594 : Card gy true := ⟨Group414.side35594,Group414.side35594_sound⟩
def t35595 : Card gx false := ⟨Group414.side35595,Group414.side35595_sound⟩
def t35596 : Card gx false := ⟨Group414.side35596,Group414.side35596_sound⟩
def t35597 : Card gx false := ⟨Group414.side35597,Group414.side35597_sound⟩
def t35598 : Card gx false := ⟨Group414.side35598,Group414.side35598_sound⟩
def t35599 : Card gx false := ⟨Group414.side35599,Group414.side35599_sound⟩
def t35600 : Card gx false := ⟨Group414.side35600,Group414.side35600_sound⟩
def t35601 : Card gx false := ⟨Group414.side35601,Group414.side35601_sound⟩
def t35602 : Card gx false := ⟨Group414.side35602,Group414.side35602_sound⟩
def t35603 : Card gy true := ⟨Group414.side35603,Group414.side35603_sound⟩
def t35604 : Card gy true := ⟨Group414.side35604,Group414.side35604_sound⟩
def t35605 : Card gy true := ⟨Group414.side35605,Group414.side35605_sound⟩
def t35606 : Card gy true := ⟨Group414.side35606,Group414.side35606_sound⟩
def t35607 : Card gy true := ⟨Group414.side35607,Group414.side35607_sound⟩
def t35608 : Card gy true := ⟨Group414.side35608,Group414.side35608_sound⟩
def t35609 : Card gy true := ⟨Group414.side35609,Group414.side35609_sound⟩
def t35610 : Card gx false := ⟨Group414.side35610,Group414.side35610_sound⟩
def t35611 : Card gx false := ⟨Group414.side35611,Group414.side35611_sound⟩
def t35612 : Card gy true := ⟨Group414.side35612,Group414.side35612_sound⟩
def t35613 : Card gy true := ⟨Group414.side35613,Group414.side35613_sound⟩
def t35614 : Card gy true := ⟨Group414.side35614,Group414.side35614_sound⟩
def t35615 : Card gy true := ⟨Group414.side35615,Group414.side35615_sound⟩
def t35616 : Card gy true := ⟨Group414.side35616,Group414.side35616_sound⟩
def t35617 : Card gy true := ⟨Group414.side35617,Group414.side35617_sound⟩
def t35618 : Card gy true := ⟨Group414.side35618,Group414.side35618_sound⟩
def t35619 : Card gy true := ⟨Group414.side35619,Group414.side35619_sound⟩
def t35620 : Card gy true := ⟨Group414.side35620,Group414.side35620_sound⟩
def t35621 : Card gy true := ⟨Group414.side35621,Group414.side35621_sound⟩
def t35622 : Card gy true := ⟨Group414.side35622,Group414.side35622_sound⟩
def t35623 : Card gy true := ⟨Group414.side35623,Group414.side35623_sound⟩
def t35624 : Card gy true := ⟨Group414.side35624,Group414.side35624_sound⟩
def t35625 : Card gy true := ⟨Group414.side35625,Group414.side35625_sound⟩
def t35626 : Card gy true := ⟨Group414.side35626,Group414.side35626_sound⟩
def t35627 : Card gx false := ⟨Group414.side35627,Group414.side35627_sound⟩
def t35628 : Card gx false := ⟨Group414.side35628,Group414.side35628_sound⟩
def t35629 : Card gx false := ⟨Group414.side35629,Group414.side35629_sound⟩
def t35630 : Card gx false := ⟨Group414.side35630,Group414.side35630_sound⟩
def t35631 : Card gx false := ⟨Group414.side35631,Group414.side35631_sound⟩
def t35632 : Card gx false := ⟨Group414.side35632,Group414.side35632_sound⟩
def t35633 : Card gx false := ⟨Group414.side35633,Group414.side35633_sound⟩
def t35634 : Card gx false := ⟨Group414.side35634,Group414.side35634_sound⟩
def t35635 : Card gx false := ⟨Group414.side35635,Group414.side35635_sound⟩
def t35636 : Card gx false := ⟨Group414.side35636,Group414.side35636_sound⟩
def t35637 : Card gx false := ⟨Group414.side35637,Group414.side35637_sound⟩
def t35638 : Card gx false := ⟨Group414.side35638,Group414.side35638_sound⟩
def t35639 : Card gy true := ⟨Group414.side35639,Group414.side35639_sound⟩
def t35640 : Card gy true := ⟨Group414.side35640,Group414.side35640_sound⟩
def t35641 : Card gy true := ⟨Group414.side35641,Group414.side35641_sound⟩
def t35642 : Card gy true := ⟨Group414.side35642,Group414.side35642_sound⟩
def t35643 : Card gy true := ⟨Group414.side35643,Group414.side35643_sound⟩
def t35644 : Card gy true := ⟨Group414.side35644,Group414.side35644_sound⟩
def t35645 : Card gy true := ⟨Group414.side35645,Group414.side35645_sound⟩
def t35646 : Card gy true := ⟨Group414.side35646,Group414.side35646_sound⟩
def t35647 : Card gy true := ⟨Group414.side35647,Group414.side35647_sound⟩
def t35648 : Card gy true := ⟨Group414.side35648,Group414.side35648_sound⟩
def t35649 : Card gy true := ⟨Group414.side35649,Group414.side35649_sound⟩
def t35650 : Card gy true := ⟨Group414.side35650,Group414.side35650_sound⟩
def t35651 : Card gy true := ⟨Group414.side35651,Group414.side35651_sound⟩
def t35652 : Card gy true := ⟨Group414.side35652,Group414.side35652_sound⟩
def t35653 : Card gy true := ⟨Group414.side35653,Group414.side35653_sound⟩
def t35654 : Card gy true := ⟨Group414.side35654,Group414.side35654_sound⟩
def t35655 : Card gx false := ⟨Group414.side35655,Group414.side35655_sound⟩
def t35656 : Card gy true := ⟨Group414.side35656,Group414.side35656_sound⟩
def t35657 : Card gy true := ⟨Group414.side35657,Group414.side35657_sound⟩
def t35658 : Card gy true := ⟨Group414.side35658,Group414.side35658_sound⟩
def t35659 : Card gy true := ⟨Group414.side35659,Group414.side35659_sound⟩
def t35660 : Card gy true := ⟨Group414.side35660,Group414.side35660_sound⟩
def t35661 : Card gy true := ⟨Group414.side35661,Group414.side35661_sound⟩
def t35662 : Card gy true := ⟨Group414.side35662,Group414.side35662_sound⟩
def t35663 : Card gy true := ⟨Group414.side35663,Group414.side35663_sound⟩
def t35664 : Card gy true := ⟨Group414.side35664,Group414.side35664_sound⟩
def t35665 : Card gy true := ⟨Group414.side35665,Group414.side35665_sound⟩
def t35666 : Card gx false := ⟨Group414.side35666,Group414.side35666_sound⟩
def t35667 : Card gx false := ⟨Group414.side35667,Group414.side35667_sound⟩
def t35668 : Card gx false := ⟨Group414.side35668,Group414.side35668_sound⟩
def t35669 : Card gx false := ⟨Group415.side35669,Group415.side35669_sound⟩
def t35670 : Card gx false := ⟨Group415.side35670,Group415.side35670_sound⟩
def t35671 : Card gx false := ⟨Group415.side35671,Group415.side35671_sound⟩
def t35672 : Card gx false := ⟨Group415.side35672,Group415.side35672_sound⟩
def t35673 : Card gx false := ⟨Group415.side35673,Group415.side35673_sound⟩
def t35674 : Card gx false := ⟨Group415.side35674,Group415.side35674_sound⟩
def t35675 : Card gx false := ⟨Group415.side35675,Group415.side35675_sound⟩
def t35676 : Card gy true := ⟨Group415.side35676,Group415.side35676_sound⟩
def t35677 : Card gy true := ⟨Group415.side35677,Group415.side35677_sound⟩
def t35678 : Card gy true := ⟨Group415.side35678,Group415.side35678_sound⟩
def t35679 : Card gy true := ⟨Group415.side35679,Group415.side35679_sound⟩
def t35680 : Card gy true := ⟨Group415.side35680,Group415.side35680_sound⟩
def t35681 : Card gy true := ⟨Group415.side35681,Group415.side35681_sound⟩
def t35682 : Card gy true := ⟨Group415.side35682,Group415.side35682_sound⟩
def t35683 : Card gy true := ⟨Group415.side35683,Group415.side35683_sound⟩
def t35684 : Card gx false := ⟨Group415.side35684,Group415.side35684_sound⟩
def t35685 : Card gx false := ⟨Group415.side35685,Group415.side35685_sound⟩
def t35686 : Card gx false := ⟨Group415.side35686,Group415.side35686_sound⟩
def t35687 : Card gy true := ⟨Group415.side35687,Group415.side35687_sound⟩
def t35688 : Card gx false := ⟨Group415.side35688,Group415.side35688_sound⟩
def t35689 : Card gx false := ⟨Group415.side35689,Group415.side35689_sound⟩
def t35690 : Card gx false := ⟨Group415.side35690,Group415.side35690_sound⟩
def t35691 : Card gx false := ⟨Group415.side35691,Group415.side35691_sound⟩
def t35692 : Card gy true := ⟨Group415.side35692,Group415.side35692_sound⟩
def t35693 : Card gy true := ⟨Group415.side35693,Group415.side35693_sound⟩
def t35694 : Card gx false := ⟨Group415.side35694,Group415.side35694_sound⟩
def t35695 : Card gx false := ⟨Group415.side35695,Group415.side35695_sound⟩
def t35696 : Card gx false := ⟨Group415.side35696,Group415.side35696_sound⟩
def t35697 : Card gx false := ⟨Group415.side35697,Group415.side35697_sound⟩
def t35698 : Card gx false := ⟨Group415.side35698,Group415.side35698_sound⟩
def t35699 : Card gx false := ⟨Group415.side35699,Group415.side35699_sound⟩
def t35700 : Card gx false := ⟨Group415.side35700,Group415.side35700_sound⟩
def t35701 : Card gx false := ⟨Group415.side35701,Group415.side35701_sound⟩
def t35702 : Card gx false := ⟨Group415.side35702,Group415.side35702_sound⟩
def t35703 : Card gx false := ⟨Group415.side35703,Group415.side35703_sound⟩
def t35704 : Card gx false := ⟨Group415.side35704,Group415.side35704_sound⟩
def t35705 : Card gx false := ⟨Group415.side35705,Group415.side35705_sound⟩
def t35706 : Card gx false := ⟨Group415.side35706,Group415.side35706_sound⟩
def t35707 : Card gx false := ⟨Group415.side35707,Group415.side35707_sound⟩
def t35708 : Card gx false := ⟨Group415.side35708,Group415.side35708_sound⟩
def t35709 : Card gy true := ⟨Group415.side35709,Group415.side35709_sound⟩
def t35710 : Card gx false := ⟨Group415.side35710,Group415.side35710_sound⟩
def t35711 : Card gy true := ⟨Group415.side35711,Group415.side35711_sound⟩
def t35712 : Card gx false := ⟨Group415.side35712,Group415.side35712_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 63 t34682 t34683)
(.right false 375000000000000000000000000
(.stop 95 t34682 t34684)
(.left false 125000000000000000000000000
(.stop 63 t34685 t34686)
(.right true 255000000000000000000000000
(.stop 47 t34687 t34689)
(.stop 63 t34687 t34688)))))
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t34690 t34683)
(.right false 125000000000000000000000000
(.stop 63 t34691 t34692)
(.left true 255000000000000000000000000
(.stop 47 t34695 t34694)
(.stop 63 t34693 t34694))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34697 t34684)
(.stop 63 t34696 t34684))
(.right true 255000000000000000000000000
(.stop 63 t34690 t34689)
(.left true 255000000000000000000000000
(.stop 63 t34697 t34688)
(.stop 95 t34696 t34688))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34695 t34684)
(.right true 255000000000000000000000000
(.stop 63 t34693 t34699)
(.stop 95 t34693 t34698)))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34695 t34689)
(.stop 95 t34695 t34688))
(.right true 255000000000000000000000000
(.stop 95 t34693 t34689)
(.stop 127 t34693 t34688)))))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t34685 t34700)
(.right true 255000000000000000000000000
(.stop 63 t34687 t34702)
(.stop 95 t34687 t34701)))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t34685 t34704)
(.stop 63 t34685 t34703))
(.right true 255000000000000000000000000
(.stop 63 t34687 t34704)
(.left false 187500000000000000000000000
(.stop 63 t34705 t34703)
(.stop 95 t34706 t34703)))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 127 t34690 t34702)
(.left true 255000000000000000000000000
(.stop 95 t34697 t34701)
(.left false 312500000000000000000000000
(.stop 95 t34707 t34701)
(.stop 95 t34708 t34701))))
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34697 t34704)
(.stop 95 t34696 t34704))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34710 t34703)
(.stop 95 t34709 t34703))
(.left false 312500000000000000000000000
(.stop 95 t34707 t34703)
(.stop 95 t34708 t34703)))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34695 t34702)
(.stop 95 t34693 t34702))
(.left true 255000000000000000000000000
(.stop 63 t34695 t34704)
(.stop 159 t34693 t34704)))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34695 t34701)
(.left false 437500000000000000000000000
(.stop 95 t34711 t34701)
(.stop 95 t34712 t34701)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34716 t34703)
(.stop 95 t34715 t34703))
(.left false 437500000000000000000000000
(.stop 127 t34711 t34703)
(.right true 318750000000000000000000000
(.stop 95 t34712 t34714)
(.stop 95 t34712 t34713))))))))
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t34685 t34718)
(.stop 95 t34685 t34717))
(.right true 255000000000000000000000000
(.stop 63 t34687 t34718)
(.left false 187500000000000000000000000
(.stop 95 t34705 t34717)
(.left true 255000000000000000000000000
(.stop 95 t34720 t34717)
(.stop 95 t34719 t34717)))))
(.left false 125000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34685 t34724)
(.left false 62500000000000000000000000
(.stop 63 t34721 t34722)
(.stop 95 t34723 t34722)))
(.right true 255000000000000000000000000
(.stop 63 t34687 t34724)
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34705 t34725)
(.stop 95 t34705 t34726))
(.left true 255000000000000000000000000
(.stop 95 t34720 t34722)
(.stop 95 t34719 t34722))))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t34690 t34730)
(.stop 95 t34690 t34729))
(.right true 148750000000000000000000000
(.stop 63 t34690 t34732)
(.stop 95 t34690 t34731)))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34710 t34717)
(.stop 95 t34709 t34717))
(.left false 312500000000000000000000000
(.stop 95 t34707 t34717)
(.stop 127 t34708 t34717)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34710 t34722)
(.left false 312500000000000000000000000
(.stop 95 t34727 t34722)
(.stop 95 t34728 t34722)))
(.left false 312500000000000000000000000
(.stop 127 t34707 t34722)
(.right false 937500000000000000000000000
(.stop 95 t34708 t34725)
(.stop 95 t34708 t34726))))))
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34695 t34718)
(.right true 148750000000000000000000000
(.stop 63 t34693 t34730)
(.stop 95 t34693 t34729)))
(.left true 255000000000000000000000000
(.stop 95 t34695 t34724)
(.right true 148750000000000000000000000
(.stop 63 t34693 t34732)
(.stop 95 t34693 t34731))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34716 t34717)
(.stop 95 t34715 t34717))
(.left true 148750000000000000000000000
(.stop 95 t34716 t34722)
(.stop 95 t34715 t34722)))
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34711 t34734)
(.stop 127 t34711 t34733))
(.right true 318750000000000000000000000
(.stop 95 t34712 t34734)
(.stop 127 t34712 t34733)))
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t34711 t34736)
(.stop 127 t34711 t34735))
(.right true 318750000000000000000000000
(.stop 95 t34712 t34736)
(.stop 127 t34712 t34735))))))))))
(.right false 500000000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 95 t34737 t34692)
(.left true 255000000000000000000000000
(.stop 63 t34739 t34694)
(.stop 95 t34738 t34694)))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t34741 t34692)
(.stop 63 t34740 t34692))
(.left true 255000000000000000000000000
(.stop 63 t34741 t34694)
(.right false 187500000000000000000000000
(.stop 63 t34740 t34742)
(.stop 95 t34740 t34743)))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 127 t34739 t34684)
(.right true 255000000000000000000000000
(.stop 95 t34738 t34699)
(.right false 312500000000000000000000000
(.stop 95 t34738 t34744)
(.stop 95 t34738 t34745))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34741 t34699)
(.stop 95 t34741 t34698))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34740 t34747)
(.stop 95 t34740 t34746))
(.right false 312500000000000000000000000
(.stop 95 t34740 t34744)
(.stop 95 t34740 t34745)))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34739 t34689)
(.stop 95 t34739 t34688))
(.right true 255000000000000000000000000
(.stop 63 t34741 t34689)
(.stop 159 t34741 t34688)))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t34738 t34689)
(.right false 437500000000000000000000000
(.stop 95 t34738 t34748)
(.stop 95 t34738 t34749)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34740 t34753)
(.stop 95 t34740 t34752))
(.right false 437500000000000000000000000
(.stop 127 t34740 t34748)
(.left true 318750000000000000000000000
(.stop 95 t34751 t34749)
(.stop 95 t34750 t34749))))))))
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t34755 t34692)
(.stop 95 t34754 t34692))
(.left true 255000000000000000000000000
(.stop 63 t34755 t34694)
(.right false 187500000000000000000000000
(.stop 95 t34754 t34742)
(.right true 255000000000000000000000000
(.stop 95 t34754 t34757)
(.stop 95 t34754 t34756)))))
(.right false 125000000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34761 t34692)
(.right false 62500000000000000000000000
(.stop 63 t34758 t34759)
(.stop 95 t34758 t34760)))
(.left true 255000000000000000000000000
(.stop 63 t34761 t34694)
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34762 t34742)
(.stop 95 t34763 t34742))
(.right true 255000000000000000000000000
(.stop 95 t34758 t34757)
(.stop 95 t34758 t34756))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t34767 t34684)
(.stop 95 t34766 t34684))
(.left true 148750000000000000000000000
(.stop 63 t34769 t34684)
(.stop 95 t34768 t34684)))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34754 t34747)
(.stop 95 t34754 t34746))
(.right false 312500000000000000000000000
(.stop 95 t34754 t34744)
(.stop 127 t34754 t34745)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34758 t34747)
(.right false 312500000000000000000000000
(.stop 95 t34758 t34764)
(.stop 95 t34758 t34765)))
(.right false 312500000000000000000000000
(.stop 127 t34758 t34744)
(.left false 937500000000000000000000000
(.stop 95 t34762 t34745)
(.stop 95 t34763 t34745))))))
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t34755 t34689)
(.left true 148750000000000000000000000
(.stop 63 t34767 t34688)
(.stop 95 t34766 t34688)))
(.right true 255000000000000000000000000
(.stop 95 t34761 t34689)
(.left true 148750000000000000000000000
(.stop 63 t34769 t34688)
(.stop 95 t34768 t34688))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34754 t34753)
(.stop 95 t34754 t34752))
(.right true 148750000000000000000000000
(.stop 95 t34758 t34753)
(.stop 95 t34758 t34752)))
(.left false 875000000000000000000000000
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34771 t34748)
(.stop 127 t34770 t34748))
(.left true 318750000000000000000000000
(.stop 95 t34771 t34749)
(.stop 127 t34770 t34749)))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34773 t34748)
(.stop 127 t34772 t34748))
(.left true 318750000000000000000000000
(.stop 95 t34773 t34749)
(.stop 127 t34772 t34749)))))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t34739 t34702)
(.stop 95 t34739 t34704))
(.right false 625000000000000000000000000
(.stop 95 t34741 t34702)
(.stop 95 t34741 t34704)))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34783 t34701)
(.stop 95 t34782 t34701))
(.left true 148750000000000000000000000
(.stop 63 t34785 t34701)
(.stop 95 t34784 t34701)))
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34783 t34703)
(.stop 95 t34782 t34703))
(.left true 148750000000000000000000000
(.stop 63 t34785 t34703)
(.stop 95 t34784 t34703)))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34738 t34779)
(.stop 95 t34738 t34778))
(.right true 148750000000000000000000000
(.stop 63 t34738 t34781)
(.stop 95 t34738 t34780)))
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t34740 t34779)
(.stop 95 t34740 t34778))
(.right true 148750000000000000000000000
(.stop 63 t34740 t34781)
(.stop 95 t34740 t34780))))
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34777 t34701)
(.right true 318750000000000000000000000
(.stop 95 t34774 t34776)
(.stop 127 t34774 t34775)))
(.right true 318750000000000000000000000
(.stop 127 t34738 t34714)
(.left true 318750000000000000000000000
(.stop 127 t34777 t34713)
(.stop 159 t34774 t34713))))
(.right false 625000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34751 t34701)
(.right true 318750000000000000000000000
(.stop 127 t34750 t34776)
(.stop 159 t34750 t34775)))
(.left true 318750000000000000000000000
(.stop 127 t34751 t34703)
(.right true 318750000000000000000000000
(.stop 127 t34750 t34714)
(.stop 127 t34750 t34713)))))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t34739 t34718)
(.stop 95 t34739 t34724))
(.right false 875000000000000000000000000
(.stop 95 t34741 t34718)
(.right true 148750000000000000000000000
(.stop 63 t34741 t34732)
(.stop 63 t34741 t34731))))
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t34783 t34717)
(.stop 95 t34785 t34717))
(.left false 625000000000000000000000000
(.stop 95 t34782 t34717)
(.stop 95 t34784 t34717)))
(.left true 148750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t34783 t34722)
(.stop 95 t34785 t34722))
(.left false 625000000000000000000000000
(.stop 95 t34782 t34722)
(.stop 95 t34784 t34722)))))
(.right true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t34738 t34786)
(.right false 875000000000000000000000000
(.stop 95 t34738 t34729)
(.stop 95 t34738 t34731)))
(.right true 148750000000000000000000000
(.stop 127 t34740 t34786)
(.right false 875000000000000000000000000
(.stop 95 t34740 t34729)
(.stop 95 t34740 t34731))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 191 t34738 t34734)
(.left true 318750000000000000000000000
(.stop 127 t34777 t34733)
(.stop 159 t34774 t34733)))
(.right true 318750000000000000000000000
(.stop 255 t34738 t34736)
(.left true 318750000000000000000000000
(.stop 127 t34777 t34735)
(.stop 159 t34774 t34735))))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t34740 t34734)
(.left true 318750000000000000000000000
(.stop 127 t34751 t34733)
(.stop 127 t34750 t34733)))
(.right true 318750000000000000000000000
(.stop 127 t34740 t34736)
(.left true 318750000000000000000000000
(.stop 127 t34751 t34735)
(.stop 127 t34750 t34735))))))))
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t34755 t34702)
(.stop 95 t34761 t34702))
(.left false 875000000000000000000000000
(.stop 95 t34755 t34704)
(.left true 148750000000000000000000000
(.stop 63 t34769 t34704)
(.stop 63 t34768 t34704))))
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t34754 t34779)
(.stop 95 t34754 t34781))
(.right false 625000000000000000000000000
(.stop 95 t34754 t34778)
(.stop 95 t34754 t34780)))
(.right true 148750000000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t34758 t34779)
(.stop 95 t34758 t34781))
(.right false 625000000000000000000000000
(.stop 95 t34758 t34778)
(.stop 95 t34758 t34780)))))
(.left true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34787 t34701)
(.left false 875000000000000000000000000
(.stop 95 t34766 t34701)
(.stop 95 t34768 t34701)))
(.left true 148750000000000000000000000
(.stop 127 t34787 t34703)
(.left false 875000000000000000000000000
(.stop 95 t34766 t34703)
(.stop 95 t34768 t34703))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 191 t34771 t34701)
(.right true 318750000000000000000000000
(.stop 127 t34770 t34776)
(.stop 159 t34770 t34775)))
(.left true 318750000000000000000000000
(.stop 255 t34773 t34701)
(.right true 318750000000000000000000000
(.stop 127 t34772 t34776)
(.stop 159 t34772 t34775))))
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34771 t34703)
(.right true 318750000000000000000000000
(.stop 127 t34770 t34714)
(.stop 127 t34770 t34713)))
(.left true 318750000000000000000000000
(.stop 127 t34773 t34703)
(.right true 318750000000000000000000000
(.stop 127 t34772 t34714)
(.stop 127 t34772 t34713)))))))
(.left true 255000000000000000000000000
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34767 t34718)
(.stop 95 t34766 t34718))
(.right true 148750000000000000000000000
(.stop 63 t34755 t34732)
(.stop 95 t34755 t34731)))
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34769 t34718)
(.stop 95 t34768 t34718))
(.left true 148750000000000000000000000
(.stop 63 t34769 t34724)
(.stop 95 t34768 t34724))))
(.left true 148750000000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t34767 t34717)
(.stop 95 t34769 t34717))
(.left false 875000000000000000000000000
(.stop 95 t34767 t34722)
(.stop 95 t34769 t34722)))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t34766 t34717)
(.stop 95 t34768 t34717))
(.left false 875000000000000000000000000
(.stop 95 t34766 t34722)
(.stop 95 t34768 t34722)))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t34754 t34730)
(.stop 95 t34754 t34732))
(.right false 875000000000000000000000000
(.stop 95 t34758 t34730)
(.stop 95 t34758 t34732)))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t34754 t34729)
(.stop 95 t34754 t34731))
(.right false 875000000000000000000000000
(.stop 95 t34758 t34729)
(.stop 95 t34758 t34731))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34771 t34717)
(.right true 318750000000000000000000000
(.stop 127 t34770 t34734)
(.stop 127 t34770 t34733)))
(.right true 318750000000000000000000000
(.stop 127 t34754 t34736)
(.left true 318750000000000000000000000
(.stop 95 t34771 t34735)
(.stop 127 t34770 t34735))))
(.right false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34773 t34717)
(.right true 318750000000000000000000000
(.stop 95 t34772 t34734)
(.stop 127 t34772 t34733)))
(.left true 318750000000000000000000000
(.stop 127 t34773 t34722)
(.right true 318750000000000000000000000
(.stop 95 t34772 t34736)
(.stop 95 t34772 t34735)))))))))))

theorem tree11_ok : Route.test 92 359 61274057879493 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.right false 500000000000000000000000000
(.right true 1505000000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t34682 t34788)
(.stop 95 t34682 t34789))
(.right false 125000000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t34690 t34788)
(.right true 412812500000000000000000000
(.stop 63 t34691 t34790)
(.stop 47 t34691 t34791)))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t34690 t34792)
(.stop 47 t34690 t34793))
(.right true 412812500000000000000000000
(.stop 95 t34691 t34792)
(.right true 503828125000000000000000000
(.stop 63 t34691 t34794)
(.stop 47 t34691 t34795))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34682 t34796)
(.right false 125000000000000000000000000
(.stop 47 t34797 t34798)
(.stop 63 t34797 t34799)))
(.left false 250000000000000000000000000
(.stop 31 t34682 t34800)
(.stop 47 t34797 t34800))))
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t34682 t34801)
(.stop 95 t34682 t34802))
(.left false 125000000000000000000000000
(.stop 95 t34685 t34803)
(.right true 412812500000000000000000000
(.stop 63 t34687 t34804)
(.right true 503828125000000000000000000
(.stop 63 t34687 t34805)
(.stop 47 t34687 t34806)))))
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t34690 t34801)
(.right true 503828125000000000000000000
(.stop 63 t34690 t34807)
(.stop 47 t34690 t34808)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34695 t34801)
(.stop 95 t34693 t34801))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t34691 t34809)
(.stop 47 t34691 t34810))
(.left true 255000000000000000000000000
(.stop 63 t34695 t34811)
(.stop 95 t34693 t34811)))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34697 t34804)
(.stop 95 t34696 t34804))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34697 t34805)
(.stop 95 t34696 t34805))
(.stop 95 t34690 t34806)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34695 t34804)
(.right false 437500000000000000000000000
(.stop 95 t34693 t34812)
(.stop 95 t34693 t34813)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34695 t34805)
(.stop 63 t34695 t34806))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t34693 t34814)
(.stop 95 t34693 t34815))
(.stop 95 t34693 t34806)))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t34682 t34816)
(.right true 795078125000000000000000000
(.stop 47 t34682 t34817)
(.stop 47 t34682 t34818)))
(.right false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t34797 t34819)
(.stop 47 t34797 t34820))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t34690 t34817)
(.stop 47 t34690 t34818))
(.right true 795078125000000000000000000
(.stop 63 t34691 t34817)
(.stop 47 t34691 t34818)))))
(.right false 375000000000000000000000000
(.stop 47 t34821 t34822)
(.left false 250000000000000000000000000
(.stop 31 t34682 t34823)
(.stop 47 t34797 t34823))))))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t34737 t34790)
(.left true 255000000000000000000000000
(.stop 47 t34739 t34791)
(.stop 63 t34738 t34791)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t34741 t34790)
(.stop 63 t34740 t34790))
(.left true 255000000000000000000000000
(.stop 47 t34741 t34791)
(.right true 503828125000000000000000000
(.stop 63 t34740 t34824)
(.stop 47 t34740 t34825)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34739 t34792)
(.stop 95 t34738 t34792))
(.right true 503828125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t34739 t34794)
(.stop 63 t34738 t34794))
(.stop 63 t34737 t34795)))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34741 t34792)
(.right false 187500000000000000000000000
(.stop 63 t34740 t34826)
(.stop 95 t34740 t34827)))
(.left true 255000000000000000000000000
(.stop 63 t34741 t34793)
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t34740 t34828)
(.stop 63 t34740 t34829))
(.stop 63 t34740 t34795))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t34737 t34798)
(.stop 47 t34830 t34798))
(.left false 625000000000000000000000000
(.stop 47 t34737 t34799)
(.right true 795078125000000000000000000
(.stop 47 t34830 t34831)
(.stop 47 t34830 t34832))))
(.right false 125000000000000000000000000
(.stop 31 t34833 t34834)
(.stop 31 t34833 t34835))))
(.right true 631250000000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34755 t34790)
(.stop 95 t34754 t34790))
(.left true 255000000000000000000000000
(.stop 47 t34755 t34791)
(.right true 503828125000000000000000000
(.stop 63 t34754 t34824)
(.stop 63 t34754 t34825))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34761 t34790)
(.right false 62500000000000000000000000
(.stop 63 t34758 t34836)
(.stop 95 t34758 t34837)))
(.left true 255000000000000000000000000
(.stop 63 t34761 t34791)
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t34758 t34838)
(.stop 63 t34758 t34839))
(.stop 63 t34758 t34825)))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34755 t34792)
(.right false 187500000000000000000000000
(.stop 95 t34754 t34826)
(.stop 95 t34754 t34827)))
(.left true 255000000000000000000000000
(.stop 95 t34755 t34793)
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t34754 t34828)
(.stop 63 t34754 t34840))
(.right true 503828125000000000000000000
(.stop 95 t34754 t34829)
(.stop 63 t34754 t34841)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34761 t34792)
(.right false 187500000000000000000000000
(.stop 95 t34758 t34826)
(.left false 937500000000000000000000000
(.stop 95 t34762 t34827)
(.stop 95 t34763 t34827))))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t34761 t34794)
(.stop 47 t34761 t34795))
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34758 t34828)
(.stop 63 t34758 t34840))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34762 t34829)
(.stop 95 t34763 t34829))
(.stop 95 t34758 t34841)))))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t34842 t34843)
(.stop 47 t34842 t34844))
(.right true 795078125000000000000000000
(.stop 47 t34845 t34843)
(.stop 47 t34845 t34844)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.stop 63 t34842 t34831)
(.stop 47 t34842 t34832))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t34761 t34831)
(.stop 63 t34758 t34831))
(.stop 47 t34845 t34832))))
(.right false 125000000000000000000000000
(.stop 47 t34846 t34834)
(.stop 47 t34846 t34835)))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34739 t34801)
(.right false 312500000000000000000000000
(.stop 95 t34738 t34847)
(.stop 95 t34738 t34848)))
(.right false 312500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34739 t34849)
(.stop 191 t34738 t34849))
(.left true 255000000000000000000000000
(.stop 63 t34739 t34811)
(.right true 503828125000000000000000000
(.stop 95 t34738 t34850)
(.stop 63 t34738 t34851)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34741 t34801)
(.right false 312500000000000000000000000
(.stop 95 t34740 t34847)
(.stop 127 t34740 t34848)))
(.left true 255000000000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t34741 t34849)
(.stop 95 t34741 t34811))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34740 t34809)
(.stop 63 t34740 t34810))
(.right true 503828125000000000000000000
(.stop 95 t34740 t34850)
(.stop 63 t34740 t34851))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34783 t34804)
(.stop 95 t34782 t34804))
(.left true 148750000000000000000000000
(.stop 63 t34785 t34804)
(.stop 95 t34784 t34804)))
(.left false 625000000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t34739 t34805)
(.stop 95 t34739 t34806))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34785 t34805)
(.stop 95 t34784 t34805))
(.right false 437500000000000000000000000
(.stop 63 t34741 t34852)
(.stop 63 t34741 t34853)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t34738 t34812)
(.stop 127 t34738 t34813))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t34738 t34814)
(.stop 95 t34738 t34815))
(.right false 437500000000000000000000000
(.stop 63 t34738 t34852)
(.stop 95 t34738 t34853))))
(.right true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t34854 t34812)
(.stop 95 t34855 t34812))
(.left true 318750000000000000000000000
(.stop 95 t34751 t34813)
(.stop 127 t34750 t34813)))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t34740 t34814)
(.left false 687500000000000000000000000
(.stop 95 t34854 t34815)
(.stop 95 t34855 t34815)))
(.right false 437500000000000000000000000
(.stop 95 t34740 t34852)
(.stop 127 t34740 t34853)))))))
(.right false 375000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 47 t34767 t34801)
(.stop 63 t34766 t34801))
(.left true 148750000000000000000000000
(.stop 47 t34769 t34801)
(.stop 95 t34768 t34801)))
(.left false 875000000000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t34755 t34849)
(.right true 503828125000000000000000000
(.stop 63 t34755 t34850)
(.stop 63 t34755 t34851)))
(.right false 312500000000000000000000000
(.stop 95 t34761 t34849)
(.left true 148750000000000000000000000
(.stop 47 t34769 t34811)
(.stop 63 t34768 t34811)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34856 t34847)
(.stop 95 t34857 t34847))
(.left false 812500000000000000000000000
(.stop 95 t34856 t34848)
(.stop 127 t34857 t34848)))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34762 t34847)
(.stop 127 t34763 t34847))
(.left false 937500000000000000000000000
(.stop 191 t34762 t34848)
(.left true 318750000000000000000000000
(.stop 95 t34859 t34848)
(.stop 127 t34858 t34848)))))
(.left false 875000000000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t34754 t34809)
(.stop 95 t34754 t34810))
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34856 t34850)
(.stop 95 t34857 t34850))
(.stop 95 t34754 t34851)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34762 t34809)
(.stop 95 t34763 t34809))
(.left false 937500000000000000000000000
(.stop 63 t34762 t34810)
(.stop 95 t34763 t34810)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34762 t34850)
(.stop 127 t34763 t34850))
(.left false 937500000000000000000000000
(.stop 95 t34762 t34851)
(.stop 95 t34763 t34851)))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34767 t34804)
(.stop 95 t34766 t34804))
(.left true 148750000000000000000000000
(.stop 63 t34769 t34804)
(.stop 95 t34768 t34804)))
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34767 t34865)
(.right true 503828125000000000000000000
(.stop 95 t34766 t34805)
(.stop 95 t34766 t34806)))
(.left true 148750000000000000000000000
(.stop 63 t34769 t34865)
(.right true 503828125000000000000000000
(.stop 95 t34768 t34805)
(.stop 95 t34768 t34806)))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34771 t34812)
(.stop 191 t34770 t34812))
(.left true 318750000000000000000000000
(.stop 127 t34771 t34813)
(.stop 191 t34770 t34813)))
(.right false 437500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34773 t34812)
(.left false 937500000000000000000000000
(.stop 127 t34860 t34812)
(.stop 127 t34858 t34812)))
(.left true 318750000000000000000000000
(.stop 127 t34773 t34813)
(.left false 937500000000000000000000000
(.stop 127 t34860 t34813)
(.stop 127 t34858 t34813)))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34856 t34814)
(.stop 127 t34857 t34814))
(.left true 318750000000000000000000000
(.stop 95 t34771 t34815)
(.stop 159 t34770 t34815)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34856 t34852)
(.stop 95 t34857 t34852))
(.right true 562988281250000000000000000
(.stop 127 t34754 t34861)
(.stop 95 t34754 t34862))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t34762 t34814)
(.left true 318750000000000000000000000
(.stop 95 t34859 t34814)
(.stop 127 t34858 t34814)))
(.left true 318750000000000000000000000
(.stop 127 t34773 t34815)
(.left false 937500000000000000000000000
(.stop 127 t34860 t34815)
(.stop 127 t34858 t34815))))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t34762 t34852)
(.right true 562988281250000000000000000
(.stop 95 t34763 t34863)
(.stop 95 t34763 t34864)))
(.left false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t34762 t34861)
(.stop 95 t34762 t34862))
(.right true 562988281250000000000000000
(.stop 95 t34763 t34861)
(.stop 95 t34763 t34862))))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t34737 t34819)
(.stop 47 t34737 t34820))
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 47 t34830 t34866)
(.stop 63 t34830 t34867))
(.stop 47 t34830 t34820)))
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 437500000000000000000000000
(.stop 47 t34737 t34868)
(.stop 63 t34737 t34869))
(.left true 255000000000000000000000000
(.stop 63 t34741 t34817)
(.right false 437500000000000000000000000
(.stop 63 t34740 t34868)
(.stop 63 t34740 t34869))))
(.left false 625000000000000000000000000
(.stop 47 t34737 t34818)
(.stop 47 t34830 t34818))))
(.right false 375000000000000000000000000
(.stop 47 t34833 t34822)
(.stop 47 t34833 t34823)))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t34842 t34866)
(.stop 95 t34842 t34867))
(.stop 47 t34842 t34820))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t34761 t34819)
(.right false 312500000000000000000000000
(.stop 63 t34758 t34866)
(.stop 63 t34758 t34867)))
(.stop 47 t34845 t34820)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34755 t34817)
(.right false 437500000000000000000000000
(.stop 63 t34754 t34868)
(.stop 63 t34754 t34869)))
(.stop 47 t34842 t34818))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 437500000000000000000000000
(.stop 47 t34761 t34868)
(.stop 63 t34761 t34869))
(.right false 437500000000000000000000000
(.stop 63 t34758 t34868)
(.stop 95 t34758 t34869)))
(.stop 127 t34845 t34818))))
(.right false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t34846 t34870)
(.stop 31 t34846 t34871))
(.right true 1231953125000000000000000000
(.stop 47 t34846 t34872)
(.stop 31 t34846 t34873))))))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34821 t34874)
(.stop 23 t34821 t34875))
(.right true 2160312500000000000000000000
(.stop 47 t34821 t34876)
(.stop 23 t34821 t34877)))
(.right false 250000000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.stop 23 t34833 t34874)
(.stop 23 t34833 t34875))
(.right true 2160312500000000000000000000
(.stop 31 t34846 t34874)
(.stop 23 t34846 t34875)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.stop 31 t34833 t34876)
(.stop 47 t34846 t34876))
(.left false 750000000000000000000000000
(.stop 23 t34833 t34877)
(.stop 23 t34846 t34877)))))
(.right false 250000000000000000000000000
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34821 t34878)
(.stop 15 t34821 t34879))
(.right true 3907812500000000000000000000
(.stop 23 t34880 t34878)
(.stop 15 t34880 t34879)))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34821 t34881)
(.stop 15 t34821 t34882))
(.right true 3907812500000000000000000000
(.stop 23 t34880 t34881)
(.stop 23 t34880 t34882))))))
(.right true 1505000000000000000000000000
(.right false 750000000000000000000000000
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t34685 t34883)
(.stop 95 t34685 t34884))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t34705 t34883)
(.stop 95 t34706 t34883))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t34687 t34885)
(.stop 63 t34687 t34886))
(.stop 95 t34687 t34887))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t34685 t34888)
(.right true 503828125000000000000000000
(.stop 95 t34685 t34889)
(.right false 687500000000000000000000000
(.stop 63 t34685 t34890)
(.stop 63 t34685 t34891))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t34705 t34888)
(.left true 255000000000000000000000000
(.stop 95 t34720 t34888)
(.stop 95 t34719 t34888)))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t34705 t34889)
(.right false 687500000000000000000000000
(.stop 63 t34706 t34892)
(.stop 95 t34706 t34893)))
(.right false 687500000000000000000000000
(.stop 95 t34687 t34890)
(.left false 187500000000000000000000000
(.stop 63 t34705 t34891)
(.stop 95 t34706 t34891)))))))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34697 t34883)
(.left false 312500000000000000000000000
(.stop 95 t34707 t34883)
(.stop 95 t34708 t34883)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34697 t34894)
(.stop 95 t34697 t34887))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34707 t34894)
(.stop 95 t34708 t34894))
(.right false 562500000000000000000000000
(.stop 63 t34696 t34895)
(.stop 95 t34696 t34896)))))
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34716 t34883)
(.stop 95 t34715 t34883))
(.left false 437500000000000000000000000
(.stop 95 t34711 t34883)
(.stop 127 t34712 t34883)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34716 t34894)
(.stop 95 t34715 t34894))
(.right false 562500000000000000000000000
(.stop 63 t34695 t34895)
(.stop 95 t34695 t34896)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34693 t34885)
(.stop 95 t34693 t34886))
(.right false 562500000000000000000000000
(.stop 95 t34693 t34895)
(.stop 95 t34693 t34896))))))
(.left false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34710 t34888)
(.stop 95 t34709 t34888))
(.left false 312500000000000000000000000
(.stop 95 t34707 t34888)
(.stop 127 t34708 t34888)))
(.left true 255000000000000000000000000
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34710 t34889)
(.right false 687500000000000000000000000
(.stop 63 t34709 t34892)
(.stop 95 t34709 t34893)))
(.right false 687500000000000000000000000
(.stop 95 t34697 t34890)
(.left true 148750000000000000000000000
(.stop 63 t34710 t34891)
(.stop 95 t34709 t34891))))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t34707 t34889)
(.right false 687500000000000000000000000
(.stop 95 t34708 t34892)
(.stop 95 t34708 t34893)))
(.right false 687500000000000000000000000
(.stop 95 t34696 t34890)
(.left false 312500000000000000000000000
(.stop 95 t34707 t34891)
(.stop 95 t34708 t34891))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34716 t34888)
(.stop 127 t34715 t34888))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34716 t34889)
(.right false 687500000000000000000000000
(.stop 95 t34715 t34892)
(.stop 95 t34715 t34893)))
(.left true 148750000000000000000000000
(.stop 95 t34716 t34899)
(.right false 687500000000000000000000000
(.stop 95 t34715 t34890)
(.stop 95 t34715 t34891)))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t34711 t34897)
(.stop 95 t34711 t34898))
(.right false 687500000000000000000000000
(.stop 95 t34712 t34897)
(.stop 95 t34712 t34898)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t34711 t34892)
(.stop 95 t34711 t34893))
(.right false 687500000000000000000000000
(.stop 95 t34712 t34892)
(.stop 95 t34712 t34893)))
(.right false 687500000000000000000000000
(.stop 127 t34693 t34890)
(.left false 437500000000000000000000000
(.stop 95 t34711 t34891)
(.stop 95 t34712 t34891)))))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t34685 t34900)
(.stop 63 t34687 t34900))
(.stop 47 t34682 t34901))
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t34685 t34902)
(.right false 687500000000000000000000000
(.stop 63 t34687 t34903)
(.stop 63 t34687 t34904)))
(.left false 125000000000000000000000000
(.stop 47 t34685 t34905)
(.stop 47 t34687 t34905))))
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 562500000000000000000000000
(.stop 47 t34690 t34906)
(.stop 63 t34690 t34907))
(.stop 47 t34690 t34901))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34695 t34900)
(.stop 95 t34693 t34900))
(.stop 47 t34691 t34901)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t34690 t34903)
(.left true 255000000000000000000000000
(.stop 63 t34697 t34904)
(.stop 95 t34696 t34904)))
(.stop 63 t34690 t34905))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t34695 t34903)
(.stop 95 t34695 t34904))
(.right false 687500000000000000000000000
(.stop 95 t34693 t34903)
(.stop 95 t34693 t34904)))
(.right false 687500000000000000000000000
(.stop 47 t34691 t34908)
(.stop 63 t34691 t34909))))))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t34682 t34910)
(.right true 1231953125000000000000000000
(.stop 47 t34797 t34911)
(.stop 31 t34797 t34912)))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t34682 t34913)
(.stop 31 t34682 t34914))
(.right true 1231953125000000000000000000
(.stop 47 t34797 t34913)
(.stop 31 t34797 t34914))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34783 t34883)
(.stop 95 t34782 t34883))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34783 t34894)
(.stop 95 t34782 t34894))
(.left true 148750000000000000000000000
(.stop 63 t34783 t34887)
(.stop 95 t34782 t34887))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34785 t34883)
(.stop 95 t34784 t34883))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t34785 t34894)
(.stop 63 t34785 t34887))
(.right true 503828125000000000000000000
(.stop 95 t34784 t34894)
(.stop 95 t34784 t34887)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34915 t34916)
(.stop 95 t34917 t34916))
(.left true 318750000000000000000000000
(.stop 95 t34777 t34918)
(.stop 127 t34774 t34918)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t34738 t34885)
(.stop 127 t34738 t34886))
(.right false 562500000000000000000000000
(.stop 95 t34738 t34895)
(.stop 127 t34738 t34896))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t34751 t34916)
(.stop 127 t34751 t34918))
(.right false 562500000000000000000000000
(.stop 127 t34750 t34916)
(.stop 127 t34750 t34918)))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34751 t34885)
(.stop 127 t34750 t34885))
(.left true 318750000000000000000000000
(.stop 95 t34751 t34886)
(.stop 127 t34750 t34886)))
(.right false 562500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t34740 t34919)
(.stop 95 t34740 t34920))
(.right true 562988281250000000000000000
(.stop 127 t34740 t34921)
(.stop 95 t34740 t34922)))))))
(.left true 255000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34783 t34888)
(.stop 95 t34782 t34888))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34783 t34889)
(.stop 95 t34783 t34899))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t34782 t34892)
(.stop 95 t34782 t34893))
(.right false 687500000000000000000000000
(.stop 95 t34782 t34890)
(.stop 95 t34782 t34891)))))
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34785 t34888)
(.stop 95 t34784 t34888))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34785 t34889)
(.stop 95 t34785 t34899))
(.right true 503828125000000000000000000
(.stop 127 t34784 t34889)
(.right false 687500000000000000000000000
(.stop 95 t34784 t34890)
(.stop 95 t34784 t34891))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t34777 t34897)
(.stop 127 t34777 t34898))
(.left false 562500000000000000000000000
(.stop 127 t34923 t34888)
(.stop 127 t34924 t34888)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34777 t34892)
(.stop 127 t34774 t34892))
(.left true 318750000000000000000000000
(.stop 127 t34777 t34893)
(.stop 127 t34774 t34893)))
(.right false 687500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t34915 t34890)
(.stop 95 t34917 t34890))
(.left false 562500000000000000000000000
(.stop 95 t34915 t34891)
(.stop 95 t34917 t34891)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 255 t34751 t34888)
(.right false 687500000000000000000000000
(.stop 127 t34750 t34897)
(.stop 127 t34750 t34898)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t34751 t34892)
(.stop 127 t34751 t34893))
(.right false 687500000000000000000000000
(.stop 127 t34750 t34892)
(.stop 127 t34750 t34893)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34751 t34890)
(.stop 127 t34750 t34890))
(.left true 318750000000000000000000000
(.stop 127 t34751 t34891)
(.stop 127 t34750 t34891))))))))
(.right false 625000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t34767 t34883)
(.stop 63 t34769 t34883))
(.left false 875000000000000000000000000
(.stop 95 t34766 t34883)
(.stop 95 t34768 t34883)))
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t34767 t34894)
(.stop 63 t34767 t34887))
(.right true 503828125000000000000000000
(.stop 95 t34766 t34894)
(.right false 562500000000000000000000000
(.stop 63 t34766 t34895)
(.stop 95 t34766 t34896))))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t34769 t34894)
(.stop 63 t34769 t34887))
(.right true 503828125000000000000000000
(.stop 127 t34768 t34894)
(.right false 562500000000000000000000000
(.stop 95 t34768 t34895)
(.stop 95 t34768 t34896))))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t34771 t34916)
(.stop 127 t34771 t34918))
(.right false 562500000000000000000000000
(.stop 159 t34770 t34916)
(.stop 159 t34770 t34918)))
(.left true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t34773 t34916)
(.stop 127 t34773 t34918))
(.right false 562500000000000000000000000
(.stop 191 t34772 t34916)
(.stop 159 t34772 t34918))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34771 t34885)
(.stop 191 t34770 t34885))
(.left true 318750000000000000000000000
(.stop 127 t34771 t34886)
(.stop 159 t34770 t34886)))
(.right false 562500000000000000000000000
(.right true 562988281250000000000000000
(.left false 812500000000000000000000000
(.stop 95 t34856 t34919)
(.stop 95 t34857 t34919))
(.stop 95 t34754 t34920))
(.left true 318750000000000000000000000
(.stop 127 t34771 t34896)
(.stop 191 t34770 t34896))))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34773 t34885)
(.left false 937500000000000000000000000
(.stop 127 t34860 t34885)
(.stop 159 t34858 t34885)))
(.left true 318750000000000000000000000
(.stop 127 t34773 t34886)
(.left false 937500000000000000000000000
(.stop 127 t34860 t34886)
(.stop 127 t34858 t34886))))
(.right false 562500000000000000000000000
(.right true 562988281250000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34773 t34919)
(.stop 127 t34772 t34919))
(.stop 191 t34758 t34920))
(.left true 318750000000000000000000000
(.stop 127 t34773 t34896)
(.right true 562988281250000000000000000
(.stop 127 t34772 t34921)
(.stop 127 t34772 t34922))))))))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t34767 t34888)
(.stop 95 t34769 t34888))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t34767 t34889)
(.stop 95 t34767 t34899))
(.right true 503828125000000000000000000
(.stop 95 t34769 t34889)
(.stop 95 t34769 t34899))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t34766 t34888)
(.right true 503828125000000000000000000
(.stop 127 t34766 t34889)
(.right false 687500000000000000000000000
(.stop 95 t34766 t34890)
(.stop 95 t34766 t34891))))
(.right true 412812500000000000000000000
(.stop 95 t34768 t34888)
(.right true 503828125000000000000000000
(.stop 127 t34768 t34889)
(.right false 687500000000000000000000000
(.stop 95 t34768 t34890)
(.stop 95 t34768 t34891))))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 191 t34771 t34888)
(.right false 687500000000000000000000000
(.stop 127 t34770 t34897)
(.stop 127 t34770 t34898)))
(.left true 318750000000000000000000000
(.stop 191 t34773 t34888)
(.right false 687500000000000000000000000
(.stop 127 t34772 t34897)
(.stop 127 t34772 t34898))))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t34771 t34892)
(.stop 127 t34771 t34893))
(.right false 687500000000000000000000000
(.stop 159 t34770 t34892)
(.stop 159 t34770 t34893)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34771 t34890)
(.stop 159 t34770 t34890))
(.left true 318750000000000000000000000
(.stop 127 t34771 t34891)
(.stop 127 t34770 t34891))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t34773 t34892)
(.stop 127 t34773 t34893))
(.right false 687500000000000000000000000
(.stop 191 t34772 t34892)
(.stop 159 t34772 t34893)))
(.right false 687500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34773 t34890)
(.stop 191 t34772 t34890))
(.left true 318750000000000000000000000
(.stop 127 t34773 t34891)
(.stop 159 t34772 t34891)))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34739 t34900)
(.right false 562500000000000000000000000
(.stop 63 t34738 t34906)
(.stop 63 t34738 t34907)))
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t34741 t34906)
(.stop 63 t34741 t34907))
(.right false 562500000000000000000000000
(.stop 63 t34740 t34906)
(.stop 95 t34740 t34907))))
(.left false 625000000000000000000000000
(.stop 63 t34737 t34901)
(.stop 63 t34830 t34901)))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t34739 t34903)
(.stop 127 t34739 t34904))
(.left true 148750000000000000000000000
(.stop 95 t34785 t34902)
(.right false 687500000000000000000000000
(.stop 63 t34784 t34903)
(.stop 95 t34784 t34904))))
(.left false 625000000000000000000000000
(.stop 63 t34739 t34905)
(.stop 63 t34741 t34905)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t34738 t34903)
(.stop 95 t34738 t34904))
(.stop 63 t34738 t34905))
(.right true 795078125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t34740 t34903)
(.stop 127 t34740 t34904))
(.stop 95 t34740 t34905)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t34833 t34911)
(.stop 31 t34833 t34912))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t34737 t34913)
(.stop 47 t34830 t34913))
(.stop 31 t34833 t34914))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t34755 t34906)
(.stop 95 t34755 t34907))
(.right false 562500000000000000000000000
(.stop 95 t34754 t34906)
(.stop 95 t34754 t34907)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34769 t34900)
(.stop 95 t34768 t34900))
(.right false 562500000000000000000000000
(.stop 127 t34758 t34906)
(.right true 708613281250000000000000000
(.stop 95 t34758 t34925)
(.stop 63 t34758 t34926)))))
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 47 t34755 t34901)
(.stop 63 t34754 t34901))
(.left true 255000000000000000000000000
(.stop 63 t34761 t34901)
(.stop 63 t34758 t34901))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34767 t34902)
(.right false 687500000000000000000000000
(.stop 63 t34766 t34903)
(.stop 95 t34766 t34904)))
(.left true 148750000000000000000000000
(.stop 95 t34769 t34902)
(.right false 687500000000000000000000000
(.stop 63 t34768 t34903)
(.stop 95 t34768 t34904))))
(.left false 875000000000000000000000000
(.stop 95 t34755 t34905)
(.stop 95 t34761 t34905)))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t34754 t34903)
(.right true 708613281250000000000000000
(.stop 95 t34754 t34927)
(.stop 63 t34754 t34928)))
(.right false 687500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34758 t34929)
(.stop 63 t34758 t34930))
(.right true 708613281250000000000000000
(.stop 95 t34758 t34927)
(.stop 95 t34758 t34928))))
(.left false 875000000000000000000000000
(.stop 95 t34754 t34905)
(.stop 95 t34758 t34905)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t34846 t34911)
(.stop 31 t34846 t34912))
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t34842 t34913)
(.stop 47 t34845 t34913))
(.stop 47 t34846 t34914)))))))
(.left false 500000000000000000000000000
(.right true 631250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34685 t34931)
(.stop 95 t34685 t34932))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34685 t34933)
(.left false 62500000000000000000000000
(.stop 63 t34721 t34934)
(.stop 95 t34723 t34934)))
(.right false 812500000000000000000000000
(.stop 95 t34685 t34935)
(.left false 62500000000000000000000000
(.stop 95 t34721 t34936)
(.stop 95 t34723 t34936)))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34705 t34931)
(.stop 95 t34705 t34932))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34720 t34931)
(.stop 95 t34720 t34932))
(.right false 812500000000000000000000000
(.stop 95 t34719 t34931)
(.stop 95 t34719 t34932))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34705 t34933)
(.left true 255000000000000000000000000
(.stop 95 t34938 t34934)
(.stop 95 t34937 t34934)))
(.right false 812500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34720 t34933)
(.stop 95 t34719 t34933))
(.left true 255000000000000000000000000
(.stop 95 t34720 t34934)
(.stop 95 t34719 t34934))))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t34705 t34935)
(.left true 255000000000000000000000000
(.stop 95 t34720 t34935)
(.stop 95 t34719 t34935)))
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t34705 t34939)
(.stop 95 t34705 t34940))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t34720 t34939)
(.stop 95 t34720 t34940))
(.right true 562988281250000000000000000
(.stop 95 t34719 t34939)
(.stop 95 t34719 t34940))))))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t34721 t34941)
(.stop 95 t34723 t34941))
(.left false 62500000000000000000000000
(.stop 95 t34721 t34942)
(.stop 95 t34723 t34942)))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t34721 t34943)
(.right true 453769531250000000000000000
(.stop 95 t34723 t34944)
(.right false 906250000000000000000000000
(.stop 95 t34723 t34945)
(.stop 95 t34723 t34946))))
(.left false 62500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t34721 t34947)
(.right false 968750000000000000000000000
(.stop 95 t34721 t34948)
(.stop 95 t34721 t34949)))
(.right true 453769531250000000000000000
(.stop 95 t34723 t34947)
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34951 t34948)
(.stop 95 t34950 t34948))
(.left true 255000000000000000000000000
(.stop 95 t34951 t34949)
(.stop 95 t34950 t34949))))))
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t34721 t34952)
(.stop 95 t34721 t34953))
(.right true 562988281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t34723 t34954)
(.stop 95 t34723 t34955))
(.right false 906250000000000000000000000
(.stop 95 t34723 t34956)
(.stop 95 t34723 t34957))))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34721 t34958)
(.left false 31250000000000000000000000
(.stop 95 t34959 t34960)
(.right true 532270507812500000000000000
(.stop 95 t34961 t34962)
(.stop 95 t34961 t34963))))
(.right false 968750000000000000000000000
(.stop 95 t34721 t34964)
(.left false 31250000000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t34959 t34965)
(.stop 95 t34959 t34966))
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t34961 t34967)
(.left true 255000000000000000000000000
(.stop 95 t34970 t34969)
(.stop 95 t34968 t34969)))
(.right false 984375000000000000000000000
(.stop 95 t34961 t34971)
(.left true 255000000000000000000000000
(.stop 95 t34970 t34972)
(.stop 95 t34968 t34972)))))))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34951 t34958)
(.left false 93750000000000000000000000
(.stop 95 t34973 t34958)
(.stop 95 t34974 t34958)))
(.left true 255000000000000000000000000
(.left false 93750000000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t34975 t34962)
(.stop 95 t34975 t34963))
(.left true 148750000000000000000000000
(.stop 95 t34977 t34960)
(.stop 95 t34976 t34960)))
(.left false 93750000000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t34973 t34962)
(.stop 95 t34973 t34963))
(.right true 532270507812500000000000000
(.stop 95 t34974 t34962)
(.stop 127 t34974 t34963)))))
(.right false 968750000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34951 t34964)
(.left false 93750000000000000000000000
(.stop 95 t34973 t34964)
(.stop 95 t34974 t34964)))
(.left true 255000000000000000000000000
(.right true 595981445312500000000000000
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t34975 t34967)
(.stop 95 t34975 t34969))
(.left true 148750000000000000000000000
(.stop 95 t34977 t34965)
(.stop 95 t34976 t34965)))
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t34975 t34971)
(.stop 95 t34975 t34972))
(.left true 148750000000000000000000000
(.stop 95 t34977 t34966)
(.stop 95 t34976 t34966))))
(.left false 93750000000000000000000000
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t34973 t34967)
(.stop 95 t34973 t34969))
(.right false 984375000000000000000000000
(.stop 95 t34973 t34971)
(.stop 95 t34973 t34972)))
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t34974 t34967)
(.stop 127 t34974 t34969))
(.right false 984375000000000000000000000
(.stop 95 t34974 t34971)
(.stop 127 t34974 t34972)))))))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34938 t34941)
(.stop 95 t34937 t34941))
(.left true 255000000000000000000000000
(.stop 95 t34938 t34942)
(.stop 95 t34937 t34942)))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34720 t34941)
(.stop 95 t34720 t34942))
(.right false 937500000000000000000000000
(.stop 95 t34719 t34941)
(.stop 95 t34719 t34942))))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34980 t34943)
(.stop 95 t34979 t34943))
(.right true 453769531250000000000000000
(.stop 95 t34937 t34944)
(.stop 95 t34937 t34978)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t34980 t34947)
(.stop 95 t34980 t34983))
(.right true 453769531250000000000000000
(.stop 95 t34979 t34947)
(.right false 968750000000000000000000000
(.stop 95 t34979 t34948)
(.stop 95 t34979 t34949))))
(.right true 453769531250000000000000000
(.stop 95 t34937 t34947)
(.right false 968750000000000000000000000
(.stop 95 t34937 t34948)
(.left false 156250000000000000000000000
(.stop 95 t34981 t34949)
(.stop 95 t34982 t34949))))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34985 t34943)
(.stop 95 t34984 t34943))
(.right true 453769531250000000000000000
(.stop 95 t34719 t34944)
(.stop 127 t34719 t34978)))
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t34985 t34947)
(.stop 95 t34985 t34983))
(.right true 453769531250000000000000000
(.stop 95 t34984 t34947)
(.stop 127 t34984 t34983)))
(.left false 218750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t34986 t34947)
(.right false 968750000000000000000000000
(.stop 95 t34986 t34948)
(.stop 95 t34986 t34949)))
(.right true 453769531250000000000000000
(.stop 95 t34987 t34947)
(.stop 127 t34987 t34983))))))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 562988281250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34980 t34952)
(.stop 95 t34979 t34952))
(.right false 906250000000000000000000000
(.stop 95 t34937 t34954)
(.stop 95 t34937 t34955)))
(.left true 255000000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t34938 t34956)
(.stop 95 t34938 t34957))
(.right false 906250000000000000000000000
(.stop 95 t34937 t34956)
(.stop 95 t34937 t34957))))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34985 t34952)
(.stop 95 t34984 t34952))
(.left true 148750000000000000000000000
(.stop 95 t34985 t34953)
(.stop 95 t34984 t34953)))
(.right true 562988281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t34719 t34954)
(.stop 95 t34719 t34955))
(.right false 906250000000000000000000000
(.stop 95 t34719 t34956)
(.stop 95 t34719 t34957)))))
(.left false 187500000000000000000000000
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34980 t34958)
(.right true 532270507812500000000000000
(.stop 95 t34980 t34962)
(.stop 95 t34980 t34963)))
(.right false 968750000000000000000000000
(.stop 95 t34979 t34958)
(.left false 156250000000000000000000000
(.stop 127 t34990 t34960)
(.stop 95 t34991 t34960))))
(.right false 968750000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34980 t34964)
(.stop 95 t34979 t34964))
(.left true 148750000000000000000000000
(.right true 595981445312500000000000000
(.left true 79687500000000000000000000
(.stop 95 t34993 t34965)
(.stop 95 t34992 t34965))
(.left true 79687500000000000000000000
(.stop 95 t34993 t34966)
(.stop 95 t34992 t34966)))
(.right true 595981445312500000000000000
(.left false 156250000000000000000000000
(.stop 95 t34990 t34965)
(.stop 95 t34991 t34965))
(.left false 156250000000000000000000000
(.stop 95 t34990 t34966)
(.stop 95 t34991 t34966))))))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34981 t34958)
(.stop 95 t34982 t34958))
(.left false 156250000000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t34981 t34962)
(.right false 984375000000000000000000000
(.stop 95 t34981 t34988)
(.stop 95 t34981 t34989)))
(.right true 532270507812500000000000000
(.stop 95 t34982 t34962)
(.stop 127 t34982 t34963))))
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34981 t34964)
(.stop 95 t34982 t34964))
(.left false 156250000000000000000000000
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t34981 t34967)
(.stop 127 t34981 t34969))
(.right false 984375000000000000000000000
(.stop 95 t34981 t34971)
(.stop 127 t34981 t34972)))
(.right true 595981445312500000000000000
(.stop 127 t34982 t34965)
(.stop 127 t34982 t34966))))))
(.left true 255000000000000000000000000
(.right true 562988281250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34985 t34958)
(.left true 79687500000000000000000000
(.stop 95 t34998 t34960)
(.stop 95 t34997 t34960)))
(.right false 968750000000000000000000000
(.stop 95 t34984 t34958)
(.left false 218750000000000000000000000
(.stop 95 t34995 t34960)
(.stop 95 t34996 t34960))))
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34985 t34964)
(.right true 595981445312500000000000000
(.left true 79687500000000000000000000
(.stop 95 t34998 t34965)
(.stop 95 t34997 t34965))
(.left true 79687500000000000000000000
(.stop 95 t34998 t34966)
(.stop 95 t34997 t34966))))
(.right false 968750000000000000000000000
(.stop 95 t34984 t34964)
(.right true 595981445312500000000000000
(.left false 218750000000000000000000000
(.stop 95 t34995 t34965)
(.stop 95 t34996 t34965))
(.left false 218750000000000000000000000
(.stop 95 t34995 t34966)
(.stop 95 t34996 t34966))))))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t34986 t34958)
(.stop 95 t34987 t34958))
(.left false 218750000000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t34986 t34962)
(.stop 127 t34986 t34963))
(.stop 127 t34987 t34960)))
(.right false 968750000000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t34986 t34964)
(.stop 95 t34987 t34964))
(.left false 218750000000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t34986 t34965)
(.stop 95 t34986 t34966))
(.stop 127 t34987 t34994)))))))))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34710 t34999)
(.left false 312500000000000000000000000
(.stop 95 t34727 t34999)
(.stop 95 t34728 t34999)))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34710 t34933)
(.stop 95 t34710 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34709 t34933)
(.left false 312500000000000000000000000
(.stop 95 t34727 t34934)
(.stop 95 t34728 t34934))))
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34710 t34935)
(.stop 127 t34709 t34935))
(.left true 148750000000000000000000000
(.stop 95 t34710 t34936)
(.left false 312500000000000000000000000
(.stop 95 t34727 t34936)
(.stop 95 t34728 t34936))))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34707 t34931)
(.stop 95 t34707 t34932))
(.right false 812500000000000000000000000
(.stop 95 t34708 t34931)
(.stop 127 t34708 t34932)))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34707 t34933)
(.stop 127 t34707 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34707 t34935)
(.right true 562988281250000000000000000
(.stop 95 t34707 t34939)
(.stop 95 t34707 t34940))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34708 t34933)
(.stop 127 t34708 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34708 t34935)
(.right true 562988281250000000000000000
(.stop 95 t34708 t34939)
(.stop 95 t34708 t34940)))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34710 t34941)
(.stop 95 t34710 t34942))
(.left false 312500000000000000000000000
(.stop 159 t34727 t35006)
(.stop 127 t34728 t35006)))
(.right true 503828125000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35007 t34943)
(.stop 95 t35008 t34943))
(.left false 312500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35007 t34947)
(.stop 95 t35007 t34983))
(.left true 79687500000000000000000000
(.stop 95 t35010 t35002)
(.stop 95 t35009 t35002))))
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34727 t34943)
(.stop 95 t34728 t34943))
(.left false 312500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t34727 t34947)
(.stop 95 t34727 t34983))
(.stop 127 t34728 t35002))))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 562988281250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35007 t34952)
(.stop 95 t35008 t34952))
(.left false 312500000000000000000000000
(.stop 95 t35007 t34953)
(.stop 95 t35008 t34953)))
(.left false 312500000000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t34727 t34952)
(.stop 95 t34727 t34953))
(.right true 562988281250000000000000000
(.stop 95 t34728 t34952)
(.stop 95 t34728 t34953))))
(.left true 148750000000000000000000000
(.right true 562988281250000000000000000
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35007 t34958)
(.left true 79687500000000000000000000
(.stop 95 t35012 t34960)
(.stop 95 t35011 t34960)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35010 t34958)
(.stop 95 t35010 t34960))
(.stop 127 t35009 t35005)))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35007 t34964)
(.left true 79687500000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35012 t34965)
(.stop 95 t35012 t34966))
(.stop 127 t35011 t34994)))
(.right false 968750000000000000000000000
(.stop 95 t35008 t34964)
(.left true 79687500000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35010 t34965)
(.stop 95 t35010 t34966))
(.stop 95 t35009 t34994)))))
(.left false 312500000000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34727 t34958)
(.stop 127 t34727 t34960))
(.right false 968750000000000000000000000
(.stop 95 t34727 t34964)
(.right true 595981445312500000000000000
(.stop 127 t34727 t34965)
(.stop 127 t34727 t34966))))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34728 t34958)
(.stop 127 t34728 t34960))
(.right false 968750000000000000000000000
(.stop 95 t34728 t34964)
(.stop 127 t34728 t34994))))))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34707 t34941)
(.stop 127 t34707 t34942))
(.right false 937500000000000000000000000
(.stop 127 t34708 t34941)
(.stop 127 t34708 t34942)))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t34707 t34944)
(.stop 127 t34707 t34978))
(.left false 281250000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35000 t34947)
(.stop 127 t35000 t34983))
(.stop 159 t35001 t35002)))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 159 t34707 t34952)
(.stop 159 t34707 t34953))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 127 t34707 t34958)
(.left false 281250000000000000000000000
(.stop 95 t35000 t34960)
(.stop 95 t35001 t34960)))
(.right false 968750000000000000000000000
(.stop 127 t34707 t34964)
(.left false 281250000000000000000000000
(.stop 95 t35000 t34994)
(.stop 95 t35001 t34994))))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35004 t34943)
(.stop 127 t35003 t34943))
(.left true 318750000000000000000000000
(.stop 127 t35004 t35002)
(.stop 127 t35003 t35002)))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t34708 t34952)
(.stop 127 t34708 t34953))
(.right true 562988281250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t35004 t35005)
(.stop 127 t35003 t35005))
(.right false 968750000000000000000000000
(.stop 127 t34708 t34964)
(.stop 127 t34708 t34994)))))))))
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34716 t34999)
(.right false 812500000000000000000000000
(.stop 95 t34715 t34931)
(.stop 95 t34715 t34932)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34716 t34933)
(.stop 95 t34716 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34716 t34935)
(.stop 95 t34716 t34936)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34715 t34933)
(.stop 159 t34715 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34715 t34935)
(.left false 437500000000000000000000000
(.stop 95 t35015 t34936)
(.stop 95 t35016 t34936))))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34711 t34931)
(.stop 127 t34711 t34932))
(.left true 318750000000000000000000000
(.stop 127 t35014 t34999)
(.stop 127 t35013 t34999)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34711 t34933)
(.stop 127 t34711 t34934))
(.right false 812500000000000000000000000
(.stop 127 t34712 t34933)
(.stop 127 t34712 t34934)))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t34711 t34935)
(.stop 127 t34712 t34935))
(.left false 437500000000000000000000000
(.stop 127 t34711 t34936)
(.stop 127 t34712 t34936))))))
(.left true 255000000000000000000000000
(.right true 412812500000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34716 t34941)
(.stop 95 t34716 t34942))
(.right false 937500000000000000000000000
(.stop 95 t34715 t34941)
(.stop 127 t34715 t34942)))
(.left true 148750000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35023 t34943)
(.stop 95 t35022 t34943))
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35023 t34947)
(.stop 95 t35023 t34983))
(.left false 437500000000000000000000000
(.stop 95 t35024 t35002)
(.stop 95 t35025 t35002))))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35023 t34952)
(.stop 95 t35022 t34952))
(.left true 79687500000000000000000000
(.stop 95 t35023 t34953)
(.stop 95 t35022 t34953)))
(.right true 562988281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35023 t34958)
(.left false 437500000000000000000000000
(.stop 95 t35026 t34960)
(.stop 95 t35027 t34960)))
(.left false 437500000000000000000000000
(.stop 95 t35024 t35005)
(.stop 95 t35025 t35005)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35023 t34964)
(.left false 437500000000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35026 t34965)
(.stop 127 t35026 t34966))
(.right true 595981445312500000000000000
(.stop 95 t35027 t34965)
(.left true 41171875000000000000000000
(.stop 95 t35029 t34966)
(.stop 95 t35028 t34966)))))
(.left false 437500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35024 t34964)
(.stop 95 t35024 t34994))
(.right false 968750000000000000000000000
(.stop 95 t35025 t34964)
(.stop 95 t35025 t34994)))))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35015 t34943)
(.stop 95 t35016 t34943))
(.left false 437500000000000000000000000
(.stop 127 t35015 t35002)
(.stop 127 t35016 t35002)))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t35015 t35019)
(.stop 127 t35016 t35019))
(.left false 437500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t35015 t35005)
(.right false 968750000000000000000000000
(.stop 95 t35015 t34964)
(.stop 95 t35015 t34994)))
(.right true 562988281250000000000000000
(.stop 127 t35016 t35005)
(.stop 127 t35016 t35020)))))))
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34711 t34941)
(.stop 127 t34711 t34942))
(.left true 318750000000000000000000000
(.stop 127 t35014 t35006)
(.stop 127 t35013 t35006)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t34711 t34943)
(.left true 318750000000000000000000000
(.stop 127 t35018 t35002)
(.stop 127 t35017 t35002)))
(.right false 937500000000000000000000000
(.stop 191 t34712 t34943)
(.left true 318750000000000000000000000
(.stop 127 t35014 t35002)
(.stop 127 t35013 t35002))))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t34711 t34952)
(.stop 127 t34711 t34953))
(.left true 318750000000000000000000000
(.stop 127 t35014 t35019)
(.stop 127 t35013 t35019)))
(.left false 437500000000000000000000000
(.right true 562988281250000000000000000
(.stop 191 t34711 t35005)
(.stop 159 t34711 t35020))
(.left true 318750000000000000000000000
(.stop 127 t35014 t35021)
(.stop 127 t35013 t35021))))))))))
(.right true 995312500000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t34685 t35030)
(.right true 708613281250000000000000000
(.stop 95 t34685 t35031)
(.stop 63 t34685 t35032)))
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t34705 t35030)
(.stop 95 t34706 t35030))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34705 t35031)
(.stop 63 t34705 t35032))
(.right true 708613281250000000000000000
(.stop 95 t34706 t35031)
(.stop 63 t34706 t35032)))))
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t34685 t35033)
(.stop 63 t34685 t35034))
(.right false 812500000000000000000000000
(.stop 47 t34687 t35033)
(.stop 63 t34687 t35034))))
(.right true 795078125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t34721 t35035)
(.right false 906250000000000000000000000
(.stop 63 t34723 t35036)
(.stop 95 t34723 t35037)))
(.left false 62500000000000000000000000
(.stop 63 t34721 t35038)
(.stop 63 t34723 t35038)))
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34721 t35039)
(.right true 668793945312500000000000000
(.left false 31250000000000000000000000
(.stop 95 t34959 t35040)
(.right false 984375000000000000000000000
(.stop 95 t34961 t35041)
(.stop 95 t34961 t35042)))
(.left false 31250000000000000000000000
(.stop 95 t34959 t35043)
(.stop 95 t34961 t35043))))
(.right false 968750000000000000000000000
(.right true 668793945312500000000000000
(.stop 127 t34723 t35044)
(.stop 95 t34723 t35045))
(.right true 668793945312500000000000000
(.left true 255000000000000000000000000
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t34975 t35041)
(.stop 95 t34975 t35042))
(.left true 148750000000000000000000000
(.stop 95 t34977 t35040)
(.stop 95 t34976 t35040)))
(.left false 93750000000000000000000000
(.right false 984375000000000000000000000
(.stop 95 t34973 t35041)
(.stop 95 t34973 t35042))
(.right false 984375000000000000000000000
(.stop 95 t34974 t35041)
(.stop 95 t34974 t35042))))
(.left true 255000000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t34975 t35043)
(.stop 95 t35046 t35043))
(.left false 93750000000000000000000000
(.stop 95 t34973 t35043)
(.stop 95 t34974 t35043))))))
(.left false 62500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34721 t35047)
(.right true 750708007812500000000000000
(.stop 95 t34721 t35048)
(.stop 63 t34721 t35049)))
(.right false 968750000000000000000000000
(.stop 95 t34723 t35047)
(.right true 750708007812500000000000000
(.stop 127 t34723 t35048)
(.stop 95 t34723 t35049))))))
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.right false 906250000000000000000000000
(.stop 63 t34938 t35036)
(.stop 95 t34938 t35037))
(.stop 95 t34937 t35035))
(.stop 95 t34705 t35038))
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34985 t35035)
(.stop 95 t34984 t35035))
(.stop 95 t34719 t35035))
(.left true 255000000000000000000000000
(.stop 95 t34720 t35038)
(.stop 95 t34719 t35038))))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.left true 148750000000000000000000000
(.stop 95 t34980 t35039)
(.stop 95 t34979 t35039))
(.left true 148750000000000000000000000
(.right true 668793945312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t34980 t35041)
(.stop 95 t34980 t35042))
(.stop 95 t34980 t35043))
(.right true 668793945312500000000000000
(.left false 156250000000000000000000000
(.stop 95 t34990 t35040)
(.stop 95 t34991 t35040))
(.stop 95 t34979 t35043))))
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t34981 t35039)
(.stop 95 t34982 t35039))
(.left false 156250000000000000000000000
(.right true 668793945312500000000000000
(.stop 127 t34981 t35040)
(.stop 95 t34981 t35043))
(.right true 668793945312500000000000000
(.stop 95 t34982 t35040)
(.stop 95 t34982 t35043)))))
(.right false 968750000000000000000000000
(.stop 95 t34705 t35047)
(.left true 255000000000000000000000000
(.right true 750708007812500000000000000
(.left true 148750000000000000000000000
(.stop 95 t34980 t35048)
(.stop 95 t34979 t35048))
(.stop 95 t34938 t35049))
(.stop 95 t34937 t35050))))
(.right true 708613281250000000000000000
(.left true 255000000000000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34985 t35039)
(.right true 668793945312500000000000000
(.left true 79687500000000000000000000
(.stop 95 t34998 t35040)
(.stop 95 t34997 t35040))
(.left true 79687500000000000000000000
(.stop 95 t34998 t35043)
(.stop 95 t34997 t35043))))
(.right false 968750000000000000000000000
(.stop 95 t34984 t35039)
(.right true 668793945312500000000000000
(.stop 159 t34984 t35040)
(.stop 95 t34984 t35043))))
(.right false 968750000000000000000000000
(.stop 127 t34719 t35039)
(.left false 218750000000000000000000000
(.stop 127 t34986 t35051)
(.stop 95 t34987 t35051))))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34720 t35047)
(.left true 148750000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t34985 t35048)
(.stop 95 t34985 t35049))
(.stop 95 t34984 t35050)))
(.right false 968750000000000000000000000
(.stop 95 t34719 t35047)
(.stop 95 t34719 t35050)))))))
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t34685 t35052)
(.stop 47 t34685 t35053))
(.right true 890644531250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t34721 t35054)
(.stop 95 t34723 t35054))
(.stop 63 t34685 t35055)))
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t34687 t35052)
(.stop 63 t34687 t35053))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t34705 t35056)
(.stop 95 t34705 t35057))
(.left true 255000000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t34720 t35056)
(.stop 95 t34720 t35057))
(.stop 95 t34719 t35054)))
(.stop 95 t34687 t35055))))))
(.right false 875000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34710 t35030)
(.stop 95 t34709 t35030))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 63 t34710 t35031)
(.stop 63 t34710 t35032))
(.right true 708613281250000000000000000
(.stop 95 t34709 t35031)
(.stop 63 t34709 t35032))))
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34707 t35030)
(.stop 95 t34708 t35030))
(.left false 312500000000000000000000000
(.stop 127 t34707 t35058)
(.stop 127 t34708 t35058))))
(.right false 812500000000000000000000000
(.stop 63 t34690 t35033)
(.left true 255000000000000000000000000
(.stop 63 t34697 t35034)
(.stop 63 t34696 t35034))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34716 t35030)
(.stop 95 t34715 t35030))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34716 t35031)
(.stop 63 t34716 t35032))
(.right true 708613281250000000000000000
(.stop 95 t34715 t35031)
(.stop 95 t34715 t35032))))
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t34711 t35030)
(.stop 95 t34712 t35030))
(.left false 437500000000000000000000000
(.stop 127 t34711 t35058)
(.stop 127 t34712 t35058))))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t34695 t35033)
(.stop 95 t34695 t35034))
(.right false 812500000000000000000000000
(.stop 63 t34693 t35033)
(.stop 95 t34693 t35034)))))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35007 t35035)
(.stop 95 t35008 t35035))
(.stop 95 t34710 t35038))
(.right true 708613281250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34727 t35035)
(.stop 95 t34728 t35035))
(.stop 127 t34709 t35038)))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35007 t35039)
(.left true 79687500000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t35012 t35040)
(.stop 95 t35012 t35043))
(.right true 668793945312500000000000000
(.stop 95 t35011 t35040)
(.stop 95 t35011 t35043))))
(.right false 968750000000000000000000000
(.stop 127 t35008 t35039)
(.left true 79687500000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t35010 t35040)
(.stop 95 t35010 t35043))
(.stop 95 t35009 t35051))))
(.right false 968750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35007 t35047)
(.stop 95 t35008 t35047))
(.left false 312500000000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t35007 t35048)
(.stop 95 t35007 t35049))
(.right true 750708007812500000000000000
(.stop 95 t35008 t35048)
(.stop 95 t35008 t35049)))))
(.right true 708613281250000000000000000
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34727 t35039)
(.right true 668793945312500000000000000
(.stop 95 t34727 t35040)
(.stop 95 t34727 t35043)))
(.right false 968750000000000000000000000
(.stop 95 t34728 t35039)
(.stop 127 t34728 t35051)))
(.left false 312500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34727 t35047)
(.stop 95 t34727 t35050))
(.stop 127 t34728 t35059)))))
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34707 t35035)
(.stop 95 t34707 t35038))
(.right true 708613281250000000000000000
(.stop 95 t34708 t35035)
(.stop 95 t34708 t35038)))
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34707 t35039)
(.stop 191 t34707 t35051))
(.stop 127 t34707 t35059))
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34708 t35039)
(.stop 127 t34708 t35051))
(.stop 95 t34708 t35059)))))
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t34697 t35052)
(.stop 63 t34697 t35053))
(.right true 890644531250000000000000000
(.stop 95 t34696 t35052)
(.stop 63 t34696 t35053)))
(.left true 255000000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.right false 968750000000000000000000000
(.stop 63 t34710 t35056)
(.stop 95 t34710 t35057))
(.stop 127 t34709 t35054))
(.stop 95 t34697 t35055))
(.right true 890644531250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t34707 t35054)
(.stop 95 t34708 t35054))
(.stop 63 t34696 t35055)))))
(.right true 795078125000000000000000000
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35023 t35035)
(.stop 95 t35022 t35035))
(.stop 95 t34716 t35038))
(.right true 708613281250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35015 t35035)
(.stop 95 t35016 t35035))
(.stop 95 t34715 t35038)))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35023 t35039)
(.right true 668793945312500000000000000
(.left false 437500000000000000000000000
(.stop 127 t35026 t35040)
(.left true 41171875000000000000000000
(.stop 95 t35029 t35040)
(.stop 95 t35028 t35040)))
(.left false 437500000000000000000000000
(.stop 95 t35026 t35043)
(.stop 95 t35027 t35043))))
(.right false 968750000000000000000000000
(.stop 95 t35022 t35039)
(.left false 437500000000000000000000000
(.stop 95 t35024 t35051)
(.stop 95 t35025 t35051))))
(.right false 968750000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35023 t35047)
(.stop 95 t35022 t35047))
(.left true 79687500000000000000000000
(.right true 750708007812500000000000000
(.stop 95 t35023 t35048)
(.stop 95 t35023 t35049))
(.stop 95 t35022 t35050))))
(.right true 708613281250000000000000000
(.left false 437500000000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35015 t35039)
(.stop 95 t35015 t35051))
(.stop 127 t35016 t35060))
(.left false 437500000000000000000000000
(.stop 95 t35015 t35059)
(.stop 95 t35016 t35059)))))
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34711 t35035)
(.stop 95 t34711 t35038))
(.right true 708613281250000000000000000
(.stop 95 t34712 t35035)
(.stop 95 t34712 t35038)))
(.left false 437500000000000000000000000
(.right true 708613281250000000000000000
(.stop 127 t34711 t35060)
(.stop 95 t34711 t35059))
(.right true 708613281250000000000000000
(.stop 127 t34712 t35060)
(.stop 95 t34712 t35059)))))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34716 t35052)
(.stop 63 t34715 t35052))
(.stop 63 t34695 t35053))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34716 t35056)
(.stop 95 t34716 t35057))
(.stop 63 t34716 t35055))
(.right true 890644531250000000000000000
(.stop 95 t34715 t35054)
(.stop 63 t34715 t35055))))
(.right false 937500000000000000000000000
(.stop 127 t34693 t35061)
(.right true 890644531250000000000000000
(.stop 95 t34693 t35054)
(.stop 63 t34693 t35055))))))))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t34682 t35062)
(.stop 47 t34682 t35063))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t34690 t35062)
(.stop 95 t34691 t35062))
(.stop 47 t34797 t35063)))
(.left false 250000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t34682 t35064)
(.left false 125000000000000000000000000
(.stop 63 t34685 t35065)
(.stop 63 t34687 t35065)))
(.stop 47 t34682 t35066))
(.right true 1231953125000000000000000000
(.left false 375000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t34690 t35064)
(.right true 1109082031250000000000000000
(.stop 63 t34690 t35067)
(.stop 47 t34690 t35068)))
(.right false 937500000000000000000000000
(.stop 63 t34691 t35064)
(.left true 255000000000000000000000000
(.stop 95 t34695 t35065)
(.stop 63 t34693 t35065))))
(.right false 937500000000000000000000000
(.stop 47 t34797 t35069)
(.stop 47 t34797 t35070)))))))
(.right true 631250000000000000000000000
(.left false 750000000000000000000000000
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t34783 t34999)
(.stop 95 t34785 t34999))
(.left false 625000000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34783 t34933)
(.stop 95 t34783 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34783 t34935)
(.stop 95 t34783 t34936)))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34785 t34933)
(.stop 95 t34785 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34785 t34935)
(.stop 127 t34785 t34936)))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t34782 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34782 t34933)
(.stop 127 t34782 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34782 t34935)
(.stop 127 t34782 t34936))))
(.right true 412812500000000000000000000
(.stop 127 t34784 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34784 t34933)
(.stop 127 t34784 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34784 t34935)
(.stop 127 t34784 t34936))))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34783 t34941)
(.stop 95 t34783 t34942))
(.right false 937500000000000000000000000
(.stop 95 t34785 t34941)
(.stop 95 t34785 t34942)))
(.left false 625000000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35079 t34943)
(.stop 95 t35078 t34943))
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35079 t34947)
(.stop 95 t35079 t34983))
(.stop 95 t35078 t35002)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35079 t34952)
(.stop 95 t35079 t34953))
(.right true 562988281250000000000000000
(.stop 95 t35078 t34952)
(.stop 95 t35078 t34953)))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35079 t34958)
(.left false 562500000000000000000000000
(.stop 95 t35082 t34960)
(.stop 95 t35083 t34960)))
(.right false 968750000000000000000000000
(.stop 95 t35079 t34964)
(.left false 562500000000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35082 t34965)
(.left true 41171875000000000000000000
(.stop 95 t35085 t34966)
(.stop 95 t35084 t34966)))
(.right true 595981445312500000000000000
(.stop 127 t35083 t34965)
(.left true 41171875000000000000000000
(.stop 95 t35087 t34966)
(.stop 95 t35086 t34966))))))
(.right true 562988281250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35080 t35005)
(.stop 95 t35081 t35005))
(.right false 968750000000000000000000000
(.stop 95 t35078 t34964)
(.stop 95 t35078 t34994))))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35089 t34943)
(.stop 95 t35088 t34943))
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35089 t34947)
(.stop 95 t35089 t34983))
(.stop 95 t35088 t35002)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35089 t34952)
(.stop 95 t35089 t34953))
(.stop 95 t35088 t35019))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35089 t34958)
(.left true 41171875000000000000000000
(.stop 95 t35091 t34960)
(.stop 95 t35090 t34960)))
(.right false 968750000000000000000000000
(.stop 95 t35089 t34964)
(.left true 41171875000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35091 t34965)
(.stop 127 t35091 t34966))
(.stop 95 t35090 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t35088 t35005)
(.stop 127 t35088 t35020)))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34782 t34941)
(.stop 95 t34782 t34942))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35074 t34943)
(.stop 95 t35075 t34943))
(.left false 562500000000000000000000000
(.stop 95 t35074 t35002)
(.stop 95 t35075 t35002)))
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35074 t35019)
(.stop 127 t35075 t35019))
(.left false 562500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t35074 t35005)
(.stop 127 t35074 t35020))
(.right true 562988281250000000000000000
(.stop 95 t35075 t35005)
(.stop 95 t35075 t35020))))))
(.right true 412812500000000000000000000
(.stop 127 t34784 t35006)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34784 t34943)
(.stop 127 t34784 t35002))
(.right false 937500000000000000000000000
(.left true 207187500000000000000000000
(.stop 95 t35077 t35019)
(.stop 95 t35076 t35019))
(.left true 207187500000000000000000000
(.stop 127 t35077 t35021)
(.stop 95 t35076 t35021))))))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35071 t34999)
(.stop 127 t35072 t34999))
(.left false 562500000000000000000000000
(.stop 127 t34923 t34999)
(.stop 127 t34924 t34999)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34777 t34933)
(.stop 159 t34777 t34934))
(.right false 812500000000000000000000000
(.stop 159 t34774 t34933)
(.stop 159 t34774 t34934)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34777 t34935)
(.stop 159 t34774 t34935))
(.left true 318750000000000000000000000
(.stop 159 t34777 t34936)
(.stop 159 t34774 t34936)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34751 t34999)
(.stop 191 t34750 t34999))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34751 t34933)
(.stop 127 t34751 t34934))
(.right false 812500000000000000000000000
(.stop 159 t34750 t34933)
(.stop 127 t34750 t34934)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34751 t34935)
(.stop 127 t34751 t34936))
(.right false 812500000000000000000000000
(.stop 127 t34750 t34935)
(.stop 127 t34750 t34936))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35071 t35006)
(.stop 127 t35072 t35006))
(.left false 562500000000000000000000000
(.stop 127 t34923 t35006)
(.stop 127 t34924 t35006)))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 191 t34777 t34943)
(.stop 255 t34777 t35002))
(.left false 562500000000000000000000000
(.stop 159 t34923 t35073)
(.stop 159 t34924 t35073)))
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35071 t35019)
(.stop 127 t35072 t35019))
(.stop 159 t34774 t35019))
(.left true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35071 t35021)
(.stop 127 t35072 t35021))
(.stop 191 t34774 t35021)))))
(.right true 412812500000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34751 t35006)
(.stop 159 t34750 t35006))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34751 t34943)
(.stop 127 t34751 t35002))
(.right false 937500000000000000000000000
(.stop 127 t34750 t34943)
(.stop 127 t34750 t35002)))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t34751 t35019)
(.stop 159 t34751 t35021))
(.right false 937500000000000000000000000
(.stop 127 t34750 t35019)
(.stop 127 t34750 t35021))))))))
(.left true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t34767 t34999)
(.left true 79687500000000000000000000
(.stop 95 t35093 t34999)
(.stop 95 t35092 t34999)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34767 t34933)
(.stop 95 t34767 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34767 t34935)
(.left true 79687500000000000000000000
(.stop 95 t35095 t34936)
(.stop 95 t35094 t34936))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34769 t34933)
(.left true 79687500000000000000000000
(.stop 95 t35093 t34934)
(.stop 95 t35092 t34934)))
(.right false 812500000000000000000000000
(.stop 95 t34769 t34935)
(.left true 79687500000000000000000000
(.stop 95 t35093 t34936)
(.stop 95 t35092 t34936))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t34766 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34766 t34933)
(.stop 127 t34766 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34766 t34935)
(.stop 127 t34766 t34936))))
(.right true 412812500000000000000000000
(.stop 95 t34768 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34768 t34933)
(.stop 95 t34768 t34934))
(.right false 812500000000000000000000000
(.stop 95 t34768 t34935)
(.stop 127 t34768 t34936))))))
(.left true 148750000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35095 t35006)
(.stop 95 t35094 t35006))
(.left true 79687500000000000000000000
(.stop 95 t35093 t35006)
(.stop 95 t35092 t35006)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35095 t34943)
(.stop 95 t35094 t34943))
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35095 t34947)
(.stop 95 t35095 t34983))
(.stop 95 t35094 t35002)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35095 t34952)
(.stop 95 t35095 t34953))
(.stop 95 t35094 t35019))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35095 t34958)
(.left true 41171875000000000000000000
(.stop 95 t35101 t34960)
(.stop 95 t35100 t34960)))
(.right false 968750000000000000000000000
(.stop 127 t35095 t34964)
(.left true 41171875000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35101 t34965)
(.left false 812500000000000000000000000
(.stop 95 t35102 t34966)
(.stop 95 t35103 t34966)))
(.stop 95 t35100 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t35094 t35005)
(.stop 95 t35094 t35020)))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35093 t34943)
(.stop 95 t35092 t34943))
(.left true 79687500000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35093 t34947)
(.stop 127 t35093 t34983))
(.stop 95 t35092 t35002)))
(.right false 937500000000000000000000000
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.stop 95 t35093 t34952)
(.stop 95 t35093 t34953))
(.stop 95 t35092 t35019))
(.left true 79687500000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35093 t34958)
(.left true 41171875000000000000000000
(.stop 95 t35105 t34960)
(.stop 95 t35104 t34960)))
(.right false 968750000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t35105 t34964)
(.stop 95 t35104 t34964))
(.left true 41171875000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35105 t34965)
(.left false 937500000000000000000000000
(.stop 95 t35106 t34966)
(.stop 95 t35107 t34966)))
(.stop 95 t35104 t34994))))
(.right true 562988281250000000000000000
(.stop 95 t35092 t35005)
(.stop 95 t35092 t35020)))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t34766 t35006)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34766 t34943)
(.stop 127 t34766 t35002))
(.right false 937500000000000000000000000
(.left true 207187500000000000000000000
(.stop 95 t35097 t35019)
(.stop 95 t35096 t35019))
(.left true 207187500000000000000000000
(.stop 95 t35097 t35021)
(.stop 95 t35096 t35021)))))
(.right true 412812500000000000000000000
(.stop 127 t34768 t35006)
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34768 t34943)
(.stop 127 t34768 t35002))
(.right false 937500000000000000000000000
(.stop 127 t34768 t35019)
(.left true 207187500000000000000000000
(.stop 95 t35099 t35021)
(.stop 95 t35098 t35021))))))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34771 t34999)
(.stop 159 t34770 t34999))
(.left true 318750000000000000000000000
(.stop 159 t34773 t34999)
(.stop 159 t34772 t34999)))
(.left false 875000000000000000000000000
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34771 t34933)
(.stop 127 t34771 t34934))
(.right false 812500000000000000000000000
(.stop 127 t34770 t34933)
(.stop 127 t34770 t34934)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34771 t34935)
(.stop 127 t34771 t34936))
(.right false 812500000000000000000000000
(.stop 127 t34770 t34935)
(.stop 127 t34770 t34936))))
(.right true 503828125000000000000000000
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34773 t34933)
(.stop 127 t34773 t34934))
(.right false 812500000000000000000000000
(.stop 127 t34772 t34933)
(.stop 127 t34772 t34934)))
(.left true 318750000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t34773 t34935)
(.stop 127 t34773 t34936))
(.right false 812500000000000000000000000
(.stop 159 t34772 t34935)
(.stop 127 t34772 t34936))))))
(.right true 412812500000000000000000000
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34771 t35006)
(.stop 127 t34770 t35006))
(.left true 318750000000000000000000000
(.stop 127 t34773 t35006)
(.stop 127 t34772 t35006)))
(.left false 875000000000000000000000000
(.left true 318750000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34771 t34943)
(.stop 127 t34771 t35002))
(.right false 937500000000000000000000000
(.stop 127 t34771 t35019)
(.stop 127 t34771 t35021)))
(.right true 503828125000000000000000000
(.stop 191 t34770 t35073)
(.right false 937500000000000000000000000
(.stop 127 t34770 t35019)
(.stop 127 t34770 t35021))))
(.left true 318750000000000000000000000
(.right true 503828125000000000000000000
(.stop 255 t34773 t35073)
(.right false 937500000000000000000000000
(.stop 127 t34773 t35019)
(.stop 127 t34773 t35021)))
(.right true 503828125000000000000000000
(.stop 159 t34772 t35073)
(.right false 937500000000000000000000000
(.stop 127 t34772 t35019)
(.stop 127 t34772 t35021)))))))))
(.left false 750000000000000000000000000
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.left true 148750000000000000000000000
(.stop 63 t34783 t35030)
(.stop 95 t34782 t35030))
(.left true 148750000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34783 t35031)
(.stop 63 t34783 t35032))
(.right true 708613281250000000000000000
(.stop 95 t34782 t35031)
(.stop 95 t34782 t35032))))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t34785 t35030)
(.right true 708613281250000000000000000
(.stop 95 t34785 t35031)
(.stop 63 t34785 t35032)))
(.right false 812500000000000000000000000
(.stop 95 t34784 t35030)
(.stop 127 t34784 t35058))))
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t34739 t35033)
(.left true 148750000000000000000000000
(.stop 63 t34783 t35034)
(.stop 63 t34782 t35034)))
(.right false 812500000000000000000000000
(.stop 63 t34741 t35033)
(.left true 148750000000000000000000000
(.stop 63 t34785 t35034)
(.stop 63 t34784 t35034)))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34738 t35108)
(.stop 95 t34738 t35109))
(.right true 708613281250000000000000000
(.stop 191 t34738 t35031)
(.stop 95 t34738 t35032)))
(.right false 812500000000000000000000000
(.stop 63 t34738 t35033)
(.stop 95 t34738 t35034)))
(.right true 795078125000000000000000000
(.right false 812500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34740 t35108)
(.stop 95 t34740 t35109))
(.left true 318750000000000000000000000
(.stop 127 t34751 t35058)
(.stop 127 t34750 t35058)))
(.right false 812500000000000000000000000
(.stop 63 t34740 t35033)
(.stop 95 t34740 t35034)))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 625000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35079 t35035)
(.stop 95 t35078 t35035))
(.stop 127 t34783 t35038))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35079 t35039)
(.right true 668793945312500000000000000
(.left false 562500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t35085 t35040)
(.stop 95 t35084 t35040))
(.left true 41171875000000000000000000
(.stop 95 t35087 t35040)
(.stop 95 t35086 t35040)))
(.left false 562500000000000000000000000
(.stop 95 t35082 t35043)
(.stop 95 t35083 t35043))))
(.right false 968750000000000000000000000
(.stop 95 t35078 t35039)
(.stop 95 t35078 t35051)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35079 t35047)
(.right true 750708007812500000000000000
(.stop 95 t35079 t35048)
(.stop 95 t35079 t35049)))
(.right false 968750000000000000000000000
(.stop 95 t35078 t35047)
(.stop 95 t35078 t35050)))))
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 127 t34782 t35035)
(.stop 95 t34782 t35038))
(.right true 708613281250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35074 t35060)
(.stop 95 t35075 t35060))
(.left false 562500000000000000000000000
(.stop 95 t35074 t35059)
(.stop 95 t35075 t35059)))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35089 t35035)
(.stop 95 t35088 t35035))
(.left true 79687500000000000000000000
(.stop 95 t35089 t35038)
(.stop 95 t35088 t35038)))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35089 t35039)
(.right true 668793945312500000000000000
(.left false 687500000000000000000000000
(.left true 41171875000000000000000000
(.stop 95 t35113 t35040)
(.stop 95 t35112 t35040))
(.left true 41171875000000000000000000
(.stop 95 t35115 t35040)
(.stop 95 t35114 t35040)))
(.left false 687500000000000000000000000
(.stop 127 t35116 t35043)
(.left true 41171875000000000000000000
(.stop 95 t35115 t35043)
(.stop 95 t35114 t35043)))))
(.right false 968750000000000000000000000
(.stop 95 t35088 t35039)
(.stop 95 t35088 t35051)))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35089 t35047)
(.right true 750708007812500000000000000
(.stop 95 t35089 t35048)
(.stop 95 t35089 t35049)))
(.stop 95 t35088 t35059))))
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34784 t35035)
(.stop 95 t34784 t35038))
(.right true 708613281250000000000000000
(.left true 207187500000000000000000000
(.stop 95 t35077 t35060)
(.stop 95 t35076 t35060))
(.stop 127 t34784 t35059)))))
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t34783 t35052)
(.stop 63 t34783 t35053))
(.stop 95 t34782 t35061))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.right false 968750000000000000000000000
(.stop 95 t34783 t35056)
(.stop 95 t34783 t35057))
(.stop 63 t34783 t35055))
(.right true 890644531250000000000000000
(.stop 95 t34782 t35054)
(.stop 63 t34782 t35055))))
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t34785 t35052)
(.stop 63 t34785 t35053))
(.stop 95 t34784 t35061))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35089 t35054)
(.stop 95 t35088 t35054))
(.stop 63 t34785 t35055))
(.stop 127 t34784 t35117)))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34777 t35035)
(.stop 127 t34774 t35035))
(.stop 127 t34738 t35038))
(.left true 318750000000000000000000000
(.right true 708613281250000000000000000
(.stop 127 t34777 t35060)
(.stop 95 t34777 t35059))
(.right true 708613281250000000000000000
(.stop 127 t34774 t35060)
(.stop 95 t34774 t35059))))
(.right false 937500000000000000000000000
(.stop 95 t34738 t35061)
(.right true 890644531250000000000000000
(.stop 95 t34738 t35054)
(.stop 63 t34738 t35055))))
(.right true 795078125000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 159 t34751 t35110)
(.stop 127 t34750 t35110))
(.left true 318750000000000000000000000
(.stop 191 t34751 t35111)
(.stop 127 t34750 t35111)))
(.right false 937500000000000000000000000
(.stop 95 t34740 t35061)
(.right true 890644531250000000000000000
(.stop 95 t34740 t35054)
(.stop 63 t34740 t35055)))))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t34737 t35118)
(.stop 47 t34737 t35119))
(.left true 255000000000000000000000000
(.stop 63 t34741 t35062)
(.stop 47 t34740 t35062)))
(.stop 47 t34833 t35063))
(.right true 1231953125000000000000000000
(.left false 625000000000000000000000000
(.right false 937500000000000000000000000
(.left true 255000000000000000000000000
(.stop 63 t34739 t35064)
(.stop 47 t34738 t35064))
(.left true 255000000000000000000000000
(.stop 95 t34739 t35065)
(.stop 63 t34738 t35065)))
(.left true 255000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t34741 t35064)
(.right true 1109082031250000000000000000
(.stop 63 t34741 t35067)
(.stop 47 t34741 t35068)))
(.stop 95 t34740 t35120)))
(.right false 937500000000000000000000000
(.stop 47 t34833 t35069)
(.left false 625000000000000000000000000
(.stop 47 t34737 t35070)
(.stop 47 t34830 t35070))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34767 t35030)
(.right true 708613281250000000000000000
(.stop 95 t34767 t35031)
(.stop 95 t34767 t35032)))
(.right false 812500000000000000000000000
(.stop 95 t34766 t35030)
(.stop 127 t34766 t35058)))
(.left true 148750000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34769 t35030)
(.right true 708613281250000000000000000
(.stop 95 t34769 t35031)
(.stop 95 t34769 t35032)))
(.right false 812500000000000000000000000
(.stop 95 t34768 t35030)
(.stop 127 t34768 t35058))))
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t34755 t35033)
(.left true 148750000000000000000000000
(.stop 63 t34767 t35034)
(.stop 63 t34766 t35034)))
(.right false 812500000000000000000000000
(.stop 95 t34761 t35033)
(.left true 148750000000000000000000000
(.stop 95 t34769 t35034)
(.stop 63 t34768 t35034)))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 95 t34771 t35030)
(.stop 127 t34770 t35030))
(.left true 318750000000000000000000000
(.stop 127 t34771 t35058)
(.stop 127 t34770 t35058)))
(.right false 812500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34773 t35030)
(.stop 127 t34772 t35030))
(.left true 318750000000000000000000000
(.stop 127 t34773 t35058)
(.stop 127 t34772 t35058))))
(.left false 875000000000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t34754 t35033)
(.stop 95 t34754 t35034))
(.right false 812500000000000000000000000
(.stop 63 t34758 t35033)
(.stop 95 t34758 t35034)))))
(.left true 255000000000000000000000000
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35095 t35035)
(.stop 95 t35094 t35035))
(.left true 79687500000000000000000000
(.stop 95 t35095 t35038)
(.stop 95 t35094 t35038)))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t35095 t35044)
(.stop 95 t35095 t35045))
(.right true 668793945312500000000000000
(.left true 41171875000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35102 t35040)
(.stop 95 t35103 t35040))
(.stop 95 t35100 t35040))
(.left true 41171875000000000000000000
(.stop 95 t35101 t35043)
(.stop 95 t35100 t35043))))
(.stop 95 t35094 t35060))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35095 t35047)
(.right true 750708007812500000000000000
(.left false 812500000000000000000000000
(.stop 95 t35121 t35048)
(.stop 95 t35122 t35048))
(.stop 95 t35095 t35049)))
(.stop 95 t35094 t35059))))
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34766 t35035)
(.stop 95 t34766 t35038))
(.right true 708613281250000000000000000
(.stop 127 t34766 t35060)
(.stop 95 t34766 t35059))))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35093 t35035)
(.stop 95 t35092 t35035))
(.left true 79687500000000000000000000
(.stop 95 t35093 t35038)
(.stop 95 t35092 t35038)))
(.right true 708613281250000000000000000
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35123 t35039)
(.stop 95 t35124 t35039))
(.left false 937500000000000000000000000
(.right true 668793945312500000000000000
(.left true 41171875000000000000000000
(.stop 95 t35106 t35040)
(.stop 95 t35125 t35040))
(.left true 41171875000000000000000000
(.stop 95 t35106 t35043)
(.stop 95 t35125 t35043)))
(.left true 41171875000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t35107 t35040)
(.stop 95 t35107 t35043))
(.stop 95 t35126 t35051))))
(.stop 95 t35092 t35060))
(.left true 79687500000000000000000000
(.right false 968750000000000000000000000
(.stop 95 t35093 t35047)
(.right true 750708007812500000000000000
(.left false 937500000000000000000000000
(.stop 95 t35123 t35048)
(.stop 95 t35124 t35048))
(.stop 95 t35093 t35049)))
(.stop 95 t35092 t35059))))
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t34768 t35035)
(.stop 95 t34768 t35038))
(.right true 708613281250000000000000000
(.stop 95 t34768 t35060)
(.stop 95 t34768 t35059)))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t34767 t35052)
(.stop 63 t34767 t35053))
(.stop 95 t34766 t35061))
(.left true 148750000000000000000000000
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35095 t35054)
(.stop 63 t35094 t35054))
(.stop 95 t34767 t35055))
(.stop 95 t34766 t35117)))
(.left true 148750000000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t34769 t35052)
(.stop 63 t34769 t35053))
(.right true 890644531250000000000000000
(.left true 79687500000000000000000000
(.stop 95 t35093 t35054)
(.stop 63 t35092 t35054))
(.stop 95 t34769 t35055)))
(.right false 937500000000000000000000000
(.stop 95 t34768 t35061)
(.stop 95 t34768 t35117)))))
(.right true 795078125000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.left true 318750000000000000000000000
(.stop 127 t34771 t35110)
(.stop 127 t34770 t35110))
(.left true 318750000000000000000000000
(.stop 127 t34771 t35111)
(.stop 127 t34770 t35111)))
(.left true 318750000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t34773 t35110)
(.stop 127 t34773 t35111))
(.right false 937500000000000000000000000
(.stop 127 t34772 t35110)
(.stop 95 t34772 t35111))))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t34754 t35061)
(.stop 127 t34754 t35117))
(.right false 937500000000000000000000000
(.stop 95 t34758 t35061)
(.stop 127 t34758 t35117))))))
(.right false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.left false 875000000000000000000000000
(.left true 255000000000000000000000000
(.stop 95 t34755 t35062)
(.stop 47 t34754 t35062))
(.left true 255000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t34761 t35118)
(.stop 63 t34761 t35119))
(.stop 47 t34758 t35062)))
(.left false 875000000000000000000000000
(.stop 47 t34842 t35063)
(.stop 47 t34845 t35063)))
(.right true 1231953125000000000000000000
(.left true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t34755 t35064)
(.left true 148750000000000000000000000
(.stop 63 t34767 t35065)
(.stop 63 t34766 t35065)))
(.right false 937500000000000000000000000
(.stop 95 t34761 t35064)
(.left true 148750000000000000000000000
(.stop 63 t34769 t35065)
(.stop 63 t34768 t35065))))
(.left false 875000000000000000000000000
(.stop 95 t34754 t35120)
(.stop 63 t34758 t35120)))
(.left false 875000000000000000000000000
(.right false 937500000000000000000000000
(.stop 47 t34842 t35069)
(.stop 47 t34842 t35070))
(.right false 937500000000000000000000000
(.stop 47 t34845 t35069)
(.stop 63 t34845 t35070))))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right true 2160312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t34821 t35127)
(.stop 31 t34821 t35128))
(.right false 625000000000000000000000000
(.stop 23 t34821 t35129)
(.stop 23 t34821 t35130)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t34833 t35127)
(.stop 31 t34833 t35128))
(.right false 625000000000000000000000000
(.stop 31 t34846 t35127)
(.stop 31 t34846 t35128)))
(.right false 625000000000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t34833 t35129)
(.stop 23 t34846 t35129))
(.left false 750000000000000000000000000
(.stop 23 t34833 t35130)
(.stop 23 t34846 t35130)))))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34821 t35131)
(.stop 23 t34821 t35132))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t34880 t35133)
(.stop 23 t34880 t35134))
(.right false 625000000000000000000000000
(.stop 15 t34880 t35135)
(.stop 15 t34880 t35136)))))
(.right true 2961250000000000000000000000
(.left false 500000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t34821 t35137)
(.stop 23 t34821 t35138))
(.stop 23 t34821 t35139))
(.right true 2160312500000000000000000000
(.right true 1814453125000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t34682 t35140)
(.stop 31 t34797 t35140))
(.stop 31 t34821 t35141))
(.stop 31 t34821 t35142)))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t34833 t35137)
(.stop 23 t34833 t35138))
(.right true 1814453125000000000000000000
(.stop 31 t34846 t35137)
(.stop 23 t34846 t35138)))
(.left false 750000000000000000000000000
(.stop 23 t34833 t35139)
(.stop 23 t34846 t35139)))
(.right true 2160312500000000000000000000
(.left false 750000000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t34833 t35140)
(.stop 23 t34833 t35141))
(.right true 1814453125000000000000000000
(.stop 63 t34846 t35140)
(.stop 31 t34846 t35141)))
(.left false 750000000000000000000000000
(.stop 31 t34833 t35142)
(.stop 47 t34846 t35142)))))
(.right false 875000000000000000000000000
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 15 t34821 t35143)
(.stop 15 t34821 t35144))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 15 t34833 t35143)
(.stop 15 t34846 t35143))
(.stop 23 t34880 t35144)))
(.left false 500000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t34821 t35145)
(.stop 15 t34821 t35146))
(.right true 3907812500000000000000000000
(.left false 750000000000000000000000000
(.stop 23 t34833 t35145)
(.stop 23 t34846 t35145))
(.right true 4435703125000000000000000000
(.stop 15 t34880 t35147)
(.stop 15 t34880 t35148)))))))))

theorem tree10_ok : Route.test 92 359 61274057879493 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1505000000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35149 t34683)
(.stop 95 t35150 t34683))
(.left false 125000000000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t35149 t34684)
(.left true 412812500000000000000000000
(.stop 63 t35151 t34686)
(.stop 47 t35152 t34686)))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35153 t34684)
(.stop 47 t35154 t34684))
(.left true 412812500000000000000000000
(.stop 95 t35153 t34686)
(.left true 503828125000000000000000000
(.stop 63 t35155 t34686)
(.stop 47 t35156 t34686))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t35157 t34683)
(.left false 125000000000000000000000000
(.stop 47 t35158 t35159)
(.stop 63 t35160 t35159)))
(.right false 250000000000000000000000000
(.stop 31 t35161 t34683)
(.stop 47 t35161 t35159))))
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35162 t34683)
(.stop 95 t35163 t34683))
(.right false 125000000000000000000000000
(.stop 95 t35164 t34692)
(.left true 412812500000000000000000000
(.stop 63 t35165 t34694)
(.left true 503828125000000000000000000
(.stop 63 t35166 t34694)
(.stop 47 t35167 t34694)))))
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35162 t34684)
(.left true 503828125000000000000000000
(.stop 63 t35168 t34684)
(.stop 47 t35169 t34684)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35162 t34689)
(.stop 95 t35162 t34688))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35170 t34686)
(.stop 47 t35171 t34686))
(.right true 255000000000000000000000000
(.stop 63 t35172 t34689)
(.stop 95 t35172 t34688)))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35165 t34699)
(.stop 95 t35165 t34698))
(.left true 503828125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35166 t34699)
(.stop 95 t35166 t34698))
(.stop 95 t35167 t34684)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35165 t34689)
(.left false 437500000000000000000000000
(.stop 95 t35173 t34688)
(.stop 95 t35174 t34688)))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35166 t34689)
(.stop 63 t35167 t34689))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t35175 t34688)
(.stop 95 t35176 t34688))
(.stop 95 t35167 t34688)))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t35177 t34683)
(.left true 795078125000000000000000000
(.stop 47 t35178 t34683)
(.stop 47 t35179 t34683)))
(.left false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t35180 t35159)
(.stop 47 t35181 t35159))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35178 t34684)
(.stop 47 t35179 t34684))
(.left true 795078125000000000000000000
(.stop 63 t35178 t34686)
(.stop 47 t35179 t34686)))))
(.left false 375000000000000000000000000
(.stop 47 t35182 t35183)
(.right false 250000000000000000000000000
(.stop 31 t35184 t34683)
(.stop 47 t35184 t35159))))))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35151 t34700)
(.right true 255000000000000000000000000
(.stop 47 t35152 t34702)
(.stop 63 t35152 t34701)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t35151 t34704)
(.stop 63 t35151 t34703))
(.right true 255000000000000000000000000
(.stop 47 t35152 t34704)
(.left true 503828125000000000000000000
(.stop 63 t35185 t34703)
(.stop 47 t35186 t34703)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35153 t34702)
(.stop 95 t35153 t34701))
(.left true 503828125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t35155 t34702)
(.stop 63 t35155 t34701))
(.stop 63 t35156 t34700)))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35153 t34704)
(.left false 187500000000000000000000000
(.stop 63 t35187 t34703)
(.stop 95 t35188 t34703)))
(.right true 255000000000000000000000000
(.stop 63 t35154 t34704)
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35189 t34703)
(.stop 63 t35190 t34703))
(.stop 63 t35156 t34703))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t35158 t34700)
(.stop 47 t35158 t35191))
(.right false 625000000000000000000000000
(.stop 47 t35160 t34700)
(.left true 795078125000000000000000000
(.stop 47 t35192 t35191)
(.stop 47 t35193 t35191))))
(.left false 125000000000000000000000000
(.stop 31 t35194 t35195)
(.stop 31 t35196 t35195))))
(.left true 631250000000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35151 t34718)
(.stop 95 t35151 t34717))
(.right true 255000000000000000000000000
(.stop 47 t35152 t34718)
(.left true 503828125000000000000000000
(.stop 63 t35185 t34717)
(.stop 63 t35186 t34717))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35151 t34724)
(.left false 62500000000000000000000000
(.stop 63 t35197 t34722)
(.stop 95 t35198 t34722)))
(.right true 255000000000000000000000000
(.stop 63 t35152 t34724)
(.left true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t35199 t34722)
(.stop 63 t35200 t34722))
(.stop 63 t35186 t34722)))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35153 t34718)
(.left false 187500000000000000000000000
(.stop 95 t35187 t34717)
(.stop 95 t35188 t34717)))
(.right true 255000000000000000000000000
(.stop 95 t35154 t34718)
(.left false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35189 t34717)
(.stop 63 t35201 t34717))
(.left true 503828125000000000000000000
(.stop 95 t35190 t34717)
(.stop 63 t35202 t34717)))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35153 t34724)
(.left false 187500000000000000000000000
(.stop 95 t35187 t34722)
(.right false 937500000000000000000000000
(.stop 95 t35188 t34725)
(.stop 95 t35188 t34726))))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35155 t34724)
(.stop 47 t35156 t34724))
(.left false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35189 t34722)
(.stop 63 t35201 t34722))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35190 t34725)
(.stop 95 t35190 t34726))
(.stop 95 t35202 t34722)))))))
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35203 t35204)
(.stop 47 t35205 t35204))
(.left true 795078125000000000000000000
(.stop 47 t35203 t35206)
(.stop 47 t35205 t35206)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.stop 63 t35192 t35204)
(.stop 47 t35193 t35204))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t35192 t34724)
(.stop 63 t35192 t34722))
(.stop 47 t35193 t35206))))
(.left false 125000000000000000000000000
(.stop 47 t35194 t35207)
(.stop 47 t35196 t35207)))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35162 t34702)
(.left false 312500000000000000000000000
(.stop 95 t35208 t34701)
(.stop 95 t35209 t34701)))
(.left false 312500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35210 t34702)
(.stop 191 t35210 t34701))
(.right true 255000000000000000000000000
(.stop 63 t35172 t34702)
(.left true 503828125000000000000000000
(.stop 95 t35211 t34701)
(.stop 63 t35212 t34701)))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35162 t34704)
(.left false 312500000000000000000000000
(.stop 95 t35208 t34703)
(.stop 127 t35209 t34703)))
(.right true 255000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35210 t34704)
(.stop 95 t35172 t34704))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35170 t34703)
(.stop 63 t35171 t34703))
(.left true 503828125000000000000000000
(.stop 95 t35211 t34703)
(.stop 63 t35212 t34703))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35165 t34779)
(.stop 95 t35165 t34778))
(.right true 148750000000000000000000000
(.stop 63 t35165 t34781)
(.stop 95 t35165 t34780)))
(.right false 625000000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35166 t34702)
(.stop 95 t35167 t34702))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35166 t34781)
(.stop 95 t35166 t34780))
(.left false 437500000000000000000000000
(.stop 63 t35213 t34704)
(.stop 63 t35214 t34704)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35173 t34701)
(.stop 127 t35174 t34701))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35175 t34701)
(.stop 95 t35176 t34701))
(.left false 437500000000000000000000000
(.stop 63 t35213 t34701)
(.stop 95 t35214 t34701))))
(.left true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35173 t35215)
(.stop 95 t35173 t35216))
(.right true 318750000000000000000000000
(.stop 95 t35174 t34714)
(.stop 127 t35174 t34713)))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t35175 t34703)
(.right false 687500000000000000000000000
(.stop 95 t35176 t35215)
(.stop 95 t35176 t35216)))
(.left false 437500000000000000000000000
(.stop 95 t35213 t34703)
(.stop 127 t35214 t34703)))))))
(.left false 375000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 47 t35162 t34730)
(.stop 63 t35162 t34729))
(.right true 148750000000000000000000000
(.stop 47 t35162 t34732)
(.stop 95 t35162 t34731)))
(.right false 875000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35210 t34718)
(.left true 503828125000000000000000000
(.stop 63 t35211 t34718)
(.stop 63 t35212 t34718)))
(.left false 312500000000000000000000000
(.stop 95 t35210 t34724)
(.right true 148750000000000000000000000
(.stop 47 t35172 t34732)
(.stop 63 t35172 t34731)))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35208 t35217)
(.stop 95 t35208 t35218))
(.right false 812500000000000000000000000
(.stop 95 t35209 t35217)
(.stop 127 t35209 t35218)))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35208 t34725)
(.stop 127 t35208 t34726))
(.right false 937500000000000000000000000
(.stop 191 t35209 t34725)
(.right true 318750000000000000000000000
(.stop 95 t35209 t35220)
(.stop 127 t35209 t35219)))))
(.right false 875000000000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35170 t34717)
(.stop 95 t35171 t34717))
(.left true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35211 t35217)
(.stop 95 t35211 t35218))
(.stop 95 t35212 t34717)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35170 t34725)
(.stop 95 t35170 t34726))
(.right false 937500000000000000000000000
(.stop 63 t35171 t34725)
(.stop 95 t35171 t34726)))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35211 t34725)
(.stop 127 t35211 t34726))
(.right false 937500000000000000000000000
(.stop 95 t35212 t34725)
(.stop 95 t35212 t34726)))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35165 t34730)
(.stop 95 t35165 t34729))
(.right true 148750000000000000000000000
(.stop 63 t35165 t34732)
(.stop 95 t35165 t34731)))
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35226 t34730)
(.left true 503828125000000000000000000
(.stop 95 t35166 t34729)
(.stop 95 t35167 t34729)))
(.right true 148750000000000000000000000
(.stop 63 t35226 t34732)
(.left true 503828125000000000000000000
(.stop 95 t35166 t34731)
(.stop 95 t35167 t34731)))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35173 t34734)
(.stop 191 t35173 t34733))
(.right true 318750000000000000000000000
(.stop 127 t35174 t34734)
(.stop 191 t35174 t34733)))
(.left false 437500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35173 t34736)
(.right false 937500000000000000000000000
(.stop 127 t35173 t35221)
(.stop 127 t35173 t35219)))
(.right true 318750000000000000000000000
(.stop 127 t35174 t34736)
(.right false 937500000000000000000000000
(.stop 127 t35174 t35221)
(.stop 127 t35174 t35219)))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35175 t35217)
(.stop 127 t35175 t35218))
(.right true 318750000000000000000000000
(.stop 95 t35176 t34734)
(.stop 159 t35176 t34733)))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35213 t35217)
(.stop 95 t35213 t35218))
(.left true 562988281250000000000000000
(.stop 127 t35222 t34717)
(.stop 95 t35223 t34717))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t35175 t34725)
(.right true 318750000000000000000000000
(.stop 95 t35175 t35220)
(.stop 127 t35175 t35219)))
(.right true 318750000000000000000000000
(.stop 127 t35176 t34736)
(.right false 937500000000000000000000000
(.stop 127 t35176 t35221)
(.stop 127 t35176 t35219))))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35213 t34725)
(.left true 562988281250000000000000000
(.stop 95 t35224 t34726)
(.stop 95 t35225 t34726)))
(.right false 937500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35222 t34725)
(.stop 95 t35223 t34725))
(.left true 562988281250000000000000000
(.stop 95 t35222 t34726)
(.stop 95 t35223 t34726))))))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35180 t34700)
(.stop 47 t35181 t34700))
(.left true 795078125000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t35227 t35191)
(.stop 63 t35228 t35191))
(.stop 47 t35181 t35191)))
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t35229 t34700)
(.stop 63 t35230 t34700))
(.right true 255000000000000000000000000
(.stop 63 t35178 t34704)
(.left false 437500000000000000000000000
(.stop 63 t35229 t34703)
(.stop 63 t35230 t34703))))
(.right false 625000000000000000000000000
(.stop 47 t35179 t34700)
(.stop 47 t35179 t35191))))
(.left false 375000000000000000000000000
(.stop 47 t35182 t35195)
(.stop 47 t35184 t35195)))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35227 t35204)
(.stop 95 t35228 t35204))
(.stop 47 t35181 t35204))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t35180 t34724)
(.left false 312500000000000000000000000
(.stop 63 t35227 t34722)
(.stop 63 t35228 t34722)))
(.stop 47 t35181 t35206)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35178 t34718)
(.left false 437500000000000000000000000
(.stop 63 t35229 t34717)
(.stop 63 t35230 t34717)))
(.stop 47 t35179 t35204))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t35229 t34724)
(.stop 63 t35230 t34724))
(.left false 437500000000000000000000000
(.stop 63 t35229 t34722)
(.stop 95 t35230 t34722)))
(.stop 127 t35179 t35206))))
(.left false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35231 t35207)
(.stop 31 t35232 t35207))
(.left true 1231953125000000000000000000
(.stop 47 t35233 t35207)
(.stop 31 t35234 t35207))))))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t35235 t35183)
(.stop 23 t35236 t35183))
(.left true 2160312500000000000000000000
(.stop 47 t35237 t35183)
(.stop 23 t35238 t35183)))
(.left false 250000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.stop 23 t35235 t35195)
(.stop 23 t35236 t35195))
(.left true 2160312500000000000000000000
(.stop 31 t35235 t35207)
(.stop 23 t35236 t35207)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.stop 31 t35237 t35195)
(.stop 47 t35237 t35207))
(.right false 750000000000000000000000000
(.stop 23 t35238 t35195)
(.stop 23 t35238 t35207)))))
(.left false 250000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35239 t35183)
(.stop 15 t35240 t35183))
(.left true 3907812500000000000000000000
(.stop 23 t35239 t35241)
(.stop 15 t35240 t35241)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35242 t35183)
(.stop 15 t35243 t35183))
(.left true 3907812500000000000000000000
(.stop 23 t35242 t35241)
(.stop 23 t35243 t35241))))))
(.left true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35244 t34692)
(.stop 95 t35245 t34692))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t35244 t34742)
(.stop 95 t35244 t34743))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t35246 t34694)
(.stop 63 t35247 t34694))
(.stop 95 t35248 t34694))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35249 t34692)
(.left true 503828125000000000000000000
(.stop 95 t35250 t34692)
(.left false 687500000000000000000000000
(.stop 63 t35251 t34692)
(.stop 63 t35252 t34692))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35249 t34742)
(.right true 255000000000000000000000000
(.stop 95 t35249 t34757)
(.stop 95 t35249 t34756)))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35250 t34742)
(.left false 687500000000000000000000000
(.stop 63 t35253 t34743)
(.stop 95 t35254 t34743)))
(.left false 687500000000000000000000000
(.stop 95 t35251 t34694)
(.right false 187500000000000000000000000
(.stop 63 t35252 t34742)
(.stop 95 t35252 t34743)))))))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35244 t34699)
(.right false 312500000000000000000000000
(.stop 95 t35244 t34744)
(.stop 95 t35244 t34745)))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35255 t34699)
(.stop 95 t35248 t34699))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35255 t34744)
(.stop 95 t35255 t34745))
(.left false 562500000000000000000000000
(.stop 63 t35256 t34698)
(.stop 95 t35257 t34698)))))
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35244 t34753)
(.stop 95 t35244 t34752))
(.right false 437500000000000000000000000
(.stop 95 t35244 t34748)
(.stop 127 t35244 t34749)))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35255 t34753)
(.stop 95 t35255 t34752))
(.left false 562500000000000000000000000
(.stop 63 t35256 t34689)
(.stop 95 t35257 t34689)))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35246 t34688)
(.stop 95 t35247 t34688))
(.left false 562500000000000000000000000
(.stop 95 t35256 t34688)
(.stop 95 t35257 t34688))))))
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35249 t34747)
(.stop 95 t35249 t34746))
(.right false 312500000000000000000000000
(.stop 95 t35249 t34744)
(.stop 127 t35249 t34745)))
(.right true 255000000000000000000000000
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35250 t34747)
(.left false 687500000000000000000000000
(.stop 63 t35253 t34746)
(.stop 95 t35254 t34746)))
(.left false 687500000000000000000000000
(.stop 95 t35251 t34699)
(.right true 148750000000000000000000000
(.stop 63 t35252 t34747)
(.stop 95 t35252 t34746))))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.stop 127 t35250 t34744)
(.left false 687500000000000000000000000
(.stop 95 t35253 t34745)
(.stop 95 t35254 t34745)))
(.left false 687500000000000000000000000
(.stop 95 t35251 t34698)
(.right false 312500000000000000000000000
(.stop 95 t35252 t34744)
(.stop 95 t35252 t34745))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35249 t34753)
(.stop 127 t35249 t34752))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35250 t34753)
(.left false 687500000000000000000000000
(.stop 95 t35253 t34752)
(.stop 95 t35254 t34752)))
(.right true 148750000000000000000000000
(.stop 95 t35260 t34753)
(.left false 687500000000000000000000000
(.stop 95 t35251 t34752)
(.stop 95 t35252 t34752)))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35258 t34748)
(.stop 95 t35259 t34748))
(.left false 687500000000000000000000000
(.stop 95 t35258 t34749)
(.stop 95 t35259 t34749)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35253 t34748)
(.stop 95 t35254 t34748))
(.left false 687500000000000000000000000
(.stop 95 t35253 t34749)
(.stop 95 t35254 t34749)))
(.left false 687500000000000000000000000
(.stop 127 t35251 t34688)
(.right false 437500000000000000000000000
(.stop 95 t35252 t34748)
(.stop 95 t35252 t34749)))))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35261 t34692)
(.stop 63 t35261 t34694))
(.stop 47 t35262 t34683))
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.stop 95 t35263 t34692)
(.left false 687500000000000000000000000
(.stop 63 t35264 t34694)
(.stop 63 t35265 t34694)))
(.right false 125000000000000000000000000
(.stop 47 t35266 t34692)
(.stop 47 t35266 t34694))))
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t35267 t34684)
(.stop 63 t35268 t34684))
(.stop 47 t35262 t34684))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35261 t34689)
(.stop 95 t35261 t34688))
(.stop 47 t35262 t34686)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35264 t34684)
(.right true 255000000000000000000000000
(.stop 63 t35265 t34699)
(.stop 95 t35265 t34698)))
(.stop 63 t35266 t34684))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t35264 t34689)
(.stop 95 t35265 t34689))
(.left false 687500000000000000000000000
(.stop 95 t35264 t34688)
(.stop 95 t35265 t34688)))
(.left false 687500000000000000000000000
(.stop 47 t35269 t34686)
(.stop 63 t35270 t34686))))))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 47 t35271 t34683)
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35159)
(.stop 31 t35273 t35159)))
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35274 t34683)
(.stop 31 t35275 t34683))
(.left true 1231953125000000000000000000
(.stop 47 t35274 t35159)
(.stop 31 t35275 t35159))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35244 t34779)
(.stop 95 t35244 t34778))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35255 t34779)
(.stop 95 t35255 t34778))
(.right true 148750000000000000000000000
(.stop 63 t35248 t34779)
(.stop 95 t35248 t34778))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35244 t34781)
(.stop 95 t35244 t34780))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35255 t34781)
(.stop 63 t35248 t34781))
(.left true 503828125000000000000000000
(.stop 95 t35255 t34780)
(.stop 95 t35248 t34780)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35276 t35277)
(.stop 95 t35276 t35278))
(.right true 318750000000000000000000000
(.stop 95 t35279 t34776)
(.stop 127 t35279 t34775)))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35246 t34701)
(.stop 127 t35247 t34701))
(.left false 562500000000000000000000000
(.stop 95 t35256 t34701)
(.stop 127 t35257 t34701))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35276 t34714)
(.stop 127 t35279 t34714))
(.left false 562500000000000000000000000
(.stop 127 t35276 t34713)
(.stop 127 t35279 t34713)))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35246 t34714)
(.stop 127 t35246 t34713))
(.right true 318750000000000000000000000
(.stop 95 t35247 t34714)
(.stop 127 t35247 t34713)))
(.left false 562500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35280 t34703)
(.stop 95 t35281 t34703))
(.left true 562988281250000000000000000
(.stop 127 t35282 t34703)
(.stop 95 t35283 t34703)))))))
(.right true 255000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35249 t34779)
(.stop 95 t35249 t34778))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35250 t34779)
(.stop 95 t35260 t34779))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35253 t34778)
(.stop 95 t35254 t34778))
(.left false 687500000000000000000000000
(.stop 95 t35251 t34778)
(.stop 95 t35252 t34778)))))
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35249 t34781)
(.stop 95 t35249 t34780))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35250 t34781)
(.stop 95 t35260 t34781))
(.left true 503828125000000000000000000
(.stop 127 t35250 t34780)
(.left false 687500000000000000000000000
(.stop 95 t35251 t34780)
(.stop 95 t35252 t34780))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35258 t34776)
(.stop 127 t35259 t34776))
(.right false 562500000000000000000000000
(.stop 127 t35249 t35284)
(.stop 127 t35249 t35285)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35253 t34776)
(.stop 127 t35253 t34775))
(.right true 318750000000000000000000000
(.stop 127 t35254 t34776)
(.stop 127 t35254 t34775)))
(.left false 687500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35251 t35277)
(.stop 95 t35251 t35278))
(.right false 562500000000000000000000000
(.stop 95 t35252 t35277)
(.stop 95 t35252 t35278)))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 255 t35249 t34714)
(.left false 687500000000000000000000000
(.stop 127 t35258 t34713)
(.stop 127 t35259 t34713)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35253 t34714)
(.stop 127 t35254 t34714))
(.left false 687500000000000000000000000
(.stop 127 t35253 t34713)
(.stop 127 t35254 t34713)))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35251 t34714)
(.stop 127 t35251 t34713))
(.right true 318750000000000000000000000
(.stop 127 t35252 t34714)
(.stop 127 t35252 t34713))))))))
(.left false 625000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.right false 875000000000000000000000000
(.stop 63 t35244 t34730)
(.stop 63 t35244 t34732))
(.right false 875000000000000000000000000
(.stop 95 t35244 t34729)
(.stop 95 t35244 t34731)))
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35255 t34730)
(.stop 63 t35248 t34730))
(.left true 503828125000000000000000000
(.stop 95 t35255 t34729)
(.left false 562500000000000000000000000
(.stop 63 t35256 t34729)
(.stop 95 t35257 t34729))))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35255 t34732)
(.stop 63 t35248 t34732))
(.left true 503828125000000000000000000
(.stop 127 t35255 t34731)
(.left false 562500000000000000000000000
(.stop 95 t35256 t34731)
(.stop 95 t35257 t34731))))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35276 t34734)
(.stop 127 t35279 t34734))
(.left false 562500000000000000000000000
(.stop 159 t35276 t34733)
(.stop 159 t35279 t34733)))
(.right true 318750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35276 t34736)
(.stop 127 t35279 t34736))
(.left false 562500000000000000000000000
(.stop 191 t35276 t34735)
(.stop 159 t35279 t34735))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35246 t34734)
(.stop 191 t35246 t34733))
(.right true 318750000000000000000000000
(.stop 127 t35247 t34734)
(.stop 159 t35247 t34733)))
(.left false 562500000000000000000000000
(.left true 562988281250000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35280 t35217)
(.stop 95 t35280 t35218))
(.stop 95 t35281 t34717))
(.right true 318750000000000000000000000
(.stop 127 t35257 t34734)
(.stop 191 t35257 t34733))))
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35246 t34736)
(.right false 937500000000000000000000000
(.stop 127 t35246 t35221)
(.stop 159 t35246 t35219)))
(.right true 318750000000000000000000000
(.stop 127 t35247 t34736)
(.right false 937500000000000000000000000
(.stop 127 t35247 t35221)
(.stop 127 t35247 t35219))))
(.left false 562500000000000000000000000
(.left true 562988281250000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35280 t34736)
(.stop 127 t35280 t34735))
(.stop 191 t35281 t34722))
(.right true 318750000000000000000000000
(.stop 127 t35257 t34736)
(.left true 562988281250000000000000000
(.stop 127 t35282 t34735)
(.stop 127 t35283 t34735))))))))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t35249 t34730)
(.stop 95 t35249 t34732))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35250 t34730)
(.stop 95 t35260 t34730))
(.left true 503828125000000000000000000
(.stop 95 t35250 t34732)
(.stop 95 t35260 t34732))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35249 t34729)
(.left true 503828125000000000000000000
(.stop 127 t35250 t34729)
(.left false 687500000000000000000000000
(.stop 95 t35251 t34729)
(.stop 95 t35252 t34729))))
(.left true 412812500000000000000000000
(.stop 95 t35249 t34731)
(.left true 503828125000000000000000000
(.stop 127 t35250 t34731)
(.left false 687500000000000000000000000
(.stop 95 t35251 t34731)
(.stop 95 t35252 t34731))))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 191 t35249 t34734)
(.left false 687500000000000000000000000
(.stop 127 t35258 t34733)
(.stop 127 t35259 t34733)))
(.right true 318750000000000000000000000
(.stop 191 t35249 t34736)
(.left false 687500000000000000000000000
(.stop 127 t35258 t34735)
(.stop 127 t35259 t34735))))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35253 t34734)
(.stop 127 t35254 t34734))
(.left false 687500000000000000000000000
(.stop 159 t35253 t34733)
(.stop 159 t35254 t34733)))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35251 t34734)
(.stop 159 t35251 t34733))
(.right true 318750000000000000000000000
(.stop 127 t35252 t34734)
(.stop 127 t35252 t34733))))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35253 t34736)
(.stop 127 t35254 t34736))
(.left false 687500000000000000000000000
(.stop 191 t35253 t34735)
(.stop 159 t35254 t34735)))
(.left false 687500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35251 t34736)
(.stop 191 t35251 t34735))
(.right true 318750000000000000000000000
(.stop 127 t35252 t34736)
(.stop 159 t35252 t34735)))))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35261 t34702)
(.left false 562500000000000000000000000
(.stop 63 t35267 t34701)
(.stop 63 t35268 t34701)))
(.right true 255000000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t35267 t34704)
(.stop 63 t35268 t34704))
(.left false 562500000000000000000000000
(.stop 63 t35267 t34703)
(.stop 95 t35268 t34703))))
(.right false 625000000000000000000000000
(.stop 63 t35262 t34700)
(.stop 63 t35262 t35191)))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t35264 t34702)
(.stop 127 t35265 t34702))
(.right true 148750000000000000000000000
(.stop 95 t35263 t34781)
(.left false 687500000000000000000000000
(.stop 63 t35264 t34780)
(.stop 95 t35265 t34780))))
(.right false 625000000000000000000000000
(.stop 63 t35266 t34702)
(.stop 63 t35266 t34704)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35264 t34701)
(.stop 95 t35265 t34701))
(.stop 63 t35266 t34701))
(.left true 795078125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35264 t34703)
(.stop 127 t35265 t34703))
(.stop 95 t35266 t34703)))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35195)
(.stop 31 t35273 t35195))
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t35274 t34700)
(.stop 47 t35274 t35191))
(.stop 31 t35275 t35195))))
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t35267 t34718)
(.stop 95 t35268 t34718))
(.left false 562500000000000000000000000
(.stop 95 t35267 t34717)
(.stop 95 t35268 t34717)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35261 t34732)
(.stop 95 t35261 t34731))
(.left false 562500000000000000000000000
(.stop 127 t35267 t34722)
(.left true 708613281250000000000000000
(.stop 95 t35286 t34722)
(.stop 63 t35287 t34722)))))
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 47 t35262 t34718)
(.stop 63 t35262 t34717))
(.right true 255000000000000000000000000
(.stop 63 t35262 t34724)
(.stop 63 t35262 t34722))))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35263 t34730)
(.left false 687500000000000000000000000
(.stop 63 t35264 t34729)
(.stop 95 t35265 t34729)))
(.right true 148750000000000000000000000
(.stop 95 t35263 t34732)
(.left false 687500000000000000000000000
(.stop 63 t35264 t34731)
(.stop 95 t35265 t34731))))
(.right false 875000000000000000000000000
(.stop 95 t35266 t34718)
(.stop 95 t35266 t34724)))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35264 t34717)
(.left true 708613281250000000000000000
(.stop 95 t35288 t34717)
(.stop 63 t35289 t34717)))
(.left false 687500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35290 t34722)
(.stop 63 t35291 t34722))
(.left true 708613281250000000000000000
(.stop 95 t35288 t34722)
(.stop 95 t35289 t34722))))
(.right false 875000000000000000000000000
(.stop 95 t35266 t34717)
(.stop 95 t35266 t34722)))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35207)
(.stop 31 t35273 t35207))
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t35274 t35204)
(.stop 47 t35274 t35206))
(.stop 47 t35275 t35207)))))))
(.right false 500000000000000000000000000
(.left true 631250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34692)
(.stop 95 t35293 t34692))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34692)
(.right false 62500000000000000000000000
(.stop 63 t35295 t34759)
(.stop 95 t35295 t34760)))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34692)
(.right false 62500000000000000000000000
(.stop 95 t35297 t34759)
(.stop 95 t35297 t34760)))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34742)
(.stop 95 t35293 t34742))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34757)
(.stop 95 t35293 t34757))
(.left false 812500000000000000000000000
(.stop 95 t35292 t34756)
(.stop 95 t35293 t34756))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34742)
(.right true 255000000000000000000000000
(.stop 95 t35295 t35299)
(.stop 95 t35295 t35298)))
(.left false 812500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35294 t34757)
(.stop 95 t35294 t34756))
(.right true 255000000000000000000000000
(.stop 95 t35295 t34757)
(.stop 95 t35295 t34756))))
(.left false 812500000000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35296 t34742)
(.right true 255000000000000000000000000
(.stop 95 t35296 t34757)
(.stop 95 t35296 t34756)))
(.right false 187500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35300 t34742)
(.stop 95 t35301 t34742))
(.right true 255000000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35300 t34757)
(.stop 95 t35301 t34757))
(.left true 562988281250000000000000000
(.stop 95 t35300 t34756)
(.stop 95 t35301 t34756))))))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t35302 t34759)
(.stop 95 t35302 t34760))
(.right false 62500000000000000000000000
(.stop 95 t35303 t34759)
(.stop 95 t35303 t34760)))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35304 t34759)
(.left true 453769531250000000000000000
(.stop 95 t35305 t34760)
(.left false 906250000000000000000000000
(.stop 95 t35306 t34760)
(.stop 95 t35307 t34760))))
(.right false 62500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t34759)
(.left false 968750000000000000000000000
(.stop 95 t35309 t34759)
(.stop 95 t35310 t34759)))
(.left true 453769531250000000000000000
(.stop 95 t35308 t34760)
(.left false 968750000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35309 t35312)
(.stop 95 t35309 t35311))
(.right true 255000000000000000000000000
(.stop 95 t35310 t35312)
(.stop 95 t35310 t35311))))))
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35313 t34759)
(.stop 95 t35314 t34759))
(.left true 562988281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35315 t34760)
(.stop 95 t35316 t34760))
(.left false 906250000000000000000000000
(.stop 95 t35317 t34760)
(.stop 95 t35318 t34760))))
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t34759)
(.right false 31250000000000000000000000
(.stop 95 t35320 t35321)
(.left true 532270507812500000000000000
(.stop 95 t35322 t35323)
(.stop 95 t35324 t35323))))
(.left false 968750000000000000000000000
(.stop 95 t35325 t34759)
(.right false 31250000000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35321)
(.stop 95 t35327 t35321))
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35323)
(.right true 255000000000000000000000000
(.stop 95 t35329 t35331)
(.stop 95 t35329 t35330)))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35323)
(.right true 255000000000000000000000000
(.stop 95 t35333 t35331)
(.stop 95 t35333 t35330)))))))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35319 t35312)
(.right false 93750000000000000000000000
(.stop 95 t35319 t35334)
(.stop 95 t35319 t35335)))
(.right true 255000000000000000000000000
(.right false 93750000000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35336)
(.stop 95 t35324 t35336))
(.right true 148750000000000000000000000
(.stop 95 t35320 t35338)
(.stop 95 t35320 t35337)))
(.right false 93750000000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35334)
(.stop 95 t35324 t35334))
(.left true 532270507812500000000000000
(.stop 95 t35322 t35335)
(.stop 127 t35324 t35335)))))
(.left false 968750000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35325 t35312)
(.right false 93750000000000000000000000
(.stop 95 t35325 t35334)
(.stop 95 t35325 t35335)))
(.right true 255000000000000000000000000
(.left true 595981445312500000000000000
(.right false 93750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35336)
(.stop 95 t35329 t35336))
(.right true 148750000000000000000000000
(.stop 95 t35326 t35338)
(.stop 95 t35326 t35337)))
(.right false 93750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t35332 t35336)
(.stop 95 t35333 t35336))
(.right true 148750000000000000000000000
(.stop 95 t35327 t35338)
(.stop 95 t35327 t35337))))
(.right false 93750000000000000000000000
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35334)
(.stop 95 t35329 t35334))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35334)
(.stop 95 t35333 t35334)))
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35335)
(.stop 127 t35329 t35335))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35335)
(.stop 127 t35333 t35335)))))))))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35302 t35299)
(.stop 95 t35302 t35298))
(.right true 255000000000000000000000000
(.stop 95 t35303 t35299)
(.stop 95 t35303 t35298)))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34757)
(.stop 95 t35303 t34757))
(.left false 937500000000000000000000000
(.stop 95 t35302 t34756)
(.stop 95 t35303 t34756))))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35304 t35341)
(.stop 95 t35304 t35340))
(.left true 453769531250000000000000000
(.stop 95 t35305 t35298)
(.stop 95 t35339 t35298)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35341)
(.stop 95 t35344 t35341))
(.left true 453769531250000000000000000
(.stop 95 t35308 t35340)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35340)
(.stop 95 t35310 t35340))))
(.left true 453769531250000000000000000
(.stop 95 t35308 t35298)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35298)
(.right false 156250000000000000000000000
(.stop 95 t35310 t35342)
(.stop 95 t35310 t35343))))))
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35304 t35346)
(.stop 95 t35304 t35345))
(.left true 453769531250000000000000000
(.stop 95 t35305 t34756)
(.stop 127 t35339 t34756)))
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35346)
(.stop 95 t35344 t35346))
(.left true 453769531250000000000000000
(.stop 95 t35308 t35345)
(.stop 127 t35344 t35345)))
(.right false 218750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35347)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35347)
(.stop 95 t35310 t35347)))
(.left true 453769531250000000000000000
(.stop 95 t35308 t35348)
(.stop 127 t35344 t35348))))))
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.left true 562988281250000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35313 t35341)
(.stop 95 t35313 t35340))
(.left false 906250000000000000000000000
(.stop 95 t35315 t35298)
(.stop 95 t35316 t35298)))
(.right true 255000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35317 t35299)
(.stop 95 t35318 t35299))
(.left false 906250000000000000000000000
(.stop 95 t35317 t35298)
(.stop 95 t35318 t35298))))
(.right true 255000000000000000000000000
(.left true 562988281250000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35313 t35346)
(.stop 95 t35313 t35345))
(.right true 148750000000000000000000000
(.stop 95 t35314 t35346)
(.stop 95 t35314 t35345)))
(.left true 562988281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35315 t34756)
(.stop 95 t35316 t34756))
(.left false 906250000000000000000000000
(.stop 95 t35317 t34756)
(.stop 95 t35318 t34756)))))
(.right false 187500000000000000000000000
(.right true 255000000000000000000000000
(.left true 562988281250000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35341)
(.left true 532270507812500000000000000
(.stop 95 t35322 t35341)
(.stop 95 t35324 t35341)))
(.left false 968750000000000000000000000
(.stop 95 t35319 t35340)
(.right false 156250000000000000000000000
(.stop 127 t35320 t35351)
(.stop 95 t35320 t35352))))
(.left false 968750000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35325 t35341)
(.stop 95 t35325 t35340))
(.right true 148750000000000000000000000
(.left true 595981445312500000000000000
(.right true 79687500000000000000000000
(.stop 95 t35326 t35354)
(.stop 95 t35326 t35353))
(.right true 79687500000000000000000000
(.stop 95 t35327 t35354)
(.stop 95 t35327 t35353)))
(.left true 595981445312500000000000000
(.right false 156250000000000000000000000
(.stop 95 t35326 t35351)
(.stop 95 t35326 t35352))
(.right false 156250000000000000000000000
(.stop 95 t35327 t35351)
(.stop 95 t35327 t35352))))))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t35319 t35342)
(.stop 95 t35319 t35343))
(.right false 156250000000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35342)
(.left false 984375000000000000000000000
(.stop 95 t35349 t35342)
(.stop 95 t35350 t35342)))
(.left true 532270507812500000000000000
(.stop 95 t35322 t35343)
(.stop 127 t35324 t35343))))
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t35325 t35342)
(.stop 95 t35325 t35343))
(.right false 156250000000000000000000000
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35342)
(.stop 127 t35329 t35342))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35342)
(.stop 127 t35333 t35342)))
(.left true 595981445312500000000000000
(.stop 127 t35326 t35343)
(.stop 127 t35327 t35343))))))
(.right true 255000000000000000000000000
(.left true 562988281250000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35346)
(.right true 79687500000000000000000000
(.stop 95 t35320 t35359)
(.stop 95 t35320 t35358)))
(.left false 968750000000000000000000000
(.stop 95 t35319 t35345)
(.right false 218750000000000000000000000
(.stop 95 t35320 t35356)
(.stop 95 t35320 t35357))))
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35325 t35346)
(.left true 595981445312500000000000000
(.right true 79687500000000000000000000
(.stop 95 t35326 t35359)
(.stop 95 t35326 t35358))
(.right true 79687500000000000000000000
(.stop 95 t35327 t35359)
(.stop 95 t35327 t35358))))
(.left false 968750000000000000000000000
(.stop 95 t35325 t35345)
(.left true 595981445312500000000000000
(.right false 218750000000000000000000000
(.stop 95 t35326 t35356)
(.stop 95 t35326 t35357))
(.right false 218750000000000000000000000
(.stop 95 t35327 t35356)
(.stop 95 t35327 t35357))))))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right false 218750000000000000000000000
(.stop 95 t35319 t35347)
(.stop 95 t35319 t35348))
(.right false 218750000000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35347)
(.stop 127 t35324 t35347))
(.stop 127 t35320 t35348)))
(.left false 968750000000000000000000000
(.right false 218750000000000000000000000
(.stop 95 t35325 t35347)
(.stop 95 t35325 t35348))
(.right false 218750000000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35347)
(.stop 95 t35327 t35347))
(.stop 127 t35355 t35348)))))))))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35360 t34747)
(.right false 312500000000000000000000000
(.stop 95 t35360 t34764)
(.stop 95 t35360 t34765)))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34747)
(.stop 95 t35295 t34747))
(.left false 812500000000000000000000000
(.stop 95 t35294 t34746)
(.right false 312500000000000000000000000
(.stop 95 t35295 t34764)
(.stop 95 t35295 t34765))))
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35296 t34747)
(.stop 127 t35296 t34746))
(.right true 148750000000000000000000000
(.stop 95 t35297 t34747)
(.right false 312500000000000000000000000
(.stop 95 t35297 t34764)
(.stop 95 t35297 t34765))))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34744)
(.stop 95 t35293 t34744))
(.left false 812500000000000000000000000
(.stop 95 t35292 t34745)
(.stop 127 t35293 t34745)))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34744)
(.stop 127 t35295 t34744))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34744)
(.left true 562988281250000000000000000
(.stop 95 t35300 t34744)
(.stop 95 t35301 t34744))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34745)
(.stop 127 t35295 t34745))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34745)
(.left true 562988281250000000000000000
(.stop 95 t35300 t34745)
(.stop 95 t35301 t34745)))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34747)
(.stop 95 t35303 t34747))
(.right false 312500000000000000000000000
(.stop 159 t35367 t34764)
(.stop 127 t35367 t34765)))
(.left true 503828125000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35304 t35368)
(.stop 95 t35304 t35369))
(.right false 312500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35368)
(.stop 95 t35344 t35368))
(.right true 79687500000000000000000000
(.stop 95 t35362 t35371)
(.stop 95 t35362 t35370))))
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35304 t34764)
(.stop 95 t35304 t34765))
(.right false 312500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t34764)
(.stop 95 t35344 t34764))
(.stop 127 t35362 t34765))))
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.left true 562988281250000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35313 t35368)
(.stop 95 t35313 t35369))
(.right false 312500000000000000000000000
(.stop 95 t35314 t35368)
(.stop 95 t35314 t35369)))
(.right false 312500000000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35313 t34764)
(.stop 95 t35314 t34764))
(.left true 562988281250000000000000000
(.stop 95 t35313 t34765)
(.stop 95 t35314 t34765))))
(.right true 148750000000000000000000000
(.left true 562988281250000000000000000
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35368)
(.right true 79687500000000000000000000
(.stop 95 t35320 t35373)
(.stop 95 t35320 t35372)))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35371)
(.stop 95 t35320 t35371))
(.stop 127 t35366 t35370)))
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35325 t35368)
(.right true 79687500000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35373)
(.stop 95 t35327 t35373))
(.stop 127 t35355 t35372)))
(.left false 968750000000000000000000000
(.stop 95 t35325 t35369)
(.right true 79687500000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35371)
(.stop 95 t35327 t35371))
(.stop 95 t35355 t35370)))))
(.right false 312500000000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t34764)
(.stop 127 t35320 t34764))
(.left false 968750000000000000000000000
(.stop 95 t35325 t34764)
(.left true 595981445312500000000000000
(.stop 127 t35326 t34764)
(.stop 127 t35327 t34764))))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t34765)
(.stop 127 t35320 t34765))
(.left false 968750000000000000000000000
(.stop 95 t35325 t34765)
(.stop 127 t35355 t34765))))))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34744)
(.stop 127 t35303 t34744))
(.left false 937500000000000000000000000
(.stop 127 t35302 t34745)
(.stop 127 t35303 t34745)))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35305 t34744)
(.stop 127 t35339 t34744))
(.right false 281250000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35361)
(.stop 127 t35344 t35361))
(.stop 159 t35362 t35363)))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.stop 159 t35313 t34744)
(.stop 159 t35314 t34744))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 127 t35319 t34744)
(.right false 281250000000000000000000000
(.stop 95 t35320 t35361)
(.stop 95 t35320 t35363)))
(.left false 968750000000000000000000000
(.stop 127 t35325 t34744)
(.right false 281250000000000000000000000
(.stop 95 t35355 t35361)
(.stop 95 t35355 t35363))))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35304 t35365)
(.stop 127 t35304 t35364))
(.right true 318750000000000000000000000
(.stop 127 t35362 t35365)
(.stop 127 t35362 t35364)))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t35313 t34745)
(.stop 127 t35314 t34745))
(.left true 562988281250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35366 t35365)
(.stop 127 t35366 t35364))
(.left false 968750000000000000000000000
(.stop 127 t35325 t34745)
(.stop 127 t35355 t34745)))))))))
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35360 t34753)
(.left false 812500000000000000000000000
(.stop 95 t35292 t34752)
(.stop 95 t35293 t34752)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34753)
(.stop 95 t35295 t34753))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34753)
(.stop 95 t35297 t34753)))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34752)
(.stop 159 t35295 t34752))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34752)
(.right false 437500000000000000000000000
(.stop 95 t35297 t35376)
(.stop 95 t35297 t35377))))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34748)
(.stop 127 t35293 t34748))
(.right true 318750000000000000000000000
(.stop 127 t35360 t35375)
(.stop 127 t35360 t35374)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t34748)
(.stop 127 t35295 t34748))
(.left false 812500000000000000000000000
(.stop 127 t35294 t34749)
(.stop 127 t35295 t34749)))
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t35296 t34748)
(.stop 127 t35296 t34749))
(.right false 437500000000000000000000000
(.stop 127 t35297 t34748)
(.stop 127 t35297 t34749))))))
(.right true 255000000000000000000000000
(.left true 412812500000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34753)
(.stop 95 t35303 t34753))
(.left false 937500000000000000000000000
(.stop 95 t35302 t34752)
(.stop 127 t35303 t34752)))
(.right true 148750000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35304 t35384)
(.stop 95 t35304 t35383))
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35384)
(.stop 95 t35344 t35384))
(.right false 437500000000000000000000000
(.stop 95 t35362 t35385)
(.stop 95 t35362 t35386))))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35313 t35384)
(.stop 95 t35313 t35383))
(.right true 79687500000000000000000000
(.stop 95 t35314 t35384)
(.stop 95 t35314 t35383)))
(.left true 562988281250000000000000000
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35384)
(.right false 437500000000000000000000000
(.stop 95 t35320 t35387)
(.stop 95 t35320 t35388)))
(.right false 437500000000000000000000000
(.stop 95 t35366 t35385)
(.stop 95 t35366 t35386)))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35325 t35384)
(.right false 437500000000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35387)
(.stop 127 t35327 t35387))
(.left true 595981445312500000000000000
(.stop 95 t35326 t35388)
(.right true 41171875000000000000000000
(.stop 95 t35327 t35390)
(.stop 95 t35327 t35389)))))
(.right false 437500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35325 t35385)
(.stop 95 t35355 t35385))
(.left false 968750000000000000000000000
(.stop 95 t35325 t35386)
(.stop 95 t35355 t35386)))))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35304 t35376)
(.stop 95 t35304 t35377))
(.right false 437500000000000000000000000
(.stop 127 t35362 t35376)
(.stop 127 t35362 t35377)))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 159 t35380 t35376)
(.stop 127 t35380 t35377))
(.right false 437500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t35366 t35376)
(.left false 968750000000000000000000000
(.stop 95 t35325 t35376)
(.stop 95 t35355 t35376)))
(.left true 562988281250000000000000000
(.stop 127 t35366 t35377)
(.stop 127 t35381 t35377)))))))
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34748)
(.stop 127 t35303 t34748))
(.right true 318750000000000000000000000
(.stop 127 t35367 t35375)
(.stop 127 t35367 t35374)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t35304 t34748)
(.right true 318750000000000000000000000
(.stop 127 t35362 t35379)
(.stop 127 t35362 t35378)))
(.left false 937500000000000000000000000
(.stop 191 t35304 t34749)
(.right true 318750000000000000000000000
(.stop 127 t35362 t35375)
(.stop 127 t35362 t35374))))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t35313 t34748)
(.stop 127 t35314 t34748))
(.right true 318750000000000000000000000
(.stop 127 t35380 t35375)
(.stop 127 t35380 t35374)))
(.right false 437500000000000000000000000
(.left true 562988281250000000000000000
(.stop 191 t35366 t34748)
(.stop 159 t35381 t34748))
(.right true 318750000000000000000000000
(.stop 127 t35382 t35375)
(.stop 127 t35382 t35374))))))))))
(.left true 995312500000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35391 t34692)
(.left true 708613281250000000000000000
(.stop 95 t35392 t34692)
(.stop 63 t35393 t34692)))
(.left false 812500000000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t35391 t34742)
(.stop 95 t35391 t34743))
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35392 t34742)
(.stop 63 t35393 t34742))
(.left true 708613281250000000000000000
(.stop 95 t35392 t34743)
(.stop 63 t35393 t34743)))))
(.right false 125000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35394 t34692)
(.stop 63 t35395 t34692))
(.left false 812500000000000000000000000
(.stop 47 t35394 t34694)
(.stop 63 t35395 t34694))))
(.left true 795078125000000000000000000
(.right false 125000000000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35396 t34759)
(.left false 906250000000000000000000000
(.stop 63 t35397 t34760)
(.stop 95 t35398 t34760)))
(.right false 62500000000000000000000000
(.stop 63 t35399 t34759)
(.stop 63 t35399 t34760)))
(.left true 708613281250000000000000000
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t34759)
(.left true 668793945312500000000000000
(.right false 31250000000000000000000000
(.stop 95 t35401 t35321)
(.left false 984375000000000000000000000
(.stop 95 t35402 t35323)
(.stop 95 t35403 t35323)))
(.right false 31250000000000000000000000
(.stop 95 t35404 t35321)
(.stop 95 t35404 t35323))))
(.left false 968750000000000000000000000
(.left true 668793945312500000000000000
(.stop 127 t35405 t34760)
(.stop 95 t35406 t34760))
(.left true 668793945312500000000000000
(.right true 255000000000000000000000000
(.right false 93750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t35402 t35336)
(.stop 95 t35403 t35336))
(.right true 148750000000000000000000000
(.stop 95 t35401 t35338)
(.stop 95 t35401 t35337)))
(.right false 93750000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t35402 t35334)
(.stop 95 t35403 t35334))
(.left false 984375000000000000000000000
(.stop 95 t35402 t35335)
(.stop 95 t35403 t35335))))
(.right true 255000000000000000000000000
(.right false 93750000000000000000000000
(.stop 95 t35404 t35336)
(.stop 95 t35404 t35407))
(.right false 93750000000000000000000000
(.stop 95 t35404 t35334)
(.stop 95 t35404 t35335))))))
(.right false 62500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35408 t34759)
(.left true 750708007812500000000000000
(.stop 95 t35409 t34759)
(.stop 63 t35410 t34759)))
(.left false 968750000000000000000000000
(.stop 95 t35408 t34760)
(.left true 750708007812500000000000000
(.stop 127 t35409 t34760)
(.stop 95 t35410 t34760))))))
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.right true 255000000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t35397 t35299)
(.stop 95 t35398 t35299))
(.stop 95 t35396 t35298))
(.stop 95 t35399 t34742))
(.left true 708613281250000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35396 t35346)
(.stop 95 t35396 t35345))
(.stop 95 t35396 t34756))
(.right true 255000000000000000000000000
(.stop 95 t35399 t34757)
(.stop 95 t35399 t34756))))
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.right true 148750000000000000000000000
(.stop 95 t35400 t35341)
(.stop 95 t35400 t35340))
(.right true 148750000000000000000000000
(.left true 668793945312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35402 t35341)
(.stop 95 t35403 t35341))
(.stop 95 t35404 t35341))
(.left true 668793945312500000000000000
(.right false 156250000000000000000000000
(.stop 95 t35401 t35351)
(.stop 95 t35401 t35352))
(.stop 95 t35404 t35340))))
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.stop 95 t35400 t35342)
(.stop 95 t35400 t35343))
(.right false 156250000000000000000000000
(.left true 668793945312500000000000000
(.stop 127 t35401 t35342)
(.stop 95 t35404 t35342))
(.left true 668793945312500000000000000
(.stop 95 t35401 t35343)
(.stop 95 t35404 t35343)))))
(.left false 968750000000000000000000000
(.stop 95 t35408 t34742)
(.right true 255000000000000000000000000
(.left true 750708007812500000000000000
(.right true 148750000000000000000000000
(.stop 95 t35409 t35341)
(.stop 95 t35409 t35340))
(.stop 95 t35410 t35299))
(.stop 95 t35411 t35298))))
(.left true 708613281250000000000000000
(.right true 255000000000000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t35346)
(.left true 668793945312500000000000000
(.right true 79687500000000000000000000
(.stop 95 t35401 t35359)
(.stop 95 t35401 t35358))
(.right true 79687500000000000000000000
(.stop 95 t35404 t35359)
(.stop 95 t35404 t35358))))
(.left false 968750000000000000000000000
(.stop 95 t35400 t35345)
(.left true 668793945312500000000000000
(.stop 159 t35401 t35345)
(.stop 95 t35404 t35345))))
(.left false 968750000000000000000000000
(.stop 127 t35400 t34756)
(.right false 218750000000000000000000000
(.stop 127 t35412 t35347)
(.stop 95 t35412 t35348))))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35408 t34757)
(.right true 148750000000000000000000000
(.left true 750708007812500000000000000
(.stop 95 t35409 t35346)
(.stop 95 t35410 t35346))
(.stop 95 t35411 t35345)))
(.left false 968750000000000000000000000
(.stop 95 t35408 t34756)
(.stop 95 t35411 t34756)))))))
(.right false 125000000000000000000000000
(.left false 937500000000000000000000000
(.left true 890644531250000000000000000
(.stop 63 t35413 t34692)
(.stop 47 t35414 t34692))
(.left true 890644531250000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35415 t34759)
(.stop 95 t35415 t34760))
(.stop 63 t35416 t34692)))
(.left false 937500000000000000000000000
(.left true 890644531250000000000000000
(.stop 95 t35413 t34694)
(.stop 63 t35414 t34694))
(.left true 890644531250000000000000000
(.right false 187500000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t35417 t34742)
(.stop 95 t35418 t34742))
(.right true 255000000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t35417 t34757)
(.stop 95 t35418 t34757))
(.stop 95 t35415 t34756)))
(.stop 95 t35416 t34694))))))
(.left false 875000000000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35391 t34747)
(.stop 95 t35391 t34746))
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.stop 63 t35392 t34747)
(.stop 63 t35393 t34747))
(.left true 708613281250000000000000000
(.stop 95 t35392 t34746)
(.stop 63 t35393 t34746))))
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35391 t34744)
(.stop 95 t35391 t34745))
(.right false 312500000000000000000000000
(.stop 127 t35419 t34744)
(.stop 127 t35419 t34745))))
(.left false 812500000000000000000000000
(.stop 63 t35394 t34684)
(.right true 255000000000000000000000000
(.stop 63 t35395 t34699)
(.stop 63 t35395 t34698))))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35391 t34753)
(.stop 95 t35391 t34752))
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35392 t34753)
(.stop 63 t35393 t34753))
(.left true 708613281250000000000000000
(.stop 95 t35392 t34752)
(.stop 95 t35393 t34752))))
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35391 t34748)
(.stop 95 t35391 t34749))
(.right false 437500000000000000000000000
(.stop 127 t35419 t34748)
(.stop 127 t35419 t34749))))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35394 t34689)
(.stop 95 t35395 t34689))
(.left false 812500000000000000000000000
(.stop 63 t35394 t34688)
(.stop 95 t35395 t34688)))))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35396 t35368)
(.stop 95 t35396 t35369))
(.stop 95 t35399 t34747))
(.left true 708613281250000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35396 t34764)
(.stop 95 t35396 t34765))
(.stop 127 t35399 t34746)))
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t35368)
(.right true 79687500000000000000000000
(.left true 668793945312500000000000000
(.stop 95 t35401 t35373)
(.stop 95 t35404 t35373))
(.left true 668793945312500000000000000
(.stop 95 t35401 t35372)
(.stop 95 t35404 t35372))))
(.left false 968750000000000000000000000
(.stop 127 t35400 t35369)
(.right true 79687500000000000000000000
(.left true 668793945312500000000000000
(.stop 95 t35401 t35371)
(.stop 95 t35404 t35371))
(.stop 95 t35412 t35370))))
(.left false 968750000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35408 t35368)
(.stop 95 t35408 t35369))
(.right false 312500000000000000000000000
(.left true 750708007812500000000000000
(.stop 95 t35409 t35368)
(.stop 95 t35410 t35368))
(.left true 750708007812500000000000000
(.stop 95 t35409 t35369)
(.stop 95 t35410 t35369)))))
(.left true 708613281250000000000000000
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t34764)
(.left true 668793945312500000000000000
(.stop 95 t35401 t34764)
(.stop 95 t35404 t34764)))
(.left false 968750000000000000000000000
(.stop 95 t35400 t34765)
(.stop 127 t35412 t34765)))
(.right false 312500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35408 t34764)
(.stop 95 t35411 t34764))
(.stop 127 t35420 t34765)))))
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35396 t34744)
(.stop 95 t35399 t34744))
(.left true 708613281250000000000000000
(.stop 95 t35396 t34745)
(.stop 95 t35399 t34745)))
(.right false 312500000000000000000000000
(.left true 708613281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t34744)
(.stop 191 t35412 t34744))
(.stop 127 t35420 t34744))
(.left true 708613281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t34745)
(.stop 127 t35412 t34745))
(.stop 95 t35420 t34745)))))
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.left true 890644531250000000000000000
(.stop 95 t35413 t34699)
(.stop 63 t35414 t34699))
(.left true 890644531250000000000000000
(.stop 95 t35413 t34698)
(.stop 63 t35414 t34698)))
(.right true 255000000000000000000000000
(.left true 890644531250000000000000000
(.right true 148750000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t35417 t34747)
(.stop 95 t35418 t34747))
(.stop 127 t35415 t34746))
(.stop 95 t35416 t34699))
(.left true 890644531250000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35415 t34744)
(.stop 95 t35415 t34745))
(.stop 63 t35416 t34698)))))
(.left true 795078125000000000000000000
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35396 t35384)
(.stop 95 t35396 t35383))
(.stop 95 t35399 t34753))
(.left true 708613281250000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35396 t35376)
(.stop 95 t35396 t35377))
(.stop 95 t35399 t34752)))
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t35384)
(.left true 668793945312500000000000000
(.right false 437500000000000000000000000
(.stop 127 t35401 t35387)
(.right true 41171875000000000000000000
(.stop 95 t35401 t35390)
(.stop 95 t35401 t35389)))
(.right false 437500000000000000000000000
(.stop 95 t35404 t35387)
(.stop 95 t35404 t35388))))
(.left false 968750000000000000000000000
(.stop 95 t35400 t35383)
(.right false 437500000000000000000000000
(.stop 95 t35412 t35385)
(.stop 95 t35412 t35386))))
(.left false 968750000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35408 t35384)
(.stop 95 t35408 t35383))
(.right true 79687500000000000000000000
(.left true 750708007812500000000000000
(.stop 95 t35409 t35384)
(.stop 95 t35410 t35384))
(.stop 95 t35411 t35383))))
(.left true 708613281250000000000000000
(.right false 437500000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t35376)
(.stop 95 t35412 t35376))
(.stop 127 t35421 t35377))
(.right false 437500000000000000000000000
(.stop 95 t35420 t35376)
(.stop 95 t35420 t35377)))))
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35396 t34748)
(.stop 95 t35399 t34748))
(.left true 708613281250000000000000000
(.stop 95 t35396 t34749)
(.stop 95 t35399 t34749)))
(.right false 437500000000000000000000000
(.left true 708613281250000000000000000
(.stop 127 t35421 t34748)
(.stop 95 t35420 t34748))
(.left true 708613281250000000000000000
(.stop 127 t35421 t34749)
(.stop 95 t35420 t34749)))))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.left true 890644531250000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35413 t34753)
(.stop 63 t35413 t34752))
(.stop 63 t35414 t34689))
(.right true 148750000000000000000000000
(.left true 890644531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35417 t34753)
(.stop 95 t35418 t34753))
(.stop 63 t35416 t34753))
(.left true 890644531250000000000000000
(.stop 95 t35415 t34752)
(.stop 63 t35416 t34752))))
(.left false 937500000000000000000000000
(.stop 127 t35422 t34688)
(.left true 890644531250000000000000000
(.stop 95 t35415 t34688)
(.stop 63 t35416 t34688))))))))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 63 t35423 t34683)
(.stop 47 t35424 t34683))
(.left true 1231953125000000000000000000
(.right false 375000000000000000000000000
(.stop 63 t35423 t34684)
(.stop 95 t35423 t34686))
(.stop 47 t35424 t35159)))
(.right false 250000000000000000000000000
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t34683)
(.right false 125000000000000000000000000
(.stop 63 t35426 t34692)
(.stop 63 t35426 t34694)))
(.stop 47 t35427 t34683))
(.left true 1231953125000000000000000000
(.right false 375000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t35425 t34684)
(.left true 1109082031250000000000000000
(.stop 63 t35428 t34684)
(.stop 47 t35429 t34684)))
(.left false 937500000000000000000000000
(.stop 63 t35425 t34686)
(.right true 255000000000000000000000000
(.stop 95 t35426 t34689)
(.stop 63 t35426 t34688))))
(.left false 937500000000000000000000000
(.stop 47 t35430 t35159)
(.stop 47 t35431 t35159)))))))
(.left true 631250000000000000000000000
(.right false 750000000000000000000000000
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 625000000000000000000000000
(.stop 95 t35360 t34779)
(.stop 95 t35360 t34781))
(.right false 625000000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34779)
(.stop 95 t35295 t34779))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34779)
(.stop 95 t35297 t34779)))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34781)
(.stop 95 t35295 t34781))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34781)
(.stop 127 t35297 t34781)))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35360 t34778)
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34778)
(.stop 127 t35295 t34778))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34778)
(.stop 127 t35297 t34778))))
(.left true 412812500000000000000000000
(.stop 127 t35360 t34780)
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34780)
(.stop 127 t35295 t34780))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34780)
(.stop 127 t35297 t34780))))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34779)
(.stop 95 t35303 t34779))
(.left false 937500000000000000000000000
(.stop 95 t35302 t34781)
(.stop 95 t35303 t34781)))
(.right false 625000000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35304 t35440)
(.stop 95 t35304 t35439))
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35440)
(.stop 95 t35344 t35440))
(.stop 95 t35362 t35439)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35313 t35440)
(.stop 95 t35314 t35440))
(.left true 562988281250000000000000000
(.stop 95 t35313 t35439)
(.stop 95 t35314 t35439)))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35440)
(.right false 562500000000000000000000000
(.stop 95 t35320 t35443)
(.stop 95 t35320 t35444)))
(.left false 968750000000000000000000000
(.stop 95 t35325 t35440)
(.right false 562500000000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35443)
(.right true 41171875000000000000000000
(.stop 95 t35327 t35446)
(.stop 95 t35327 t35445)))
(.left true 595981445312500000000000000
(.stop 127 t35326 t35444)
(.right true 41171875000000000000000000
(.stop 95 t35327 t35448)
(.stop 95 t35327 t35447))))))
(.left true 562988281250000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35366 t35441)
(.stop 95 t35366 t35442))
(.left false 968750000000000000000000000
(.stop 95 t35325 t35439)
(.stop 95 t35355 t35439))))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35304 t35450)
(.stop 95 t35304 t35449))
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35450)
(.stop 95 t35344 t35450))
(.stop 95 t35362 t35449)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35313 t35450)
(.stop 95 t35314 t35450))
(.stop 95 t35380 t35449))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35450)
(.right true 41171875000000000000000000
(.stop 95 t35320 t35452)
(.stop 95 t35320 t35451)))
(.left false 968750000000000000000000000
(.stop 95 t35325 t35450)
(.right true 41171875000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35452)
(.stop 127 t35327 t35452))
(.stop 95 t35355 t35451))))
(.left true 562988281250000000000000000
(.stop 95 t35366 t35449)
(.stop 127 t35381 t35449)))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34778)
(.stop 95 t35303 t34778))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35304 t35435)
(.stop 95 t35304 t35436))
(.right false 562500000000000000000000000
(.stop 95 t35362 t35435)
(.stop 95 t35362 t35436)))
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35380 t35435)
(.stop 127 t35380 t35436))
(.right false 562500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t35366 t35435)
(.stop 127 t35381 t35435))
(.left true 562988281250000000000000000
(.stop 95 t35366 t35436)
(.stop 95 t35381 t35436))))))
(.left true 412812500000000000000000000
(.stop 127 t35367 t34780)
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35304 t34780)
(.stop 127 t35362 t34780))
(.left false 937500000000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t35380 t35438)
(.stop 95 t35380 t35437))
(.right true 207187500000000000000000000
(.stop 127 t35382 t35438)
(.stop 95 t35382 t35437))))))))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35360 t35432)
(.stop 127 t35360 t35433))
(.right false 562500000000000000000000000
(.stop 127 t35360 t35284)
(.stop 127 t35360 t35285)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t34776)
(.stop 159 t35295 t34776))
(.left false 812500000000000000000000000
(.stop 159 t35294 t34775)
(.stop 159 t35295 t34775)))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35296 t34776)
(.stop 159 t35296 t34775))
(.right true 318750000000000000000000000
(.stop 159 t35297 t34776)
(.stop 159 t35297 t34775)))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t35360 t34714)
(.stop 191 t35360 t34713))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t34714)
(.stop 127 t35295 t34714))
(.left false 812500000000000000000000000
(.stop 159 t35294 t34713)
(.stop 127 t35295 t34713)))
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35296 t34714)
(.stop 127 t35297 t34714))
(.left false 812500000000000000000000000
(.stop 127 t35296 t34713)
(.stop 127 t35297 t34713))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35367 t35432)
(.stop 127 t35367 t35433))
(.right false 562500000000000000000000000
(.stop 127 t35367 t35284)
(.stop 127 t35367 t35285)))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t35304 t34776)
(.stop 255 t35362 t34776))
(.right false 562500000000000000000000000
(.stop 159 t35434 t35284)
(.stop 159 t35434 t35285)))
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35380 t35432)
(.stop 127 t35380 t35433))
(.stop 159 t35380 t34775))
(.right true 318750000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35382 t35432)
(.stop 127 t35382 t35433))
(.stop 191 t35382 t34775)))))
(.left true 412812500000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t35367 t34714)
(.stop 159 t35367 t34713))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35304 t34714)
(.stop 127 t35362 t34714))
(.left false 937500000000000000000000000
(.stop 127 t35304 t34713)
(.stop 127 t35362 t34713)))
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t35380 t34714)
(.stop 159 t35382 t34714))
(.left false 937500000000000000000000000
(.stop 127 t35380 t34713)
(.stop 127 t35382 t34713))))))))
(.right true 255000000000000000000000000
(.left false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.stop 95 t35360 t34730)
(.right true 79687500000000000000000000
(.stop 95 t35360 t35454)
(.stop 95 t35360 t35453)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34730)
(.stop 95 t35295 t34730))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34730)
(.right true 79687500000000000000000000
(.stop 95 t35297 t35456)
(.stop 95 t35297 t35455))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34732)
(.right true 79687500000000000000000000
(.stop 95 t35295 t35454)
(.stop 95 t35295 t35453)))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34732)
(.right true 79687500000000000000000000
(.stop 95 t35297 t35454)
(.stop 95 t35297 t35453))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35360 t34729)
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34729)
(.stop 127 t35295 t34729))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34729)
(.stop 127 t35297 t34729))))
(.left true 412812500000000000000000000
(.stop 95 t35360 t34731)
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34731)
(.stop 95 t35295 t34731))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34731)
(.stop 127 t35297 t34731))))))
(.right true 148750000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35367 t35456)
(.stop 95 t35367 t35455))
(.right true 79687500000000000000000000
(.stop 95 t35367 t35454)
(.stop 95 t35367 t35453)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35304 t35456)
(.stop 95 t35304 t35455))
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35456)
(.stop 95 t35344 t35456))
(.stop 95 t35362 t35455)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35313 t35456)
(.stop 95 t35314 t35456))
(.stop 95 t35380 t35455))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35456)
(.right true 41171875000000000000000000
(.stop 95 t35320 t35462)
(.stop 95 t35320 t35461)))
(.left false 968750000000000000000000000
(.stop 127 t35325 t35456)
(.right true 41171875000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35462)
(.right false 812500000000000000000000000
(.stop 95 t35327 t35463)
(.stop 95 t35327 t35464)))
(.stop 95 t35355 t35461))))
(.left true 562988281250000000000000000
(.stop 95 t35366 t35455)
(.stop 95 t35381 t35455)))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35304 t35454)
(.stop 95 t35304 t35453))
(.right true 79687500000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35454)
(.stop 127 t35344 t35454))
(.stop 95 t35362 t35453)))
(.left false 937500000000000000000000000
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.stop 95 t35313 t35454)
(.stop 95 t35314 t35454))
(.stop 95 t35380 t35453))
(.right true 79687500000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35319 t35454)
(.right true 41171875000000000000000000
(.stop 95 t35320 t35466)
(.stop 95 t35320 t35465)))
(.left false 968750000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t35325 t35466)
(.stop 95 t35325 t35465))
(.right true 41171875000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35466)
(.right false 937500000000000000000000000
(.stop 95 t35327 t35467)
(.stop 95 t35327 t35468)))
(.stop 95 t35355 t35465))))
(.left true 562988281250000000000000000
(.stop 95 t35366 t35453)
(.stop 95 t35381 t35453)))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35367 t34729)
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35304 t34729)
(.stop 127 t35362 t34729))
(.left false 937500000000000000000000000
(.right true 207187500000000000000000000
(.stop 95 t35380 t35458)
(.stop 95 t35380 t35457))
(.right true 207187500000000000000000000
(.stop 95 t35382 t35458)
(.stop 95 t35382 t35457)))))
(.left true 412812500000000000000000000
(.stop 127 t35367 t34731)
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35304 t34731)
(.stop 127 t35362 t34731))
(.left false 937500000000000000000000000
(.stop 127 t35380 t34731)
(.right true 207187500000000000000000000
(.stop 95 t35382 t35460)
(.stop 95 t35382 t35459))))))))
(.left false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t35360 t34734)
(.stop 159 t35360 t34733))
(.right true 318750000000000000000000000
(.stop 159 t35360 t34736)
(.stop 159 t35360 t34735)))
(.right false 875000000000000000000000000
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t34734)
(.stop 127 t35295 t34734))
(.left false 812500000000000000000000000
(.stop 127 t35294 t34733)
(.stop 127 t35295 t34733)))
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35296 t34734)
(.stop 127 t35297 t34734))
(.left false 812500000000000000000000000
(.stop 127 t35296 t34733)
(.stop 127 t35297 t34733))))
(.left true 503828125000000000000000000
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t34736)
(.stop 127 t35295 t34736))
(.left false 812500000000000000000000000
(.stop 127 t35294 t34735)
(.stop 127 t35295 t34735)))
(.right true 318750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35296 t34736)
(.stop 127 t35297 t34736))
(.left false 812500000000000000000000000
(.stop 159 t35296 t34735)
(.stop 127 t35297 t34735))))))
(.left true 412812500000000000000000000
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35367 t34734)
(.stop 127 t35367 t34733))
(.right true 318750000000000000000000000
(.stop 127 t35367 t34736)
(.stop 127 t35367 t34735)))
(.right false 875000000000000000000000000
(.right true 318750000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35304 t34734)
(.stop 127 t35362 t34734))
(.left false 937500000000000000000000000
(.stop 127 t35380 t34734)
(.stop 127 t35382 t34734)))
(.left true 503828125000000000000000000
(.stop 191 t35434 t34733)
(.left false 937500000000000000000000000
(.stop 127 t35380 t34733)
(.stop 127 t35382 t34733))))
(.right true 318750000000000000000000000
(.left true 503828125000000000000000000
(.stop 255 t35434 t34736)
(.left false 937500000000000000000000000
(.stop 127 t35380 t34736)
(.stop 127 t35382 t34736)))
(.left true 503828125000000000000000000
(.stop 159 t35434 t34735)
(.left false 937500000000000000000000000
(.stop 127 t35380 t34735)
(.stop 127 t35382 t34735)))))))))
(.right false 750000000000000000000000000
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.left false 812500000000000000000000000
(.right true 148750000000000000000000000
(.stop 63 t35391 t34779)
(.stop 95 t35391 t34778))
(.right true 148750000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35392 t34779)
(.stop 63 t35393 t34779))
(.left true 708613281250000000000000000
(.stop 95 t35392 t34778)
(.stop 95 t35393 t34778))))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35391 t34781)
(.left true 708613281250000000000000000
(.stop 95 t35392 t34781)
(.stop 63 t35393 t34781)))
(.left false 812500000000000000000000000
(.stop 95 t35391 t34780)
(.stop 127 t35419 t34780))))
(.right false 625000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35394 t34702)
(.right true 148750000000000000000000000
(.stop 63 t35395 t34779)
(.stop 63 t35395 t34778)))
(.left false 812500000000000000000000000
(.stop 63 t35394 t34704)
(.right true 148750000000000000000000000
(.stop 63 t35395 t34781)
(.stop 63 t35395 t34780)))))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.left false 812500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35469 t34701)
(.stop 95 t35470 t34701))
(.left true 708613281250000000000000000
(.stop 191 t35392 t34701)
(.stop 95 t35393 t34701)))
(.left false 812500000000000000000000000
(.stop 63 t35394 t34701)
(.stop 95 t35395 t34701)))
(.left true 795078125000000000000000000
(.left false 812500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35469 t34703)
(.stop 95 t35470 t34703))
(.right true 318750000000000000000000000
(.stop 127 t35419 t34714)
(.stop 127 t35419 t34713)))
(.left false 812500000000000000000000000
(.stop 63 t35394 t34703)
(.stop 95 t35395 t34703)))))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 625000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35396 t35440)
(.stop 95 t35396 t35439))
(.stop 127 t35399 t34779))
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t35440)
(.left true 668793945312500000000000000
(.right false 562500000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t35401 t35446)
(.stop 95 t35401 t35445))
(.right true 41171875000000000000000000
(.stop 95 t35401 t35448)
(.stop 95 t35401 t35447)))
(.right false 562500000000000000000000000
(.stop 95 t35404 t35443)
(.stop 95 t35404 t35444))))
(.left false 968750000000000000000000000
(.stop 95 t35400 t35439)
(.stop 95 t35412 t35439)))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35408 t35440)
(.left true 750708007812500000000000000
(.stop 95 t35409 t35440)
(.stop 95 t35410 t35440)))
(.left false 968750000000000000000000000
(.stop 95 t35408 t35439)
(.stop 95 t35411 t35439)))))
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.stop 127 t35396 t34778)
(.stop 95 t35399 t34778))
(.left true 708613281250000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35421 t35435)
(.stop 95 t35421 t35436))
(.right false 562500000000000000000000000
(.stop 95 t35420 t35435)
(.stop 95 t35420 t35436)))))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35396 t35450)
(.stop 95 t35396 t35449))
(.right true 79687500000000000000000000
(.stop 95 t35399 t35450)
(.stop 95 t35399 t35449)))
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35400 t35450)
(.left true 668793945312500000000000000
(.right false 687500000000000000000000000
(.right true 41171875000000000000000000
(.stop 95 t35401 t35474)
(.stop 95 t35401 t35473))
(.right true 41171875000000000000000000
(.stop 95 t35401 t35476)
(.stop 95 t35401 t35475)))
(.right false 687500000000000000000000000
(.stop 127 t35404 t35477)
(.right true 41171875000000000000000000
(.stop 95 t35404 t35476)
(.stop 95 t35404 t35475)))))
(.left false 968750000000000000000000000
(.stop 95 t35400 t35449)
(.stop 95 t35412 t35449)))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35408 t35450)
(.left true 750708007812500000000000000
(.stop 95 t35409 t35450)
(.stop 95 t35410 t35450)))
(.stop 95 t35420 t35449))))
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35396 t34780)
(.stop 95 t35399 t34780))
(.left true 708613281250000000000000000
(.right true 207187500000000000000000000
(.stop 95 t35421 t35438)
(.stop 95 t35421 t35437))
(.stop 127 t35420 t34780)))))
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.left true 890644531250000000000000000
(.stop 63 t35413 t34779)
(.stop 63 t35414 t34779))
(.stop 95 t35422 t34778))
(.right true 148750000000000000000000000
(.left true 890644531250000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35417 t34779)
(.stop 95 t35418 t34779))
(.stop 63 t35416 t34779))
(.left true 890644531250000000000000000
(.stop 95 t35415 t34778)
(.stop 63 t35416 t34778))))
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.left true 890644531250000000000000000
(.stop 95 t35413 t34781)
(.stop 63 t35414 t34781))
(.stop 95 t35422 t34780))
(.right true 148750000000000000000000000
(.left true 890644531250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35415 t35450)
(.stop 95 t35415 t35449))
(.stop 63 t35416 t34781))
(.stop 127 t35478 t34780)))))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35396 t34776)
(.stop 127 t35396 t34775))
(.stop 127 t35399 t34701))
(.right true 318750000000000000000000000
(.left true 708613281250000000000000000
(.stop 127 t35421 t34776)
(.stop 95 t35420 t34776))
(.left true 708613281250000000000000000
(.stop 127 t35421 t34775)
(.stop 95 t35420 t34775))))
(.left false 937500000000000000000000000
(.stop 95 t35422 t34701)
(.left true 890644531250000000000000000
(.stop 95 t35415 t34701)
(.stop 63 t35416 t34701))))
(.left true 795078125000000000000000000
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 159 t35471 t34714)
(.stop 127 t35471 t34713))
(.right true 318750000000000000000000000
(.stop 191 t35472 t34714)
(.stop 127 t35472 t34713)))
(.left false 937500000000000000000000000
(.stop 95 t35422 t34703)
(.left true 890644531250000000000000000
(.stop 95 t35415 t34703)
(.stop 63 t35416 t34703)))))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35479 t34700)
(.stop 47 t35480 t34700))
(.right true 255000000000000000000000000
(.stop 63 t35423 t34704)
(.stop 47 t35423 t34703)))
(.stop 47 t35424 t35195))
(.left true 1231953125000000000000000000
(.right false 625000000000000000000000000
(.left false 937500000000000000000000000
(.right true 255000000000000000000000000
(.stop 63 t35425 t34702)
(.stop 47 t35425 t34701))
(.right true 255000000000000000000000000
(.stop 95 t35426 t34702)
(.stop 63 t35426 t34701)))
(.right true 255000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t34704)
(.left true 1109082031250000000000000000
(.stop 63 t35428 t34704)
(.stop 47 t35429 t34704)))
(.stop 95 t35481 t34703)))
(.left false 937500000000000000000000000
(.stop 47 t35430 t35195)
(.right false 625000000000000000000000000
(.stop 47 t35431 t34700)
(.stop 47 t35431 t35191))))))
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35391 t34730)
(.left true 708613281250000000000000000
(.stop 95 t35392 t34730)
(.stop 95 t35393 t34730)))
(.left false 812500000000000000000000000
(.stop 95 t35391 t34729)
(.stop 127 t35419 t34729)))
(.right true 148750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35391 t34732)
(.left true 708613281250000000000000000
(.stop 95 t35392 t34732)
(.stop 95 t35393 t34732)))
(.left false 812500000000000000000000000
(.stop 95 t35391 t34731)
(.stop 127 t35419 t34731))))
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35394 t34718)
(.right true 148750000000000000000000000
(.stop 63 t35395 t34730)
(.stop 63 t35395 t34729)))
(.left false 812500000000000000000000000
(.stop 95 t35394 t34724)
(.right true 148750000000000000000000000
(.stop 95 t35395 t34732)
(.stop 63 t35395 t34731)))))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 95 t35391 t34734)
(.stop 127 t35391 t34733))
(.right true 318750000000000000000000000
(.stop 127 t35419 t34734)
(.stop 127 t35419 t34733)))
(.left false 812500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35391 t34736)
(.stop 127 t35391 t34735))
(.right true 318750000000000000000000000
(.stop 127 t35419 t34736)
(.stop 127 t35419 t34735))))
(.right false 875000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35394 t34717)
(.stop 95 t35395 t34717))
(.left false 812500000000000000000000000
(.stop 63 t35394 t34722)
(.stop 95 t35395 t34722)))))
(.right true 255000000000000000000000000
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35396 t35456)
(.stop 95 t35396 t35455))
(.right true 79687500000000000000000000
(.stop 95 t35399 t35456)
(.stop 95 t35399 t35455)))
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.left true 668793945312500000000000000
(.stop 95 t35405 t35456)
(.stop 95 t35406 t35456))
(.left true 668793945312500000000000000
(.right true 41171875000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35401 t35463)
(.stop 95 t35401 t35464))
(.stop 95 t35401 t35461))
(.right true 41171875000000000000000000
(.stop 95 t35404 t35462)
(.stop 95 t35404 t35461))))
(.stop 95 t35421 t35455))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35408 t35456)
(.left true 750708007812500000000000000
(.right false 812500000000000000000000000
(.stop 95 t35409 t35482)
(.stop 95 t35409 t35483))
(.stop 95 t35410 t35456)))
(.stop 95 t35420 t35455))))
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35396 t34729)
(.stop 95 t35399 t34729))
(.left true 708613281250000000000000000
(.stop 127 t35421 t34729)
(.stop 95 t35420 t34729))))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35396 t35454)
(.stop 95 t35396 t35453))
(.right true 79687500000000000000000000
(.stop 95 t35399 t35454)
(.stop 95 t35399 t35453)))
(.left true 708613281250000000000000000
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35400 t35484)
(.stop 95 t35400 t35485))
(.right false 937500000000000000000000000
(.left true 668793945312500000000000000
(.right true 41171875000000000000000000
(.stop 95 t35401 t35467)
(.stop 95 t35401 t35486))
(.right true 41171875000000000000000000
(.stop 95 t35404 t35467)
(.stop 95 t35404 t35486)))
(.right true 41171875000000000000000000
(.left true 668793945312500000000000000
(.stop 95 t35401 t35468)
(.stop 95 t35404 t35468))
(.stop 95 t35412 t35487))))
(.stop 95 t35421 t35453))
(.right true 79687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t35408 t35454)
(.left true 750708007812500000000000000
(.right false 937500000000000000000000000
(.stop 95 t35409 t35484)
(.stop 95 t35409 t35485))
(.stop 95 t35410 t35454)))
(.stop 95 t35420 t35453))))
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35396 t34731)
(.stop 95 t35399 t34731))
(.left true 708613281250000000000000000
(.stop 95 t35421 t34731)
(.stop 95 t35420 t34731)))))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 148750000000000000000000000
(.left true 890644531250000000000000000
(.stop 95 t35413 t34730)
(.stop 63 t35414 t34730))
(.stop 95 t35422 t34729))
(.right true 148750000000000000000000000
(.left true 890644531250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35415 t35456)
(.stop 63 t35415 t35455))
(.stop 95 t35416 t34730))
(.stop 95 t35478 t34729)))
(.right true 148750000000000000000000000
(.left false 937500000000000000000000000
(.left true 890644531250000000000000000
(.stop 95 t35413 t34732)
(.stop 63 t35414 t34732))
(.left true 890644531250000000000000000
(.right true 79687500000000000000000000
(.stop 95 t35415 t35454)
(.stop 63 t35415 t35453))
(.stop 95 t35416 t34732)))
(.left false 937500000000000000000000000
(.stop 95 t35422 t34731)
(.stop 95 t35478 t34731)))))
(.left true 795078125000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.right true 318750000000000000000000000
(.stop 127 t35471 t34734)
(.stop 127 t35471 t34733))
(.right true 318750000000000000000000000
(.stop 127 t35472 t34734)
(.stop 127 t35472 t34733)))
(.right true 318750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35471 t34736)
(.stop 127 t35472 t34736))
(.left false 937500000000000000000000000
(.stop 127 t35471 t34735)
(.stop 95 t35472 t34735))))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35422 t34717)
(.stop 127 t35478 t34717))
(.left false 937500000000000000000000000
(.stop 95 t35422 t34722)
(.stop 127 t35478 t34722))))))
(.left false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.right false 875000000000000000000000000
(.right true 255000000000000000000000000
(.stop 95 t35423 t34718)
(.stop 47 t35423 t34717))
(.right true 255000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35479 t34724)
(.stop 63 t35480 t34724))
(.stop 47 t35423 t34722)))
(.right false 875000000000000000000000000
(.stop 47 t35424 t35204)
(.stop 47 t35424 t35206)))
(.left true 1231953125000000000000000000
(.right true 255000000000000000000000000
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t34718)
(.right true 148750000000000000000000000
(.stop 63 t35426 t34730)
(.stop 63 t35426 t34729)))
(.left false 937500000000000000000000000
(.stop 95 t35425 t34724)
(.right true 148750000000000000000000000
(.stop 63 t35426 t34732)
(.stop 63 t35426 t34731))))
(.right false 875000000000000000000000000
(.stop 95 t35481 t34717)
(.stop 63 t35481 t34722)))
(.right false 875000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t35430 t35204)
(.stop 47 t35431 t35204))
(.left false 937500000000000000000000000
(.stop 47 t35430 t35206)
(.stop 63 t35431 t35206))))))))))
(.left false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left true 2160312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35488 t35183)
(.stop 31 t35489 t35183))
(.left false 625000000000000000000000000
(.stop 23 t35490 t35183)
(.stop 23 t35491 t35183)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35488 t35195)
(.stop 31 t35489 t35195))
(.left false 625000000000000000000000000
(.stop 31 t35488 t35207)
(.stop 31 t35489 t35207)))
(.left false 625000000000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t35490 t35195)
(.stop 23 t35490 t35207))
(.right false 750000000000000000000000000
(.stop 23 t35491 t35195)
(.stop 23 t35491 t35207)))))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35492 t35183)
(.stop 23 t35493 t35183))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35494 t35241)
(.stop 23 t35495 t35241))
(.left false 625000000000000000000000000
(.stop 15 t35496 t35241)
(.stop 15 t35497 t35241)))))
(.left true 2961250000000000000000000000
(.right false 500000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t35498 t35183)
(.stop 23 t35499 t35183))
(.stop 23 t35500 t35183))
(.left true 2160312500000000000000000000
(.left true 1814453125000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t35501 t34683)
(.stop 31 t35501 t35159))
(.stop 31 t35502 t35183))
(.stop 31 t35503 t35183)))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t35498 t35195)
(.stop 23 t35499 t35195))
(.left true 1814453125000000000000000000
(.stop 31 t35498 t35207)
(.stop 23 t35499 t35207)))
(.right false 750000000000000000000000000
(.stop 23 t35500 t35195)
(.stop 23 t35500 t35207)))
(.left true 2160312500000000000000000000
(.right false 750000000000000000000000000
(.left true 1814453125000000000000000000
(.stop 47 t35501 t35195)
(.stop 23 t35502 t35195))
(.left true 1814453125000000000000000000
(.stop 63 t35501 t35207)
(.stop 31 t35502 t35207)))
(.right false 750000000000000000000000000
(.stop 31 t35503 t35195)
(.stop 47 t35503 t35207)))))
(.left false 875000000000000000000000000
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 15 t35504 t35183)
(.stop 15 t35505 t35183))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 15 t35504 t35195)
(.stop 15 t35504 t35207))
(.stop 23 t35505 t35241)))
(.right false 500000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35506 t35183)
(.stop 15 t35507 t35183))
(.left true 3907812500000000000000000000
(.right false 750000000000000000000000000
(.stop 23 t35506 t35195)
(.stop 23 t35506 t35207))
(.left true 4435703125000000000000000000
(.stop 15 t35508 t35241)
(.stop 15 t35509 t35241)))))))))

theorem tree01_ok : Route.test 92 359 61274057879493 tree01 x0 y1 = true := by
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
(.stop 47 t35149 t34788)
(.stop 47 t35149 t34789))
(.right false 125000000000000000000000000
(.stop 47 t35150 t34788)
(.left true 412812500000000000000000000
(.stop 47 t35153 t34789)
(.stop 47 t35154 t34789))))
(.right true 995312500000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35510 t34798)
(.stop 47 t35510 t34799))
(.stop 31 t35510 t34800)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35158 t35511)
(.stop 47 t35160 t35511))
(.stop 31 t35161 t35511))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t35157 t34796)
(.stop 23 t35157 t34800))
(.stop 23 t35161 t35512))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t35149 t34801)
(.stop 47 t35149 t34802))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t35153 t34801)
(.stop 47 t35153 t34802))
(.right true 412812500000000000000000000
(.stop 47 t35154 t34801)
(.stop 47 t35154 t34802))))
(.left false 125000000000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t35149 t34804)
(.left true 412812500000000000000000000
(.stop 63 t35151 t34865)
(.stop 47 t35152 t34865)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35153 t34804)
(.stop 159 t35153 t34865))
(.right true 412812500000000000000000000
(.stop 63 t35154 t34804)
(.stop 63 t35154 t34865)))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35158 t35513)
(.stop 47 t35160 t35513))
(.left false 125000000000000000000000000
(.stop 47 t35158 t34803)
(.stop 47 t35160 t34803)))
(.stop 47 t35161 t35514)))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35149 t34816)
(.stop 47 t35150 t34816))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35149 t34817)
(.stop 47 t35149 t34818))
(.right true 795078125000000000000000000
(.stop 47 t35150 t34817)
(.stop 47 t35150 t34818))))
(.right false 375000000000000000000000000
(.stop 31 t35510 t34822)
(.stop 47 t35510 t34823)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 31 t35157 t35515)
(.stop 23 t35161 t35515))
(.stop 31 t35516 t35517)))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35162 t34788)
(.stop 47 t35163 t34788))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35162 t34792)
(.stop 47 t35163 t34792))
(.left true 412812500000000000000000000
(.stop 47 t35162 t34793)
(.stop 47 t35163 t34793))))
(.right false 125000000000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35165 t34788)
(.right true 412812500000000000000000000
(.stop 63 t35226 t34790)
(.stop 47 t35226 t34791)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35165 t34792)
(.stop 159 t35226 t34792))
(.left true 412812500000000000000000000
(.stop 63 t35165 t34793)
(.stop 63 t35226 t34793)))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35518 t34798)
(.stop 47 t35518 t34799))
(.right false 125000000000000000000000000
(.stop 47 t35164 t34798)
(.stop 47 t35164 t34799)))
(.stop 47 t35519 t34800)))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35177 t34788)
(.stop 47 t35177 t34789))
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35178 t34788)
(.stop 47 t35179 t34788))
(.left true 795078125000000000000000000
(.stop 47 t35178 t34789)
(.stop 47 t35179 t34789))))
(.left false 375000000000000000000000000
(.stop 31 t35182 t35511)
(.stop 47 t35184 t35511)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 31 t35520 t34796)
(.stop 23 t35520 t34800))
(.stop 31 t35521 t35512))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35162 t34801)
(.stop 95 t35162 t34802))
(.right true 412812500000000000000000000
(.stop 95 t35163 t34801)
(.stop 63 t35163 t34802)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35208 t34804)
(.stop 95 t35209 t34804))
(.right true 503828125000000000000000000
(.stop 95 t35162 t34805)
(.stop 63 t35162 t34806)))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35210 t34804)
(.stop 95 t35172 t34804))
(.left false 312500000000000000000000000
(.stop 63 t35210 t34865)
(.stop 95 t35172 t34865)))))
(.right false 375000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t35165 t34847)
(.stop 95 t35165 t34848))
(.left true 503828125000000000000000000
(.stop 95 t35166 t34801)
(.stop 63 t35167 t34801)))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t35165 t34849)
(.stop 95 t35165 t34811))
(.right false 312500000000000000000000000
(.stop 63 t35226 t34849)
(.stop 95 t35226 t34811))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35173 t34804)
(.stop 95 t35174 t34804))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35165 t34814)
(.stop 95 t35165 t34815))
(.right false 437500000000000000000000000
(.stop 63 t35165 t34852)
(.stop 63 t35165 t34853))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35175 t34804)
(.stop 95 t35176 t34804))
(.left false 437500000000000000000000000
(.stop 63 t35213 t34804)
(.stop 63 t35214 t34804)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35166 t34805)
(.stop 63 t35166 t34806))
(.stop 63 t35167 t34865))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35518 t34819)
(.stop 31 t35518 t34820))
(.right true 795078125000000000000000000
(.stop 47 t35164 t34819)
(.stop 47 t35164 t34820)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35162 t34817)
(.stop 47 t35163 t34817))
(.stop 47 t35518 t34818))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35165 t34817)
(.stop 47 t35226 t34817))
(.stop 47 t35164 t34818))))
(.right false 375000000000000000000000000
(.stop 31 t35519 t34822)
(.stop 63 t35519 t34823))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35180 t35513)
(.stop 31 t35181 t35513))
(.left true 795078125000000000000000000
(.stop 47 t35180 t34803)
(.stop 47 t35181 t34803)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t35178 t34801)
(.stop 47 t35178 t34802))
(.stop 47 t35179 t35513))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35178 t34804)
(.stop 47 t35178 t34865))
(.stop 47 t35179 t34803))))
(.left false 375000000000000000000000000
(.stop 31 t35182 t35514)
(.stop 63 t35184 t35514)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t35177 t35515)
(.stop 31 t35522 t35515))
(.stop 23 t35520 t35517))
(.stop 31 t35521 t35523))))))
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35510 t34874)
(.stop 23 t35516 t34874))
(.stop 23 t35524 t34875))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35519 t34874)
(.stop 23 t35525 t34874))
(.stop 31 t35526 t34875)))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t35510 t34876)
(.stop 23 t35516 t34876))
(.left true 631250000000000000000000000
(.stop 31 t35519 t34876)
(.stop 23 t35525 t34876)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35510 t34877)
(.stop 15 t35516 t34877))
(.left true 631250000000000000000000000
(.stop 23 t35519 t34877)
(.stop 15 t35525 t34877)))))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t35524 t34878)
(.stop 23 t35526 t34878))
(.left false 250000000000000000000000000
(.stop 15 t35524 t34879)
(.stop 15 t35526 t34879)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 23 t35524 t34881)
(.stop 23 t35526 t34881))
(.right false 375000000000000000000000000
(.stop 23 t35527 t35528)
(.stop 23 t35527 t35529))))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35235 t35511)
(.stop 23 t35235 t35512))
(.stop 23 t35236 t35530))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35235 t35514)
(.stop 23 t35235 t35523))
(.stop 31 t35236 t35531)))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t35237 t35511)
(.stop 23 t35237 t35512))
(.right true 631250000000000000000000000
(.stop 31 t35237 t35514)
(.stop 23 t35237 t35523)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35238 t35511)
(.stop 15 t35238 t35512))
(.right true 631250000000000000000000000
(.stop 23 t35238 t35514)
(.stop 15 t35238 t35523)))))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t35239 t35530)
(.stop 23 t35239 t35531))
(.right false 250000000000000000000000000
(.stop 15 t35240 t35530)
(.stop 15 t35240 t35531)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 23 t35242 t35530)
(.stop 23 t35242 t35531))
(.left false 375000000000000000000000000
(.stop 23 t35532 t35533)
(.stop 23 t35534 t35533)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t35535 t35536)
(.stop 15 t35535 t35537))
(.right false 250000000000000000000000000
(.stop 15 t35538 t35536)
(.stop 15 t35538 t35537)))
(.right false 250000000000000000000000000
(.stop 15 t35539 t35540)
(.right true 3907812500000000000000000000
(.stop 11 t35539 t34881)
(.stop 11 t35539 t34882))))
(.right true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35541 t35542)
(.left true 3907812500000000000000000000
(.stop 11 t35242 t35542)
(.stop 11 t35243 t35542)))
(.left false 250000000000000000000000000
(.stop 23 t35541 t35543)
(.right false 250000000000000000000000000
(.stop 11 t35544 t35540)
(.stop 11 t35544 t35545)))))))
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
(.stop 63 t35151 t34883)
(.right true 503828125000000000000000000
(.stop 63 t35151 t34894)
(.stop 63 t35151 t34887)))
(.right true 412812500000000000000000000
(.stop 63 t35152 t34883)
(.stop 63 t35152 t34884)))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t35153 t34883)
(.right true 503828125000000000000000000
(.stop 95 t35153 t34894)
(.stop 95 t35153 t34887)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35155 t34883)
(.stop 47 t35156 t34883))
(.left true 503828125000000000000000000
(.stop 63 t35155 t34884)
(.stop 47 t35156 t34884)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t35151 t34888)
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35151 t34892)
(.stop 63 t35151 t34893))
(.right false 687500000000000000000000000
(.stop 63 t35151 t34890)
(.stop 63 t35151 t34891))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35185 t34888)
(.stop 47 t35186 t34888))
(.left true 503828125000000000000000000
(.stop 63 t35185 t35546)
(.stop 47 t35186 t35546))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35187 t34888)
(.stop 95 t35188 t34888))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35187 t34889)
(.stop 127 t35188 t34889))
(.right false 687500000000000000000000000
(.stop 95 t35153 t34890)
(.left false 187500000000000000000000000
(.stop 63 t35187 t34891)
(.stop 95 t35188 t34891)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35189 t34888)
(.stop 63 t35190 t34888))
(.stop 63 t35156 t34888))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35155 t34889)
(.stop 63 t35155 t34899))
(.stop 63 t35156 t35546))))))
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t35158 t35547)
(.left true 795078125000000000000000000
(.stop 47 t35192 t35547)
(.stop 31 t35193 t35547)))
(.left false 125000000000000000000000000
(.stop 63 t35158 t35548)
(.left true 795078125000000000000000000
(.stop 63 t35192 t35548)
(.stop 47 t35193 t35548))))
(.left false 125000000000000000000000000
(.stop 47 t35194 t35549)
(.stop 47 t35196 t35549))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t35149 t34900)
(.stop 47 t35149 t34901))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35153 t34900)
(.stop 47 t35154 t34900))
(.stop 47 t35150 t34901)))
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35151 t34902)
(.stop 47 t35152 t34902))
(.left true 412812500000000000000000000
(.stop 47 t35151 t34905)
(.stop 47 t35152 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35153 t34903)
(.stop 63 t35153 t34904))
(.stop 47 t35154 t34902))
(.left true 412812500000000000000000000
(.stop 47 t35153 t34905)
(.stop 47 t35154 t34905)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35510 t34911)
(.stop 31 t35510 t34912))
(.right true 1231953125000000000000000000
(.stop 47 t35510 t34913)
(.stop 31 t35510 t34914))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t35157 t35550)
(.stop 31 t35157 t35551))
(.stop 23 t35161 t35552))
(.right false 625000000000000000000000000
(.stop 23 t35516 t34910)
(.stop 31 t35516 t35553)))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35208 t34883)
(.stop 95 t35209 t34883))
(.right true 503828125000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35208 t34894)
(.stop 95 t35209 t34894))
(.right false 562500000000000000000000000
(.stop 63 t35162 t34895)
(.stop 95 t35162 t34896))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35170 t34883)
(.stop 63 t35171 t34883))
(.left true 503828125000000000000000000
(.stop 95 t35211 t34883)
(.stop 63 t35212 t34883)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35170 t34884)
(.stop 47 t35171 t34884))
(.left true 503828125000000000000000000
(.stop 95 t35211 t34884)
(.stop 47 t35212 t34884)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t35208 t34888)
(.stop 159 t35209 t34888))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35208 t34892)
(.stop 95 t35208 t34893))
(.right false 687500000000000000000000000
(.stop 63 t35208 t34890)
(.stop 95 t35208 t34891)))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35209 t34892)
(.stop 95 t35209 t34893))
(.right false 687500000000000000000000000
(.stop 95 t35209 t34890)
(.stop 95 t35209 t34891)))))
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35170 t34888)
(.stop 63 t35171 t34888))
(.left true 503828125000000000000000000
(.stop 95 t35211 t34888)
(.stop 95 t35212 t34888)))
(.left false 312500000000000000000000000
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35170 t34889)
(.stop 63 t35170 t34899))
(.stop 63 t35171 t35546))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35211 t34889)
(.stop 63 t35211 t34899))
(.stop 63 t35212 t35546))))))
(.right false 625000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t35173 t34883)
(.stop 127 t35174 t34883))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t35173 t34894)
(.stop 127 t35174 t34894))
(.right false 562500000000000000000000000
(.stop 95 t35165 t34895)
(.stop 95 t35165 t34896))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35175 t34883)
(.stop 95 t35176 t34883))
(.left false 437500000000000000000000000
(.stop 63 t35213 t34883)
(.stop 95 t35214 t34883)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35166 t34894)
(.stop 63 t35166 t34887))
(.stop 95 t35167 t34884))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t35173 t34888)
(.stop 255 t35174 t34888))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35173 t34892)
(.stop 95 t35173 t34893))
(.right false 687500000000000000000000000
(.stop 95 t35174 t34892)
(.stop 95 t35174 t34893)))
(.right false 687500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35173 t34890)
(.stop 95 t35174 t34890))
(.left false 437500000000000000000000000
(.stop 95 t35173 t34891)
(.stop 95 t35174 t34891)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t35175 t34888)
(.stop 159 t35176 t34888))
(.left false 437500000000000000000000000
(.stop 95 t35213 t34888)
(.stop 127 t35214 t34888)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35175 t34889)
(.stop 95 t35176 t34889))
(.stop 95 t35166 t34899))
(.left false 437500000000000000000000000
(.stop 63 t35213 t35546)
(.stop 95 t35214 t35546)))))))
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t35180 t34883)
(.stop 47 t35180 t34884))
(.stop 47 t35181 t35547))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35180 t34888)
(.stop 47 t35180 t35546))
(.stop 47 t35181 t35548)))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35178 t34883)
(.stop 47 t35178 t34884))
(.stop 47 t35179 t35547))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t35229 t34888)
(.stop 63 t35230 t34888))
(.stop 47 t35178 t35546))
(.stop 63 t35179 t35548))))
(.left false 375000000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t35182 t35547)
(.stop 31 t35182 t35548))
(.right false 625000000000000000000000000
(.stop 47 t35184 t35547)
(.stop 47 t35184 t35548)))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35162 t34900)
(.stop 47 t35163 t34900))
(.stop 47 t35518 t34901))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35165 t34900)
(.stop 47 t35226 t34900))
(.stop 63 t35164 t34901)))
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 63 t35162 t34903)
(.stop 95 t35162 t34904))
(.stop 63 t35163 t34902))
(.left true 412812500000000000000000000
(.stop 63 t35162 t34905)
(.stop 47 t35163 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35165 t34903)
(.stop 95 t35165 t34904))
(.stop 63 t35226 t34902))
(.left true 412812500000000000000000000
(.stop 63 t35165 t34905)
(.stop 47 t35226 t34905)))))
(.right false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35519 t34911)
(.stop 31 t35519 t34912))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35518 t34913)
(.stop 31 t35518 t34914))
(.right true 1231953125000000000000000000
(.stop 47 t35164 t34913)
(.stop 31 t35164 t34914)))))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t35520 t35550)
(.stop 47 t35520 t35551))
(.stop 23 t35521 t35552))
(.left true 995312500000000000000000000
(.stop 31 t35520 t35554)
(.stop 23 t35521 t35554))))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35197 t34999)
(.stop 95 t35198 t34999))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35151 t34933)
(.left false 62500000000000000000000000
(.stop 95 t35197 t34934)
(.stop 95 t35198 t34934)))
(.right false 812500000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t35197 t34935)
(.stop 63 t35198 t34935))
(.left false 62500000000000000000000000
(.stop 95 t35197 t34936)
(.right true 562988281250000000000000000
(.stop 95 t35198 t34939)
(.stop 95 t35198 t34940))))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35185 t34999)
(.stop 63 t35186 t34999))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35185 t35555)
(.stop 63 t35185 t35556))
(.stop 63 t35186 t35557))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35187 t34931)
(.stop 95 t35187 t34932))
(.right false 812500000000000000000000000
(.stop 95 t35188 t34931)
(.stop 95 t35188 t34932)))
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35187 t34933)
(.stop 127 t35187 t34934))
(.right false 812500000000000000000000000
(.stop 95 t35188 t34933)
(.left false 218750000000000000000000000
(.stop 95 t35558 t34934)
(.stop 95 t35559 t34934))))
(.left false 187500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35187 t34935)
(.right true 562988281250000000000000000
(.stop 95 t35187 t34939)
(.stop 95 t35187 t34940)))
(.right false 812500000000000000000000000
(.stop 95 t35188 t34935)
(.right true 562988281250000000000000000
(.stop 95 t35188 t34939)
(.stop 95 t35188 t34940))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35189 t34999)
(.stop 63 t35201 t34999))
(.left true 503828125000000000000000000
(.stop 95 t35190 t34999)
(.stop 63 t35202 t34999)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35189 t35555)
(.stop 95 t35190 t35555))
(.stop 95 t35155 t35556))
(.stop 95 t35156 t35557)))))
(.left false 125000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 62500000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35197 t34941)
(.stop 95 t35197 t34942))
(.right false 937500000000000000000000000
(.stop 95 t35198 t34941)
(.stop 95 t35198 t34942)))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35197 t34944)
(.stop 95 t35197 t34978))
(.right true 453769531250000000000000000
(.stop 95 t35198 t34944)
(.left false 93750000000000000000000000
(.stop 95 t35560 t34978)
(.stop 95 t35561 t34978))))
(.left false 62500000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35197 t34947)
(.right false 968750000000000000000000000
(.stop 95 t35197 t34948)
(.left false 31250000000000000000000000
(.stop 95 t35562 t34949)
(.stop 95 t35563 t34949))))
(.left false 93750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35560 t34947)
(.right false 968750000000000000000000000
(.stop 95 t35560 t34948)
(.stop 95 t35560 t34949)))
(.right true 453769531250000000000000000
(.stop 95 t35561 t34947)
(.right false 968750000000000000000000000
(.stop 95 t35561 t34948)
(.left true 358203125000000000000000000
(.stop 95 t35564 t34949)
(.stop 63 t35565 t34949)))))))
(.right false 937500000000000000000000000
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t35197 t34954)
(.stop 95 t35197 t34955))
(.right false 906250000000000000000000000
(.stop 95 t35197 t34956)
(.stop 95 t35197 t34957)))
(.right true 562988281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t35198 t34954)
(.left false 93750000000000000000000000
(.stop 95 t35560 t34955)
(.stop 95 t35561 t34955)))
(.right false 906250000000000000000000000
(.stop 95 t35198 t34956)
(.left false 93750000000000000000000000
(.stop 95 t35560 t34957)
(.stop 95 t35561 t34957)))))
(.left false 62500000000000000000000000
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t35562 t34958)
(.stop 95 t35563 t34958))
(.left false 31250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35566 t34960)
(.stop 63 t35567 t34960))
(.left true 358203125000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t35568 t34962)
(.stop 95 t35568 t34963))
(.stop 63 t35569 t34960))))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35570 t34964)
(.stop 63 t35571 t34964))
(.left true 358203125000000000000000000
(.left false 31250000000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35566 t34965)
(.stop 95 t35566 t34966))
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t35568 t34967)
(.stop 95 t35568 t34969))
(.right false 984375000000000000000000000
(.stop 95 t35568 t34971)
(.stop 95 t35568 t34972))))
(.stop 63 t35571 t34994))))
(.right true 562988281250000000000000000
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35572 t34958)
(.stop 63 t35573 t34958))
(.left true 358203125000000000000000000
(.stop 95 t35564 t34958)
(.stop 63 t35565 t34958)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t35572 t34962)
(.stop 95 t35572 t34963))
(.stop 63 t35573 t34960))
(.left true 358203125000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t35564 t34962)
(.stop 127 t35564 t34963))
(.stop 63 t35565 t34960))))
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35572 t34964)
(.stop 63 t35573 t34964))
(.left true 358203125000000000000000000
(.stop 95 t35564 t34964)
(.stop 63 t35565 t34964)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t35572 t34967)
(.stop 95 t35572 t34969))
(.right false 984375000000000000000000000
(.stop 95 t35572 t34971)
(.stop 127 t35572 t34972)))
(.stop 63 t35573 t34994))
(.left true 358203125000000000000000000
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t35564 t34967)
(.stop 127 t35564 t34969))
(.right false 984375000000000000000000000
(.stop 95 t35564 t34971)
(.stop 127 t35564 t34972)))
(.stop 63 t35565 t34994)))))))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t35199 t35006)
(.stop 63 t35200 t35006))
(.stop 63 t35186 t35006))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35185 t34943)
(.stop 63 t35185 t35019))
(.right true 503828125000000000000000000
(.stop 63 t35185 t35002)
(.stop 63 t35185 t35021)))
(.stop 95 t35186 t35574))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35187 t34941)
(.stop 95 t35187 t34942))
(.right false 937500000000000000000000000
(.stop 95 t35188 t34941)
(.stop 191 t35188 t34942)))
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.left false 156250000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35575 t34944)
(.stop 95 t35575 t34978))
(.right true 453769531250000000000000000
(.stop 95 t35576 t34944)
(.stop 95 t35576 t34978)))
(.right true 562988281250000000000000000
(.left false 156250000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t35575 t34954)
(.stop 95 t35575 t34955))
(.right false 906250000000000000000000000
(.stop 95 t35576 t34954)
(.stop 95 t35576 t34955)))
(.right false 906250000000000000000000000
(.stop 95 t35187 t34956)
(.left false 156250000000000000000000000
(.stop 95 t35575 t34957)
(.stop 95 t35576 t34957)))))
(.right true 503828125000000000000000000
(.left false 156250000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35575 t34947)
(.right false 968750000000000000000000000
(.stop 95 t35575 t34948)
(.left true 358203125000000000000000000
(.stop 95 t35577 t34949)
(.stop 95 t35578 t34949))))
(.right true 453769531250000000000000000
(.stop 95 t35576 t34947)
(.right false 968750000000000000000000000
(.stop 95 t35576 t34948)
(.left true 358203125000000000000000000
(.stop 95 t35579 t34949)
(.stop 95 t35580 t34949)))))
(.right true 562988281250000000000000000
(.left false 156250000000000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35577 t34958)
(.stop 63 t35578 t34958))
(.left true 358203125000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t35577 t34962)
(.stop 159 t35577 t34963))
(.stop 95 t35578 t34960)))
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35579 t34958)
(.stop 95 t35580 t34958))
(.left true 358203125000000000000000000
(.right true 532270507812500000000000000
(.stop 95 t35579 t34962)
(.stop 127 t35579 t34963))
(.stop 95 t35580 t34960))))
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35577 t34964)
(.stop 63 t35578 t34964))
(.left true 358203125000000000000000000
(.stop 95 t35579 t34964)
(.stop 63 t35580 t34964)))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right true 595981445312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t35577 t34967)
(.stop 127 t35577 t34969))
(.right false 984375000000000000000000000
(.stop 95 t35577 t34971)
(.stop 127 t35577 t34972)))
(.stop 63 t35578 t34994))
(.left true 358203125000000000000000000
(.right true 595981445312500000000000000
(.stop 127 t35579 t34965)
(.stop 127 t35579 t34966))
(.stop 95 t35580 t34994)))))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 218750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35558 t34944)
(.stop 127 t35558 t34978))
(.right true 453769531250000000000000000
(.stop 95 t35559 t34944)
(.stop 127 t35559 t34978)))
(.left false 218750000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35558 t34947)
(.right false 968750000000000000000000000
(.stop 95 t35558 t34948)
(.left true 358203125000000000000000000
(.stop 95 t35581 t34949)
(.stop 95 t35582 t34949))))
(.right true 453769531250000000000000000
(.stop 95 t35559 t34947)
(.left true 358203125000000000000000000
(.stop 127 t35583 t34983)
(.stop 95 t35584 t34983)))))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.left false 218750000000000000000000000
(.right false 906250000000000000000000000
(.stop 95 t35558 t34954)
(.stop 95 t35558 t34955))
(.stop 127 t35559 t34952))
(.right false 906250000000000000000000000
(.stop 95 t35188 t34956)
(.left false 218750000000000000000000000
(.stop 95 t35558 t34957)
(.stop 95 t35559 t34957))))
(.right true 562988281250000000000000000
(.left false 218750000000000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35581 t34958)
(.stop 95 t35582 t34958))
(.left true 358203125000000000000000000
(.stop 127 t35581 t34960)
(.stop 95 t35582 t34960)))
(.right false 968750000000000000000000000
(.stop 127 t35559 t34958)
(.left true 358203125000000000000000000
(.stop 127 t35583 t34960)
(.stop 95 t35584 t34960))))
(.right false 968750000000000000000000000
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35581 t34964)
(.stop 63 t35582 t34964))
(.stop 127 t35559 t34964))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.right true 595981445312500000000000000
(.stop 95 t35581 t34965)
(.stop 95 t35581 t34966))
(.stop 95 t35582 t34994))
(.left true 358203125000000000000000000
(.stop 127 t35583 t34994)
(.stop 95 t35584 t34994)))))))))
(.right true 412812500000000000000000000
(.left false 187500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35189 t35006)
(.stop 63 t35201 t35006))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35190 t34941)
(.stop 95 t35190 t34942))
(.stop 95 t35202 t35006)))
(.left true 503828125000000000000000000
(.left false 187500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35189 t35585)
(.right true 503828125000000000000000000
(.stop 63 t35189 t35002)
(.stop 63 t35189 t35021)))
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35190 t34943)
(.stop 63 t35190 t35019))
(.right true 503828125000000000000000000
(.stop 95 t35190 t35002)
(.stop 63 t35190 t35021))))
(.left false 187500000000000000000000000
(.stop 63 t35201 t35574)
(.stop 95 t35202 t35574)))))))
(.left true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 47 t35203 t35586)
(.stop 47 t35205 t35586))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 47 t35192 t34999)
(.stop 47 t35192 t35557))
(.stop 47 t35193 t35586)))
(.left false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t35203 t35587)
(.stop 47 t35205 t35587))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35192 t35006)
(.stop 47 t35192 t35574))
(.stop 47 t35193 t35587))))
(.right false 875000000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t35194 t35586)
(.stop 31 t35196 t35586))
(.left false 125000000000000000000000000
(.stop 31 t35194 t35587)
(.stop 47 t35196 t35587)))))
(.left true 631250000000000000000000000
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35151 t35030)
(.right true 708613281250000000000000000
(.stop 95 t35151 t35031)
(.stop 63 t35151 t35032)))
(.stop 63 t35152 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t35151 t35033)
(.stop 63 t35151 t35034))
(.stop 47 t35152 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t35187 t35030)
(.stop 95 t35188 t35030))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.stop 63 t35187 t35031)
(.stop 63 t35187 t35032))
(.right true 708613281250000000000000000
(.stop 95 t35188 t35031)
(.stop 63 t35188 t35032))))
(.stop 63 t35154 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t35153 t35033)
(.stop 63 t35153 t35034))
(.stop 47 t35154 t35589))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t35149 t35118)
(.stop 47 t35149 t35119))
(.right false 812500000000000000000000000
(.stop 47 t35150 t35118)
(.stop 47 t35150 t35119)))
(.stop 47 t35510 t35063)))
(.right true 995312500000000000000000000
(.left false 125000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 708613281250000000000000000
(.left false 62500000000000000000000000
(.right false 906250000000000000000000000
(.stop 63 t35197 t35036)
(.stop 95 t35197 t35037))
(.right false 906250000000000000000000000
(.stop 63 t35198 t35036)
(.stop 95 t35198 t35037)))
(.left false 62500000000000000000000000
(.stop 95 t35197 t35038)
(.stop 95 t35198 t35038)))
(.left false 62500000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35570 t35039)
(.stop 63 t35571 t35039))
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.left false 31250000000000000000000000
(.stop 95 t35566 t35040)
(.right false 984375000000000000000000000
(.stop 95 t35568 t35041)
(.stop 95 t35568 t35042)))
(.left false 31250000000000000000000000
(.stop 95 t35566 t35043)
(.stop 95 t35568 t35043)))
(.stop 63 t35571 t35051)))
(.right false 968750000000000000000000000
(.stop 95 t35197 t35047)
(.right true 750708007812500000000000000
(.left true 358203125000000000000000000
(.stop 95 t35570 t35048)
(.stop 63 t35571 t35048))
(.stop 95 t35197 t35049))))
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35572 t35039)
(.stop 63 t35573 t35039))
(.left true 358203125000000000000000000
(.stop 95 t35564 t35039)
(.stop 63 t35565 t35039)))
(.left false 93750000000000000000000000
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t35572 t35041)
(.stop 95 t35572 t35042))
(.stop 95 t35572 t35043))
(.stop 63 t35573 t35051))
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.right false 984375000000000000000000000
(.stop 95 t35564 t35041)
(.stop 95 t35564 t35042))
(.stop 95 t35564 t35043))
(.stop 63 t35565 t35051))))
(.right false 968750000000000000000000000
(.stop 95 t35198 t35047)
(.right true 750708007812500000000000000
(.left false 93750000000000000000000000
(.stop 95 t35560 t35048)
(.stop 95 t35561 t35048))
(.stop 95 t35198 t35049))))))
(.right false 937500000000000000000000000
(.stop 63 t35152 t35110)
(.stop 63 t35152 t35111)))
(.right false 937500000000000000000000000
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.stop 63 t35151 t35052)
(.stop 47 t35151 t35053))
(.stop 47 t35152 t35061))
(.left true 412812500000000000000000000
(.right true 890644531250000000000000000
(.left false 62500000000000000000000000
(.stop 95 t35197 t35054)
(.stop 95 t35198 t35054))
(.stop 63 t35151 t35055))
(.stop 47 t35152 t35117))))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t35187 t35036)
(.stop 95 t35187 t35037))
(.stop 95 t35187 t35038))
(.right true 708613281250000000000000000
(.right false 906250000000000000000000000
(.stop 95 t35188 t35036)
(.stop 95 t35188 t35037))
(.stop 95 t35188 t35038)))
(.left false 187500000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.stop 95 t35577 t35039)
(.stop 63 t35578 t35039))
(.stop 127 t35576 t35039))
(.left false 156250000000000000000000000
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.stop 127 t35577 t35040)
(.stop 95 t35577 t35043))
(.stop 63 t35578 t35051))
(.left true 358203125000000000000000000
(.right true 668793945312500000000000000
(.stop 95 t35579 t35040)
(.stop 95 t35579 t35043))
(.stop 63 t35580 t35051))))
(.right false 968750000000000000000000000
(.stop 95 t35187 t35047)
(.left false 156250000000000000000000000
(.stop 95 t35575 t35050)
(.stop 95 t35576 t35050))))
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t35558 t35039)
(.stop 95 t35559 t35039))
(.left false 218750000000000000000000000
(.left true 358203125000000000000000000
(.stop 127 t35581 t35051)
(.stop 63 t35582 t35051))
(.left true 358203125000000000000000000
(.stop 95 t35583 t35051)
(.stop 63 t35584 t35051))))
(.right false 968750000000000000000000000
(.stop 95 t35188 t35047)
(.stop 95 t35188 t35050)))))
(.right false 937500000000000000000000000
(.stop 63 t35154 t35110)
(.stop 95 t35154 t35111)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.right true 890644531250000000000000000
(.stop 95 t35153 t35052)
(.stop 47 t35153 t35053))
(.right true 890644531250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t35187 t35054)
(.stop 95 t35188 t35054))
(.stop 63 t35153 t35055)))
(.stop 63 t35154 t35590))))
(.right true 1231953125000000000000000000
(.left false 125000000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35149 t35064)
(.left true 412812500000000000000000000
(.stop 63 t35151 t35065)
(.stop 47 t35152 t35065)))
(.right false 937500000000000000000000000
(.stop 63 t35150 t35064)
(.left true 412812500000000000000000000
(.stop 63 t35153 t35065)
(.stop 47 t35154 t35065))))
(.right false 937500000000000000000000000
(.stop 47 t35510 t35069)
(.stop 47 t35510 t35070)))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t35157 t35591)
(.stop 23 t35161 t35591))
(.stop 31 t35516 t35592))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t35157 t35593)
(.stop 23 t35161 t35593))
(.left true 995312500000000000000000000
(.stop 31 t35157 t35594)
(.stop 23 t35161 t35594))))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35208 t34931)
(.stop 95 t35208 t34932))
(.right false 812500000000000000000000000
(.stop 95 t35209 t34931)
(.stop 127 t35209 t34932)))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35208 t34933)
(.left false 281250000000000000000000000
(.stop 95 t35595 t34934)
(.stop 95 t35596 t34934)))
(.right false 812500000000000000000000000
(.stop 95 t35208 t34935)
(.right true 562988281250000000000000000
(.stop 127 t35208 t34939)
(.stop 95 t35208 t34940))))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35209 t34933)
(.stop 159 t35209 t34934))
(.right false 812500000000000000000000000
(.stop 127 t35209 t34935)
(.right true 562988281250000000000000000
(.stop 127 t35209 t34939)
(.stop 95 t35209 t34940))))))
(.left false 312500000000000000000000000
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35170 t34931)
(.stop 95 t35170 t34932))
(.stop 95 t35171 t34999))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35170 t35555)
(.stop 63 t35170 t35556))
(.stop 63 t35171 t35557)))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35211 t34931)
(.stop 95 t35211 t34932))
(.stop 127 t35212 t34999))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35211 t35555)
(.stop 95 t35211 t35556))
(.stop 95 t35212 t35557)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35208 t34941)
(.stop 159 t35208 t34942))
(.right false 937500000000000000000000000
(.stop 127 t35209 t34941)
(.stop 127 t35209 t34942)))
(.left false 312500000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 281250000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35595 t34944)
(.stop 127 t35595 t34978))
(.stop 127 t35596 t34943))
(.left false 281250000000000000000000000
(.right true 453769531250000000000000000
(.stop 95 t35595 t34947)
(.left true 358203125000000000000000000
(.stop 127 t35597 t34983)
(.stop 95 t35598 t34983)))
(.left true 358203125000000000000000000
(.stop 127 t35599 t35002)
(.stop 95 t35600 t35002))))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.left false 281250000000000000000000000
(.stop 127 t35595 t34952)
(.stop 127 t35596 t34952))
(.right false 906250000000000000000000000
(.stop 95 t35208 t34956)
(.stop 127 t35208 t34957)))
(.right true 562988281250000000000000000
(.left false 281250000000000000000000000
(.right false 968750000000000000000000000
(.stop 127 t35595 t34958)
(.stop 127 t35595 t34960))
(.stop 159 t35596 t35005))
(.right false 968750000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t35595 t34964)
(.stop 95 t35596 t34964))
(.left false 281250000000000000000000000
(.stop 127 t35595 t34994)
(.stop 127 t35596 t34994))))))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t35601 t34943)
(.stop 127 t35602 t34943))
(.left false 343750000000000000000000000
(.stop 127 t35601 t35002)
(.stop 127 t35602 t35002)))
(.right false 937500000000000000000000000
(.right true 562988281250000000000000000
(.stop 127 t35209 t34952)
(.stop 127 t35209 t34953))
(.right true 562988281250000000000000000
(.left false 343750000000000000000000000
(.stop 127 t35601 t35005)
(.stop 127 t35602 t35005))
(.right false 968750000000000000000000000
(.stop 127 t35209 t34964)
(.stop 127 t35209 t34994)))))))
(.left false 312500000000000000000000000
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35170 t34941)
(.stop 95 t35170 t34942))
(.right false 937500000000000000000000000
(.stop 63 t35171 t34941)
(.stop 95 t35171 t34942)))
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35170 t34943)
(.stop 63 t35170 t35019))
(.right true 503828125000000000000000000
(.stop 95 t35170 t35002)
(.stop 63 t35170 t35021)))
(.right false 937500000000000000000000000
(.stop 63 t35171 t35585)
(.stop 63 t35171 t35603))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35211 t34941)
(.stop 127 t35211 t34942))
(.right false 937500000000000000000000000
(.stop 95 t35212 t34941)
(.stop 95 t35212 t34942)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35211 t34943)
(.stop 95 t35211 t35002))
(.stop 127 t35211 t35604))
(.right false 937500000000000000000000000
(.stop 63 t35212 t35585)
(.stop 95 t35212 t35603)))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35173 t34931)
(.stop 127 t35173 t34932))
(.right false 812500000000000000000000000
(.stop 127 t35174 t34931)
(.stop 127 t35174 t34932)))
(.right true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35173 t34933)
(.stop 127 t35173 t34934))
(.right false 812500000000000000000000000
(.stop 127 t35174 t34933)
(.stop 127 t35174 t34934)))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35173 t34935)
(.stop 127 t35173 t34936))
(.right false 812500000000000000000000000
(.stop 127 t35174 t34935)
(.stop 127 t35174 t34936)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35175 t34931)
(.stop 95 t35175 t34932))
(.right false 812500000000000000000000000
(.stop 95 t35176 t34931)
(.stop 127 t35176 t34932)))
(.left false 437500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35213 t34931)
(.stop 95 t35213 t34932))
(.right false 812500000000000000000000000
(.stop 95 t35214 t34931)
(.stop 95 t35214 t34932))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35175 t35555)
(.stop 95 t35175 t35556))
(.right true 503828125000000000000000000
(.stop 127 t35176 t35555)
(.stop 95 t35176 t35556)))
(.left false 437500000000000000000000000
(.stop 95 t35213 t35557)
(.stop 127 t35214 t35557)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35173 t34941)
(.stop 159 t35173 t34942))
(.right false 937500000000000000000000000
(.stop 127 t35174 t34941)
(.stop 159 t35174 t34942)))
(.left false 437500000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35173 t34943)
(.stop 159 t35173 t35002))
(.right false 937500000000000000000000000
(.stop 159 t35173 t35019)
(.stop 159 t35173 t35021)))
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35174 t34943)
(.stop 127 t35174 t35002))
(.right false 937500000000000000000000000
(.stop 127 t35174 t35019)
(.stop 127 t35174 t35021)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35175 t34941)
(.stop 127 t35175 t34942))
(.right false 937500000000000000000000000
(.stop 127 t35176 t34941)
(.stop 159 t35176 t34942)))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35213 t34941)
(.stop 127 t35213 t34942))
(.right false 937500000000000000000000000
(.stop 127 t35214 t34941)
(.stop 191 t35214 t34942))))
(.left true 503828125000000000000000000
(.left false 437500000000000000000000000
(.right true 503828125000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35175 t34943)
(.stop 95 t35175 t35002))
(.stop 95 t35175 t35604))
(.right true 503828125000000000000000000
(.stop 127 t35176 t35073)
(.stop 95 t35176 t35604)))
(.left false 437500000000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35213 t35585)
(.stop 95 t35213 t35603))
(.right true 503828125000000000000000000
(.stop 95 t35214 t35073)
(.stop 63 t35214 t35604))))))))
(.right false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35208 t35030)
(.stop 95 t35209 t35030))
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35208 t35031)
(.stop 63 t35208 t35032))
(.stop 127 t35209 t35058)))
(.left false 312500000000000000000000000
(.stop 63 t35210 t35588)
(.stop 63 t35172 t35588)))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35162 t35033)
(.stop 95 t35162 t35034))
(.stop 47 t35163 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35173 t35030)
(.stop 95 t35174 t35030))
(.left false 437500000000000000000000000
(.stop 127 t35173 t35058)
(.stop 95 t35174 t35058)))
(.left true 503828125000000000000000000
(.stop 63 t35166 t35588)
(.stop 47 t35167 t35588)))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35165 t35033)
(.stop 95 t35165 t35034))
(.stop 47 t35226 t35589))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t35518 t35118)
(.stop 47 t35518 t35119))
(.stop 31 t35518 t35063))
(.right true 1231953125000000000000000000
(.right false 812500000000000000000000000
(.stop 47 t35164 t35118)
(.stop 47 t35164 t35119))
(.stop 31 t35164 t35063))))
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.stop 127 t35208 t35035)
(.stop 95 t35208 t35038))
(.right true 708613281250000000000000000
(.stop 95 t35209 t35035)
(.stop 95 t35209 t35038)))
(.left false 312500000000000000000000000
(.right true 708613281250000000000000000
(.right false 968750000000000000000000000
(.stop 127 t35208 t35039)
(.left false 281250000000000000000000000
(.stop 95 t35595 t35051)
(.stop 95 t35596 t35051)))
(.stop 127 t35208 t35059))
(.right true 708613281250000000000000000
(.stop 127 t35209 t35060)
(.stop 95 t35209 t35059))))
(.left false 312500000000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35210 t35110)
(.stop 63 t35210 t35111))
(.stop 127 t35172 t35605)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t35208 t35061)
(.stop 95 t35209 t35061))
(.left false 312500000000000000000000000
(.stop 127 t35208 t35117)
(.stop 95 t35209 t35117)))
(.stop 63 t35163 t35590)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t35173 t35110)
(.stop 127 t35174 t35110))
(.left false 437500000000000000000000000
(.right true 708613281250000000000000000
(.stop 95 t35173 t35060)
(.stop 95 t35173 t35059))
(.stop 127 t35174 t35111)))
(.left true 503828125000000000000000000
(.stop 95 t35166 t35605)
(.stop 47 t35167 t35605)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35165 t35061)
(.right true 890644531250000000000000000
(.stop 95 t35165 t35054)
(.stop 63 t35165 t35055)))
(.stop 63 t35226 t35590))))
(.left false 375000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35518 t35064)
(.left true 412812500000000000000000000
(.stop 63 t35162 t35065)
(.stop 47 t35163 t35065)))
(.stop 47 t35518 t35066))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35164 t35064)
(.left true 412812500000000000000000000
(.stop 47 t35165 t35065)
(.stop 47 t35226 t35065)))
(.stop 47 t35164 t35066))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t35180 t34999)
(.stop 47 t35180 t35557))
(.stop 47 t35181 t35586))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t35227 t35006)
(.stop 63 t35228 t35006))
(.stop 63 t35180 t35574))
(.stop 63 t35181 t35587)))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t35229 t34999)
(.stop 63 t35230 t34999))
(.stop 63 t35178 t35557))
(.stop 95 t35179 t35586))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t35229 t35006)
(.stop 95 t35230 t35006))
(.stop 63 t35178 t35574))
(.right true 412812500000000000000000000
(.stop 47 t35179 t35006)
(.stop 47 t35179 t35574)))))
(.left false 375000000000000000000000000
(.right false 875000000000000000000000000
(.stop 47 t35182 t35586)
(.stop 47 t35182 t35587))
(.right false 875000000000000000000000000
(.stop 47 t35184 t35586)
(.stop 63 t35184 t35587))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t35177 t35591)
(.stop 47 t35522 t35591))
(.stop 23 t35520 t35592))
(.stop 31 t35521 t35606))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t35177 t35593)
(.stop 47 t35522 t35593))
(.stop 31 t35520 t35594))
(.right true 995312500000000000000000000
(.stop 23 t35521 t35593)
(.stop 23 t35521 t35594))))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t35235 t35549)
(.stop 23 t35235 t35607))
(.right true 631250000000000000000000000
(.stop 23 t35236 t35549)
(.stop 15 t35236 t35607)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t35237 t35549)
(.stop 23 t35237 t35607))
(.right true 631250000000000000000000000
(.stop 23 t35238 t35549)
(.stop 15 t35238 t35607))))
(.left false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 31 t35235 t35608)
(.stop 23 t35236 t35608))
(.left true 2160312500000000000000000000
(.stop 31 t35235 t35609)
(.stop 23 t35236 t35609)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t35610 t35608)
(.stop 23 t35611 t35608))
(.stop 31 t35237 t35609))
(.right true 631250000000000000000000000
(.stop 23 t35238 t35608)
(.stop 15 t35238 t35609)))))
(.right false 750000000000000000000000000
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 23 t35239 t35612)
(.stop 15 t35240 t35612))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35242 t35549)
(.stop 15 t35242 t35607))
(.stop 23 t35243 t35612)))
(.left false 250000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35239 t35608)
(.stop 15 t35239 t35609))
(.right true 631250000000000000000000000
(.stop 15 t35240 t35608)
(.stop 11 t35240 t35609)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35242 t35608)
(.stop 15 t35242 t35609))
(.right true 631250000000000000000000000
(.stop 15 t35243 t35608)
(.stop 11 t35243 t35609)))))))
(.right false 750000000000000000000000000
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35510 t35127)
(.stop 23 t35516 t35127))
(.left true 631250000000000000000000000
(.stop 31 t35510 t35128)
(.stop 23 t35516 t35128)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35519 t35127)
(.stop 31 t35519 t35128))
(.stop 23 t35525 t35613)))
(.left false 250000000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35524 t35129)
(.left true 631250000000000000000000000
(.stop 23 t35510 t35130)
(.stop 15 t35516 t35130)))
(.right false 625000000000000000000000000
(.stop 31 t35526 t35129)
(.left true 631250000000000000000000000
(.stop 23 t35519 t35130)
(.stop 15 t35525 t35130)))))
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35524 t35133)
(.stop 23 t35526 t35133))
(.left false 250000000000000000000000000
(.stop 23 t35524 t35134)
(.stop 23 t35526 t35134)))
(.right false 625000000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35524 t35135)
(.stop 15 t35526 t35135))
(.left false 250000000000000000000000000
(.stop 15 t35524 t35136)
(.stop 15 t35526 t35136)))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35535 t35614)
(.stop 15 t35538 t35614))
(.left false 250000000000000000000000000
(.stop 11 t35541 t35614)
(.stop 15 t35544 t35614)))
(.left true 2961250000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t35539 t35131)
(.stop 11 t35539 t35132))
(.left false 250000000000000000000000000
(.stop 11 t35541 t35615)
(.stop 11 t35544 t35615)))))
(.left true 1505000000000000000000000000
(.right true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 47 t35510 t35616)
(.stop 23 t35516 t35616))
(.left true 631250000000000000000000000
(.stop 47 t35519 t35616)
(.stop 23 t35525 t35616)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35510 t35139)
(.stop 15 t35516 t35139))
(.left true 631250000000000000000000000
(.stop 23 t35519 t35139)
(.stop 15 t35525 t35139))))
(.right true 2160312500000000000000000000
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35510 t35140)
(.stop 23 t35510 t35141))
(.stop 23 t35516 t35617))
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35519 t35140)
(.stop 23 t35519 t35141))
(.stop 23 t35525 t35617)))
(.left false 250000000000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t35510 t35142)
(.stop 15 t35516 t35142))
(.left true 631250000000000000000000000
(.stop 23 t35519 t35142)
(.stop 15 t35525 t35142)))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.stop 31 t35524 t35143)
(.left true 631250000000000000000000000
(.stop 15 t35519 t35143)
(.stop 11 t35525 t35143)))
(.right true 4435703125000000000000000000
(.stop 23 t35527 t35618)
(.stop 15 t35527 t35619)))
(.right true 3907812500000000000000000000
(.left false 250000000000000000000000000
(.right true 3416328125000000000000000000
(.stop 23 t35524 t35620)
(.stop 15 t35524 t35621))
(.right true 3416328125000000000000000000
(.stop 23 t35526 t35620)
(.stop 15 t35526 t35621)))
(.right true 4435703125000000000000000000
(.left false 250000000000000000000000000
(.stop 15 t35524 t35147)
(.stop 15 t35526 t35147))
(.left false 250000000000000000000000000
(.stop 15 t35524 t35148)
(.stop 15 t35526 t35148))))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.left false 250000000000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t35535 t35622)
(.stop 23 t35535 t35623))
(.right false 875000000000000000000000000
(.stop 15 t35538 t35622)
(.stop 23 t35538 t35623)))
(.left false 250000000000000000000000000
(.stop 23 t35541 t35624)
(.right false 875000000000000000000000000
(.stop 11 t35544 t35622)
(.stop 11 t35544 t35623))))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t35539 t35143)
(.stop 11 t35539 t35144))
(.right true 3907812500000000000000000000
(.stop 11 t35539 t35145)
(.stop 11 t35539 t35146)))
(.right false 875000000000000000000000000
(.left false 250000000000000000000000000
(.stop 11 t35541 t35625)
(.stop 11 t35544 t35625))
(.left false 250000000000000000000000000
(.stop 15 t35541 t35626)
(.right true 3907812500000000000000000000
(.stop 7 t35544 t35145)
(.stop 7 t35544 t35146))))))))))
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
(.stop 63 t35244 t34790)
(.left true 503828125000000000000000000
(.stop 63 t35255 t34790)
(.stop 63 t35248 t34790)))
(.left true 412812500000000000000000000
(.stop 63 t35244 t34791)
(.stop 63 t35245 t34791)))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 127 t35244 t34792)
(.left true 503828125000000000000000000
(.stop 95 t35255 t34792)
(.stop 95 t35248 t34792)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35244 t34794)
(.stop 47 t35244 t34795))
(.right true 503828125000000000000000000
(.stop 63 t35245 t34794)
(.stop 47 t35245 t34795)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35249 t34790)
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t35253 t34790)
(.stop 63 t35254 t34790))
(.left false 687500000000000000000000000
(.stop 63 t35251 t34790)
(.stop 63 t35252 t34790))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35249 t34824)
(.stop 47 t35249 t34825))
(.right true 503828125000000000000000000
(.stop 63 t35627 t34824)
(.stop 47 t35627 t34825))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35249 t34826)
(.stop 95 t35249 t34827))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35250 t34826)
(.stop 127 t35250 t34827))
(.left false 687500000000000000000000000
(.stop 95 t35251 t34792)
(.right false 187500000000000000000000000
(.stop 63 t35252 t34826)
(.stop 95 t35252 t34827)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t35249 t34828)
(.stop 63 t35249 t34829))
(.stop 63 t35249 t34795))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35250 t34794)
(.stop 63 t35260 t34794))
(.stop 63 t35627 t34795))))))
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.stop 47 t35628 t34798)
(.right true 795078125000000000000000000
(.stop 47 t35628 t34831)
(.stop 31 t35628 t34832)))
(.right false 125000000000000000000000000
(.stop 63 t35629 t34798)
(.right true 795078125000000000000000000
(.stop 63 t35629 t34831)
(.stop 47 t35629 t34832))))
(.right false 125000000000000000000000000
(.stop 47 t35630 t34834)
(.stop 47 t35630 t34835))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.stop 95 t35261 t34788)
(.stop 47 t35262 t34788))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35261 t34792)
(.stop 47 t35261 t34793))
(.stop 47 t35262 t34789)))
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 95 t35263 t34790)
(.stop 47 t35263 t34791))
(.right true 412812500000000000000000000
(.stop 47 t35266 t34790)
(.stop 47 t35266 t34791)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t35264 t34792)
(.stop 63 t35265 t34792))
(.stop 47 t35263 t34793))
(.right true 412812500000000000000000000
(.stop 47 t35266 t34792)
(.stop 47 t35266 t34793)))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35511)
(.stop 31 t35273 t35511))
(.left true 1231953125000000000000000000
(.stop 47 t35274 t35511)
(.stop 31 t35275 t35511))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35631 t34796)
(.stop 31 t35632 t34796))
(.stop 23 t35633 t34800))
(.left false 625000000000000000000000000
(.stop 23 t35271 t35512)
(.stop 31 t35634 t35512)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35244 t34847)
(.stop 95 t35244 t34848))
(.left true 503828125000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35255 t34847)
(.stop 95 t35255 t34848))
(.left false 562500000000000000000000000
(.stop 63 t35256 t34801)
(.stop 95 t35257 t34801))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35244 t34809)
(.stop 63 t35244 t34810))
(.right true 503828125000000000000000000
(.stop 95 t35244 t34850)
(.stop 63 t35244 t34851)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35245 t34809)
(.stop 47 t35245 t34810))
(.right true 503828125000000000000000000
(.stop 95 t35245 t34850)
(.stop 47 t35245 t34851)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 127 t35249 t34847)
(.stop 159 t35249 t34848))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35253 t34847)
(.stop 95 t35254 t34847))
(.left false 687500000000000000000000000
(.stop 63 t35251 t34847)
(.stop 95 t35252 t34847)))
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35253 t34848)
(.stop 95 t35254 t34848))
(.left false 687500000000000000000000000
(.stop 95 t35251 t34848)
(.stop 95 t35252 t34848)))))
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35249 t34809)
(.stop 63 t35249 t34810))
(.right true 503828125000000000000000000
(.stop 95 t35249 t34850)
(.stop 95 t35249 t34851)))
(.right false 312500000000000000000000000
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35250 t34809)
(.stop 63 t35260 t34809))
(.stop 63 t35627 t34810))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35250 t34850)
(.stop 63 t35260 t34850))
(.stop 63 t35627 t34851))))))
(.left false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t35244 t34812)
(.stop 127 t35244 t34813))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t35255 t34812)
(.stop 127 t35255 t34813))
(.left false 562500000000000000000000000
(.stop 95 t35256 t34804)
(.stop 95 t35257 t34804))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35244 t34814)
(.stop 95 t35244 t34815))
(.right false 437500000000000000000000000
(.stop 63 t35244 t34852)
(.stop 95 t35244 t34853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35255 t34805)
(.stop 63 t35248 t34805))
(.stop 95 t35245 t34806))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 159 t35249 t34812)
(.stop 255 t35249 t34813))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35253 t34812)
(.stop 95 t35254 t34812))
(.left false 687500000000000000000000000
(.stop 95 t35253 t34813)
(.stop 95 t35254 t34813)))
(.left false 687500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35251 t34812)
(.stop 95 t35251 t34813))
(.right false 437500000000000000000000000
(.stop 95 t35252 t34812)
(.stop 95 t35252 t34813)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 127 t35249 t34814)
(.stop 159 t35249 t34815))
(.right false 437500000000000000000000000
(.stop 95 t35249 t34852)
(.stop 127 t35249 t34853)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35250 t34814)
(.stop 95 t35250 t34815))
(.stop 95 t35260 t34805))
(.right false 437500000000000000000000000
(.stop 63 t35627 t34852)
(.stop 95 t35627 t34853)))))))
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35244 t34819)
(.stop 47 t35245 t34819))
(.stop 47 t35628 t34820))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35249 t34819)
(.stop 47 t35627 t34819))
(.stop 47 t35629 t34820)))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35244 t34817)
(.stop 47 t35245 t34817))
(.stop 47 t35628 t34818))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t35249 t34868)
(.stop 63 t35249 t34869))
(.stop 47 t35627 t34817))
(.stop 63 t35629 t34818))))
(.right false 375000000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35628 t34822)
(.stop 31 t35629 t34822))
(.left false 625000000000000000000000000
(.stop 47 t35628 t34823)
(.stop 47 t35629 t34823)))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 63 t35261 t34801)
(.stop 47 t35261 t34802))
(.stop 47 t35262 t35513))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t35261 t34804)
(.stop 47 t35261 t34865))
(.stop 63 t35262 t34803)))
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t35264 t34801)
(.stop 95 t35265 t34801))
(.stop 63 t35263 t34802))
(.right true 412812500000000000000000000
(.stop 63 t35266 t34801)
(.stop 47 t35266 t34802)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35264 t34804)
(.stop 95 t35265 t34804))
(.stop 63 t35263 t34865))
(.right true 412812500000000000000000000
(.stop 63 t35266 t34804)
(.stop 47 t35266 t34865)))))
(.left false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35514)
(.stop 31 t35273 t35514))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35274 t35513)
(.stop 31 t35275 t35513))
(.left true 1231953125000000000000000000
(.stop 47 t35274 t34803)
(.stop 31 t35275 t34803)))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t35631 t35515)
(.stop 47 t35632 t35515))
(.stop 23 t35633 t35517))
(.right true 995312500000000000000000000
(.stop 31 t35635 t35515)
(.stop 23 t35635 t35517))))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35360 t34836)
(.stop 95 t35360 t34837))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34790)
(.right false 62500000000000000000000000
(.stop 95 t35295 t34836)
(.stop 95 t35295 t34837)))
(.left false 812500000000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t35296 t34836)
(.stop 63 t35296 t34837))
(.right false 62500000000000000000000000
(.stop 95 t35297 t34836)
(.left true 562988281250000000000000000
(.stop 95 t35300 t34837)
(.stop 95 t35301 t34837))))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35360 t34824)
(.stop 63 t35360 t34825))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35636 t34824)
(.stop 63 t35637 t34824))
(.stop 63 t35638 t34825))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34826)
(.stop 95 t35293 t34826))
(.left false 812500000000000000000000000
(.stop 95 t35292 t34827)
(.stop 95 t35293 t34827)))
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34826)
(.stop 127 t35295 t34826))
(.left false 812500000000000000000000000
(.stop 95 t35294 t34827)
(.right false 218750000000000000000000000
(.stop 95 t35295 t35639)
(.stop 95 t35295 t35640))))
(.right false 187500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35296 t34826)
(.left true 562988281250000000000000000
(.stop 95 t35300 t34826)
(.stop 95 t35301 t34826)))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34827)
(.left true 562988281250000000000000000
(.stop 95 t35300 t34827)
(.stop 95 t35301 t34827))))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 63 t35360 t34828)
(.stop 63 t35360 t34840))
(.right true 503828125000000000000000000
(.stop 95 t35360 t34829)
(.stop 63 t35360 t34841)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t35636 t34828)
(.stop 95 t35636 t34829))
(.stop 95 t35637 t34794))
(.stop 95 t35638 t34795)))))
(.right false 125000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 62500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35302 t34836)
(.stop 95 t35303 t34836))
(.left false 937500000000000000000000000
(.stop 95 t35302 t34837)
(.stop 95 t35303 t34837)))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35305 t34836)
(.stop 95 t35339 t34836))
(.left true 453769531250000000000000000
(.stop 95 t35305 t34837)
(.right false 93750000000000000000000000
(.stop 95 t35339 t35641)
(.stop 95 t35339 t35642))))
(.right false 62500000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t34836)
(.left false 968750000000000000000000000
(.stop 95 t35309 t34836)
(.right false 31250000000000000000000000
(.stop 95 t35310 t35643)
(.stop 95 t35310 t35644))))
(.right false 93750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35641)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35641)
(.stop 95 t35310 t35641)))
(.left true 453769531250000000000000000
(.stop 95 t35308 t35642)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35642)
(.right true 358203125000000000000000000
(.stop 95 t35310 t35645)
(.stop 63 t35310 t35646)))))))
(.left false 937500000000000000000000000
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35315 t34836)
(.stop 95 t35316 t34836))
(.left false 906250000000000000000000000
(.stop 95 t35317 t34836)
(.stop 95 t35318 t34836)))
(.left true 562988281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35315 t34837)
(.right false 93750000000000000000000000
(.stop 95 t35316 t35641)
(.stop 95 t35316 t35642)))
(.left false 906250000000000000000000000
(.stop 95 t35317 t34837)
(.right false 93750000000000000000000000
(.stop 95 t35318 t35641)
(.stop 95 t35318 t35642)))))
(.right false 62500000000000000000000000
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right false 31250000000000000000000000
(.stop 95 t35319 t35643)
(.stop 95 t35319 t35644))
(.right false 31250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35320 t35647)
(.stop 63 t35320 t35648))
(.right true 358203125000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35649)
(.stop 95 t35324 t35649))
(.stop 63 t35320 t35650))))
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35325 t35651)
(.stop 63 t35325 t35652))
(.right true 358203125000000000000000000
(.right false 31250000000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35647)
(.stop 95 t35327 t35647))
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35649)
(.stop 95 t35329 t35649))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35649)
(.stop 95 t35333 t35649))))
(.stop 63 t35355 t35652))))
(.left true 562988281250000000000000000
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35319 t35653)
(.stop 63 t35319 t35654))
(.right true 358203125000000000000000000
(.stop 95 t35319 t35645)
(.stop 63 t35319 t35646)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35653)
(.stop 95 t35324 t35653))
(.stop 63 t35320 t35654))
(.right true 358203125000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35645)
(.stop 127 t35324 t35645))
(.stop 63 t35320 t35646))))
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35325 t35653)
(.stop 63 t35325 t35654))
(.right true 358203125000000000000000000
(.stop 95 t35325 t35645)
(.stop 63 t35325 t35646)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35653)
(.stop 95 t35329 t35653))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35653)
(.stop 127 t35333 t35653)))
(.stop 63 t35355 t35654))
(.right true 358203125000000000000000000
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35645)
(.stop 127 t35329 t35645))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35645)
(.stop 127 t35333 t35645)))
(.stop 63 t35355 t35646)))))))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 62500000000000000000000000
(.stop 63 t35367 t34838)
(.stop 63 t35367 t34839))
(.stop 63 t35367 t34825))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35304 t34824)
(.stop 63 t35380 t34824))
(.left true 503828125000000000000000000
(.stop 63 t35362 t34824)
(.stop 63 t35382 t34824)))
(.stop 95 t35655 t34825))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34826)
(.stop 95 t35303 t34826))
(.left false 937500000000000000000000000
(.stop 95 t35302 t34827)
(.stop 191 t35303 t34827)))
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.right false 156250000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35305 t35656)
(.stop 95 t35339 t35656))
(.left true 453769531250000000000000000
(.stop 95 t35305 t35657)
(.stop 95 t35339 t35657)))
(.left true 562988281250000000000000000
(.right false 156250000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35315 t35656)
(.stop 95 t35316 t35656))
(.left false 906250000000000000000000000
(.stop 95 t35315 t35657)
(.stop 95 t35316 t35657)))
(.left false 906250000000000000000000000
(.stop 95 t35317 t34826)
(.right false 156250000000000000000000000
(.stop 95 t35318 t35656)
(.stop 95 t35318 t35657)))))
(.left true 503828125000000000000000000
(.right false 156250000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35656)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35656)
(.right true 358203125000000000000000000
(.stop 95 t35310 t35658)
(.stop 95 t35310 t35659))))
(.left true 453769531250000000000000000
(.stop 95 t35308 t35657)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35657)
(.right true 358203125000000000000000000
(.stop 95 t35310 t35660)
(.stop 95 t35310 t35661)))))
(.left true 562988281250000000000000000
(.right false 156250000000000000000000000
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35319 t35658)
(.stop 63 t35319 t35659))
(.right true 358203125000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35658)
(.stop 159 t35324 t35658))
(.stop 95 t35320 t35659)))
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35319 t35660)
(.stop 95 t35319 t35661))
(.right true 358203125000000000000000000
(.left true 532270507812500000000000000
(.stop 95 t35322 t35660)
(.stop 127 t35324 t35660))
(.stop 95 t35320 t35661))))
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35325 t35658)
(.stop 63 t35325 t35659))
(.right true 358203125000000000000000000
(.stop 95 t35325 t35660)
(.stop 63 t35325 t35661)))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left true 595981445312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35328 t35658)
(.stop 127 t35329 t35658))
(.left false 984375000000000000000000000
(.stop 95 t35332 t35658)
(.stop 127 t35333 t35658)))
(.stop 63 t35355 t35659))
(.right true 358203125000000000000000000
(.left true 595981445312500000000000000
(.stop 127 t35326 t35660)
(.stop 127 t35327 t35660))
(.stop 95 t35355 t35661)))))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 218750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35305 t35639)
(.stop 127 t35339 t35639))
(.left true 453769531250000000000000000
(.stop 95 t35305 t35640)
(.stop 127 t35339 t35640)))
(.right false 218750000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35639)
(.left false 968750000000000000000000000
(.stop 95 t35309 t35639)
(.right true 358203125000000000000000000
(.stop 95 t35310 t35662)
(.stop 95 t35310 t35663))))
(.left true 453769531250000000000000000
(.stop 95 t35308 t35640)
(.right true 358203125000000000000000000
(.stop 127 t35344 t35664)
(.stop 95 t35344 t35665)))))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.right false 218750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35315 t35639)
(.stop 95 t35316 t35639))
(.stop 127 t35313 t35640))
(.left false 906250000000000000000000000
(.stop 95 t35317 t34827)
(.right false 218750000000000000000000000
(.stop 95 t35318 t35639)
(.stop 95 t35318 t35640))))
(.left true 562988281250000000000000000
(.right false 218750000000000000000000000
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35319 t35662)
(.stop 95 t35319 t35663))
(.right true 358203125000000000000000000
(.stop 127 t35320 t35662)
(.stop 95 t35320 t35663)))
(.left false 968750000000000000000000000
(.stop 127 t35319 t35640)
(.right true 358203125000000000000000000
(.stop 127 t35320 t35664)
(.stop 95 t35320 t35665))))
(.left false 968750000000000000000000000
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35325 t35662)
(.stop 63 t35325 t35663))
(.stop 127 t35325 t35640))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.left true 595981445312500000000000000
(.stop 95 t35326 t35662)
(.stop 95 t35327 t35662))
(.stop 95 t35355 t35663))
(.right true 358203125000000000000000000
(.stop 127 t35355 t35664)
(.stop 95 t35355 t35665)))))))))
(.left true 412812500000000000000000000
(.right false 187500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35367 t34828)
(.stop 63 t35367 t34840))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34829)
(.stop 95 t35303 t34829))
(.stop 95 t35367 t34841)))
(.right true 503828125000000000000000000
(.right false 187500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35666 t34828)
(.left true 503828125000000000000000000
(.stop 63 t35362 t34828)
(.stop 63 t35382 t34828)))
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 63 t35304 t34829)
(.stop 63 t35380 t34829))
(.left true 503828125000000000000000000
(.stop 95 t35362 t34829)
(.stop 63 t35382 t34829))))
(.right false 187500000000000000000000000
(.stop 63 t35655 t34840)
(.stop 95 t35655 t34841)))))))
(.right true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 47 t35667 t34843)
(.stop 47 t35667 t34844))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 47 t35360 t34831)
(.stop 47 t35638 t34831))
(.stop 47 t35667 t34832)))
(.right false 125000000000000000000000000
(.right true 795078125000000000000000000
(.stop 95 t35668 t34843)
(.stop 47 t35668 t34844))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 63 t35367 t34831)
(.stop 47 t35655 t34831))
(.stop 47 t35668 t34832))))
(.left false 875000000000000000000000000
(.right false 125000000000000000000000000
(.stop 31 t35667 t34834)
(.stop 31 t35667 t34835))
(.right false 125000000000000000000000000
(.stop 31 t35668 t34834)
(.stop 47 t35668 t34835)))))
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35391 t34790)
(.left true 708613281250000000000000000
(.stop 95 t35392 t34790)
(.stop 63 t35393 t34790)))
(.stop 63 t35669 t34791))
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35394 t34790)
(.stop 63 t35395 t34790))
(.stop 47 t35670 t34791)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 187500000000000000000000000
(.stop 63 t35391 t34826)
(.stop 95 t35391 t34827))
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.stop 63 t35392 t34826)
(.stop 63 t35393 t34826))
(.left true 708613281250000000000000000
(.stop 95 t35392 t34827)
(.stop 63 t35393 t34827))))
(.stop 63 t35669 t34793))
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35394 t34792)
(.stop 63 t35395 t34792))
(.stop 47 t35670 t34793))))
(.left true 1231953125000000000000000000
(.right false 125000000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35479 t34788)
(.stop 47 t35480 t34788))
(.left false 812500000000000000000000000
(.stop 47 t35479 t34789)
(.stop 47 t35480 t34789)))
(.stop 47 t35424 t35511)))
(.left true 995312500000000000000000000
(.right false 125000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.left true 708613281250000000000000000
(.right false 62500000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t35397 t34836)
(.stop 95 t35398 t34836))
(.left false 906250000000000000000000000
(.stop 63 t35397 t34837)
(.stop 95 t35398 t34837)))
(.right false 62500000000000000000000000
(.stop 95 t35399 t34836)
(.stop 95 t35399 t34837)))
(.right false 62500000000000000000000000
(.left true 708613281250000000000000000
(.left false 968750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35400 t35651)
(.stop 63 t35400 t35652))
(.right true 358203125000000000000000000
(.left true 668793945312500000000000000
(.right false 31250000000000000000000000
(.stop 95 t35401 t35647)
(.left false 984375000000000000000000000
(.stop 95 t35402 t35649)
(.stop 95 t35403 t35649)))
(.right false 31250000000000000000000000
(.stop 95 t35404 t35647)
(.stop 95 t35404 t35649)))
(.stop 63 t35412 t35652)))
(.left false 968750000000000000000000000
(.stop 95 t35408 t34836)
(.left true 750708007812500000000000000
(.right true 358203125000000000000000000
(.stop 95 t35409 t35651)
(.stop 63 t35409 t35652))
(.stop 95 t35410 t34836))))
(.left true 708613281250000000000000000
(.left false 968750000000000000000000000
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35400 t35653)
(.stop 63 t35400 t35654))
(.right true 358203125000000000000000000
(.stop 95 t35400 t35645)
(.stop 63 t35400 t35646)))
(.right false 93750000000000000000000000
(.right true 358203125000000000000000000
(.left true 668793945312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35402 t35653)
(.stop 95 t35403 t35653))
(.stop 95 t35404 t35653))
(.stop 63 t35412 t35654))
(.right true 358203125000000000000000000
(.left true 668793945312500000000000000
(.left false 984375000000000000000000000
(.stop 95 t35402 t35645)
(.stop 95 t35403 t35645))
(.stop 95 t35404 t35645))
(.stop 63 t35412 t35646))))
(.left false 968750000000000000000000000
(.stop 95 t35408 t34837)
(.left true 750708007812500000000000000
(.right false 93750000000000000000000000
(.stop 95 t35409 t35641)
(.stop 95 t35409 t35642))
(.stop 95 t35410 t34837))))))
(.left false 937500000000000000000000000
(.stop 63 t35471 t34791)
(.stop 63 t35472 t34791)))
(.left false 937500000000000000000000000
(.right true 412812500000000000000000000
(.left true 890644531250000000000000000
(.stop 63 t35413 t34790)
(.stop 47 t35414 t34790))
(.stop 47 t35422 t34791))
(.right true 412812500000000000000000000
(.left true 890644531250000000000000000
(.right false 62500000000000000000000000
(.stop 95 t35415 t34836)
(.stop 95 t35415 t34837))
(.stop 63 t35416 t34790))
(.stop 47 t35478 t34791))))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35397 t34826)
(.stop 95 t35398 t34826))
(.stop 95 t35399 t34826))
(.left true 708613281250000000000000000
(.left false 906250000000000000000000000
(.stop 95 t35397 t34827)
(.stop 95 t35398 t34827))
(.stop 95 t35399 t34827)))
(.right false 187500000000000000000000000
(.left true 708613281250000000000000000
(.left false 968750000000000000000000000
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.stop 95 t35400 t35658)
(.stop 63 t35400 t35659))
(.stop 127 t35400 t35657))
(.right false 156250000000000000000000000
(.right true 358203125000000000000000000
(.left true 668793945312500000000000000
(.stop 127 t35401 t35658)
(.stop 95 t35404 t35658))
(.stop 63 t35412 t35659))
(.right true 358203125000000000000000000
(.left true 668793945312500000000000000
(.stop 95 t35401 t35660)
(.stop 95 t35404 t35660))
(.stop 63 t35412 t35661))))
(.left false 968750000000000000000000000
(.stop 95 t35408 t34826)
(.right false 156250000000000000000000000
(.stop 95 t35411 t35656)
(.stop 95 t35411 t35657))))
(.left true 708613281250000000000000000
(.left false 968750000000000000000000000
(.right false 218750000000000000000000000
(.stop 95 t35400 t35639)
(.stop 95 t35400 t35640))
(.right false 218750000000000000000000000
(.right true 358203125000000000000000000
(.stop 127 t35412 t35662)
(.stop 63 t35412 t35663))
(.right true 358203125000000000000000000
(.stop 95 t35412 t35664)
(.stop 63 t35412 t35665))))
(.left false 968750000000000000000000000
(.stop 95 t35408 t34827)
(.stop 95 t35411 t34827)))))
(.left false 937500000000000000000000000
(.stop 63 t35471 t34793)
(.stop 95 t35472 t34793)))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.left true 890644531250000000000000000
(.stop 95 t35413 t34792)
(.stop 47 t35414 t34792))
(.left true 890644531250000000000000000
(.right false 187500000000000000000000000
(.stop 95 t35415 t34826)
(.stop 95 t35415 t34827))
(.stop 63 t35416 t34792)))
(.stop 63 t35671 t34793))))
(.left true 1231953125000000000000000000
(.right false 125000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t34788)
(.right true 412812500000000000000000000
(.stop 63 t35426 t34790)
(.stop 47 t35426 t34791)))
(.left false 937500000000000000000000000
(.stop 63 t35425 t34789)
(.right true 412812500000000000000000000
(.stop 63 t35426 t34792)
(.stop 47 t35426 t34793))))
(.left false 937500000000000000000000000
(.stop 47 t35430 t35511)
(.stop 47 t35431 t35511)))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t35672 t34796)
(.stop 23 t35672 t34800))
(.stop 31 t35673 t35512))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t35674 t34796)
(.stop 23 t35674 t34800))
(.right true 995312500000000000000000000
(.stop 31 t35675 t34796)
(.stop 23 t35675 t34800))))))
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34847)
(.stop 95 t35293 t34847))
(.left false 812500000000000000000000000
(.stop 95 t35292 t34848)
(.stop 127 t35293 t34848)))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35294 t34847)
(.right false 281250000000000000000000000
(.stop 95 t35295 t35676)
(.stop 95 t35295 t35677)))
(.left false 812500000000000000000000000
(.stop 95 t35296 t34847)
(.left true 562988281250000000000000000
(.stop 127 t35300 t34847)
(.stop 95 t35301 t34847))))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t34848)
(.stop 159 t35295 t34848))
(.left false 812500000000000000000000000
(.stop 127 t35296 t34848)
(.left true 562988281250000000000000000
(.stop 127 t35300 t34848)
(.stop 95 t35301 t34848))))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34809)
(.stop 95 t35293 t34809))
(.stop 95 t35360 t34810))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35636 t34809)
(.stop 63 t35637 t34809))
(.stop 63 t35638 t34810)))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34850)
(.stop 95 t35293 t34850))
(.stop 127 t35360 t34851))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35636 t34850)
(.stop 95 t35637 t34850))
(.stop 95 t35638 t34851)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34847)
(.stop 159 t35303 t34847))
(.left false 937500000000000000000000000
(.stop 127 t35302 t34848)
(.stop 127 t35303 t34848)))
(.right false 312500000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 281250000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35305 t35676)
(.stop 127 t35339 t35676))
(.stop 127 t35304 t35677))
(.right false 281250000000000000000000000
(.left true 453769531250000000000000000
(.stop 95 t35308 t35676)
(.right true 358203125000000000000000000
(.stop 127 t35344 t35678)
(.stop 95 t35344 t35679)))
(.right true 358203125000000000000000000
(.stop 127 t35362 t35680)
(.stop 95 t35362 t35681))))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.right false 281250000000000000000000000
(.stop 127 t35313 t35676)
(.stop 127 t35313 t35677))
(.left false 906250000000000000000000000
(.stop 95 t35317 t34847)
(.stop 127 t35318 t34847)))
(.left true 562988281250000000000000000
(.right false 281250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t35319 t35676)
(.stop 127 t35320 t35676))
(.stop 159 t35366 t35677))
(.left false 968750000000000000000000000
(.right false 281250000000000000000000000
(.stop 127 t35325 t35676)
(.stop 95 t35325 t35677))
(.right false 281250000000000000000000000
(.stop 127 t35355 t35676)
(.stop 127 t35355 t35677))))))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.right false 343750000000000000000000000
(.stop 127 t35304 t35682)
(.stop 127 t35304 t35683))
(.right false 343750000000000000000000000
(.stop 127 t35362 t35682)
(.stop 127 t35362 t35683)))
(.left false 937500000000000000000000000
(.left true 562988281250000000000000000
(.stop 127 t35313 t34848)
(.stop 127 t35314 t34848))
(.left true 562988281250000000000000000
(.right false 343750000000000000000000000
(.stop 127 t35366 t35682)
(.stop 127 t35366 t35683))
(.left false 968750000000000000000000000
(.stop 127 t35325 t34848)
(.stop 127 t35355 t34848)))))))
(.right false 312500000000000000000000000
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34809)
(.stop 95 t35303 t34809))
(.left false 937500000000000000000000000
(.stop 63 t35302 t34810)
(.stop 95 t35303 t34810)))
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35304 t34809)
(.stop 63 t35380 t34809))
(.left true 503828125000000000000000000
(.stop 95 t35362 t34809)
(.stop 63 t35382 t34809)))
(.left false 937500000000000000000000000
(.stop 63 t35666 t34810)
(.stop 63 t35684 t34810))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34850)
(.stop 127 t35303 t34850))
(.left false 937500000000000000000000000
(.stop 95 t35302 t34851)
(.stop 95 t35303 t34851)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35304 t34850)
(.stop 95 t35362 t34850))
(.stop 127 t35685 t34850))
(.left false 937500000000000000000000000
(.stop 63 t35666 t34851)
(.stop 95 t35684 t34851)))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35292 t34812)
(.stop 127 t35293 t34812))
(.left false 812500000000000000000000000
(.stop 127 t35292 t34813)
(.stop 127 t35293 t34813)))
(.left true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t34812)
(.stop 127 t35295 t34812))
(.left false 812500000000000000000000000
(.stop 127 t35294 t34813)
(.stop 127 t35295 t34813)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35296 t34812)
(.stop 127 t35297 t34812))
(.left false 812500000000000000000000000
(.stop 127 t35296 t34813)
(.stop 127 t35297 t34813)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34814)
(.stop 95 t35293 t34814))
(.left false 812500000000000000000000000
(.stop 95 t35292 t34815)
(.stop 127 t35293 t34815)))
(.right false 437500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34852)
(.stop 95 t35293 t34852))
(.left false 812500000000000000000000000
(.stop 95 t35292 t34853)
(.stop 95 t35293 t34853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35636 t34814)
(.stop 95 t35637 t34814))
(.left true 503828125000000000000000000
(.stop 127 t35636 t34815)
(.stop 95 t35637 t34815)))
(.right false 437500000000000000000000000
(.stop 95 t35638 t34852)
(.stop 127 t35638 t34853)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34812)
(.stop 159 t35303 t34812))
(.left false 937500000000000000000000000
(.stop 127 t35302 t34813)
(.stop 159 t35303 t34813)))
(.right false 437500000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35304 t34812)
(.stop 159 t35362 t34812))
(.left false 937500000000000000000000000
(.stop 159 t35380 t34812)
(.stop 159 t35382 t34812)))
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35304 t34813)
(.stop 127 t35362 t34813))
(.left false 937500000000000000000000000
(.stop 127 t35380 t34813)
(.stop 127 t35382 t34813)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34814)
(.stop 127 t35303 t34814))
(.left false 937500000000000000000000000
(.stop 127 t35302 t34815)
(.stop 159 t35303 t34815)))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35302 t34852)
(.stop 127 t35303 t34852))
(.left false 937500000000000000000000000
(.stop 127 t35302 t34853)
(.stop 191 t35303 t34853))))
(.right true 503828125000000000000000000
(.right false 437500000000000000000000000
(.left true 503828125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35304 t34814)
(.stop 95 t35362 t34814))
(.stop 95 t35685 t34814))
(.left true 503828125000000000000000000
(.stop 127 t35434 t34815)
(.stop 95 t35685 t34815)))
(.right false 437500000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35666 t34852)
(.stop 95 t35684 t34852))
(.left true 503828125000000000000000000
(.stop 95 t35434 t34853)
(.stop 63 t35685 t34853))))))))
(.left false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35391 t34847)
(.stop 95 t35391 t34848))
(.right false 312500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35392 t34847)
(.stop 63 t35393 t34847))
(.stop 127 t35419 t34848)))
(.right false 312500000000000000000000000
(.stop 63 t35669 t34849)
(.stop 63 t35669 t34811)))
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35394 t34801)
(.stop 95 t35395 t34801))
(.stop 47 t35670 t34802)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35391 t34812)
(.stop 95 t35391 t34813))
(.right false 437500000000000000000000000
(.stop 127 t35419 t34812)
(.stop 95 t35419 t34813)))
(.right true 503828125000000000000000000
(.stop 63 t35669 t34805)
(.stop 47 t35669 t34806)))
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35394 t34804)
(.stop 95 t35395 t34804))
(.stop 47 t35670 t34865))))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35479 t35513)
(.stop 47 t35480 t35513))
(.stop 31 t35424 t35513))
(.left true 1231953125000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t35479 t34803)
(.stop 47 t35480 t34803))
(.stop 31 t35424 t34803))))
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.left true 708613281250000000000000000
(.stop 127 t35396 t34847)
(.stop 95 t35399 t34847))
(.left true 708613281250000000000000000
(.stop 95 t35396 t34848)
(.stop 95 t35399 t34848)))
(.right false 312500000000000000000000000
(.left true 708613281250000000000000000
(.left false 968750000000000000000000000
(.stop 127 t35400 t34847)
(.right false 281250000000000000000000000
(.stop 95 t35412 t35676)
(.stop 95 t35412 t35677)))
(.stop 127 t35420 t34847))
(.left true 708613281250000000000000000
(.stop 127 t35421 t34848)
(.stop 95 t35420 t34848))))
(.right false 312500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35471 t34849)
(.stop 63 t35472 t34849))
(.stop 127 t35686 t34811)))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 312500000000000000000000000
(.stop 95 t35422 t34847)
(.stop 95 t35422 t34848))
(.right false 312500000000000000000000000
(.stop 127 t35478 t34847)
(.stop 95 t35478 t34848)))
(.stop 63 t35671 t34802)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 437500000000000000000000000
(.stop 159 t35471 t34812)
(.stop 127 t35471 t34813))
(.right false 437500000000000000000000000
(.left true 708613281250000000000000000
(.stop 95 t35421 t34812)
(.stop 95 t35420 t34812))
(.stop 127 t35472 t34813)))
(.right true 503828125000000000000000000
(.stop 95 t35686 t34805)
(.stop 47 t35686 t34806)))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35422 t34804)
(.left true 890644531250000000000000000
(.stop 95 t35415 t34804)
(.stop 63 t35416 t34804)))
(.stop 63 t35671 t34865))))
(.right false 375000000000000000000000000
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t35513)
(.right true 412812500000000000000000000
(.stop 63 t35426 t34801)
(.stop 47 t35426 t34802)))
(.stop 47 t35427 t35513))
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t34803)
(.right true 412812500000000000000000000
(.stop 47 t35426 t34804)
(.stop 47 t35426 t34865)))
(.stop 47 t35427 t34803))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.stop 95 t35360 t34819)
(.stop 47 t35638 t34819))
(.stop 47 t35667 t34820))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 312500000000000000000000000
(.stop 63 t35367 t34866)
(.stop 63 t35367 t34867))
(.stop 63 t35655 t34819))
(.stop 63 t35668 t34820)))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 63 t35360 t34868)
(.stop 63 t35360 t34869))
(.stop 63 t35638 t34817))
(.stop 95 t35667 t34818))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 437500000000000000000000000
(.stop 95 t35367 t34868)
(.stop 95 t35367 t34869))
(.stop 63 t35655 t34817))
(.left true 412812500000000000000000000
(.stop 47 t35367 t34818)
(.stop 47 t35655 t34818)))))
(.right false 375000000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t35667 t34822)
(.stop 47 t35668 t34822))
(.left false 875000000000000000000000000
(.stop 47 t35667 t34823)
(.stop 63 t35668 t34823))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 31 t35672 t34816)
(.stop 47 t35672 t35687))
(.stop 23 t35673 t35515))
(.stop 31 t35688 t35517))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 375000000000000000000000000
(.stop 47 t35674 t34816)
(.stop 47 t35674 t35687))
(.stop 31 t35675 t35515))
(.left true 995312500000000000000000000
(.stop 23 t35674 t35517)
(.stop 23 t35675 t35517))))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t35630 t34874)
(.stop 23 t35689 t34874))
(.left true 631250000000000000000000000
(.stop 23 t35630 t34875)
(.stop 15 t35689 t34875)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 31 t35630 t34876)
(.stop 23 t35689 t34876))
(.left true 631250000000000000000000000
(.stop 23 t35630 t34877)
(.stop 15 t35689 t34877))))
(.right false 250000000000000000000000000
(.left true 631250000000000000000000000
(.right true 2160312500000000000000000000
(.stop 31 t35690 t34874)
(.stop 23 t35690 t34875))
(.right true 2160312500000000000000000000
(.stop 31 t35691 t34874)
(.stop 23 t35691 t34875)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 375000000000000000000000000
(.stop 23 t35690 t35692)
(.stop 23 t35690 t35693))
(.stop 31 t35691 t34876))
(.left true 631250000000000000000000000
(.stop 23 t35690 t34877)
(.stop 15 t35691 t34877)))))
(.left false 750000000000000000000000000
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 23 t35694 t34878)
(.stop 15 t35694 t34879))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t35630 t34881)
(.stop 15 t35689 t34881))
(.stop 23 t35694 t34882)))
(.right false 250000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t35690 t34878)
(.stop 15 t35691 t34878))
(.left true 631250000000000000000000000
(.stop 15 t35690 t34879)
(.stop 11 t35691 t34879)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t35690 t34881)
(.stop 15 t35691 t34881))
(.left true 631250000000000000000000000
(.stop 15 t35690 t34882)
(.stop 11 t35691 t34882)))))))
(.left false 750000000000000000000000000
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35488 t35511)
(.stop 23 t35488 t35512))
(.right true 631250000000000000000000000
(.stop 31 t35489 t35511)
(.stop 23 t35489 t35512)))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35488 t35514)
(.stop 31 t35489 t35514))
(.stop 23 t35695 t35523)))
(.right false 250000000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35490 t35530)
(.right true 631250000000000000000000000
(.stop 23 t35491 t35511)
(.stop 15 t35491 t35512)))
(.left false 625000000000000000000000000
(.stop 31 t35490 t35531)
(.right true 631250000000000000000000000
(.stop 23 t35491 t35514)
(.stop 15 t35491 t35523)))))
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t35494 t35530)
(.stop 23 t35494 t35531))
(.right false 250000000000000000000000000
(.stop 23 t35495 t35530)
(.stop 23 t35495 t35531)))
(.left false 625000000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t35496 t35530)
(.stop 15 t35496 t35531))
(.right false 250000000000000000000000000
(.stop 15 t35497 t35530)
(.stop 15 t35497 t35531)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t35696 t35536)
(.stop 15 t35696 t35537))
(.right false 250000000000000000000000000
(.stop 11 t35696 t35540)
(.stop 15 t35696 t35545)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35492 t35542)
(.stop 11 t35493 t35542))
(.right false 250000000000000000000000000
(.stop 11 t35697 t35540)
(.stop 11 t35697 t35545)))))
(.right true 1505000000000000000000000000
(.left true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 47 t35698 t35511)
(.stop 23 t35698 t35512))
(.right true 631250000000000000000000000
(.stop 47 t35698 t35514)
(.stop 23 t35698 t35523)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35500 t35511)
(.stop 15 t35500 t35512))
(.right true 631250000000000000000000000
(.stop 23 t35500 t35514)
(.stop 15 t35500 t35523))))
(.left true 2160312500000000000000000000
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t35501 t35511)
(.stop 23 t35502 t35511))
(.stop 23 t35699 t35512))
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t35501 t35514)
(.stop 23 t35502 t35514))
(.stop 23 t35699 t35523)))
(.right false 250000000000000000000000000
(.right true 631250000000000000000000000
(.stop 31 t35503 t35511)
(.stop 15 t35503 t35512))
(.right true 631250000000000000000000000
(.stop 23 t35503 t35514)
(.stop 15 t35503 t35523)))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.stop 31 t35504 t35530)
(.right true 631250000000000000000000000
(.stop 15 t35504 t35514)
(.stop 11 t35504 t35523)))
(.left true 4435703125000000000000000000
(.stop 23 t35700 t35533)
(.stop 15 t35701 t35533)))
(.left true 3907812500000000000000000000
(.right false 250000000000000000000000000
(.left true 3416328125000000000000000000
(.stop 23 t35702 t35530)
(.stop 15 t35703 t35530))
(.left true 3416328125000000000000000000
(.stop 23 t35702 t35531)
(.stop 15 t35703 t35531)))
(.left true 4435703125000000000000000000
(.right false 250000000000000000000000000
(.stop 15 t35508 t35530)
(.stop 15 t35508 t35531))
(.right false 250000000000000000000000000
(.stop 15 t35509 t35530)
(.stop 15 t35509 t35531))))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.right false 250000000000000000000000000
(.left false 875000000000000000000000000
(.stop 15 t35704 t35536)
(.stop 23 t35705 t35536))
(.left false 875000000000000000000000000
(.stop 15 t35704 t35537)
(.stop 23 t35705 t35537)))
(.right false 250000000000000000000000000
(.stop 23 t35706 t35540)
(.left false 875000000000000000000000000
(.stop 11 t35704 t35545)
(.stop 11 t35705 t35545))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35504 t35542)
(.stop 11 t35505 t35542))
(.left true 3907812500000000000000000000
(.stop 11 t35506 t35542)
(.stop 11 t35507 t35542)))
(.left false 875000000000000000000000000
(.right false 250000000000000000000000000
(.stop 11 t35707 t35540)
(.stop 11 t35707 t35545))
(.right false 250000000000000000000000000
(.stop 15 t35708 t35540)
(.left true 3907812500000000000000000000
(.stop 7 t35506 t35545)
(.stop 7 t35507 t35545)))))))))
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
(.stop 159 t35276 t34883)
(.stop 191 t35279 t34883))
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35244 t34885)
(.stop 127 t35244 t34886))
(.right false 562500000000000000000000000
(.stop 95 t35244 t34895)
(.stop 127 t35244 t34896))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35246 t34883)
(.stop 127 t35247 t34883))
(.left false 562500000000000000000000000
(.stop 95 t35256 t34883)
(.stop 127 t35257 t34883)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 159 t35255 t34894)
(.stop 95 t35255 t34887))
(.right true 503828125000000000000000000
(.stop 95 t35248 t34894)
(.stop 47 t35248 t34887)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t35276 t34888)
(.stop 159 t35279 t34888))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t35276 t34889)
(.right false 687500000000000000000000000
(.stop 95 t35279 t34892)
(.stop 127 t35279 t34893)))
(.right false 687500000000000000000000000
(.stop 159 t35244 t34890)
(.left false 562500000000000000000000000
(.stop 95 t35276 t34891)
(.stop 95 t35279 t34891)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t35246 t34888)
(.stop 255 t35247 t34888))
(.left false 562500000000000000000000000
(.stop 191 t35256 t34888)
(.right false 687500000000000000000000000
(.stop 95 t35257 t34897)
(.stop 95 t35257 t34898))))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35246 t34889)
(.stop 95 t35247 t34889))
(.stop 95 t35255 t34899))
(.right true 503828125000000000000000000
(.stop 95 t35248 t34889)
(.stop 63 t35248 t34899))))))
(.right false 625000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 191 t35249 t34916)
(.stop 159 t35249 t34918))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t35250 t34916)
(.left false 687500000000000000000000000
(.stop 95 t35253 t34918)
(.stop 127 t35254 t34918)))
(.left false 687500000000000000000000000
(.stop 159 t35251 t34883)
(.right false 562500000000000000000000000
(.stop 95 t35252 t34916)
(.stop 95 t35252 t34918)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 159 t35249 t34885)
(.stop 255 t35249 t34886))
(.right false 562500000000000000000000000
(.stop 191 t35249 t34895)
(.left false 687500000000000000000000000
(.stop 95 t35258 t34896)
(.stop 95 t35259 t34896))))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35250 t34885)
(.stop 95 t35250 t34886))
(.stop 95 t35260 t34894))
(.left true 503828125000000000000000000
(.stop 95 t35250 t34887)
(.stop 63 t35260 t34887)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t35258 t34888)
(.stop 159 t35259 t34888))
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 191 t35249 t34892)
(.stop 191 t35249 t34893))
(.right false 687500000000000000000000000
(.stop 191 t35249 t34890)
(.stop 159 t35249 t34891))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t35253 t34888)
(.stop 191 t35254 t34888))
(.left false 687500000000000000000000000
(.stop 191 t35251 t34888)
(.stop 159 t35252 t34888)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35253 t34889)
(.stop 127 t35254 t34889))
(.stop 95 t35250 t34899))
(.right true 503828125000000000000000000
(.stop 95 t35260 t34889)
(.stop 63 t35260 t34899)))))))
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 63 t35244 t34906)
(.stop 95 t35244 t34907))
(.stop 63 t35245 t34900))
(.left true 412812500000000000000000000
(.stop 47 t35244 t34901)
(.stop 47 t35245 t34901)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35249 t34906)
(.stop 95 t35249 t34907))
(.stop 63 t35627 t34900))
(.left true 412812500000000000000000000
(.stop 63 t35249 t34901)
(.stop 47 t35627 t34901))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35244 t34903)
(.stop 127 t35244 t34904))
(.stop 63 t35245 t34902))
(.left true 412812500000000000000000000
(.stop 63 t35244 t34905)
(.stop 47 t35245 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 95 t35249 t34903)
(.stop 95 t35249 t34904))
(.stop 95 t35627 t34902))
(.left true 412812500000000000000000000
(.stop 95 t35249 t34905)
(.stop 47 t35627 t34905)))))
(.right false 625000000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t35628 t34910)
(.right true 1231953125000000000000000000
(.stop 47 t35629 t34911)
(.stop 31 t35629 t34912)))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35628 t34913)
(.stop 31 t35628 t34914))
(.right true 1231953125000000000000000000
(.stop 47 t35629 t34913)
(.stop 31 t35629 t34914))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t35267 t34883)
(.stop 95 t35268 t34883))
(.stop 63 t35261 t34884))
(.right true 412812500000000000000000000
(.stop 47 t35262 t34883)
(.stop 47 t35262 t34884)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35267 t34888)
(.stop 95 t35268 t34888))
(.stop 63 t35261 t35546))
(.right true 412812500000000000000000000
(.stop 63 t35262 t34888)
(.stop 47 t35262 t35546))))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35264 t34883)
(.stop 127 t35265 t34883))
(.stop 63 t35263 t34884))
(.right true 412812500000000000000000000
(.stop 63 t35266 t34883)
(.stop 47 t35266 t34884)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t35264 t34888)
(.stop 95 t35265 t34888))
(.stop 95 t35263 t35546))
(.right true 412812500000000000000000000
(.stop 95 t35266 t34888)
(.stop 47 t35266 t35546)))))
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.stop 63 t35271 t35547)
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35548)
(.stop 31 t35273 t35548)))
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35274 t35547)
(.stop 31 t35275 t35547))
(.left true 1231953125000000000000000000
(.stop 47 t35274 t35548)
(.stop 31 t35275 t35548)))))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t35631 t35550)
(.stop 47 t35631 t35551))
(.right false 625000000000000000000000000
(.stop 47 t35632 t35550)
(.stop 47 t35632 t35551)))
(.stop 31 t35633 t35554))
(.right true 995312500000000000000000000
(.stop 31 t35635 t35552)
(.stop 23 t35635 t35554)))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t35276 t34999)
(.stop 159 t35279 t34999))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t35276 t35555)
(.stop 191 t35279 t35555))
(.right false 812500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35276 t34935)
(.stop 127 t35279 t34935))
(.left false 562500000000000000000000000
(.stop 127 t35276 t34936)
(.stop 127 t35279 t34936)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35246 t34931)
(.stop 127 t35246 t34932))
(.right false 812500000000000000000000000
(.stop 127 t35247 t34931)
(.stop 127 t35247 t34932)))
(.left false 562500000000000000000000000
(.right false 812500000000000000000000000
(.stop 95 t35256 t34931)
(.stop 127 t35256 t34932))
(.right false 812500000000000000000000000
(.stop 127 t35257 t34931)
(.stop 127 t35257 t34932))))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35246 t35555)
(.stop 127 t35247 t35555))
(.stop 127 t35255 t35556))
(.right true 503828125000000000000000000
(.stop 127 t35248 t35555)
(.stop 63 t35248 t35556)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35276 t34941)
(.stop 127 t35276 t34942))
(.stop 191 t35279 t35006))
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t35276 t35073)
(.stop 159 t35279 t35073))
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35276 t35019)
(.stop 95 t35279 t35019))
(.left false 562500000000000000000000000
(.stop 127 t35276 t35021)
(.stop 127 t35279 t35021)))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 159 t35246 t34941)
(.stop 159 t35246 t34942))
(.right false 937500000000000000000000000
(.stop 127 t35247 t34941)
(.stop 159 t35247 t34942)))
(.left false 562500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35256 t34941)
(.stop 159 t35256 t34942))
(.right false 937500000000000000000000000
(.stop 127 t35257 t34941)
(.stop 127 t35257 t34942))))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35246 t35073)
(.stop 127 t35247 t35073))
(.left false 562500000000000000000000000
(.stop 95 t35246 t35604)
(.stop 95 t35247 t35604)))
(.left false 562500000000000000000000000
(.right true 503828125000000000000000000
(.stop 95 t35256 t35073)
(.stop 63 t35256 t35604))
(.right true 503828125000000000000000000
(.stop 95 t35257 t35073)
(.stop 63 t35257 t35604)))))))
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t35258 t34999)
(.stop 127 t35259 t34999))
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t35249 t34933)
(.stop 159 t35249 t34934))
(.right false 812500000000000000000000000
(.stop 159 t35249 t34935)
(.stop 159 t35249 t34936))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t35253 t34999)
(.stop 159 t35254 t34999))
(.left false 687500000000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35251 t34931)
(.stop 127 t35251 t34932))
(.stop 159 t35252 t34999)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 159 t35250 t35555)
(.stop 127 t35250 t35556))
(.right true 503828125000000000000000000
(.stop 127 t35260 t35555)
(.stop 63 t35260 t35556)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t35258 t35006)
(.stop 127 t35259 t35006))
(.right true 503828125000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35258 t35073)
(.stop 127 t35259 t35073))
(.right false 937500000000000000000000000
(.stop 159 t35249 t35019)
(.stop 127 t35249 t35021))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 687500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35253 t34941)
(.stop 127 t35253 t34942))
(.stop 159 t35254 t35006))
(.left false 687500000000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35251 t34941)
(.stop 127 t35251 t34942))
(.stop 191 t35252 t35006)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 159 t35250 t35073)
(.stop 127 t35250 t35604))
(.right true 503828125000000000000000000
(.stop 127 t35260 t35073)
(.stop 95 t35260 t35604)))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35244 t35030)
(.left false 562500000000000000000000000
(.stop 95 t35276 t35058)
(.stop 95 t35279 t35058)))
(.stop 95 t35245 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35244 t35033)
(.stop 95 t35244 t35034))
(.stop 47 t35245 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35249 t35030)
(.stop 127 t35249 t35058))
(.stop 95 t35627 t35588))
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 63 t35249 t35033)
(.stop 95 t35249 t35034))
(.stop 47 t35627 t35589))))
(.left false 625000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35276 t35110)
(.stop 95 t35279 t35110))
(.left false 562500000000000000000000000
(.stop 127 t35276 t35111)
(.stop 95 t35279 t35111)))
(.left true 503828125000000000000000000
(.stop 95 t35255 t35605)
(.stop 47 t35248 t35605)))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35244 t35061)
(.stop 95 t35244 t35117))
(.stop 63 t35245 t35590)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35249 t35110)
(.stop 127 t35249 t35111))
(.stop 127 t35627 t35605))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35249 t35061)
(.stop 95 t35249 t35117))
(.stop 63 t35627 t35590)))))
(.right false 875000000000000000000000000
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 95 t35628 t35062)
(.stop 31 t35628 t35063))
(.right true 1231953125000000000000000000
(.stop 63 t35629 t35062)
(.stop 31 t35629 t35063)))
(.left false 625000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35628 t35064)
(.stop 63 t35628 t35065))
(.stop 47 t35628 t35066))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35629 t35064)
(.stop 63 t35629 t35065))
(.stop 47 t35629 t35066))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t35267 t34999)
(.stop 95 t35268 t34999))
(.stop 63 t35261 t35557))
(.right true 412812500000000000000000000
(.stop 63 t35262 t34999)
(.stop 47 t35262 t35557)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t35267 t35006)
(.stop 159 t35268 t35006))
(.stop 95 t35261 t35574))
(.right true 412812500000000000000000000
(.stop 63 t35262 t35006)
(.stop 47 t35262 t35574))))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t35264 t34999)
(.stop 127 t35265 t34999))
(.stop 95 t35263 t35557))
(.right true 412812500000000000000000000
(.stop 95 t35266 t34999)
(.stop 47 t35266 t35557)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t35264 t35006)
(.stop 159 t35265 t35006))
(.stop 95 t35263 t35574))
(.right true 412812500000000000000000000
(.stop 95 t35266 t35006)
(.stop 47 t35266 t35574)))))
(.left false 625000000000000000000000000
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35586)
(.stop 31 t35273 t35586))
(.left true 1231953125000000000000000000
(.stop 47 t35272 t35587)
(.stop 31 t35273 t35587)))
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 47 t35274 t35586)
(.stop 31 t35275 t35586))
(.left true 1231953125000000000000000000
(.stop 47 t35274 t35587)
(.stop 31 t35275 t35587)))))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t35631 t35591)
(.stop 47 t35632 t35591))
(.stop 31 t35633 t35592))
(.right true 995312500000000000000000000
(.stop 31 t35635 t35591)
(.stop 23 t35635 t35592)))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t35631 t35593)
(.stop 47 t35632 t35593))
(.stop 31 t35633 t35594))
(.right true 995312500000000000000000000
(.stop 31 t35635 t35593)
(.stop 23 t35635 t35594)))))))
(.right false 750000000000000000000000000
(.right true 631250000000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 255 t35360 t34916)
(.stop 159 t35360 t34918))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 255 t35636 t34916)
(.stop 191 t35636 t34918))
(.left false 812500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35296 t34916)
(.stop 127 t35296 t34918))
(.right false 562500000000000000000000000
(.stop 127 t35297 t34916)
(.stop 127 t35297 t34918)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35292 t34885)
(.stop 127 t35293 t34885))
(.left false 812500000000000000000000000
(.stop 127 t35292 t34886)
(.stop 127 t35293 t34886)))
(.right false 562500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t35292 t34895)
(.stop 127 t35293 t34895))
(.left false 812500000000000000000000000
(.stop 127 t35292 t34896)
(.stop 127 t35293 t34896))))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35636 t34885)
(.stop 127 t35636 t34886))
(.stop 127 t35637 t34894))
(.left true 503828125000000000000000000
(.stop 127 t35636 t34887)
(.stop 63 t35637 t34887)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34916)
(.stop 127 t35303 t34916))
(.stop 191 t35367 t34918))
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 191 t35434 t34916)
(.stop 159 t35434 t34918))
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35380 t34916)
(.stop 95 t35380 t34918))
(.right false 562500000000000000000000000
(.stop 127 t35382 t34916)
(.stop 127 t35382 t34918)))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t35302 t34885)
(.stop 159 t35303 t34885))
(.left false 937500000000000000000000000
(.stop 127 t35302 t34886)
(.stop 159 t35303 t34886)))
(.right false 562500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34895)
(.stop 159 t35303 t34895))
(.left false 937500000000000000000000000
(.stop 127 t35302 t34896)
(.stop 127 t35303 t34896))))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35434 t34885)
(.stop 127 t35434 t34886))
(.right false 562500000000000000000000000
(.stop 95 t35685 t34885)
(.stop 95 t35685 t34886)))
(.right false 562500000000000000000000000
(.left true 503828125000000000000000000
(.stop 95 t35434 t34895)
(.stop 63 t35685 t34895))
(.left true 503828125000000000000000000
(.stop 95 t35434 t34896)
(.stop 63 t35685 t34896)))))))
(.left false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35360 t34897)
(.stop 127 t35360 t34898))
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t35294 t34888)
(.stop 159 t35295 t34888))
(.left false 812500000000000000000000000
(.stop 159 t35296 t34888)
(.stop 159 t35297 t34888))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 255 t35360 t34892)
(.stop 159 t35360 t34893))
(.right false 687500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35292 t34890)
(.stop 127 t35293 t34890))
(.stop 159 t35360 t34891)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 159 t35636 t34889)
(.stop 127 t35637 t34889))
(.left true 503828125000000000000000000
(.stop 127 t35636 t34899)
(.stop 63 t35637 t34899)))))
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35367 t34897)
(.stop 127 t35367 t34898))
(.left true 503828125000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35434 t34897)
(.stop 127 t35434 t34898))
(.left false 937500000000000000000000000
(.stop 159 t35380 t34888)
(.stop 127 t35382 t34888))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 687500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34892)
(.stop 127 t35303 t34892))
(.stop 159 t35367 t34893))
(.right false 687500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35302 t34890)
(.stop 127 t35303 t34890))
(.stop 191 t35367 t34891)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 159 t35434 t34889)
(.stop 127 t35685 t34889))
(.left true 503828125000000000000000000
(.stop 127 t35434 t34899)
(.stop 95 t35685 t34899)))))))
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35391 t34883)
(.right false 562500000000000000000000000
(.stop 95 t35419 t34916)
(.stop 95 t35419 t34918)))
(.stop 95 t35669 t34884))
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35394 t34883)
(.stop 95 t35395 t34883))
(.stop 47 t35670 t34884)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35391 t34888)
(.stop 127 t35419 t34888))
(.stop 95 t35669 t35546))
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t35394 t34888)
(.stop 95 t35395 t34888))
(.stop 47 t35670 t35546))))
(.right false 625000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35471 t34916)
(.stop 95 t35471 t34918))
(.right false 562500000000000000000000000
(.stop 127 t35472 t34916)
(.stop 95 t35472 t34918)))
(.right true 503828125000000000000000000
(.stop 95 t35686 t34894)
(.stop 47 t35686 t34887)))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35422 t34883)
(.stop 95 t35478 t34883))
(.stop 63 t35671 t34884)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35471 t34888)
(.stop 127 t35472 t34888))
(.stop 127 t35686 t35546))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35422 t34888)
(.stop 95 t35478 t34888))
(.stop 63 t35671 t35546)))))
(.left false 875000000000000000000000000
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 95 t35423 t35547)
(.stop 31 t35424 t35547))
(.left true 1231953125000000000000000000
(.stop 63 t35423 t35548)
(.stop 31 t35424 t35548)))
(.right false 625000000000000000000000000
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t35547)
(.stop 63 t35426 t35547))
(.stop 47 t35427 t35547))
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t35548)
(.stop 63 t35426 t35548))
(.stop 47 t35427 t35548))))))
(.left true 631250000000000000000000000
(.right true 995312500000000000000000000
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 95 t35360 t34906)
(.stop 95 t35360 t34907))
(.stop 63 t35638 t34900))
(.left true 412812500000000000000000000
(.stop 63 t35360 t34901)
(.stop 47 t35638 t34901)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 562500000000000000000000000
(.stop 127 t35367 t34906)
(.stop 159 t35367 t34907))
(.stop 95 t35655 t34900))
(.left true 412812500000000000000000000
(.stop 63 t35367 t34901)
(.stop 47 t35655 t34901))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 127 t35360 t34903)
(.stop 127 t35360 t34904))
(.stop 95 t35638 t34902))
(.left true 412812500000000000000000000
(.stop 95 t35360 t34905)
(.stop 47 t35638 t34905)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 687500000000000000000000000
(.stop 159 t35367 t34903)
(.stop 159 t35367 t34904))
(.stop 95 t35655 t34902))
(.left true 412812500000000000000000000
(.stop 95 t35367 t34905)
(.stop 47 t35655 t34905)))))
(.right false 625000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35667 t34911)
(.stop 31 t35667 t34912))
(.right true 1231953125000000000000000000
(.stop 47 t35668 t34911)
(.stop 31 t35668 t34912)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 47 t35667 t34913)
(.stop 31 t35667 t34914))
(.right true 1231953125000000000000000000
(.stop 47 t35668 t34913)
(.stop 31 t35668 t34914)))))
(.left false 875000000000000000000000000
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t35672 t35550)
(.stop 47 t35672 t35551))
(.stop 31 t35673 t35552))
(.left true 995312500000000000000000000
(.stop 31 t35672 t35554)
(.stop 23 t35673 t35554)))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.right false 625000000000000000000000000
(.stop 47 t35674 t35550)
(.stop 47 t35674 t35551))
(.stop 31 t35675 t35552))
(.left true 995312500000000000000000000
(.stop 31 t35674 t35554)
(.stop 23 t35675 t35554))))))
(.left true 631250000000000000000000000
(.right true 631250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t35360 t34999)
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 159 t35360 t34933)
(.stop 127 t35360 t34934))
(.right false 812500000000000000000000000
(.stop 159 t35360 t34935)
(.stop 127 t35360 t34936))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t35294 t34999)
(.stop 127 t35295 t34999))
(.left false 812500000000000000000000000
(.stop 159 t35296 t34999)
(.stop 127 t35297 t34999)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35636 t35555)
(.stop 127 t35636 t35556))
(.right true 503828125000000000000000000
(.stop 127 t35637 t35555)
(.stop 95 t35637 t35556)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 159 t35360 t35006)
(.right true 503828125000000000000000000
(.stop 159 t35360 t35073)
(.right false 937500000000000000000000000
(.stop 127 t35360 t35019)
(.stop 127 t35360 t35021))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35294 t35006)
(.stop 127 t35295 t35006))
(.left false 812500000000000000000000000
(.stop 159 t35296 t35006)
(.stop 127 t35297 t35006)))
(.left true 503828125000000000000000000
(.right true 503828125000000000000000000
(.stop 127 t35636 t35073)
(.stop 95 t35636 t35604))
(.right true 503828125000000000000000000
(.stop 127 t35637 t35073)
(.stop 95 t35637 t35604))))))
(.right false 875000000000000000000000000
(.right true 412812500000000000000000000
(.left true 412812500000000000000000000
(.stop 159 t35367 t34999)
(.left true 503828125000000000000000000
(.stop 159 t35434 t34999)
(.left false 937500000000000000000000000
(.stop 127 t35380 t34999)
(.stop 127 t35382 t34999))))
(.left true 412812500000000000000000000
(.right true 503828125000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35367 t34933)
(.stop 127 t35367 t34934))
(.right false 812500000000000000000000000
(.stop 159 t35367 t34935)
(.stop 127 t35367 t34936)))
(.right true 503828125000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35434 t35555)
(.stop 95 t35685 t35555))
(.left true 503828125000000000000000000
(.stop 127 t35434 t35556)
(.stop 95 t35685 t35556)))))
(.left true 412812500000000000000000000
(.right true 412812500000000000000000000
(.stop 127 t35367 t35006)
(.right true 503828125000000000000000000
(.stop 127 t35367 t35073)
(.right false 937500000000000000000000000
(.stop 127 t35367 t35019)
(.stop 127 t35367 t35021))))
(.right true 412812500000000000000000000
(.left true 503828125000000000000000000
(.stop 127 t35434 t35006)
(.left false 937500000000000000000000000
(.stop 127 t35380 t35006)
(.stop 127 t35382 t35006)))
(.left true 503828125000000000000000000
(.stop 159 t35434 t35574)
(.stop 159 t35685 t35574))))))
(.right true 995312500000000000000000000
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35360 t35030)
(.stop 127 t35360 t35058))
(.stop 95 t35638 t35588))
(.left true 412812500000000000000000000
(.stop 127 t35360 t35589)
(.stop 47 t35638 t35589)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 812500000000000000000000000
(.stop 127 t35367 t35030)
(.stop 127 t35367 t35058))
(.stop 95 t35655 t35588))
(.left true 412812500000000000000000000
(.stop 159 t35367 t35589)
(.stop 63 t35655 t35589))))
(.left false 875000000000000000000000000
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 127 t35360 t35110)
(.stop 95 t35360 t35111))
(.stop 127 t35638 t35605))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35360 t35061)
(.stop 95 t35360 t35117))
(.stop 63 t35638 t35590)))
(.right true 795078125000000000000000000
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35367 t35110)
(.stop 95 t35367 t35111))
(.stop 95 t35655 t35605))
(.left true 412812500000000000000000000
(.right false 937500000000000000000000000
(.stop 95 t35367 t35061)
(.stop 95 t35367 t35117))
(.stop 63 t35655 t35590)))))
(.right false 875000000000000000000000000
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.stop 63 t35667 t35062)
(.stop 31 t35667 t35063))
(.right true 1231953125000000000000000000
(.stop 63 t35668 t35062)
(.stop 31 t35668 t35063)))
(.left false 875000000000000000000000000
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35667 t35064)
(.stop 63 t35667 t35065))
(.stop 47 t35667 t35066))
(.right true 1231953125000000000000000000
(.right false 937500000000000000000000000
(.stop 63 t35668 t35064)
(.stop 63 t35668 t35065))
(.stop 47 t35668 t35066))))))
(.right true 631250000000000000000000000
(.left true 995312500000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35391 t34999)
(.stop 127 t35419 t34999))
(.stop 95 t35669 t35557))
(.right true 412812500000000000000000000
(.stop 127 t35670 t34999)
(.stop 47 t35670 t35557)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t35391 t35006)
(.stop 127 t35419 t35006))
(.stop 95 t35669 t35574))
(.right true 412812500000000000000000000
(.stop 159 t35670 t35006)
(.stop 63 t35670 t35574))))
(.right false 875000000000000000000000000
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t35471 t34999)
(.stop 95 t35472 t34999))
(.stop 127 t35686 t35557))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35422 t34999)
(.stop 95 t35478 t34999))
(.stop 63 t35671 t35557)))
(.left true 795078125000000000000000000
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35471 t35006)
(.stop 95 t35472 t35006))
(.stop 95 t35686 t35574))
(.right true 412812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t35422 t35006)
(.stop 95 t35478 t35006))
(.stop 63 t35671 t35574)))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.stop 63 t35423 t35586)
(.stop 31 t35424 t35586))
(.left true 1231953125000000000000000000
(.stop 63 t35423 t35587)
(.stop 31 t35424 t35587)))
(.right false 875000000000000000000000000
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t35586)
(.stop 63 t35426 t35586))
(.stop 47 t35427 t35586))
(.left true 1231953125000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t35425 t35587)
(.stop 63 t35426 t35587))
(.stop 47 t35427 t35587)))))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t35672 t35591)
(.stop 23 t35672 t35592))
(.stop 31 t35673 t35606))
(.right true 995312500000000000000000000
(.left true 995312500000000000000000000
(.stop 47 t35672 t35593)
(.stop 23 t35673 t35593))
(.stop 47 t35688 t35594)))
(.right false 875000000000000000000000000
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t35674 t35591)
(.stop 23 t35674 t35592))
(.stop 47 t35675 t35606))
(.left true 995312500000000000000000000
(.right true 995312500000000000000000000
(.stop 47 t35674 t35593)
(.stop 23 t35674 t35594))
(.stop 47 t35675 t35709))))))))
(.right false 750000000000000000000000000
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35630 t35127)
(.stop 31 t35630 t35128))
(.stop 23 t35689 t35613))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35630 t35129)
(.stop 15 t35689 t35129))
(.left true 631250000000000000000000000
(.stop 23 t35630 t35130)
(.stop 15 t35689 t35130))))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 31 t35690 t35127)
(.stop 31 t35690 t35128))
(.left false 875000000000000000000000000
(.stop 23 t35688 t35613)
(.stop 23 t35710 t35613)))
(.left true 631250000000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35690 t35129)
(.stop 23 t35690 t35130))
(.stop 23 t35691 t35711))))
(.left false 750000000000000000000000000
(.right true 3907812500000000000000000000
(.right false 625000000000000000000000000
(.stop 23 t35694 t35133)
(.stop 23 t35694 t35134))
(.right false 625000000000000000000000000
(.stop 15 t35694 t35135)
(.stop 15 t35694 t35136)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 23 t35690 t35131)
(.stop 15 t35691 t35131))
(.right false 625000000000000000000000000
(.left true 631250000000000000000000000
(.stop 11 t35690 t35135)
(.stop 11 t35691 t35135))
(.left true 631250000000000000000000000
(.stop 11 t35690 t35136)
(.stop 11 t35691 t35136))))))
(.right true 2961250000000000000000000000
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.stop 47 t35630 t35616)
(.stop 23 t35689 t35616))
(.left true 631250000000000000000000000
(.stop 23 t35630 t35139)
(.stop 15 t35689 t35139)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35630 t35140)
(.stop 23 t35630 t35141))
(.stop 23 t35689 t35617))
(.left true 631250000000000000000000000
(.stop 23 t35630 t35142)
(.stop 15 t35689 t35142))))
(.right false 875000000000000000000000000
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 31 t35690 t35137)
(.stop 23 t35690 t35138))
(.stop 31 t35691 t35616))
(.left true 631250000000000000000000000
(.stop 23 t35690 t35139)
(.stop 15 t35691 t35139)))
(.right true 2160312500000000000000000000
(.left true 631250000000000000000000000
(.right true 1814453125000000000000000000
(.stop 47 t35690 t35140)
(.stop 23 t35690 t35141))
(.left false 875000000000000000000000000
(.stop 23 t35688 t35617)
(.stop 23 t35710 t35617)))
(.left true 631250000000000000000000000
(.stop 23 t35690 t35142)
(.stop 23 t35691 t35142)))))
(.left false 750000000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t35630 t35143)
(.stop 11 t35689 t35143))
(.left true 631250000000000000000000000
(.stop 11 t35630 t35144)
(.stop 11 t35689 t35144)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t35630 t35145)
(.stop 15 t35689 t35145))
(.right true 4435703125000000000000000000
(.stop 15 t35694 t35147)
(.stop 15 t35694 t35148))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t35690 t35143)
(.stop 11 t35691 t35143))
(.left true 631250000000000000000000000
(.stop 11 t35690 t35144)
(.stop 11 t35691 t35144)))
(.right true 3907812500000000000000000000
(.left true 631250000000000000000000000
(.stop 15 t35690 t35145)
(.stop 15 t35691 t35145))
(.left true 631250000000000000000000000
(.stop 15 t35690 t35146)
(.stop 15 t35691 t35146))))))))
(.right true 1505000000000000000000000000
(.left false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35488 t35549)
(.stop 31 t35489 t35549))
(.stop 23 t35695 t35607))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35490 t35549)
(.stop 15 t35490 t35607))
(.right true 631250000000000000000000000
(.stop 23 t35491 t35549)
(.stop 15 t35491 t35607))))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t35488 t35608)
(.stop 31 t35489 t35608))
(.right false 875000000000000000000000000
(.stop 23 t35695 t35606)
(.stop 23 t35695 t35709)))
(.right true 631250000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35490 t35608)
(.stop 23 t35491 t35608))
(.stop 23 t35712 t35609))))
(.right false 750000000000000000000000000
(.left true 3907812500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t35494 t35612)
(.stop 23 t35495 t35612))
(.left false 625000000000000000000000000
(.stop 15 t35496 t35612)
(.stop 15 t35497 t35612)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 23 t35492 t35608)
(.stop 15 t35492 t35609))
(.left false 625000000000000000000000000
(.right true 631250000000000000000000000
(.stop 11 t35496 t35608)
(.stop 11 t35496 t35609))
(.right true 631250000000000000000000000
(.stop 11 t35497 t35608)
(.stop 11 t35497 t35609))))))
(.left true 2961250000000000000000000000
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.stop 47 t35698 t35549)
(.stop 23 t35698 t35607))
(.right true 631250000000000000000000000
(.stop 23 t35500 t35549)
(.stop 15 t35500 t35607)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t35501 t35549)
(.stop 23 t35502 t35549))
(.stop 23 t35699 t35607))
(.right true 631250000000000000000000000
(.stop 23 t35503 t35549)
(.stop 15 t35503 t35607))))
(.left false 875000000000000000000000000
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 31 t35498 t35608)
(.stop 23 t35499 t35608))
(.stop 31 t35698 t35609))
(.right true 631250000000000000000000000
(.stop 23 t35500 t35608)
(.stop 15 t35500 t35609)))
(.left true 2160312500000000000000000000
(.right true 631250000000000000000000000
(.left true 1814453125000000000000000000
(.stop 47 t35501 t35608)
(.stop 23 t35502 t35608))
(.right false 875000000000000000000000000
(.stop 23 t35699 t35606)
(.stop 23 t35699 t35709)))
(.right true 631250000000000000000000000
(.stop 23 t35503 t35608)
(.stop 23 t35503 t35609)))))
(.right false 750000000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35504 t35549)
(.stop 11 t35504 t35607))
(.right true 631250000000000000000000000
(.stop 11 t35505 t35549)
(.stop 11 t35505 t35607)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35506 t35549)
(.stop 15 t35506 t35607))
(.left true 4435703125000000000000000000
(.stop 15 t35508 t35612)
(.stop 15 t35509 t35612))))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35504 t35608)
(.stop 11 t35504 t35609))
(.right true 631250000000000000000000000
(.stop 11 t35505 t35608)
(.stop 11 t35505 t35609)))
(.left true 3907812500000000000000000000
(.right true 631250000000000000000000000
(.stop 15 t35506 t35608)
(.stop 15 t35506 t35609))
(.right true 631250000000000000000000000
(.stop 15 t35507 t35608)
(.stop 15 t35507 t35609)))))))
(.left false 750000000000000000000000000
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left true 2160312500000000000000000000
(.stop 15 t35695 t35614)
(.stop 11 t35712 t35614))
(.right true 3907812500000000000000000000
(.stop 11 t35696 t35131)
(.stop 11 t35696 t35132)))
(.right true 2961250000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35492 t35614)
(.stop 11 t35493 t35614))
(.left true 3907812500000000000000000000
(.stop 11 t35492 t35615)
(.stop 11 t35493 t35615))))
(.right true 2961250000000000000000000000
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.stop 23 t35696 t35622)
(.right true 2160312500000000000000000000
(.stop 15 t35696 t35617)
(.stop 11 t35696 t35142)))
(.left true 3907812500000000000000000000
(.stop 11 t35492 t35624)
(.stop 11 t35493 t35624)))
(.left true 2961250000000000000000000000
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t35696 t35143)
(.stop 11 t35696 t35144))
(.right true 3907812500000000000000000000
(.stop 11 t35696 t35145)
(.stop 11 t35696 t35146)))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 7 t35697 t35143)
(.stop 7 t35697 t35144))
(.right true 3907812500000000000000000000
(.stop 11 t35697 t35145)
(.stop 7 t35697 t35146))))))
(.right false 750000000000000000000000000
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.stop 23 t35704 t35614)
(.left true 2160312500000000000000000000
(.stop 15 t35699 t35614)
(.stop 11 t35503 t35614)))
(.right true 3907812500000000000000000000
(.stop 11 t35706 t35131)
(.stop 11 t35706 t35132)))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35504 t35614)
(.stop 11 t35505 t35614))
(.left true 3907812500000000000000000000
(.stop 11 t35506 t35614)
(.stop 11 t35507 t35614)))
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t35504 t35615)
(.stop 7 t35505 t35615))
(.left true 3907812500000000000000000000
(.stop 11 t35506 t35615)
(.stop 7 t35507 t35615)))))
(.left true 2961250000000000000000000000
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.stop 15 t35704 t35622)
(.stop 23 t35704 t35623))
(.right false 875000000000000000000000000
(.stop 23 t35705 t35622)
(.left true 2160312500000000000000000000
(.stop 11 t35699 t35623)
(.stop 11 t35503 t35623))))
(.right false 875000000000000000000000000
(.right true 3907812500000000000000000000
(.stop 11 t35706 t35143)
(.stop 11 t35706 t35144))
(.right true 3907812500000000000000000000
(.stop 11 t35706 t35145)
(.stop 11 t35706 t35146))))
(.right true 2961250000000000000000000000
(.left false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 11 t35504 t35624)
(.stop 11 t35505 t35624))
(.left true 3907812500000000000000000000
(.stop 11 t35506 t35624)
(.stop 11 t35507 t35624)))
(.left false 875000000000000000000000000
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t35504 t35625)
(.stop 7 t35505 t35625))
(.right true 3907812500000000000000000000
(.stop 7 t35707 t35145)
(.stop 7 t35707 t35146)))
(.right false 875000000000000000000000000
(.left true 3907812500000000000000000000
(.stop 7 t35506 t35625)
(.stop 7 t35507 t35625))
(.left true 3907812500000000000000000000
(.stop 7 t35506 t35626)
(.stop 7 t35507 t35626))))))))))))

theorem tree00_ok : Route.test 92 359 61274057879493 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R066
