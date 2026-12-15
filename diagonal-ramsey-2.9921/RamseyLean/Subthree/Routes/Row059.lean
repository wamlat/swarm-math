import Subthree.CheckedTree
import Subthree.Sides.Part372
import Subthree.Sides.Part373
import Subthree.Sides.Part374
import Subthree.Sides.Part375
import Subthree.Sides.Part376
import Subthree.Sides.Part377

/-! All 2001 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R059
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,12,9,3,86705393,61013501549030⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,30,0⟩
def gy : Grid := ⟨180,92,0,0⟩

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

def t30689 : Card gx false := ⟨Group372.side30689,Group372.side30689_sound⟩
def t30690 : Card gy true := ⟨Group372.side30690,Group372.side30690_sound⟩
def t30691 : Card gy true := ⟨Group372.side30691,Group372.side30691_sound⟩
def t30692 : Card gx false := ⟨Group372.side30692,Group372.side30692_sound⟩
def t30693 : Card gy true := ⟨Group372.side30693,Group372.side30693_sound⟩
def t30694 : Card gx false := ⟨Group372.side30694,Group372.side30694_sound⟩
def t30695 : Card gx false := ⟨Group372.side30695,Group372.side30695_sound⟩
def t30696 : Card gx false := ⟨Group372.side30696,Group372.side30696_sound⟩
def t30697 : Card gy true := ⟨Group372.side30697,Group372.side30697_sound⟩
def t30698 : Card gy true := ⟨Group372.side30698,Group372.side30698_sound⟩
def t30699 : Card gy true := ⟨Group372.side30699,Group372.side30699_sound⟩
def t30700 : Card gy true := ⟨Group372.side30700,Group372.side30700_sound⟩
def t30701 : Card gx false := ⟨Group372.side30701,Group372.side30701_sound⟩
def t30702 : Card gx false := ⟨Group372.side30702,Group372.side30702_sound⟩
def t30703 : Card gy true := ⟨Group372.side30703,Group372.side30703_sound⟩
def t30704 : Card gy true := ⟨Group372.side30704,Group372.side30704_sound⟩
def t30705 : Card gy true := ⟨Group372.side30705,Group372.side30705_sound⟩
def t30706 : Card gy true := ⟨Group372.side30706,Group372.side30706_sound⟩
def t30707 : Card gy true := ⟨Group372.side30707,Group372.side30707_sound⟩
def t30708 : Card gx false := ⟨Group372.side30708,Group372.side30708_sound⟩
def t30709 : Card gx false := ⟨Group372.side30709,Group372.side30709_sound⟩
def t30710 : Card gy true := ⟨Group372.side30710,Group372.side30710_sound⟩
def t30711 : Card gy true := ⟨Group372.side30711,Group372.side30711_sound⟩
def t30712 : Card gy true := ⟨Group372.side30712,Group372.side30712_sound⟩
def t30713 : Card gy true := ⟨Group372.side30713,Group372.side30713_sound⟩
def t30714 : Card gy true := ⟨Group372.side30714,Group372.side30714_sound⟩
def t30715 : Card gy true := ⟨Group372.side30715,Group372.side30715_sound⟩
def t30716 : Card gy true := ⟨Group372.side30716,Group372.side30716_sound⟩
def t30717 : Card gy true := ⟨Group372.side30717,Group372.side30717_sound⟩
def t30718 : Card gy true := ⟨Group372.side30718,Group372.side30718_sound⟩
def t30719 : Card gy true := ⟨Group372.side30719,Group372.side30719_sound⟩
def t30720 : Card gy true := ⟨Group372.side30720,Group372.side30720_sound⟩
def t30721 : Card gx false := ⟨Group372.side30721,Group372.side30721_sound⟩
def t30722 : Card gx false := ⟨Group372.side30722,Group372.side30722_sound⟩
def t30723 : Card gx false := ⟨Group372.side30723,Group372.side30723_sound⟩
def t30724 : Card gx false := ⟨Group372.side30724,Group372.side30724_sound⟩
def t30725 : Card gx false := ⟨Group372.side30725,Group372.side30725_sound⟩
def t30726 : Card gx false := ⟨Group372.side30726,Group372.side30726_sound⟩
def t30727 : Card gx false := ⟨Group372.side30727,Group372.side30727_sound⟩
def t30728 : Card gx false := ⟨Group372.side30728,Group372.side30728_sound⟩
def t30729 : Card gy true := ⟨Group372.side30729,Group372.side30729_sound⟩
def t30730 : Card gy true := ⟨Group372.side30730,Group372.side30730_sound⟩
def t30731 : Card gx false := ⟨Group372.side30731,Group372.side30731_sound⟩
def t30732 : Card gx false := ⟨Group372.side30732,Group372.side30732_sound⟩
def t30733 : Card gx false := ⟨Group372.side30733,Group372.side30733_sound⟩
def t30734 : Card gx false := ⟨Group372.side30734,Group372.side30734_sound⟩
def t30735 : Card gy true := ⟨Group372.side30735,Group372.side30735_sound⟩
def t30736 : Card gy true := ⟨Group372.side30736,Group372.side30736_sound⟩
def t30737 : Card gy true := ⟨Group372.side30737,Group372.side30737_sound⟩
def t30738 : Card gy true := ⟨Group372.side30738,Group372.side30738_sound⟩
def t30739 : Card gy true := ⟨Group372.side30739,Group372.side30739_sound⟩
def t30740 : Card gy true := ⟨Group372.side30740,Group372.side30740_sound⟩
def t30741 : Card gy true := ⟨Group372.side30741,Group372.side30741_sound⟩
def t30742 : Card gy true := ⟨Group372.side30742,Group372.side30742_sound⟩
def t30743 : Card gy true := ⟨Group372.side30743,Group372.side30743_sound⟩
def t30744 : Card gy true := ⟨Group372.side30744,Group372.side30744_sound⟩
def t30745 : Card gy true := ⟨Group372.side30745,Group372.side30745_sound⟩
def t30746 : Card gy true := ⟨Group372.side30746,Group372.side30746_sound⟩
def t30747 : Card gy true := ⟨Group373.side30747,Group373.side30747_sound⟩
def t30748 : Card gy true := ⟨Group373.side30748,Group373.side30748_sound⟩
def t30749 : Card gy true := ⟨Group373.side30749,Group373.side30749_sound⟩
def t30750 : Card gy true := ⟨Group373.side30750,Group373.side30750_sound⟩
def t30751 : Card gy true := ⟨Group373.side30751,Group373.side30751_sound⟩
def t30752 : Card gx false := ⟨Group373.side30752,Group373.side30752_sound⟩
def t30753 : Card gx false := ⟨Group373.side30753,Group373.side30753_sound⟩
def t30754 : Card gx false := ⟨Group373.side30754,Group373.side30754_sound⟩
def t30755 : Card gx false := ⟨Group373.side30755,Group373.side30755_sound⟩
def t30756 : Card gx false := ⟨Group373.side30756,Group373.side30756_sound⟩
def t30757 : Card gx false := ⟨Group373.side30757,Group373.side30757_sound⟩
def t30758 : Card gx false := ⟨Group373.side30758,Group373.side30758_sound⟩
def t30759 : Card gy true := ⟨Group373.side30759,Group373.side30759_sound⟩
def t30760 : Card gx false := ⟨Group373.side30760,Group373.side30760_sound⟩
def t30761 : Card gx false := ⟨Group373.side30761,Group373.side30761_sound⟩
def t30762 : Card gy true := ⟨Group373.side30762,Group373.side30762_sound⟩
def t30763 : Card gy true := ⟨Group373.side30763,Group373.side30763_sound⟩
def t30764 : Card gy true := ⟨Group373.side30764,Group373.side30764_sound⟩
def t30765 : Card gy true := ⟨Group373.side30765,Group373.side30765_sound⟩
def t30766 : Card gy true := ⟨Group373.side30766,Group373.side30766_sound⟩
def t30767 : Card gx false := ⟨Group373.side30767,Group373.side30767_sound⟩
def t30768 : Card gx false := ⟨Group373.side30768,Group373.side30768_sound⟩
def t30769 : Card gy true := ⟨Group373.side30769,Group373.side30769_sound⟩
def t30770 : Card gy true := ⟨Group373.side30770,Group373.side30770_sound⟩
def t30771 : Card gy true := ⟨Group373.side30771,Group373.side30771_sound⟩
def t30772 : Card gy true := ⟨Group373.side30772,Group373.side30772_sound⟩
def t30773 : Card gx false := ⟨Group373.side30773,Group373.side30773_sound⟩
def t30774 : Card gx false := ⟨Group373.side30774,Group373.side30774_sound⟩
def t30775 : Card gy true := ⟨Group373.side30775,Group373.side30775_sound⟩
def t30776 : Card gx false := ⟨Group373.side30776,Group373.side30776_sound⟩
def t30777 : Card gx false := ⟨Group373.side30777,Group373.side30777_sound⟩
def t30778 : Card gy true := ⟨Group373.side30778,Group373.side30778_sound⟩
def t30779 : Card gx false := ⟨Group373.side30779,Group373.side30779_sound⟩
def t30780 : Card gx false := ⟨Group373.side30780,Group373.side30780_sound⟩
def t30781 : Card gx false := ⟨Group373.side30781,Group373.side30781_sound⟩
def t30782 : Card gx false := ⟨Group373.side30782,Group373.side30782_sound⟩
def t30783 : Card gy true := ⟨Group373.side30783,Group373.side30783_sound⟩
def t30784 : Card gy true := ⟨Group373.side30784,Group373.side30784_sound⟩
def t30785 : Card gy true := ⟨Group373.side30785,Group373.side30785_sound⟩
def t30786 : Card gy true := ⟨Group373.side30786,Group373.side30786_sound⟩
def t30787 : Card gx false := ⟨Group373.side30787,Group373.side30787_sound⟩
def t30788 : Card gx false := ⟨Group373.side30788,Group373.side30788_sound⟩
def t30789 : Card gy true := ⟨Group373.side30789,Group373.side30789_sound⟩
def t30790 : Card gx false := ⟨Group373.side30790,Group373.side30790_sound⟩
def t30791 : Card gy true := ⟨Group373.side30791,Group373.side30791_sound⟩
def t30792 : Card gx false := ⟨Group373.side30792,Group373.side30792_sound⟩
def t30793 : Card gx false := ⟨Group373.side30793,Group373.side30793_sound⟩
def t30794 : Card gx false := ⟨Group373.side30794,Group373.side30794_sound⟩
def t30795 : Card gy true := ⟨Group373.side30795,Group373.side30795_sound⟩
def t30796 : Card gy true := ⟨Group373.side30796,Group373.side30796_sound⟩
def t30797 : Card gx false := ⟨Group373.side30797,Group373.side30797_sound⟩
def t30798 : Card gx false := ⟨Group373.side30798,Group373.side30798_sound⟩
def t30799 : Card gx false := ⟨Group373.side30799,Group373.side30799_sound⟩
def t30800 : Card gx false := ⟨Group373.side30800,Group373.side30800_sound⟩
def t30801 : Card gy true := ⟨Group373.side30801,Group373.side30801_sound⟩
def t30802 : Card gy true := ⟨Group373.side30802,Group373.side30802_sound⟩
def t30803 : Card gx false := ⟨Group373.side30803,Group373.side30803_sound⟩
def t30804 : Card gx false := ⟨Group373.side30804,Group373.side30804_sound⟩
def t30805 : Card gx false := ⟨Group373.side30805,Group373.side30805_sound⟩
def t30806 : Card gx false := ⟨Group373.side30806,Group373.side30806_sound⟩
def t30807 : Card gy true := ⟨Group373.side30807,Group373.side30807_sound⟩
def t30808 : Card gx false := ⟨Group373.side30808,Group373.side30808_sound⟩
def t30809 : Card gy true := ⟨Group373.side30809,Group373.side30809_sound⟩
def t30810 : Card gx false := ⟨Group373.side30810,Group373.side30810_sound⟩
def t30811 : Card gx false := ⟨Group373.side30811,Group373.side30811_sound⟩
def t30812 : Card gx false := ⟨Group373.side30812,Group373.side30812_sound⟩
def t30813 : Card gy true := ⟨Group373.side30813,Group373.side30813_sound⟩
def t30814 : Card gy true := ⟨Group373.side30814,Group373.side30814_sound⟩
def t30815 : Card gx false := ⟨Group373.side30815,Group373.side30815_sound⟩
def t30816 : Card gx false := ⟨Group373.side30816,Group373.side30816_sound⟩
def t30817 : Card gx false := ⟨Group373.side30817,Group373.side30817_sound⟩
def t30818 : Card gy true := ⟨Group373.side30818,Group373.side30818_sound⟩
def t30819 : Card gy true := ⟨Group373.side30819,Group373.side30819_sound⟩
def t30820 : Card gy true := ⟨Group373.side30820,Group373.side30820_sound⟩
def t30821 : Card gy true := ⟨Group373.side30821,Group373.side30821_sound⟩
def t30822 : Card gy true := ⟨Group373.side30822,Group373.side30822_sound⟩
def t30823 : Card gy true := ⟨Group373.side30823,Group373.side30823_sound⟩
def t30824 : Card gy true := ⟨Group373.side30824,Group373.side30824_sound⟩
def t30825 : Card gy true := ⟨Group374.side30825,Group374.side30825_sound⟩
def t30826 : Card gx false := ⟨Group374.side30826,Group374.side30826_sound⟩
def t30827 : Card gy true := ⟨Group374.side30827,Group374.side30827_sound⟩
def t30828 : Card gx false := ⟨Group374.side30828,Group374.side30828_sound⟩
def t30829 : Card gy true := ⟨Group374.side30829,Group374.side30829_sound⟩
def t30830 : Card gx false := ⟨Group374.side30830,Group374.side30830_sound⟩
def t30831 : Card gy true := ⟨Group374.side30831,Group374.side30831_sound⟩
def t30832 : Card gy true := ⟨Group374.side30832,Group374.side30832_sound⟩
def t30833 : Card gy true := ⟨Group374.side30833,Group374.side30833_sound⟩
def t30834 : Card gy true := ⟨Group374.side30834,Group374.side30834_sound⟩
def t30835 : Card gy true := ⟨Group374.side30835,Group374.side30835_sound⟩
def t30836 : Card gy true := ⟨Group374.side30836,Group374.side30836_sound⟩
def t30837 : Card gy true := ⟨Group374.side30837,Group374.side30837_sound⟩
def t30838 : Card gx false := ⟨Group374.side30838,Group374.side30838_sound⟩
def t30839 : Card gx false := ⟨Group374.side30839,Group374.side30839_sound⟩
def t30840 : Card gy true := ⟨Group374.side30840,Group374.side30840_sound⟩
def t30841 : Card gx false := ⟨Group374.side30841,Group374.side30841_sound⟩
def t30842 : Card gx false := ⟨Group374.side30842,Group374.side30842_sound⟩
def t30843 : Card gy true := ⟨Group374.side30843,Group374.side30843_sound⟩
def t30844 : Card gy true := ⟨Group374.side30844,Group374.side30844_sound⟩
def t30845 : Card gy true := ⟨Group374.side30845,Group374.side30845_sound⟩
def t30846 : Card gy true := ⟨Group374.side30846,Group374.side30846_sound⟩
def t30847 : Card gy true := ⟨Group374.side30847,Group374.side30847_sound⟩
def t30848 : Card gy true := ⟨Group374.side30848,Group374.side30848_sound⟩
def t30849 : Card gx false := ⟨Group374.side30849,Group374.side30849_sound⟩
def t30850 : Card gx false := ⟨Group374.side30850,Group374.side30850_sound⟩
def t30851 : Card gx false := ⟨Group374.side30851,Group374.side30851_sound⟩
def t30852 : Card gx false := ⟨Group374.side30852,Group374.side30852_sound⟩
def t30853 : Card gx false := ⟨Group374.side30853,Group374.side30853_sound⟩
def t30854 : Card gx false := ⟨Group374.side30854,Group374.side30854_sound⟩
def t30855 : Card gy true := ⟨Group374.side30855,Group374.side30855_sound⟩
def t30856 : Card gy true := ⟨Group374.side30856,Group374.side30856_sound⟩
def t30857 : Card gx false := ⟨Group374.side30857,Group374.side30857_sound⟩
def t30858 : Card gx false := ⟨Group374.side30858,Group374.side30858_sound⟩
def t30859 : Card gy true := ⟨Group374.side30859,Group374.side30859_sound⟩
def t30860 : Card gy true := ⟨Group374.side30860,Group374.side30860_sound⟩
def t30861 : Card gx false := ⟨Group374.side30861,Group374.side30861_sound⟩
def t30862 : Card gx false := ⟨Group374.side30862,Group374.side30862_sound⟩
def t30863 : Card gy true := ⟨Group374.side30863,Group374.side30863_sound⟩
def t30864 : Card gy true := ⟨Group374.side30864,Group374.side30864_sound⟩
def t30865 : Card gy true := ⟨Group374.side30865,Group374.side30865_sound⟩
def t30866 : Card gx false := ⟨Group374.side30866,Group374.side30866_sound⟩
def t30867 : Card gy true := ⟨Group374.side30867,Group374.side30867_sound⟩
def t30868 : Card gx false := ⟨Group374.side30868,Group374.side30868_sound⟩
def t30869 : Card gy true := ⟨Group374.side30869,Group374.side30869_sound⟩
def t30870 : Card gy true := ⟨Group374.side30870,Group374.side30870_sound⟩
def t30871 : Card gy true := ⟨Group374.side30871,Group374.side30871_sound⟩
def t30872 : Card gx false := ⟨Group374.side30872,Group374.side30872_sound⟩
def t30873 : Card gy true := ⟨Group374.side30873,Group374.side30873_sound⟩
def t30874 : Card gx false := ⟨Group374.side30874,Group374.side30874_sound⟩
def t30875 : Card gy true := ⟨Group374.side30875,Group374.side30875_sound⟩
def t30876 : Card gy true := ⟨Group374.side30876,Group374.side30876_sound⟩
def t30877 : Card gy true := ⟨Group374.side30877,Group374.side30877_sound⟩
def t30878 : Card gy true := ⟨Group374.side30878,Group374.side30878_sound⟩
def t30879 : Card gy true := ⟨Group374.side30879,Group374.side30879_sound⟩
def t30880 : Card gy true := ⟨Group374.side30880,Group374.side30880_sound⟩
def t30881 : Card gy true := ⟨Group374.side30881,Group374.side30881_sound⟩
def t30882 : Card gy true := ⟨Group374.side30882,Group374.side30882_sound⟩
def t30883 : Card gy true := ⟨Group374.side30883,Group374.side30883_sound⟩
def t30884 : Card gy true := ⟨Group374.side30884,Group374.side30884_sound⟩
def t30885 : Card gy true := ⟨Group374.side30885,Group374.side30885_sound⟩
def t30886 : Card gy true := ⟨Group374.side30886,Group374.side30886_sound⟩
def t30887 : Card gy true := ⟨Group374.side30887,Group374.side30887_sound⟩
def t30888 : Card gy true := ⟨Group374.side30888,Group374.side30888_sound⟩
def t30889 : Card gy true := ⟨Group374.side30889,Group374.side30889_sound⟩
def t30890 : Card gy true := ⟨Group374.side30890,Group374.side30890_sound⟩
def t30891 : Card gy true := ⟨Group374.side30891,Group374.side30891_sound⟩
def t30892 : Card gy true := ⟨Group374.side30892,Group374.side30892_sound⟩
def t30893 : Card gy true := ⟨Group374.side30893,Group374.side30893_sound⟩
def t30894 : Card gy true := ⟨Group374.side30894,Group374.side30894_sound⟩
def t30895 : Card gy true := ⟨Group374.side30895,Group374.side30895_sound⟩
def t30896 : Card gy true := ⟨Group374.side30896,Group374.side30896_sound⟩
def t30897 : Card gy true := ⟨Group374.side30897,Group374.side30897_sound⟩
def t30898 : Card gy true := ⟨Group374.side30898,Group374.side30898_sound⟩
def t30899 : Card gy true := ⟨Group374.side30899,Group374.side30899_sound⟩
def t30900 : Card gx false := ⟨Group374.side30900,Group374.side30900_sound⟩
def t30901 : Card gx false := ⟨Group374.side30901,Group374.side30901_sound⟩
def t30902 : Card gy true := ⟨Group374.side30902,Group374.side30902_sound⟩
def t30903 : Card gy true := ⟨Group374.side30903,Group374.side30903_sound⟩
def t30904 : Card gy true := ⟨Group374.side30904,Group374.side30904_sound⟩
def t30905 : Card gy true := ⟨Group374.side30905,Group374.side30905_sound⟩
def t30906 : Card gx false := ⟨Group375.side30906,Group375.side30906_sound⟩
def t30907 : Card gx false := ⟨Group375.side30907,Group375.side30907_sound⟩
def t30908 : Card gx false := ⟨Group375.side30908,Group375.side30908_sound⟩
def t30909 : Card gx false := ⟨Group375.side30909,Group375.side30909_sound⟩
def t30910 : Card gx false := ⟨Group375.side30910,Group375.side30910_sound⟩
def t30911 : Card gx false := ⟨Group375.side30911,Group375.side30911_sound⟩
def t30912 : Card gy true := ⟨Group375.side30912,Group375.side30912_sound⟩
def t30913 : Card gy true := ⟨Group375.side30913,Group375.side30913_sound⟩
def t30914 : Card gx false := ⟨Group375.side30914,Group375.side30914_sound⟩
def t30915 : Card gx false := ⟨Group375.side30915,Group375.side30915_sound⟩
def t30916 : Card gx false := ⟨Group375.side30916,Group375.side30916_sound⟩
def t30917 : Card gx false := ⟨Group375.side30917,Group375.side30917_sound⟩
def t30918 : Card gx false := ⟨Group375.side30918,Group375.side30918_sound⟩
def t30919 : Card gx false := ⟨Group375.side30919,Group375.side30919_sound⟩
def t30920 : Card gx false := ⟨Group375.side30920,Group375.side30920_sound⟩
def t30921 : Card gx false := ⟨Group375.side30921,Group375.side30921_sound⟩
def t30922 : Card gx false := ⟨Group375.side30922,Group375.side30922_sound⟩
def t30923 : Card gx false := ⟨Group375.side30923,Group375.side30923_sound⟩
def t30924 : Card gx false := ⟨Group375.side30924,Group375.side30924_sound⟩
def t30925 : Card gx false := ⟨Group375.side30925,Group375.side30925_sound⟩
def t30926 : Card gx false := ⟨Group375.side30926,Group375.side30926_sound⟩
def t30927 : Card gx false := ⟨Group375.side30927,Group375.side30927_sound⟩
def t30928 : Card gy true := ⟨Group375.side30928,Group375.side30928_sound⟩
def t30929 : Card gx false := ⟨Group375.side30929,Group375.side30929_sound⟩
def t30930 : Card gx false := ⟨Group375.side30930,Group375.side30930_sound⟩
def t30931 : Card gy true := ⟨Group375.side30931,Group375.side30931_sound⟩
def t30932 : Card gx false := ⟨Group375.side30932,Group375.side30932_sound⟩
def t30933 : Card gx false := ⟨Group375.side30933,Group375.side30933_sound⟩
def t30934 : Card gx false := ⟨Group375.side30934,Group375.side30934_sound⟩
def t30935 : Card gx false := ⟨Group375.side30935,Group375.side30935_sound⟩
def t30936 : Card gx false := ⟨Group375.side30936,Group375.side30936_sound⟩
def t30937 : Card gx false := ⟨Group375.side30937,Group375.side30937_sound⟩
def t30938 : Card gx false := ⟨Group375.side30938,Group375.side30938_sound⟩
def t30939 : Card gx false := ⟨Group375.side30939,Group375.side30939_sound⟩
def t30940 : Card gx false := ⟨Group375.side30940,Group375.side30940_sound⟩
def t30941 : Card gx false := ⟨Group375.side30941,Group375.side30941_sound⟩
def t30942 : Card gx false := ⟨Group375.side30942,Group375.side30942_sound⟩
def t30943 : Card gx false := ⟨Group375.side30943,Group375.side30943_sound⟩
def t30944 : Card gx false := ⟨Group375.side30944,Group375.side30944_sound⟩
def t30945 : Card gx false := ⟨Group375.side30945,Group375.side30945_sound⟩
def t30946 : Card gx false := ⟨Group375.side30946,Group375.side30946_sound⟩
def t30947 : Card gx false := ⟨Group375.side30947,Group375.side30947_sound⟩
def t30948 : Card gx false := ⟨Group375.side30948,Group375.side30948_sound⟩
def t30949 : Card gx false := ⟨Group375.side30949,Group375.side30949_sound⟩
def t30950 : Card gy true := ⟨Group375.side30950,Group375.side30950_sound⟩
def t30951 : Card gx false := ⟨Group375.side30951,Group375.side30951_sound⟩
def t30952 : Card gx false := ⟨Group375.side30952,Group375.side30952_sound⟩
def t30953 : Card gx false := ⟨Group375.side30953,Group375.side30953_sound⟩
def t30954 : Card gy true := ⟨Group375.side30954,Group375.side30954_sound⟩
def t30955 : Card gx false := ⟨Group375.side30955,Group375.side30955_sound⟩
def t30956 : Card gx false := ⟨Group375.side30956,Group375.side30956_sound⟩
def t30957 : Card gx false := ⟨Group375.side30957,Group375.side30957_sound⟩
def t30958 : Card gx false := ⟨Group375.side30958,Group375.side30958_sound⟩
def t30959 : Card gx false := ⟨Group375.side30959,Group375.side30959_sound⟩
def t30960 : Card gx false := ⟨Group375.side30960,Group375.side30960_sound⟩
def t30961 : Card gx false := ⟨Group375.side30961,Group375.side30961_sound⟩
def t30962 : Card gx false := ⟨Group375.side30962,Group375.side30962_sound⟩
def t30963 : Card gx false := ⟨Group375.side30963,Group375.side30963_sound⟩
def t30964 : Card gx false := ⟨Group375.side30964,Group375.side30964_sound⟩
def t30965 : Card gx false := ⟨Group375.side30965,Group375.side30965_sound⟩
def t30966 : Card gx false := ⟨Group375.side30966,Group375.side30966_sound⟩
def t30967 : Card gx false := ⟨Group375.side30967,Group375.side30967_sound⟩
def t30968 : Card gx false := ⟨Group375.side30968,Group375.side30968_sound⟩
def t30969 : Card gx false := ⟨Group375.side30969,Group375.side30969_sound⟩
def t30970 : Card gx false := ⟨Group375.side30970,Group375.side30970_sound⟩
def t30971 : Card gx false := ⟨Group375.side30971,Group375.side30971_sound⟩
def t30972 : Card gx false := ⟨Group375.side30972,Group375.side30972_sound⟩
def t30973 : Card gx false := ⟨Group375.side30973,Group375.side30973_sound⟩
def t30974 : Card gx false := ⟨Group375.side30974,Group375.side30974_sound⟩
def t30975 : Card gx false := ⟨Group375.side30975,Group375.side30975_sound⟩
def t30976 : Card gy true := ⟨Group375.side30976,Group375.side30976_sound⟩
def t30977 : Card gx false := ⟨Group375.side30977,Group375.side30977_sound⟩
def t30978 : Card gx false := ⟨Group375.side30978,Group375.side30978_sound⟩
def t30979 : Card gx false := ⟨Group375.side30979,Group375.side30979_sound⟩
def t30980 : Card gy true := ⟨Group375.side30980,Group375.side30980_sound⟩
def t30981 : Card gx false := ⟨Group375.side30981,Group375.side30981_sound⟩
def t30982 : Card gx false := ⟨Group375.side30982,Group375.side30982_sound⟩
def t30983 : Card gx false := ⟨Group375.side30983,Group375.side30983_sound⟩
def t30984 : Card gx false := ⟨Group375.side30984,Group375.side30984_sound⟩
def t30985 : Card gx false := ⟨Group375.side30985,Group375.side30985_sound⟩
def t30986 : Card gx false := ⟨Group375.side30986,Group375.side30986_sound⟩
def t30987 : Card gx false := ⟨Group375.side30987,Group375.side30987_sound⟩
def t30988 : Card gx false := ⟨Group375.side30988,Group375.side30988_sound⟩
def t30989 : Card gx false := ⟨Group375.side30989,Group375.side30989_sound⟩
def t30990 : Card gx false := ⟨Group375.side30990,Group375.side30990_sound⟩
def t30991 : Card gx false := ⟨Group375.side30991,Group375.side30991_sound⟩
def t30992 : Card gx false := ⟨Group375.side30992,Group375.side30992_sound⟩
def t30993 : Card gx false := ⟨Group375.side30993,Group375.side30993_sound⟩
def t30994 : Card gx false := ⟨Group375.side30994,Group375.side30994_sound⟩
def t30995 : Card gx false := ⟨Group375.side30995,Group375.side30995_sound⟩
def t30996 : Card gx false := ⟨Group375.side30996,Group375.side30996_sound⟩
def t30997 : Card gx false := ⟨Group375.side30997,Group375.side30997_sound⟩
def t30998 : Card gx false := ⟨Group375.side30998,Group375.side30998_sound⟩
def t30999 : Card gx false := ⟨Group375.side30999,Group375.side30999_sound⟩
def t31000 : Card gx false := ⟨Group375.side31000,Group375.side31000_sound⟩
def t31001 : Card gx false := ⟨Group375.side31001,Group375.side31001_sound⟩
def t31002 : Card gx false := ⟨Group375.side31002,Group375.side31002_sound⟩
def t31003 : Card gx false := ⟨Group375.side31003,Group375.side31003_sound⟩
def t31004 : Card gy true := ⟨Group375.side31004,Group375.side31004_sound⟩
def t31005 : Card gy true := ⟨Group375.side31005,Group375.side31005_sound⟩
def t31006 : Card gy true := ⟨Group375.side31006,Group375.side31006_sound⟩
def t31007 : Card gx false := ⟨Group375.side31007,Group375.side31007_sound⟩
def t31008 : Card gx false := ⟨Group375.side31008,Group375.side31008_sound⟩
def t31009 : Card gx false := ⟨Group375.side31009,Group375.side31009_sound⟩
def t31010 : Card gx false := ⟨Group375.side31010,Group375.side31010_sound⟩
def t31011 : Card gx false := ⟨Group375.side31011,Group375.side31011_sound⟩
def t31012 : Card gx false := ⟨Group375.side31012,Group375.side31012_sound⟩
def t31013 : Card gx false := ⟨Group375.side31013,Group375.side31013_sound⟩
def t31014 : Card gx false := ⟨Group375.side31014,Group375.side31014_sound⟩
def t31015 : Card gx false := ⟨Group375.side31015,Group375.side31015_sound⟩
def t31016 : Card gx false := ⟨Group375.side31016,Group375.side31016_sound⟩
def t31017 : Card gx false := ⟨Group375.side31017,Group375.side31017_sound⟩
def t31018 : Card gx false := ⟨Group375.side31018,Group375.side31018_sound⟩
def t31019 : Card gx false := ⟨Group375.side31019,Group375.side31019_sound⟩
def t31020 : Card gx false := ⟨Group375.side31020,Group375.side31020_sound⟩
def t31021 : Card gx false := ⟨Group376.side31021,Group376.side31021_sound⟩
def t31022 : Card gx false := ⟨Group376.side31022,Group376.side31022_sound⟩
def t31023 : Card gy true := ⟨Group376.side31023,Group376.side31023_sound⟩
def t31024 : Card gy true := ⟨Group376.side31024,Group376.side31024_sound⟩
def t31025 : Card gx false := ⟨Group376.side31025,Group376.side31025_sound⟩
def t31026 : Card gx false := ⟨Group376.side31026,Group376.side31026_sound⟩
def t31027 : Card gx false := ⟨Group376.side31027,Group376.side31027_sound⟩
def t31028 : Card gx false := ⟨Group376.side31028,Group376.side31028_sound⟩
def t31029 : Card gx false := ⟨Group376.side31029,Group376.side31029_sound⟩
def t31030 : Card gx false := ⟨Group376.side31030,Group376.side31030_sound⟩
def t31031 : Card gx false := ⟨Group376.side31031,Group376.side31031_sound⟩
def t31032 : Card gx false := ⟨Group376.side31032,Group376.side31032_sound⟩
def t31033 : Card gx false := ⟨Group376.side31033,Group376.side31033_sound⟩
def t31034 : Card gx false := ⟨Group376.side31034,Group376.side31034_sound⟩
def t31035 : Card gx false := ⟨Group376.side31035,Group376.side31035_sound⟩
def t31036 : Card gx false := ⟨Group376.side31036,Group376.side31036_sound⟩
def t31037 : Card gx false := ⟨Group376.side31037,Group376.side31037_sound⟩
def t31038 : Card gx false := ⟨Group376.side31038,Group376.side31038_sound⟩
def t31039 : Card gx false := ⟨Group376.side31039,Group376.side31039_sound⟩
def t31040 : Card gx false := ⟨Group376.side31040,Group376.side31040_sound⟩
def t31041 : Card gy true := ⟨Group376.side31041,Group376.side31041_sound⟩
def t31042 : Card gy true := ⟨Group376.side31042,Group376.side31042_sound⟩
def t31043 : Card gy true := ⟨Group376.side31043,Group376.side31043_sound⟩
def t31044 : Card gy true := ⟨Group376.side31044,Group376.side31044_sound⟩
def t31045 : Card gy true := ⟨Group376.side31045,Group376.side31045_sound⟩
def t31046 : Card gy true := ⟨Group376.side31046,Group376.side31046_sound⟩
def t31047 : Card gx false := ⟨Group376.side31047,Group376.side31047_sound⟩
def t31048 : Card gx false := ⟨Group376.side31048,Group376.side31048_sound⟩
def t31049 : Card gx false := ⟨Group376.side31049,Group376.side31049_sound⟩
def t31050 : Card gx false := ⟨Group376.side31050,Group376.side31050_sound⟩
def t31051 : Card gx false := ⟨Group376.side31051,Group376.side31051_sound⟩
def t31052 : Card gx false := ⟨Group376.side31052,Group376.side31052_sound⟩
def t31053 : Card gx false := ⟨Group376.side31053,Group376.side31053_sound⟩
def t31054 : Card gx false := ⟨Group376.side31054,Group376.side31054_sound⟩
def t31055 : Card gx false := ⟨Group376.side31055,Group376.side31055_sound⟩
def t31056 : Card gx false := ⟨Group376.side31056,Group376.side31056_sound⟩
def t31057 : Card gx false := ⟨Group376.side31057,Group376.side31057_sound⟩
def t31058 : Card gx false := ⟨Group376.side31058,Group376.side31058_sound⟩
def t31059 : Card gx false := ⟨Group376.side31059,Group376.side31059_sound⟩
def t31060 : Card gx false := ⟨Group376.side31060,Group376.side31060_sound⟩
def t31061 : Card gx false := ⟨Group376.side31061,Group376.side31061_sound⟩
def t31062 : Card gx false := ⟨Group376.side31062,Group376.side31062_sound⟩
def t31063 : Card gx false := ⟨Group376.side31063,Group376.side31063_sound⟩
def t31064 : Card gx false := ⟨Group376.side31064,Group376.side31064_sound⟩
def t31065 : Card gx false := ⟨Group376.side31065,Group376.side31065_sound⟩
def t31066 : Card gx false := ⟨Group376.side31066,Group376.side31066_sound⟩
def t31067 : Card gx false := ⟨Group376.side31067,Group376.side31067_sound⟩
def t31068 : Card gx false := ⟨Group376.side31068,Group376.side31068_sound⟩
def t31069 : Card gy true := ⟨Group376.side31069,Group376.side31069_sound⟩
def t31070 : Card gy true := ⟨Group376.side31070,Group376.side31070_sound⟩
def t31071 : Card gx false := ⟨Group376.side31071,Group376.side31071_sound⟩
def t31072 : Card gx false := ⟨Group376.side31072,Group376.side31072_sound⟩
def t31073 : Card gx false := ⟨Group376.side31073,Group376.side31073_sound⟩
def t31074 : Card gx false := ⟨Group376.side31074,Group376.side31074_sound⟩
def t31075 : Card gx false := ⟨Group376.side31075,Group376.side31075_sound⟩
def t31076 : Card gx false := ⟨Group376.side31076,Group376.side31076_sound⟩
def t31077 : Card gy true := ⟨Group376.side31077,Group376.side31077_sound⟩
def t31078 : Card gy true := ⟨Group376.side31078,Group376.side31078_sound⟩
def t31079 : Card gx false := ⟨Group376.side31079,Group376.side31079_sound⟩
def t31080 : Card gx false := ⟨Group376.side31080,Group376.side31080_sound⟩
def t31081 : Card gy true := ⟨Group376.side31081,Group376.side31081_sound⟩
def t31082 : Card gy true := ⟨Group376.side31082,Group376.side31082_sound⟩
def t31083 : Card gx false := ⟨Group376.side31083,Group376.side31083_sound⟩
def t31084 : Card gx false := ⟨Group376.side31084,Group376.side31084_sound⟩
def t31085 : Card gy true := ⟨Group376.side31085,Group376.side31085_sound⟩
def t31086 : Card gx false := ⟨Group376.side31086,Group376.side31086_sound⟩
def t31087 : Card gx false := ⟨Group376.side31087,Group376.side31087_sound⟩
def t31088 : Card gy true := ⟨Group376.side31088,Group376.side31088_sound⟩
def t31089 : Card gx false := ⟨Group376.side31089,Group376.side31089_sound⟩
def t31090 : Card gx false := ⟨Group376.side31090,Group376.side31090_sound⟩
def t31091 : Card gx false := ⟨Group376.side31091,Group376.side31091_sound⟩
def t31092 : Card gx false := ⟨Group376.side31092,Group376.side31092_sound⟩
def t31093 : Card gx false := ⟨Group376.side31093,Group376.side31093_sound⟩
def t31094 : Card gx false := ⟨Group376.side31094,Group376.side31094_sound⟩
def t31095 : Card gx false := ⟨Group376.side31095,Group376.side31095_sound⟩
def t31096 : Card gx false := ⟨Group376.side31096,Group376.side31096_sound⟩
def t31097 : Card gx false := ⟨Group376.side31097,Group376.side31097_sound⟩
def t31098 : Card gx false := ⟨Group376.side31098,Group376.side31098_sound⟩
def t31099 : Card gx false := ⟨Group376.side31099,Group376.side31099_sound⟩
def t31100 : Card gx false := ⟨Group376.side31100,Group376.side31100_sound⟩
def t31101 : Card gx false := ⟨Group376.side31101,Group376.side31101_sound⟩
def t31102 : Card gx false := ⟨Group376.side31102,Group376.side31102_sound⟩
def t31103 : Card gx false := ⟨Group376.side31103,Group376.side31103_sound⟩
def t31104 : Card gx false := ⟨Group376.side31104,Group376.side31104_sound⟩
def t31105 : Card gx false := ⟨Group376.side31105,Group376.side31105_sound⟩
def t31106 : Card gx false := ⟨Group376.side31106,Group376.side31106_sound⟩
def t31107 : Card gx false := ⟨Group376.side31107,Group376.side31107_sound⟩
def t31108 : Card gx false := ⟨Group376.side31108,Group376.side31108_sound⟩
def t31109 : Card gx false := ⟨Group376.side31109,Group376.side31109_sound⟩
def t31110 : Card gx false := ⟨Group376.side31110,Group376.side31110_sound⟩
def t31111 : Card gx false := ⟨Group376.side31111,Group376.side31111_sound⟩
def t31112 : Card gx false := ⟨Group376.side31112,Group376.side31112_sound⟩
def t31113 : Card gx false := ⟨Group376.side31113,Group376.side31113_sound⟩
def t31114 : Card gx false := ⟨Group376.side31114,Group376.side31114_sound⟩
def t31115 : Card gx false := ⟨Group376.side31115,Group376.side31115_sound⟩
def t31116 : Card gx false := ⟨Group376.side31116,Group376.side31116_sound⟩
def t31117 : Card gx false := ⟨Group376.side31117,Group376.side31117_sound⟩
def t31118 : Card gx false := ⟨Group376.side31118,Group376.side31118_sound⟩
def t31119 : Card gx false := ⟨Group376.side31119,Group376.side31119_sound⟩
def t31120 : Card gx false := ⟨Group377.side31120,Group377.side31120_sound⟩
def t31121 : Card gx false := ⟨Group377.side31121,Group377.side31121_sound⟩
def t31122 : Card gx false := ⟨Group377.side31122,Group377.side31122_sound⟩
def t31123 : Card gx false := ⟨Group377.side31123,Group377.side31123_sound⟩
def t31124 : Card gx false := ⟨Group377.side31124,Group377.side31124_sound⟩
def t31125 : Card gx false := ⟨Group377.side31125,Group377.side31125_sound⟩
def t31126 : Card gx false := ⟨Group377.side31126,Group377.side31126_sound⟩
def t31127 : Card gx false := ⟨Group377.side31127,Group377.side31127_sound⟩
def t31128 : Card gx false := ⟨Group377.side31128,Group377.side31128_sound⟩
def t31129 : Card gx false := ⟨Group377.side31129,Group377.side31129_sound⟩
def t31130 : Card gx false := ⟨Group377.side31130,Group377.side31130_sound⟩
def t31131 : Card gx false := ⟨Group377.side31131,Group377.side31131_sound⟩
def t31132 : Card gy true := ⟨Group377.side31132,Group377.side31132_sound⟩
def t31133 : Card gx false := ⟨Group377.side31133,Group377.side31133_sound⟩
def t31134 : Card gx false := ⟨Group377.side31134,Group377.side31134_sound⟩
def t31135 : Card gx false := ⟨Group377.side31135,Group377.side31135_sound⟩
def t31136 : Card gx false := ⟨Group377.side31136,Group377.side31136_sound⟩
def t31137 : Card gx false := ⟨Group377.side31137,Group377.side31137_sound⟩
def t31138 : Card gx false := ⟨Group377.side31138,Group377.side31138_sound⟩
def t31139 : Card gx false := ⟨Group377.side31139,Group377.side31139_sound⟩
def t31140 : Card gx false := ⟨Group377.side31140,Group377.side31140_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t30689 t30690)
(.right false 309375000000000000000000000
(.stop 63 t30689 t30691)
(.left false 125000000000000000000000000
(.stop 63 t30692 t30693)
(.stop 63 t30694 t30693))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t30695 t30690)
(.right false 103125000000000000000000000
(.stop 63 t30696 t30697)
(.stop 63 t30696 t30698)))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30695 t30691)
(.right true 213750000000000000000000000
(.stop 63 t30695 t30700)
(.stop 95 t30695 t30699)))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30702 t30691)
(.stop 95 t30701 t30691))
(.right true 213750000000000000000000000
(.stop 95 t30696 t30700)
(.left true 213750000000000000000000000
(.stop 63 t30702 t30699)
(.stop 95 t30701 t30699)))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30692 t30703)
(.stop 63 t30692 t30704))
(.right true 213750000000000000000000000
(.stop 63 t30694 t30707)
(.right false 515625000000000000000000000
(.stop 63 t30694 t30705)
(.stop 95 t30694 t30706))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30695 t30710)
(.stop 95 t30695 t30711))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30709 t30705)
(.stop 95 t30708 t30705))
(.left true 213750000000000000000000000
(.stop 63 t30709 t30706)
(.stop 95 t30708 t30706))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30696 t30714)
(.right false 515625000000000000000000000
(.stop 95 t30696 t30712)
(.stop 95 t30696 t30713)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30702 t30705)
(.stop 95 t30701 t30705))
(.left true 213750000000000000000000000
(.stop 95 t30702 t30706)
(.stop 95 t30701 t30706))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30692 t30716)
(.stop 95 t30692 t30715))
(.right true 213750000000000000000000000
(.stop 63 t30694 t30716)
(.right false 721875000000000000000000000
(.stop 95 t30694 t30717)
(.stop 95 t30694 t30718))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30695 t30720)
(.stop 95 t30695 t30719))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30709 t30717)
(.stop 95 t30709 t30718))
(.right false 721875000000000000000000000
(.stop 95 t30708 t30717)
(.stop 95 t30708 t30718))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30696 t30720)
(.left true 213750000000000000000000000
(.stop 63 t30702 t30719)
(.stop 95 t30701 t30719)))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30702 t30717)
(.stop 95 t30702 t30718))
(.right false 721875000000000000000000000
(.stop 127 t30701 t30717)
(.left false 437500000000000000000000000
(.stop 95 t30721 t30718)
(.stop 95 t30722 t30718)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30723 t30697)
(.left true 213750000000000000000000000
(.stop 63 t30725 t30698)
(.stop 63 t30724 t30698)))
(.right false 103125000000000000000000000
(.stop 95 t30726 t30697)
(.left true 213750000000000000000000000
(.stop 63 t30728 t30698)
(.stop 95 t30727 t30698))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30725 t30691)
(.right true 213750000000000000000000000
(.stop 63 t30724 t30730)
(.stop 95 t30724 t30729)))
(.left true 213750000000000000000000000
(.stop 95 t30728 t30691)
(.right true 213750000000000000000000000
(.stop 95 t30727 t30730)
(.stop 95 t30727 t30729))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30725 t30700)
(.stop 63 t30725 t30699))
(.right true 213750000000000000000000000
(.stop 63 t30728 t30700)
(.stop 95 t30728 t30699)))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30724 t30700)
(.stop 95 t30724 t30699))
(.right true 213750000000000000000000000
(.stop 95 t30727 t30700)
(.stop 127 t30727 t30699))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30732 t30697)
(.stop 63 t30731 t30697))
(.left true 213750000000000000000000000
(.stop 63 t30732 t30698)
(.stop 127 t30731 t30698)))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30734 t30697)
(.stop 63 t30733 t30697))
(.left true 213750000000000000000000000
(.stop 63 t30734 t30698)
(.right true 213750000000000000000000000
(.stop 95 t30733 t30736)
(.stop 95 t30733 t30735)))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t30732 t30691)
(.stop 95 t30734 t30691))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30731 t30730)
(.stop 127 t30731 t30729))
(.right true 213750000000000000000000000
(.stop 95 t30733 t30730)
(.right false 257812500000000000000000000
(.stop 95 t30733 t30737)
(.stop 95 t30733 t30738)))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30732 t30700)
(.stop 95 t30732 t30699))
(.right true 213750000000000000000000000
(.stop 63 t30734 t30700)
(.stop 95 t30734 t30699)))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t30731 t30700)
(.right true 124687500000000000000000000
(.stop 95 t30733 t30742)
(.stop 95 t30733 t30741)))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30731 t30739)
(.stop 95 t30731 t30740))
(.right false 360937500000000000000000000
(.stop 95 t30733 t30739)
(.stop 95 t30733 t30740))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30725 t30710)
(.stop 63 t30725 t30711))
(.right true 124687500000000000000000000
(.stop 63 t30724 t30714)
(.stop 159 t30724 t30747)))
(.left true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30728 t30714)
(.stop 95 t30728 t30747))
(.right true 124687500000000000000000000
(.stop 95 t30727 t30714)
(.right false 515625000000000000000000000
(.stop 95 t30727 t30712)
(.stop 95 t30727 t30713)))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t30725 t30705)
(.stop 95 t30728 t30705))
(.left false 625000000000000000000000000
(.stop 95 t30725 t30706)
(.stop 95 t30728 t30706)))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30724 t30705)
(.right true 267187500000000000000000000
(.stop 95 t30724 t30744)
(.stop 95 t30724 t30743)))
(.right false 515625000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30727 t30746)
(.stop 127 t30727 t30745))
(.right true 267187500000000000000000000
(.stop 95 t30727 t30744)
(.stop 127 t30727 t30743))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t30725 t30716)
(.right true 124687500000000000000000000
(.stop 63 t30728 t30720)
(.stop 95 t30728 t30719)))
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30724 t30720)
(.stop 95 t30724 t30719))
(.right true 124687500000000000000000000
(.stop 95 t30727 t30720)
(.stop 95 t30727 t30719))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30754 t30717)
(.stop 95 t30754 t30718))
(.left false 625000000000000000000000000
(.stop 95 t30752 t30715)
(.stop 95 t30753 t30715)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30724 t30749)
(.stop 95 t30724 t30748))
(.right true 267187500000000000000000000
(.stop 95 t30724 t30751)
(.stop 95 t30724 t30750)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30727 t30749)
(.stop 95 t30727 t30748))
(.right true 267187500000000000000000000
(.stop 95 t30727 t30751)
(.stop 95 t30727 t30750)))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30732 t30714)
(.stop 95 t30732 t30747))
(.right true 124687500000000000000000000
(.stop 63 t30734 t30714)
(.stop 95 t30734 t30747)))
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30731 t30714)
(.right false 515625000000000000000000000
(.stop 95 t30731 t30712)
(.stop 95 t30731 t30713)))
(.right true 124687500000000000000000000
(.stop 95 t30733 t30714)
(.right false 515625000000000000000000000
(.stop 95 t30733 t30712)
(.stop 95 t30733 t30713)))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t30732 t30705)
(.stop 95 t30734 t30705))
(.left true 124687500000000000000000000
(.stop 95 t30756 t30706)
(.stop 191 t30755 t30706)))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30731 t30746)
(.stop 127 t30731 t30745))
(.right true 267187500000000000000000000
(.stop 95 t30733 t30746)
(.stop 127 t30733 t30745)))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30731 t30744)
(.stop 127 t30731 t30743))
(.right true 267187500000000000000000000
(.stop 95 t30733 t30744)
(.stop 127 t30733 t30743))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30732 t30720)
(.stop 95 t30732 t30719))
(.right true 124687500000000000000000000
(.stop 63 t30734 t30720)
(.stop 95 t30734 t30719)))
(.right true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t30731 t30720)
(.stop 95 t30733 t30720))
(.left false 875000000000000000000000000
(.stop 95 t30731 t30719)
(.stop 127 t30733 t30719))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30756 t30717)
(.stop 95 t30756 t30718))
(.left false 875000000000000000000000000
(.stop 95 t30760 t30715)
(.stop 95 t30761 t30715)))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30731 t30749)
(.stop 95 t30731 t30751))
(.right false 721875000000000000000000000
(.stop 127 t30731 t30748)
(.stop 127 t30731 t30750)))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30733 t30749)
(.stop 95 t30733 t30751))
(.left true 267187500000000000000000000
(.stop 127 t30758 t30759)
(.right false 721875000000000000000000000
(.stop 95 t30757 t30748)
(.stop 95 t30757 t30750)))))))))))

theorem tree11_ok : Route.test 92 359 61013501549030 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t30689 t30762)
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t30692 t30763)
(.stop 63 t30694 t30763))
(.left false 125000000000000000000000000
(.stop 63 t30692 t30764)
(.stop 95 t30694 t30764))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 47 t30695 t30765)
(.stop 63 t30695 t30766))
(.right false 103125000000000000000000000
(.stop 63 t30696 t30765)
(.left true 213750000000000000000000000
(.stop 63 t30702 t30766)
(.stop 95 t30701 t30766))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30709 t30763)
(.stop 95 t30708 t30763))
(.left true 213750000000000000000000000
(.stop 95 t30709 t30764)
(.left false 312500000000000000000000000
(.stop 95 t30767 t30764)
(.stop 95 t30768 t30764))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30702 t30763)
(.right false 257812500000000000000000000
(.stop 95 t30701 t30769)
(.stop 95 t30701 t30770)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30774 t30764)
(.stop 95 t30773 t30764))
(.right false 360937500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30721 t30771)
(.stop 95 t30722 t30771))
(.left false 437500000000000000000000000
(.stop 95 t30721 t30772)
(.stop 127 t30722 t30772))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.right false 515625000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30692 t30775)
(.left false 187500000000000000000000000
(.stop 95 t30776 t30775)
(.stop 127 t30777 t30775)))
(.left false 125000000000000000000000000
(.stop 95 t30692 t30778)
(.left false 187500000000000000000000000
(.stop 95 t30776 t30778)
(.left true 213750000000000000000000000
(.stop 95 t30780 t30778)
(.stop 95 t30779 t30778)))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30782 t30775)
(.stop 95 t30781 t30775))
(.left false 312500000000000000000000000
(.stop 95 t30767 t30775)
(.stop 127 t30768 t30775)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30782 t30778)
(.stop 127 t30781 t30778))
(.left false 312500000000000000000000000
(.stop 127 t30767 t30778)
(.stop 159 t30768 t30778))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30774 t30775)
(.stop 95 t30773 t30775))
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t30721 t30783)
(.stop 127 t30721 t30784))
(.right false 464062500000000000000000000
(.stop 127 t30722 t30783)
(.stop 127 t30722 t30784))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30774 t30778)
(.stop 127 t30773 t30778))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t30721 t30785)
(.stop 127 t30721 t30786))
(.left true 267187500000000000000000000
(.stop 127 t30788 t30778)
(.stop 191 t30787 t30778)))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30692 t30789)
(.left false 62500000000000000000000000
(.stop 95 t30790 t30791)
(.stop 95 t30792 t30791)))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30794 t30789)
(.stop 95 t30793 t30789))
(.left true 213750000000000000000000000
(.stop 95 t30780 t30789)
(.stop 95 t30779 t30789)))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30794 t30791)
(.stop 95 t30793 t30791))
(.left true 213750000000000000000000000
(.stop 95 t30780 t30791)
(.stop 127 t30779 t30791)))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30782 t30789)
(.left false 312500000000000000000000000
(.stop 95 t30797 t30789)
(.stop 95 t30798 t30789)))
(.left true 124687500000000000000000000
(.stop 95 t30782 t30791)
(.left false 312500000000000000000000000
(.stop 95 t30797 t30791)
(.stop 95 t30798 t30791))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t30767 t30789)
(.right false 670312500000000000000000000
(.stop 127 t30768 t30795)
(.stop 127 t30768 t30796)))
(.left false 312500000000000000000000000
(.stop 127 t30767 t30791)
(.stop 255 t30768 t30791))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30774 t30789)
(.stop 127 t30773 t30789))
(.left true 124687500000000000000000000
(.stop 95 t30774 t30791)
(.stop 127 t30773 t30791)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30800 t30789)
(.stop 159 t30799 t30789))
(.left true 267187500000000000000000000
(.stop 127 t30788 t30789)
(.stop 159 t30787 t30789)))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30800 t30791)
(.stop 127 t30799 t30791))
(.left true 267187500000000000000000000
(.stop 127 t30788 t30791)
(.stop 127 t30787 t30791)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30725 t30765)
(.stop 63 t30724 t30765))
(.left true 213750000000000000000000000
(.stop 63 t30725 t30766)
(.right false 154687500000000000000000000
(.stop 95 t30724 t30801)
(.stop 95 t30724 t30802))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30728 t30765)
(.stop 95 t30727 t30765))
(.left true 213750000000000000000000000
(.stop 63 t30728 t30766)
(.right false 154687500000000000000000000
(.stop 95 t30727 t30801)
(.left false 687500000000000000000000000
(.stop 95 t30803 t30802)
(.stop 127 t30804 t30802))))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30725 t30763)
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30805 t30769)
(.stop 95 t30806 t30769))
(.left false 562500000000000000000000000
(.stop 95 t30805 t30770)
(.stop 127 t30806 t30770))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30815 t30763)
(.stop 95 t30753 t30763))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30803 t30769)
(.right false 232031250000000000000000000
(.stop 127 t30804 t30807)
(.left true 267187500000000000000000000
(.stop 95 t30810 t30809)
(.stop 127 t30808 t30809))))
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30812 t30770)
(.stop 191 t30811 t30770))
(.left true 267187500000000000000000000
(.stop 95 t30810 t30770)
(.right false 283593750000000000000000000
(.stop 159 t30808 t30813)
(.stop 191 t30808 t30814)))))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30826 t30764)
(.stop 95 t30752 t30764))
(.left true 124687500000000000000000000
(.stop 63 t30815 t30764)
(.stop 127 t30753 t30764)))
(.left false 625000000000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30805 t30771)
(.left true 267187500000000000000000000
(.stop 95 t30817 t30771)
(.stop 127 t30816 t30771)))
(.left false 562500000000000000000000000
(.stop 159 t30805 t30772)
(.left true 267187500000000000000000000
(.stop 127 t30817 t30772)
(.stop 159 t30816 t30772))))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30812 t30771)
(.right true 298750000000000000000000000
(.stop 95 t30811 t30818)
(.stop 159 t30811 t30819)))
(.left true 267187500000000000000000000
(.stop 127 t30810 t30771)
(.right true 298750000000000000000000000
(.stop 95 t30808 t30818)
(.right false 335156250000000000000000000
(.stop 159 t30808 t30820)
(.stop 159 t30808 t30821)))))
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30812 t30772)
(.stop 127 t30810 t30772))
(.left false 687500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30811 t30822)
(.stop 191 t30811 t30823))
(.right true 298750000000000000000000000
(.stop 95 t30808 t30822)
(.right false 386718750000000000000000000
(.stop 159 t30808 t30824)
(.stop 159 t30808 t30825))))))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30732 t30765)
(.right false 51562500000000000000000000
(.stop 95 t30731 t30827)
(.left false 812500000000000000000000000
(.stop 95 t30828 t30829)
(.stop 95 t30830 t30829))))
(.left true 213750000000000000000000000
(.stop 95 t30732 t30766)
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30828 t30801)
(.right false 128906250000000000000000000
(.stop 95 t30830 t30831)
(.stop 95 t30830 t30832)))
(.left false 812500000000000000000000000
(.right false 180468750000000000000000000
(.stop 95 t30828 t30833)
(.right true 298750000000000000000000000
(.stop 95 t30828 t30834)
(.stop 127 t30828 t30835)))
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t30830 t30836)
(.stop 127 t30830 t30837))
(.left true 267187500000000000000000000
(.stop 95 t30839 t30840)
(.right true 298750000000000000000000000
(.stop 95 t30838 t30834)
(.stop 127 t30838 t30835))))))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30734 t30765)
(.right false 51562500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30841 t30827)
(.stop 95 t30842 t30827))
(.left false 937500000000000000000000000
(.stop 95 t30841 t30829)
(.right false 77343750000000000000000000
(.stop 95 t30842 t30843)
(.stop 95 t30842 t30844)))))
(.left true 213750000000000000000000000
(.stop 95 t30734 t30766)
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.right false 128906250000000000000000000
(.stop 95 t30841 t30831)
(.right true 298750000000000000000000000
(.stop 63 t30841 t30845)
(.stop 127 t30841 t30846)))
(.right false 128906250000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t30842 t30847)
(.stop 95 t30842 t30848))
(.left true 267187500000000000000000000
(.stop 95 t30850 t30832)
(.right true 298750000000000000000000000
(.stop 63 t30849 t30845)
(.stop 127 t30849 t30846)))))
(.left false 937500000000000000000000000
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30841 t30836)
(.left true 267187500000000000000000000
(.stop 95 t30852 t30837)
(.stop 127 t30851 t30837)))
(.left true 267187500000000000000000000
(.stop 95 t30852 t30840)
(.right true 298750000000000000000000000
(.stop 95 t30851 t30834)
(.left false 906250000000000000000000000
(.stop 127 t30853 t30835)
(.right true 315937500000000000000000000
(.stop 95 t30854 t30855)
(.stop 127 t30854 t30856))))))
(.right false 180468750000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30850 t30833)
(.right true 298750000000000000000000000
(.stop 95 t30849 t30836)
(.left false 968750000000000000000000000
(.stop 127 t30857 t30837)
(.stop 159 t30858 t30837))))
(.left true 267187500000000000000000000
(.stop 95 t30850 t30840)
(.right true 298750000000000000000000000
(.stop 95 t30849 t30834)
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30857 t30855)
(.stop 127 t30857 t30856))
(.right true 315937500000000000000000000
(.stop 95 t30858 t30855)
(.right false 193359375000000000000000000
(.stop 127 t30858 t30859)
(.stop 127 t30858 t30860))))))))))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30900 t30763)
(.stop 95 t30760 t30763))
(.left true 124687500000000000000000000
(.stop 63 t30901 t30763)
(.stop 95 t30761 t30763)))
(.left false 875000000000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.right false 232031250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30862 t30807)
(.stop 159 t30861 t30807))
(.left true 267187500000000000000000000
(.stop 95 t30862 t30809)
(.right true 298750000000000000000000000
(.stop 95 t30861 t30863)
(.stop 159 t30861 t30864))))
(.right false 232031250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30839 t30807)
(.right true 298750000000000000000000000
(.stop 95 t30838 t30865)
(.left false 843750000000000000000000000
(.stop 127 t30866 t30867)
(.stop 127 t30868 t30867))))
(.left true 267187500000000000000000000
(.stop 95 t30839 t30809)
(.right true 298750000000000000000000000
(.stop 95 t30838 t30863)
(.left false 843750000000000000000000000
(.stop 159 t30866 t30864)
(.right true 315937500000000000000000000
(.stop 95 t30868 t30869)
(.stop 127 t30868 t30870)))))))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30862 t30770)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30861 t30871)
(.left false 781250000000000000000000000
(.stop 127 t30872 t30873)
(.stop 159 t30874 t30873)))
(.right true 298750000000000000000000000
(.stop 95 t30861 t30875)
(.right true 315937500000000000000000000
(.stop 95 t30861 t30876)
(.stop 159 t30861 t30877)))))
(.left true 267187500000000000000000000
(.stop 127 t30839 t30770)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30838 t30871)
(.left false 843750000000000000000000000
(.stop 191 t30866 t30873)
(.right true 315937500000000000000000000
(.stop 95 t30868 t30878)
(.stop 159 t30868 t30879))))
(.right true 298750000000000000000000000
(.stop 95 t30838 t30875)
(.right true 315937500000000000000000000
(.stop 95 t30838 t30876)
(.left false 843750000000000000000000000
(.stop 159 t30866 t30877)
(.stop 159 t30868 t30877))))))))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.right false 232031250000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30852 t30807)
(.right true 298750000000000000000000000
(.stop 95 t30851 t30865)
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30853 t30880)
(.stop 127 t30853 t30881))
(.right true 315937500000000000000000000
(.stop 95 t30854 t30880)
(.stop 159 t30854 t30881)))))
(.left true 267187500000000000000000000
(.stop 95 t30852 t30809)
(.right true 298750000000000000000000000
(.stop 95 t30851 t30863)
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30853 t30869)
(.stop 159 t30853 t30870))
(.right true 315937500000000000000000000
(.stop 95 t30854 t30869)
(.right false 244921875000000000000000000
(.stop 159 t30854 t30882)
(.stop 159 t30854 t30883)))))))
(.left true 267187500000000000000000000
(.stop 127 t30850 t30769)
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30849 t30865)
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30857 t30880)
(.right false 219140625000000000000000000
(.stop 127 t30857 t30884)
(.stop 159 t30857 t30885)))
(.right true 315937500000000000000000000
(.stop 95 t30858 t30880)
(.right false 219140625000000000000000000
(.stop 191 t30858 t30884)
(.right true 327109375000000000000000000
(.stop 95 t30858 t30886)
(.stop 159 t30858 t30887))))))
(.right true 298750000000000000000000000
(.stop 95 t30849 t30863)
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30857 t30869)
(.right false 244921875000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t30857 t30888)
(.stop 159 t30857 t30889))
(.right true 327109375000000000000000000
(.stop 95 t30857 t30890)
(.stop 159 t30857 t30891))))
(.right true 315937500000000000000000000
(.stop 95 t30858 t30869)
(.right false 244921875000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t30858 t30888)
(.stop 191 t30858 t30889))
(.right true 327109375000000000000000000
(.stop 95 t30858 t30890)
(.stop 255 t30858 t30891)))))))))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t30852 t30770)
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30851 t30871)
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30853 t30878)
(.stop 191 t30853 t30879))
(.right true 315937500000000000000000000
(.stop 95 t30854 t30878)
(.right false 270703125000000000000000000
(.stop 191 t30854 t30892)
(.stop 191 t30854 t30893)))))
(.right true 298750000000000000000000000
(.stop 95 t30851 t30875)
(.right true 315937500000000000000000000
(.stop 95 t30851 t30876)
(.left false 906250000000000000000000000
(.stop 255 t30853 t30877)
(.right false 296484375000000000000000000
(.stop 191 t30854 t30894)
(.stop 159 t30854 t30895)))))))
(.left true 267187500000000000000000000
(.right false 283593750000000000000000000
(.stop 127 t30850 t30813)
(.stop 127 t30850 t30814))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30849 t30871)
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30857 t30878)
(.right false 270703125000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t30857 t30896)
(.stop 159 t30857 t30897))
(.stop 255 t30857 t30893)))
(.right true 315937500000000000000000000
(.stop 95 t30858 t30878)
(.right false 270703125000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t30858 t30896)
(.stop 191 t30858 t30897))
(.right true 327109375000000000000000000
(.stop 95 t30858 t30898)
(.stop 191 t30858 t30899))))))
(.right true 298750000000000000000000000
(.stop 95 t30849 t30875)
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30857 t30876)
(.right false 296484375000000000000000000
(.stop 191 t30857 t30894)
(.stop 159 t30857 t30895)))
(.right true 315937500000000000000000000
(.stop 95 t30858 t30876)
(.right false 296484375000000000000000000
(.stop 191 t30858 t30894)
(.stop 191 t30858 t30895)))))))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30900 t30764)
(.stop 127 t30760 t30764))
(.left true 124687500000000000000000000
(.stop 63 t30901 t30764)
(.right false 360937500000000000000000000
(.stop 95 t30761 t30771)
(.stop 95 t30761 t30772))))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30862 t30771)
(.right true 298750000000000000000000000
(.stop 95 t30861 t30818)
(.right false 335156250000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30861 t30902)
(.stop 159 t30861 t30903))
(.stop 255 t30861 t30821))))
(.left true 267187500000000000000000000
(.stop 191 t30839 t30771)
(.right true 298750000000000000000000000
(.stop 95 t30838 t30818)
(.right false 335156250000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30838 t30902)
(.left false 843750000000000000000000000
(.stop 159 t30866 t30903)
(.stop 159 t30868 t30903)))
(.right true 315937500000000000000000000
(.stop 95 t30838 t30904)
(.stop 191 t30838 t30905))))))
(.left true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30862 t30772)
(.stop 191 t30839 t30772))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30861 t30822)
(.right false 386718750000000000000000000
(.stop 191 t30861 t30824)
(.stop 159 t30861 t30825)))
(.right true 298750000000000000000000000
(.stop 95 t30838 t30822)
(.right false 386718750000000000000000000
(.stop 191 t30838 t30824)
(.stop 191 t30838 t30825))))))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 95 t30907 t30771)
(.stop 159 t30906 t30771))
(.right true 298750000000000000000000000
(.stop 95 t30851 t30818)
(.right false 335156250000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30851 t30902)
(.left false 906250000000000000000000000
(.stop 191 t30853 t30903)
(.stop 191 t30854 t30903)))
(.right true 315937500000000000000000000
(.stop 95 t30851 t30904)
(.stop 191 t30851 t30905)))))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 95 t30909 t30771)
(.stop 159 t30908 t30771))
(.right true 298750000000000000000000000
(.stop 95 t30849 t30818)
(.right false 335156250000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30849 t30902)
(.left false 968750000000000000000000000
(.stop 191 t30857 t30903)
(.stop 191 t30858 t30903)))
(.right true 315937500000000000000000000
(.stop 95 t30849 t30904)
(.stop 255 t30849 t30905))))))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t30852 t30772)
(.left true 244921875000000000000000000
(.stop 95 t30909 t30772)
(.stop 159 t30908 t30772)))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30851 t30822)
(.right false 386718750000000000000000000
(.stop 255 t30851 t30824)
(.stop 191 t30851 t30825)))
(.right true 298750000000000000000000000
(.stop 95 t30849 t30822)
(.right false 386718750000000000000000000
(.stop 255 t30849 t30824)
(.stop 191 t30849 t30825)))))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30826 t30775)
(.stop 127 t30752 t30775))
(.left true 124687500000000000000000000
(.stop 95 t30815 t30775)
(.stop 127 t30753 t30775)))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30826 t30778)
(.stop 127 t30752 t30778))
(.left true 124687500000000000000000000
(.stop 95 t30815 t30778)
(.stop 127 t30753 t30778))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30911 t30783)
(.stop 127 t30910 t30783))
(.left true 267187500000000000000000000
(.stop 127 t30817 t30783)
(.stop 159 t30816 t30783)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30911 t30784)
(.stop 127 t30817 t30784))
(.left false 562500000000000000000000000
(.stop 127 t30910 t30784)
(.stop 159 t30816 t30784))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30812 t30783)
(.stop 127 t30810 t30783))
(.left false 687500000000000000000000000
(.stop 127 t30812 t30784)
(.stop 127 t30810 t30784)))
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t30811 t30783)
(.right true 298750000000000000000000000
(.stop 95 t30808 t30912)
(.stop 191 t30808 t30913)))
(.left false 687500000000000000000000000
(.stop 159 t30811 t30784)
(.stop 159 t30808 t30784)))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t30911 t30778)
(.stop 191 t30817 t30778))
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t30910 t30785)
(.stop 127 t30910 t30786))
(.right false 567187500000000000000000000
(.stop 127 t30816 t30785)
(.stop 127 t30816 t30786))))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t30915 t30785)
(.stop 159 t30915 t30786))
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t30811 t30785)
(.stop 159 t30808 t30785))
(.stop 191 t30914 t30786))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t30826 t30789)
(.stop 95 t30815 t30789))
(.left false 625000000000000000000000000
(.stop 95 t30826 t30791)
(.stop 95 t30815 t30791)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30752 t30789)
(.stop 127 t30752 t30791))
(.right false 721875000000000000000000000
(.stop 127 t30753 t30789)
(.stop 127 t30753 t30791))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30911 t30789)
(.stop 127 t30817 t30789))
(.left false 562500000000000000000000000
(.stop 159 t30910 t30789)
(.stop 159 t30816 t30789)))
(.left true 267187500000000000000000000
(.stop 191 t30917 t30791)
(.stop 255 t30916 t30791)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t30915 t30789)
(.left false 687500000000000000000000000
(.stop 159 t30811 t30789)
(.stop 159 t30808 t30789)))
(.left true 267187500000000000000000000
(.stop 159 t30915 t30791)
(.stop 159 t30914 t30791))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30900 t30775)
(.stop 127 t30760 t30775))
(.left true 124687500000000000000000000
(.stop 95 t30901 t30775)
(.right false 464062500000000000000000000
(.stop 95 t30761 t30783)
(.stop 95 t30761 t30784))))
(.left true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t30900 t30778)
(.stop 95 t30901 t30778))
(.left false 875000000000000000000000000
(.stop 127 t30760 t30778)
(.stop 127 t30761 t30778))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30862 t30783)
(.stop 159 t30839 t30783))
(.left false 812500000000000000000000000
(.stop 127 t30862 t30784)
(.stop 127 t30839 t30784)))
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30861 t30912)
(.stop 191 t30861 t30913))
(.right true 298750000000000000000000000
(.stop 95 t30838 t30912)
(.stop 255 t30838 t30913)))
(.left false 812500000000000000000000000
(.stop 159 t30861 t30784)
(.stop 191 t30838 t30784))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t30852 t30783)
(.stop 159 t30850 t30783))
(.left false 937500000000000000000000000
(.stop 127 t30852 t30784)
(.stop 127 t30850 t30784)))
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30851 t30912)
(.stop 255 t30851 t30913))
(.right true 298750000000000000000000000
(.stop 95 t30849 t30912)
(.stop 191 t30849 t30913)))
(.left false 937500000000000000000000000
(.stop 191 t30851 t30784)
(.stop 159 t30849 t30784)))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t30919 t30785)
(.stop 127 t30919 t30786))
(.right false 567187500000000000000000000
(.stop 255 t30918 t30785)
(.stop 159 t30918 t30786)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t30758 t30785)
(.stop 159 t30758 t30786))
(.right false 567187500000000000000000000
(.stop 191 t30757 t30785)
(.stop 159 t30757 t30786))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t30900 t30789)
(.stop 95 t30901 t30789))
(.left false 875000000000000000000000000
(.stop 95 t30900 t30791)
(.stop 95 t30901 t30791)))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30760 t30789)
(.stop 127 t30760 t30791))
(.right false 721875000000000000000000000
(.stop 127 t30761 t30789)
(.stop 127 t30761 t30791))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t30919 t30789)
(.stop 191 t30918 t30789))
(.left true 267187500000000000000000000
(.stop 159 t30919 t30791)
(.stop 159 t30918 t30791)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t30758 t30789)
(.stop 191 t30757 t30789))
(.left true 267187500000000000000000000
(.stop 127 t30758 t30791)
(.stop 127 t30757 t30791)))))))))

theorem tree10_ok : Route.test 92 359 61013501549030 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t30920 t30690)
(.stop 63 t30921 t30690))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30920 t30691)
(.left true 358671875000000000000000000
(.stop 63 t30922 t30693)
(.stop 47 t30923 t30693)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30924 t30691)
(.stop 63 t30924 t30693))
(.right false 309375000000000000000000000
(.stop 47 t30925 t30691)
(.stop 63 t30925 t30693)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30926 t30690)
(.left false 125000000000000000000000000
(.stop 47 t30927 t30928)
(.stop 47 t30929 t30928)))
(.stop 47 t30930 t30931)))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t30932 t30690)
(.stop 63 t30933 t30690))
(.left true 358671875000000000000000000
(.stop 95 t30934 t30690)
(.right false 103125000000000000000000000
(.stop 63 t30935 t30697)
(.stop 95 t30935 t30698))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t30932 t30691)
(.stop 95 t30933 t30691))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30932 t30700)
(.stop 95 t30932 t30699))
(.left true 450761718750000000000000000
(.stop 95 t30936 t30693)
(.stop 63 t30937 t30693))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t30934 t30691)
(.left true 450761718750000000000000000
(.stop 95 t30938 t30691)
(.stop 63 t30939 t30691)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30934 t30700)
(.stop 95 t30934 t30699))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30938 t30700)
(.stop 95 t30938 t30699))
(.stop 95 t30939 t30693))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30940 t30690)
(.left true 745449218750000000000000000
(.stop 47 t30941 t30928)
(.stop 31 t30942 t30928)))
(.right false 206250000000000000000000000
(.stop 63 t30943 t30690)
(.left true 745449218750000000000000000
(.stop 63 t30944 t30928)
(.stop 47 t30945 t30928))))
(.left false 375000000000000000000000000
(.stop 31 t30946 t30931)
(.stop 47 t30947 t30931)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30922 t30703)
(.stop 63 t30922 t30704))
(.right false 515625000000000000000000000
(.stop 63 t30923 t30703)
(.stop 95 t30923 t30704)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30924 t30707)
(.right false 515625000000000000000000000
(.stop 63 t30924 t30705)
(.stop 95 t30924 t30706)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30948 t30703)
(.stop 47 t30949 t30703))
(.left true 450761718750000000000000000
(.stop 127 t30948 t30704)
(.stop 63 t30949 t30704)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30922 t30716)
(.stop 95 t30922 t30715))
(.right true 213750000000000000000000000
(.stop 63 t30923 t30716)
(.right false 721875000000000000000000000
(.stop 63 t30923 t30717)
(.stop 95 t30923 t30718))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30924 t30716)
(.right false 721875000000000000000000000
(.stop 95 t30924 t30717)
(.stop 95 t30924 t30718)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30948 t30716)
(.stop 47 t30949 t30716))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t30948 t30717)
(.stop 95 t30948 t30718))
(.right false 721875000000000000000000000
(.stop 63 t30949 t30717)
(.stop 63 t30949 t30718)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t30927 t30950)
(.left true 745449218750000000000000000
(.stop 47 t30951 t30950)
(.stop 47 t30952 t30950)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t30953 t30954)
(.stop 47 t30955 t30954))
(.left true 745449218750000000000000000
(.stop 63 t30951 t30954)
(.stop 47 t30952 t30954))))
(.right false 618750000000000000000000000
(.stop 47 t30930 t30950)
(.stop 47 t30930 t30954))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30932 t30710)
(.stop 63 t30932 t30711))
(.right false 515625000000000000000000000
(.stop 95 t30932 t30705)
(.stop 127 t30932 t30706)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30936 t30710)
(.stop 63 t30936 t30711))
(.stop 63 t30937 t30707))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t30956 t30705)
(.stop 95 t30957 t30705))
(.left false 312500000000000000000000000
(.stop 95 t30956 t30706)
(.stop 95 t30957 t30706)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30934 t30714)
(.stop 127 t30934 t30747))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30938 t30710)
(.stop 95 t30938 t30711))
(.right false 515625000000000000000000000
(.stop 63 t30939 t30710)
(.stop 63 t30939 t30711))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30934 t30705)
(.left false 437500000000000000000000000
(.stop 95 t30958 t30706)
(.stop 95 t30959 t30706)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30938 t30705)
(.stop 95 t30939 t30705))
(.left true 450761718750000000000000000
(.stop 95 t30938 t30706)
(.stop 95 t30939 t30706))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30932 t30720)
(.stop 95 t30932 t30719))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30960 t30717)
(.stop 95 t30960 t30718))
(.right false 721875000000000000000000000
(.stop 95 t30961 t30717)
(.stop 95 t30961 t30718))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t30956 t30716)
(.left true 450761718750000000000000000
(.stop 63 t30964 t30716)
(.stop 63 t30965 t30716)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30962 t30715)
(.stop 95 t30963 t30715))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30964 t30717)
(.stop 95 t30964 t30718))
(.stop 95 t30965 t30715)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30934 t30720)
(.stop 95 t30934 t30719))
(.right true 124687500000000000000000000
(.stop 95 t30935 t30720)
(.left true 450761718750000000000000000
(.stop 95 t30938 t30719)
(.stop 95 t30939 t30719))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30958 t30717)
(.stop 95 t30959 t30717))
(.left false 437500000000000000000000000
(.stop 95 t30958 t30718)
(.stop 95 t30959 t30718)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30966 t30717)
(.stop 95 t30967 t30717))
(.left false 437500000000000000000000000
(.stop 95 t30966 t30718)
(.stop 95 t30967 t30718)))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t30968 t30717)
(.stop 95 t30968 t30718))
(.right false 721875000000000000000000000
(.stop 95 t30969 t30717)
(.stop 95 t30969 t30718))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t30941 t30950)
(.stop 47 t30942 t30950))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30944 t30703)
(.stop 95 t30944 t30704))
(.stop 47 t30945 t30950)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t30970 t30954)
(.stop 95 t30971 t30954))
(.stop 47 t30942 t30954))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30944 t30716)
(.left false 437500000000000000000000000
(.stop 63 t30972 t30715)
(.stop 95 t30973 t30715)))
(.stop 63 t30945 t30954))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t30946 t30950)
(.stop 47 t30946 t30954))
(.right false 618750000000000000000000000
(.stop 47 t30947 t30950)
(.stop 47 t30947 t30954)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t30974 t30931)
(.stop 23 t30975 t30931))
(.left true 2126796875000000000000000000
(.stop 31 t30974 t30976)
(.stop 23 t30975 t30976)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t30977 t30931)
(.stop 47 t30977 t30976))
(.right false 412500000000000000000000000
(.stop 23 t30978 t30931)
(.stop 23 t30978 t30976))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t30979 t30980)
(.stop 15 t30981 t30980))
(.left true 3894921875000000000000000000
(.stop 23 t30982 t30980)
(.stop 15 t30983 t30980)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30984 t30697)
(.stop 95 t30984 t30698))
(.right false 103125000000000000000000000
(.stop 63 t30985 t30697)
(.left true 450761718750000000000000000
(.stop 63 t30986 t30698)
(.stop 63 t30987 t30698))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30988 t30697)
(.stop 95 t30988 t30698))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30989 t30697)
(.stop 63 t30990 t30697))
(.left true 450761718750000000000000000
(.stop 95 t30989 t30698)
(.stop 95 t30990 t30698)))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30984 t30730)
(.stop 95 t30984 t30729))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30986 t30730)
(.stop 95 t30986 t30729))
(.stop 95 t30987 t30691)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30984 t30700)
(.stop 95 t30984 t30699))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30986 t30700)
(.stop 63 t30987 t30700))
(.left true 450761718750000000000000000
(.stop 95 t30986 t30699)
(.stop 95 t30987 t30699)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30988 t30730)
(.stop 127 t30988 t30729))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30989 t30730)
(.stop 95 t30990 t30730))
(.left true 450761718750000000000000000
(.stop 95 t30989 t30729)
(.stop 95 t30990 t30729))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t30988 t30700)
(.left true 450761718750000000000000000
(.stop 127 t30989 t30700)
(.stop 127 t30990 t30700)))
(.left true 358671875000000000000000000
(.stop 191 t30988 t30699)
(.left true 450761718750000000000000000
(.stop 127 t30989 t30699)
(.stop 127 t30990 t30699)))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t30991 t30690)
(.stop 47 t30992 t30690))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30991 t30691)
(.stop 63 t30991 t30693))
(.stop 47 t30992 t30928)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t30993 t30690)
(.stop 47 t30994 t30690))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t30993 t30691)
(.right true 213750000000000000000000000
(.stop 63 t30993 t30700)
(.stop 95 t30993 t30699)))
(.stop 95 t30994 t30928))))
(.left false 625000000000000000000000000
(.stop 63 t30995 t30931)
(.left true 1187480468750000000000000000
(.stop 47 t30996 t30931)
(.stop 31 t30997 t30931)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30984 t30714)
(.right false 515625000000000000000000000
(.stop 95 t30984 t30712)
(.stop 95 t30984 t30713)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30986 t30714)
(.stop 63 t30987 t30714))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30986 t30712)
(.stop 63 t30987 t30712))
(.left true 450761718750000000000000000
(.stop 95 t30986 t30713)
(.stop 95 t30987 t30713)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t30984 t30705)
(.right true 267187500000000000000000000
(.stop 95 t30984 t30744)
(.stop 127 t30984 t30743)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t30986 t30705)
(.stop 95 t30987 t30705))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30998 t30706)
(.stop 95 t30999 t30706))
(.stop 127 t30987 t30706)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30988 t30714)
(.right false 515625000000000000000000000
(.stop 95 t30988 t30712)
(.stop 95 t30988 t30713)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30989 t30714)
(.stop 95 t30990 t30714))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30989 t30712)
(.stop 95 t30990 t30712))
(.left true 450761718750000000000000000
(.stop 95 t30989 t30713)
(.stop 95 t30990 t30713)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30988 t30746)
(.stop 127 t30988 t30745))
(.left true 450761718750000000000000000
(.stop 127 t30989 t30705)
(.stop 127 t30990 t30705)))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30988 t30744)
(.stop 127 t30988 t30743))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30989 t30744)
(.stop 127 t30989 t30743))
(.left false 687500000000000000000000000
(.stop 95 t31000 t30706)
(.stop 95 t31001 t30706)))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30984 t30720)
(.stop 95 t30984 t30719))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30986 t30720)
(.stop 63 t30987 t30720))
(.left true 450761718750000000000000000
(.stop 127 t30986 t30719)
(.stop 127 t30987 t30719))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30984 t30749)
(.stop 127 t30984 t30748))
(.right true 267187500000000000000000000
(.stop 127 t30984 t30751)
(.stop 127 t30984 t30750)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30998 t30717)
(.stop 95 t30999 t30717))
(.left false 562500000000000000000000000
(.stop 95 t30998 t30718)
(.stop 127 t30999 t30718)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31002 t30717)
(.stop 95 t31003 t30717))
(.left false 562500000000000000000000000
(.stop 95 t31002 t30718)
(.stop 95 t31003 t30718))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t30988 t30720)
(.left true 450761718750000000000000000
(.stop 95 t30989 t30720)
(.stop 95 t30990 t30720)))
(.left true 358671875000000000000000000
(.stop 127 t30988 t30719)
(.left true 450761718750000000000000000
(.stop 159 t30989 t30719)
(.right false 721875000000000000000000000
(.stop 95 t30990 t31004)
(.stop 95 t30990 t31005)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30988 t30749)
(.stop 127 t30988 t30751))
(.right false 721875000000000000000000000
(.stop 127 t30988 t30748)
(.stop 127 t30988 t30750)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30989 t30749)
(.stop 127 t30989 t30748))
(.right true 267187500000000000000000000
(.stop 127 t30989 t30751)
(.stop 159 t30989 t30750)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31000 t30717)
(.stop 95 t31001 t30717))
(.right true 267187500000000000000000000
(.stop 127 t30990 t30751)
(.stop 159 t30990 t30750))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30991 t30710)
(.stop 63 t30991 t30711))
(.right false 515625000000000000000000000
(.stop 63 t30991 t30705)
(.stop 95 t30991 t30706)))
(.stop 63 t30992 t30950))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30993 t30710)
(.stop 95 t30993 t30711))
(.right false 515625000000000000000000000
(.stop 95 t30993 t30705)
(.stop 95 t30993 t30706)))
(.right true 213750000000000000000000000
(.stop 63 t30994 t30707)
(.stop 63 t30994 t31006))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30991 t30720)
(.stop 95 t30991 t30719))
(.left false 562500000000000000000000000
(.stop 95 t31007 t30715)
(.stop 127 t31008 t30715)))
(.right true 213750000000000000000000000
(.stop 47 t30992 t30716)
(.stop 63 t30992 t30715)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30993 t30720)
(.stop 95 t30993 t30719))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31009 t30717)
(.stop 95 t31010 t30717))
(.left false 687500000000000000000000000
(.stop 95 t31009 t30718)
(.stop 95 t31010 t30718))))
(.right true 213750000000000000000000000
(.stop 63 t30994 t30716)
(.stop 95 t30994 t30715)))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t30995 t30950)
(.stop 63 t30995 t30954))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t30996 t30950)
(.stop 31 t30997 t30950))
(.left true 1187480468750000000000000000
(.stop 47 t30996 t30954)
(.stop 31 t30997 t30954)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t31011 t30697)
(.left true 450761718750000000000000000
(.stop 95 t31012 t30697)
(.stop 95 t31013 t30697)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t31011 t30736)
(.stop 95 t31011 t30735))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31014 t30698)
(.stop 95 t31015 t30698))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30698)
(.stop 95 t31017 t30698)))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t31018 t30697)
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t31019 t30697)
(.stop 95 t31020 t30697))
(.left false 937500000000000000000000000
(.stop 63 t31021 t30697)
(.stop 95 t31022 t30697))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t31018 t30736)
(.stop 127 t31018 t30735))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t31019 t30698)
(.right true 213750000000000000000000000
(.stop 95 t31020 t30736)
(.stop 95 t31020 t30735)))
(.left false 937500000000000000000000000
(.stop 127 t31021 t30698)
(.right true 213750000000000000000000000
(.stop 95 t31022 t30736)
(.stop 95 t31022 t30735)))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31011 t31024)
(.stop 95 t31011 t31023))
(.right false 257812500000000000000000000
(.stop 95 t31011 t30737)
(.stop 95 t31011 t30738)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31012 t31024)
(.stop 95 t31012 t31023))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30730)
(.stop 95 t31017 t30730)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t31012 t30737)
(.stop 95 t31012 t30738))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30729)
(.stop 95 t31017 t30729)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31011 t30742)
(.stop 95 t31011 t30741))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31012 t30742)
(.stop 95 t31012 t30741))
(.right true 124687500000000000000000000
(.stop 95 t31013 t30742)
(.stop 95 t31013 t30741))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t31011 t30739)
(.stop 95 t31011 t30740))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t31012 t30739)
(.stop 95 t31012 t30740))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30699)
(.stop 95 t31017 t30699))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31018 t31024)
(.stop 95 t31018 t31023))
(.right false 257812500000000000000000000
(.stop 95 t31018 t30737)
(.stop 95 t31018 t30738)))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31025 t31024)
(.stop 159 t31025 t31023))
(.left false 937500000000000000000000000
(.stop 95 t31021 t30730)
(.stop 127 t31022 t30730)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t31025 t30737)
(.stop 95 t31025 t30738))
(.left false 937500000000000000000000000
(.stop 127 t31021 t30729)
(.stop 255 t31022 t30729)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t31018 t30742)
(.stop 95 t31018 t30741))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t31025 t30742)
(.left false 937500000000000000000000000
(.stop 95 t31021 t30742)
(.stop 95 t31022 t30742)))
(.left true 450761718750000000000000000
(.stop 127 t31025 t30741)
(.left false 937500000000000000000000000
(.stop 95 t31021 t30741)
(.stop 95 t31022 t30741)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t31018 t30739)
(.stop 95 t31018 t30740))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t31025 t30739)
(.stop 127 t31025 t30740))
(.left false 937500000000000000000000000
(.stop 95 t31021 t30699)
(.stop 127 t31022 t30699))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t31026 t30697)
(.left false 812500000000000000000000000
(.stop 63 t31027 t30698)
(.stop 63 t31028 t30698)))
(.stop 63 t31029 t30690))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t31027 t30691)
(.stop 95 t31028 t30691))
(.stop 63 t31029 t30691))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t31027 t30700)
(.stop 95 t31028 t30700))
(.stop 127 t31026 t30699))
(.stop 63 t31029 t30693))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t31030 t30697)
(.stop 63 t31031 t30697))
(.left false 937500000000000000000000000
(.stop 63 t31030 t30698)
(.stop 95 t31031 t30698)))
(.left false 937500000000000000000000000
(.stop 63 t31032 t30690)
(.stop 63 t31033 t30690)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t31030 t30730)
(.stop 95 t31030 t30729))
(.right true 213750000000000000000000000
(.stop 95 t31031 t30730)
(.stop 95 t31031 t30729)))
(.left false 937500000000000000000000000
(.stop 63 t31032 t30691)
(.stop 63 t31033 t30691)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30700)
(.right true 124687500000000000000000000
(.stop 95 t31031 t30742)
(.stop 95 t31031 t30741)))
(.left false 937500000000000000000000000
(.stop 95 t31030 t30699)
(.stop 95 t31031 t30699)))
(.left false 937500000000000000000000000
(.stop 63 t31032 t30693)
(.stop 95 t31033 t30693))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t31034 t30690)
(.stop 31 t31035 t30690))
(.left true 1187480468750000000000000000
(.stop 47 t31034 t30928)
(.stop 31 t31035 t30928)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t31036 t30690)
(.stop 31 t31037 t30690))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t31038 t30928)
(.stop 47 t31039 t30928))
(.stop 47 t31037 t30928))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t31011 t31041)
(.stop 95 t31011 t31042))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t31012 t31041)
(.stop 95 t31012 t31042))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30714)
(.stop 95 t31017 t30714))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t31011 t30712)
(.stop 95 t31011 t30713))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t31012 t30712)
(.stop 95 t31013 t30712))
(.left true 450761718750000000000000000
(.stop 95 t31012 t30713)
(.stop 95 t31013 t30713)))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t31018 t31041)
(.stop 95 t31018 t31042))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t31025 t31041)
(.stop 127 t31025 t31042))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t31021 t31041)
(.stop 95 t31021 t31042))
(.right false 515625000000000000000000000
(.stop 95 t31022 t31041)
(.stop 95 t31022 t31042)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t31018 t30712)
(.stop 95 t31018 t30713))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t31025 t30712)
(.stop 159 t31040 t30712))
(.left true 450761718750000000000000000
(.stop 95 t31025 t30713)
(.stop 127 t31040 t30713))))))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31011 t30746)
(.stop 127 t31011 t30745))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31012 t30746)
(.stop 127 t31012 t30745))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30705)
(.stop 95 t31017 t30705))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31011 t30744)
(.stop 127 t31011 t30743))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31012 t30744)
(.stop 127 t31012 t30743))
(.right true 267187500000000000000000000
(.stop 127 t31013 t30744)
(.stop 127 t31013 t30743)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31018 t30746)
(.stop 127 t31018 t30745))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31025 t30746)
(.stop 127 t31025 t30745))
(.left false 937500000000000000000000000
(.stop 127 t31021 t30705)
(.stop 127 t31022 t30705))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31018 t30744)
(.stop 127 t31018 t30743))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31025 t30744)
(.stop 127 t31025 t30743))
(.right true 267187500000000000000000000
(.stop 127 t31040 t30744)
(.stop 127 t31040 t30743)))))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t31011 t30720)
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31014 t30720)
(.stop 95 t31015 t30720))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30720)
(.stop 95 t31017 t30720))))
(.left true 358671875000000000000000000
(.stop 159 t31011 t30719)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t31012 t31004)
(.stop 95 t31012 t31005))
(.right false 721875000000000000000000000
(.stop 95 t31013 t31004)
(.stop 95 t31013 t31005)))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right true 66796875000000000000000000
(.stop 95 t31018 t31044)
(.stop 95 t31018 t31043))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31019 t30720)
(.right true 66796875000000000000000000
(.stop 95 t31020 t31044)
(.stop 95 t31020 t31043)))
(.left false 937500000000000000000000000
(.stop 95 t31021 t30720)
(.right false 721875000000000000000000000
(.stop 95 t31022 t31045)
(.stop 95 t31022 t31046)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t31018 t31004)
(.stop 95 t31018 t31005))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t31025 t31004)
(.stop 95 t31025 t31005))
(.right false 721875000000000000000000000
(.stop 127 t31040 t31004)
(.stop 127 t31040 t31005))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t31011 t30749)
(.stop 127 t31011 t30751))
(.right false 721875000000000000000000000
(.stop 127 t31011 t30748)
(.stop 127 t31011 t30750)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t31012 t30749)
(.stop 127 t31012 t30751))
(.right false 721875000000000000000000000
(.stop 127 t31012 t30748)
(.stop 127 t31012 t30750)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t31013 t30749)
(.stop 127 t31013 t30748))
(.right true 267187500000000000000000000
(.stop 127 t31013 t30751)
(.stop 127 t31013 t30750)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t31018 t30749)
(.stop 127 t31018 t30751))
(.right false 721875000000000000000000000
(.stop 127 t31018 t30748)
(.stop 127 t31018 t30750)))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t31025 t30749)
(.stop 127 t31040 t30749))
(.left true 450761718750000000000000000
(.stop 127 t31025 t30751)
(.stop 127 t31040 t30751)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t31025 t30748)
(.stop 127 t31025 t30750))
(.right false 721875000000000000000000000
(.stop 127 t31040 t30748)
(.stop 127 t31040 t30750))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t31027 t30714)
(.stop 63 t31028 t30714))
(.right false 515625000000000000000000000
(.stop 95 t31026 t30712)
(.stop 95 t31026 t30713)))
(.left false 812500000000000000000000000
(.stop 63 t31047 t30707)
(.stop 63 t31048 t30707)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31027 t30705)
(.stop 95 t31028 t30705))
(.left false 812500000000000000000000000
(.stop 95 t31027 t30706)
(.stop 95 t31028 t30706)))
(.right false 515625000000000000000000000
(.stop 63 t31029 t30705)
(.stop 63 t31029 t30706))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30714)
(.right false 515625000000000000000000000
(.stop 95 t31031 t31041)
(.stop 95 t31031 t31042)))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30712)
(.stop 95 t31031 t30712))
(.left false 937500000000000000000000000
(.stop 95 t31030 t30713)
(.stop 95 t31031 t30713))))
(.left false 937500000000000000000000000
(.stop 95 t31032 t30707)
(.right true 124687500000000000000000000
(.stop 63 t31033 t30714)
(.stop 95 t31033 t30747))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30705)
(.stop 95 t31031 t30705))
(.left false 937500000000000000000000000
(.stop 95 t31030 t30706)
(.stop 95 t31031 t30706)))
(.right false 515625000000000000000000000
(.stop 95 t31049 t30705)
(.stop 95 t31049 t30706)))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 127 t31026 t30720)
(.left false 812500000000000000000000000
(.stop 95 t31027 t30719)
(.stop 95 t31028 t30719)))
(.left false 812500000000000000000000000
(.stop 63 t31047 t30716)
(.stop 63 t31048 t30716)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31027 t30717)
(.stop 95 t31028 t30717))
(.left false 812500000000000000000000000
(.stop 95 t31027 t30718)
(.stop 95 t31028 t30718)))
(.left false 812500000000000000000000000
(.stop 63 t31047 t30715)
(.stop 95 t31048 t30715))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30720)
(.stop 127 t31031 t30720))
(.left false 937500000000000000000000000
(.stop 95 t31030 t30719)
(.stop 127 t31031 t30719)))
(.left false 937500000000000000000000000
(.stop 95 t31032 t30716)
(.right true 124687500000000000000000000
(.stop 63 t31033 t30720)
(.stop 95 t31033 t30719))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30717)
(.stop 127 t31031 t30717))
(.right true 267187500000000000000000000
(.stop 127 t31050 t30751)
(.stop 127 t31050 t30750)))
(.left false 937500000000000000000000000
(.stop 95 t31032 t30715)
(.right false 721875000000000000000000000
(.stop 63 t31033 t30717)
(.stop 95 t31033 t30718)))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t31034 t30950)
(.stop 31 t31035 t30950))
(.left true 1187480468750000000000000000
(.stop 63 t31034 t30954)
(.stop 31 t31035 t30954)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t31036 t30707)
(.stop 63 t31036 t31006))
(.stop 47 t31037 t30950))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t31036 t30716)
(.stop 63 t31036 t30715))
(.stop 47 t31037 t30954))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t31051 t30931)
(.stop 23 t31052 t30931))
(.left false 625000000000000000000000000
(.stop 23 t31051 t30976)
(.stop 31 t31052 t30976)))
(.left false 625000000000000000000000000
(.stop 23 t31053 t30980)
(.stop 31 t31054 t30980)))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t31055 t30980)
(.stop 15 t31056 t30980))
(.left false 625000000000000000000000000
(.stop 15 t31057 t30980)
(.stop 15 t31058 t30980))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t31059 t30931)
(.right false 618750000000000000000000000
(.stop 31 t31059 t30950)
(.stop 31 t31059 t30954)))
(.right false 412500000000000000000000000
(.stop 23 t31060 t30931)
(.stop 23 t31060 t30976)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t31061 t30931)
(.stop 23 t31062 t30931))
(.left true 1776855468750000000000000000
(.stop 47 t31061 t30976)
(.stop 23 t31062 t30976)))
(.right false 412500000000000000000000000
(.stop 23 t31063 t30931)
(.stop 23 t31063 t30976))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t31064 t30980)
(.stop 15 t31065 t30980))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t31066 t30931)
(.stop 23 t31066 t30976))
(.left true 4429042968750000000000000000
(.stop 15 t31067 t30980)
(.stop 11 t31068 t30980))))))))

theorem tree01_ok : Route.test 92 359 61013501549030 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30920 t30762)
(.left true 358671875000000000000000000
(.stop 63 t30924 t30762)
(.stop 47 t30925 t30762)))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30920 t30763)
(.left true 358671875000000000000000000
(.stop 63 t30922 t30764)
(.stop 47 t30923 t30764)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t30924 t30763)
(.stop 47 t30925 t30763))
(.left true 358671875000000000000000000
(.stop 95 t30924 t30764)
(.stop 95 t30925 t30764)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30926 t30762)
(.left false 125000000000000000000000000
(.stop 47 t30927 t31069)
(.stop 47 t30929 t31069)))
(.stop 47 t30930 t31070)))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t30932 t30762)
(.stop 63 t30933 t30762))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30934 t30765)
(.stop 95 t30934 t30766))
(.right false 103125000000000000000000000
(.stop 63 t30935 t30765)
(.stop 127 t30935 t30766))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t30932 t30763)
(.left true 450761718750000000000000000
(.stop 63 t30936 t30763)
(.stop 47 t30937 t30763)))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t30960 t30764)
(.stop 95 t30961 t30764))
(.left true 450761718750000000000000000
(.stop 95 t30936 t30764)
(.stop 47 t30937 t30764))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30934 t30769)
(.left false 437500000000000000000000000
(.stop 95 t30958 t30770)
(.stop 95 t30959 t30770)))
(.left true 450761718750000000000000000
(.stop 95 t30938 t30763)
(.stop 63 t30939 t30763)))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30958 t30771)
(.stop 95 t30958 t30772))
(.right false 360937500000000000000000000
(.stop 95 t30959 t30771)
(.stop 127 t30959 t30772)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30966 t30764)
(.stop 95 t30967 t30764))
(.stop 63 t30939 t30764))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30940 t30762)
(.stop 95 t30940 t31069))
(.right false 206250000000000000000000000
(.stop 63 t30943 t30762)
(.left true 745449218750000000000000000
(.stop 63 t30944 t31069)
(.stop 47 t30945 t31069))))
(.left false 375000000000000000000000000
(.stop 31 t30946 t31070)
(.stop 47 t30947 t31070)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30922 t30775)
(.stop 95 t30922 t30778))
(.right false 515625000000000000000000000
(.stop 63 t30923 t30775)
(.left true 450761718750000000000000000
(.stop 63 t31071 t30778)
(.stop 47 t31072 t30778))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t31073 t30775)
(.stop 95 t31074 t30775))
(.left false 187500000000000000000000000
(.stop 95 t31073 t30778)
(.stop 127 t31074 t30778)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30948 t30775)
(.stop 47 t30949 t30775))
(.left true 450761718750000000000000000
(.stop 95 t30948 t30778)
(.stop 63 t30949 t30778)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t31075 t30789)
(.stop 95 t31076 t30789))
(.left false 62500000000000000000000000
(.stop 95 t31075 t30791)
(.stop 95 t31076 t30791)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t31071 t30789)
(.stop 47 t31072 t30789))
(.left true 450761718750000000000000000
(.stop 95 t31071 t30791)
(.stop 63 t31072 t30791))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t31073 t30789)
(.stop 255 t31074 t30789))
(.left false 187500000000000000000000000
(.stop 95 t31073 t30791)
(.right false 773437500000000000000000000
(.stop 95 t31074 t31077)
(.stop 95 t31074 t31078))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t31079 t30789)
(.stop 95 t31080 t30789))
(.left false 187500000000000000000000000
(.stop 95 t31079 t30791)
(.stop 95 t31080 t30791)))
(.right false 721875000000000000000000000
(.stop 63 t30949 t30789)
(.stop 95 t30949 t30791))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t30927 t31081)
(.stop 63 t30929 t31081))
(.left false 125000000000000000000000000
(.stop 63 t30927 t31082)
(.left true 745449218750000000000000000
(.stop 47 t30951 t31082)
(.stop 47 t30952 t31082))))
(.right false 618750000000000000000000000
(.stop 47 t30930 t31081)
(.stop 47 t30930 t31082))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t30960 t30775)
(.right false 464062500000000000000000000
(.stop 95 t30961 t30783)
(.stop 127 t30961 t30784)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t30960 t30785)
(.stop 127 t30960 t30786))
(.right false 567187500000000000000000000
(.stop 127 t30961 t30785)
(.stop 127 t30961 t30786))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30962 t30775)
(.stop 47 t30963 t30775))
(.left true 450761718750000000000000000
(.stop 95 t30964 t30775)
(.stop 63 t30965 t30775)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30962 t30778)
(.stop 63 t30963 t30778))
(.left true 450761718750000000000000000
(.stop 95 t30964 t30778)
(.stop 63 t30965 t30778)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t30958 t30783)
(.stop 127 t30958 t30784))
(.right false 464062500000000000000000000
(.stop 127 t30959 t30783)
(.stop 159 t30959 t30784)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t30958 t30785)
(.stop 127 t30958 t30786))
(.right false 567187500000000000000000000
(.stop 159 t30959 t30785)
(.stop 159 t30959 t30786))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30966 t30775)
(.stop 95 t30967 t30775))
(.stop 95 t30939 t30775))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30966 t30778)
(.stop 127 t30967 t30778))
(.stop 159 t30939 t30778)))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t30960 t30795)
(.stop 127 t30960 t30796))
(.right false 670312500000000000000000000
(.stop 127 t30961 t30795)
(.stop 127 t30961 t30796)))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t30960 t31077)
(.stop 127 t30960 t31078))
(.left true 303417968750000000000000000
(.stop 127 t31083 t30791)
(.stop 159 t31084 t30791))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30962 t30789)
(.stop 63 t30963 t30789))
(.left true 450761718750000000000000000
(.stop 95 t30962 t30791)
(.stop 63 t30963 t30791)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30964 t30789)
(.stop 63 t30965 t30789))
(.left true 450761718750000000000000000
(.stop 127 t30964 t30791)
(.stop 95 t30965 t30791)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t30958 t30795)
(.stop 127 t30958 t30796))
(.stop 255 t30959 t30789))
(.left false 437500000000000000000000000
(.stop 191 t30958 t30791)
(.stop 159 t30959 t30791)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t30966 t30789)
(.stop 127 t30967 t30789))
(.left false 437500000000000000000000000
(.stop 127 t30966 t30791)
(.stop 127 t30967 t30791)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30968 t30789)
(.stop 95 t30969 t30789))
(.left false 437500000000000000000000000
(.stop 95 t30968 t30791)
(.stop 95 t30969 t30791)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t30941 t31081)
(.stop 47 t30942 t31081))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30944 t30775)
(.stop 63 t30944 t30778))
(.stop 47 t30945 t31081)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t30941 t30789)
(.stop 63 t30941 t30791))
(.stop 47 t30942 t31082))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t30944 t30789)
(.stop 95 t30944 t30791))
(.stop 47 t30945 t31082))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t30946 t31081)
(.stop 47 t30947 t31081))
(.left false 375000000000000000000000000
(.stop 31 t30946 t31082)
(.stop 47 t30947 t31082)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t30974 t31070)
(.stop 23 t30975 t31070))
(.left true 2126796875000000000000000000
(.stop 31 t30974 t31085)
(.stop 23 t30975 t31085)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t30977 t31070)
(.stop 23 t30978 t31070))
(.left true 2126796875000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t31086 t31085)
(.stop 23 t31087 t31085))
(.stop 23 t30978 t31085))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t30979 t31088)
(.stop 15 t30981 t31088))
(.left true 3894921875000000000000000000
(.stop 23 t30982 t31088)
(.stop 15 t30983 t31088)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30984 t30765)
(.right false 154687500000000000000000000
(.stop 95 t30984 t30801)
(.stop 95 t30984 t30802)))
(.right false 103125000000000000000000000
(.stop 95 t30985 t30765)
(.left true 450761718750000000000000000
(.stop 95 t30986 t30766)
(.stop 63 t30987 t30766))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t31089 t30765)
(.stop 95 t31090 t30765))
(.left true 450761718750000000000000000
(.stop 95 t30989 t30765)
(.stop 63 t30990 t30765)))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31089 t30801)
(.stop 95 t31090 t30801))
(.left false 687500000000000000000000000
(.stop 95 t31089 t30802)
(.stop 159 t31090 t30802)))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30989 t30801)
(.stop 127 t30989 t30802))
(.stop 95 t30990 t30766)))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31091 t30769)
(.stop 95 t31092 t30769))
(.left false 562500000000000000000000000
(.stop 95 t31091 t30770)
(.stop 159 t31092 t30770)))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30986 t30769)
(.stop 127 t30986 t30770))
(.stop 95 t30987 t30763)))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t31091 t30771)
(.left true 303417968750000000000000000
(.stop 127 t31093 t30771)
(.stop 127 t31094 t30771)))
(.left false 562500000000000000000000000
(.stop 159 t31091 t30772)
(.left true 303417968750000000000000000
(.stop 159 t31093 t30772)
(.stop 127 t31094 t30772))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30998 t30764)
(.stop 159 t30999 t30764))
(.stop 95 t30987 t30764))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.right false 232031250000000000000000000
(.stop 95 t31089 t30807)
(.stop 127 t31089 t30809))
(.right false 232031250000000000000000000
(.stop 127 t31090 t30807)
(.left true 303417968750000000000000000
(.stop 127 t31095 t30809)
(.stop 127 t31096 t30809))))
(.left false 687500000000000000000000000
(.right false 283593750000000000000000000
(.stop 159 t31089 t30813)
(.left true 303417968750000000000000000
(.stop 127 t31097 t30814)
(.stop 127 t31098 t30814)))
(.right false 283593750000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t31095 t30813)
(.stop 127 t31096 t30813))
(.left true 303417968750000000000000000
(.stop 255 t31095 t30814)
(.stop 159 t31096 t30814)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31099 t30769)
(.stop 95 t31100 t30769))
(.left false 687500000000000000000000000
(.stop 95 t31099 t30770)
(.stop 95 t31100 t30770)))
(.left false 687500000000000000000000000
(.stop 63 t31000 t30763)
(.stop 95 t31001 t30763))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31097 t30818)
(.stop 159 t31097 t30819))
(.stop 159 t31098 t30771))
(.right true 298750000000000000000000000
(.stop 95 t31090 t30818)
(.left true 303417968750000000000000000
(.right false 335156250000000000000000000
(.stop 159 t31095 t30820)
(.stop 159 t31095 t30821))
(.right false 335156250000000000000000000
(.stop 127 t31096 t30820)
(.stop 159 t31096 t30821)))))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31097 t30822)
(.stop 191 t31097 t30823))
(.stop 191 t31098 t30772))
(.right true 298750000000000000000000000
(.stop 95 t31090 t30822)
(.left true 303417968750000000000000000
(.right false 386718750000000000000000000
(.stop 159 t31095 t30824)
(.stop 159 t31095 t30825))
(.stop 255 t31096 t30823)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31099 t30771)
(.stop 127 t31100 t30771))
(.left false 687500000000000000000000000
(.stop 127 t31099 t30772)
(.stop 127 t31100 t30772)))
(.left false 687500000000000000000000000
(.stop 95 t31000 t30764)
(.stop 95 t31001 t30764)))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t30991 t30762)
(.stop 47 t30992 t30762))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30991 t30763)
(.stop 63 t30991 t30764))
(.stop 47 t30992 t31069)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30993 t30765)
(.stop 63 t30993 t30766))
(.stop 47 t30994 t30762))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t30993 t30763)
(.stop 47 t30994 t30763))
(.left true 745449218750000000000000000
(.stop 95 t30993 t30764)
(.stop 47 t30994 t30764)))))
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30995 t30762)
(.stop 47 t30995 t31069))
(.right false 206250000000000000000000000
(.stop 47 t31101 t30762)
(.stop 47 t31101 t31069)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.stop 191 t31091 t30783)
(.stop 159 t31091 t30784))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t31093 t30783)
(.stop 159 t31094 t30783))
(.stop 191 t31092 t30784)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30998 t30775)
(.stop 159 t30999 t30775))
(.stop 127 t30987 t30775)))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t31091 t30785)
(.stop 159 t31091 t30786))
(.right false 567187500000000000000000000
(.stop 159 t31092 t30785)
(.stop 159 t31092 t30786)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30998 t30778)
(.stop 159 t30999 t30778))
(.left false 562500000000000000000000000
(.stop 95 t31002 t30778)
(.stop 95 t31003 t30778)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t31097 t30783)
(.stop 159 t31098 t30783))
(.right true 298750000000000000000000000
(.stop 95 t31090 t30912)
(.left true 303417968750000000000000000
(.stop 191 t31095 t30913)
(.stop 159 t31096 t30913))))
(.left false 687500000000000000000000000
(.stop 255 t31089 t30784)
(.stop 255 t31090 t30784)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t31099 t30783)
(.stop 127 t31099 t30784))
(.right false 464062500000000000000000000
(.stop 127 t31100 t30783)
(.stop 127 t31100 t30784)))
(.left false 687500000000000000000000000
(.stop 95 t31000 t30775)
(.stop 95 t31001 t30775))))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t31089 t30785)
(.stop 159 t31089 t30786))
(.right false 567187500000000000000000000
(.stop 159 t31090 t30785)
(.stop 127 t31090 t30786)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t31099 t30778)
(.stop 159 t31100 t30778))
(.left false 687500000000000000000000000
(.stop 95 t31000 t30778)
(.stop 95 t31001 t30778))))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t31091 t30789)
(.stop 159 t31092 t30789))
(.left false 562500000000000000000000000
(.stop 159 t31091 t30791)
(.stop 159 t31092 t30791)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30998 t30789)
(.stop 127 t30999 t30789))
(.left false 562500000000000000000000000
(.stop 127 t30998 t30791)
(.stop 127 t30999 t30791)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t31002 t30789)
(.stop 95 t31003 t30789))
(.left false 562500000000000000000000000
(.stop 95 t31002 t30791)
(.stop 95 t31003 t30791)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t31089 t30789)
(.stop 159 t31090 t30789))
(.stop 191 t30988 t30791))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t31099 t30789)
(.stop 127 t31100 t30789))
(.stop 191 t30989 t30791))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t31000 t30789)
(.stop 95 t31001 t30789))
(.left false 687500000000000000000000000
(.stop 95 t31000 t30791)
(.stop 95 t31001 t30791)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30991 t30775)
(.stop 95 t30991 t30778))
(.stop 63 t30992 t31081))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30993 t30775)
(.stop 95 t30993 t30778))
(.stop 95 t30994 t31081)))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30991 t30789)
(.stop 95 t30991 t30791))
(.stop 63 t30992 t31082))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30993 t30789)
(.stop 159 t30993 t30791))
(.stop 95 t30994 t31082))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t30995 t31081)
(.stop 47 t30995 t31082))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t30996 t31081)
(.stop 31 t30997 t31081))
(.left true 1187480468750000000000000000
(.stop 47 t30996 t31082)
(.stop 31 t30997 t31082)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31102 t30765)
(.right false 51562500000000000000000000
(.stop 95 t31103 t30827)
(.stop 95 t31103 t30829)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31014 t30765)
(.stop 95 t31015 t30765))
(.stop 95 t31013 t30765)))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31102 t30801)
(.right false 128906250000000000000000000
(.stop 95 t31103 t30831)
(.stop 127 t31103 t30832)))
(.left false 812500000000000000000000000
(.right false 180468750000000000000000000
(.stop 95 t31102 t30833)
(.left true 303417968750000000000000000
(.stop 127 t31104 t30840)
(.stop 95 t31105 t30840)))
(.right false 180468750000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t31106 t30833)
(.stop 127 t31107 t30833))
(.right true 298750000000000000000000000
(.stop 95 t31103 t30834)
(.left true 303417968750000000000000000
(.stop 127 t31106 t30835)
(.stop 127 t31107 t30835))))))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31014 t30801)
(.stop 95 t31015 t30801))
(.left false 812500000000000000000000000
(.stop 95 t31014 t30802)
(.stop 95 t31015 t30802)))
(.left false 812500000000000000000000000
(.stop 95 t31016 t30766)
(.stop 95 t31017 t30766)))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t31108 t30827)
(.stop 95 t31108 t30829))
(.right false 51562500000000000000000000
(.stop 95 t31109 t30827)
(.right false 77343750000000000000000000
(.stop 95 t31109 t30843)
(.stop 95 t31109 t30844))))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 51562500000000000000000000
(.stop 95 t31019 t30827)
(.stop 95 t31019 t30829))
(.right false 51562500000000000000000000
(.stop 95 t31020 t30827)
(.stop 95 t31020 t30829)))
(.left false 937500000000000000000000000
(.stop 95 t31021 t30765)
(.stop 95 t31022 t30765))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.right false 128906250000000000000000000
(.stop 95 t31108 t30831)
(.left true 303417968750000000000000000
(.stop 127 t31110 t30832)
(.stop 127 t31111 t30832)))
(.right false 128906250000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t31112 t30831)
(.stop 95 t31113 t30831))
(.right true 298750000000000000000000000
(.stop 95 t31109 t30845)
(.left true 303417968750000000000000000
(.stop 127 t31112 t30846)
(.left false 968750000000000000000000000
(.stop 95 t31114 t30846)
(.stop 95 t31115 t30846))))))
(.left false 937500000000000000000000000
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31108 t30836)
(.left true 303417968750000000000000000
(.stop 159 t31110 t30837)
(.left false 906250000000000000000000000
(.stop 95 t31116 t30837)
(.stop 95 t31117 t30837))))
(.right true 298750000000000000000000000
(.stop 95 t31108 t30834)
(.left true 303417968750000000000000000
(.left false 906250000000000000000000000
(.stop 127 t31118 t30835)
(.right true 315937500000000000000000000
(.stop 95 t31119 t30855)
(.stop 127 t31119 t30856)))
(.left false 906250000000000000000000000
(.stop 127 t31116 t30835)
(.stop 127 t31117 t30835)))))
(.right false 180468750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31109 t30836)
(.left true 303417968750000000000000000
(.left false 968750000000000000000000000
(.stop 127 t31120 t30837)
(.stop 159 t31121 t30837))
(.left false 968750000000000000000000000
(.stop 127 t31114 t30837)
(.stop 159 t31115 t30837))))
(.right true 298750000000000000000000000
(.stop 95 t31109 t30834)
(.left true 303417968750000000000000000
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31120 t30855)
(.stop 127 t31120 t30856))
(.right true 315937500000000000000000000
(.stop 95 t31121 t30855)
(.right false 193359375000000000000000000
(.stop 127 t31121 t30859)
(.stop 127 t31121 t30860))))
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31114 t30855)
(.stop 127 t31114 t30856))
(.right true 315937500000000000000000000
(.stop 95 t31115 t30855)
(.stop 159 t31115 t30856))))))))
(.left true 450761718750000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31019 t30801)
(.left true 400112304687500000000000000
(.stop 95 t31122 t30801)
(.stop 95 t31123 t30801)))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t31124 t30802)
(.stop 95 t31125 t30802))
(.left true 400112304687500000000000000
(.right false 180468750000000000000000000
(.stop 95 t31122 t30833)
(.stop 95 t31122 t30840))
(.stop 95 t31123 t30802))))
(.left false 937500000000000000000000000
(.stop 159 t31021 t30766)
(.right false 154687500000000000000000000
(.stop 95 t31022 t30801)
(.stop 95 t31022 t30802)))))))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.right false 232031250000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t31104 t30807)
(.stop 127 t31105 t30807))
(.right true 298750000000000000000000000
(.stop 95 t31102 t30863)
(.left true 303417968750000000000000000
(.stop 159 t31104 t30864)
(.stop 127 t31105 t30864))))
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31103 t30865)
(.left true 303417968750000000000000000
(.left false 843750000000000000000000000
(.stop 127 t31126 t30867)
(.stop 127 t31127 t30867))
(.left false 843750000000000000000000000
(.stop 127 t31128 t30867)
(.stop 127 t31129 t30867))))
(.right true 298750000000000000000000000
(.stop 95 t31103 t30863)
(.left true 303417968750000000000000000
(.left false 843750000000000000000000000
(.stop 159 t31126 t30864)
(.right true 315937500000000000000000000
(.stop 95 t31127 t30869)
(.stop 127 t31127 t30870)))
(.left false 843750000000000000000000000
(.stop 127 t31128 t30864)
(.stop 159 t31129 t30864))))))
(.left false 812500000000000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31102 t30871)
(.left true 303417968750000000000000000
(.left false 781250000000000000000000000
(.stop 127 t31130 t30873)
(.stop 159 t31131 t30873))
(.stop 159 t31105 t30873)))
(.right true 298750000000000000000000000
(.stop 95 t31102 t30875)
(.left true 303417968750000000000000000
(.left false 781250000000000000000000000
(.stop 127 t31130 t31132)
(.stop 159 t31131 t31132))
(.stop 191 t31105 t31132))))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31103 t30871)
(.left true 303417968750000000000000000
(.left false 843750000000000000000000000
(.stop 191 t31126 t30873)
(.right true 315937500000000000000000000
(.stop 95 t31127 t30878)
(.stop 159 t31127 t30879)))
(.left false 843750000000000000000000000
(.stop 127 t31128 t30873)
(.stop 159 t31129 t30873))))
(.right true 298750000000000000000000000
(.stop 95 t31103 t30875)
(.left true 303417968750000000000000000
(.left false 843750000000000000000000000
(.stop 255 t31126 t31132)
(.right true 315937500000000000000000000
(.stop 95 t31127 t30876)
(.stop 159 t31127 t30877)))
(.left false 843750000000000000000000000
(.stop 159 t31128 t31132)
(.stop 191 t31129 t31132)))))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t31014 t30769)
(.stop 191 t31015 t30769))
(.left false 812500000000000000000000000
(.stop 127 t31014 t30770)
(.left true 400112304687500000000000000
(.stop 127 t31133 t30770)
(.stop 95 t31134 t30770))))
(.right false 257812500000000000000000000
(.stop 159 t31013 t30769)
(.left false 812500000000000000000000000
(.stop 95 t31016 t30770)
(.stop 95 t31017 t30770)))))
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31108 t30865)
(.left true 303417968750000000000000000
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31118 t30880)
(.stop 127 t31118 t30881))
(.right true 315937500000000000000000000
(.stop 95 t31119 t30880)
(.stop 191 t31119 t30881)))
(.left false 906250000000000000000000000
(.stop 159 t31116 t30867)
(.right true 315937500000000000000000000
(.stop 95 t31117 t30880)
(.stop 127 t31117 t30881)))))
(.right true 298750000000000000000000000
(.stop 95 t31108 t30863)
(.left true 303417968750000000000000000
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31118 t30869)
(.stop 159 t31118 t30870))
(.right true 315937500000000000000000000
(.stop 95 t31119 t30869)
(.right false 244921875000000000000000000
(.stop 159 t31119 t30882)
(.stop 159 t31119 t30883))))
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31116 t30869)
(.stop 127 t31116 t30870))
(.right true 315937500000000000000000000
(.stop 95 t31117 t30869)
(.stop 159 t31117 t30870))))))
(.right false 232031250000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31109 t30865)
(.left true 303417968750000000000000000
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31120 t30880)
(.right false 219140625000000000000000000
(.stop 127 t31120 t30884)
(.stop 191 t31120 t30885)))
(.right true 315937500000000000000000000
(.stop 95 t31121 t30880)
(.right false 219140625000000000000000000
(.stop 255 t31121 t30884)
(.right true 327109375000000000000000000
(.stop 95 t31121 t30886)
(.stop 159 t31121 t30887)))))
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31114 t30880)
(.stop 191 t31114 t30881))
(.right true 315937500000000000000000000
(.stop 95 t31115 t30880)
(.left true 326440429687500000000000000
(.stop 127 t31135 t30881)
(.stop 95 t31136 t30881))))))
(.right true 298750000000000000000000000
(.stop 95 t31109 t30863)
(.left true 303417968750000000000000000
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31120 t30869)
(.right false 244921875000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t31120 t30888)
(.stop 159 t31120 t30889))
(.right true 327109375000000000000000000
(.stop 95 t31120 t30890)
(.stop 159 t31120 t30891))))
(.right true 315937500000000000000000000
(.stop 95 t31121 t30869)
(.right false 244921875000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t31121 t30888)
(.stop 191 t31121 t30889))
(.right true 327109375000000000000000000
(.stop 95 t31121 t30890)
(.stop 191 t31121 t30891)))))
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31114 t30869)
(.stop 255 t31114 t30870))
(.right true 315937500000000000000000000
(.stop 95 t31115 t30869)
(.left true 326440429687500000000000000
(.stop 127 t31135 t30870)
(.stop 127 t31136 t30870))))))))
(.left false 937500000000000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31108 t30871)
(.left true 303417968750000000000000000
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31118 t30878)
(.stop 191 t31118 t30879))
(.right true 315937500000000000000000000
(.stop 95 t31119 t30878)
(.right false 270703125000000000000000000
(.stop 191 t31119 t30892)
(.stop 191 t31119 t30893))))
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31116 t30878)
(.stop 159 t31116 t30879))
(.right true 315937500000000000000000000
(.stop 95 t31117 t30878)
(.stop 159 t31117 t30879)))))
(.right true 298750000000000000000000000
(.stop 95 t31108 t30875)
(.left true 303417968750000000000000000
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31118 t30876)
(.stop 191 t31118 t30877))
(.right true 315937500000000000000000000
(.stop 95 t31119 t30876)
(.stop 319 t31119 t30877)))
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31116 t30876)
(.stop 159 t31116 t30877))
(.right true 315937500000000000000000000
(.stop 95 t31117 t30876)
(.stop 159 t31117 t30877))))))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31109 t30871)
(.left true 303417968750000000000000000
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31120 t30878)
(.right false 270703125000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t31120 t30896)
(.stop 159 t31120 t30897))
(.stop 255 t31120 t30893)))
(.right true 315937500000000000000000000
(.stop 95 t31121 t30878)
(.right false 270703125000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t31121 t30896)
(.stop 191 t31121 t30897))
(.stop 319 t31121 t30893))))
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31114 t30878)
(.left true 326440429687500000000000000
(.stop 159 t31137 t30879)
(.stop 127 t31138 t30879)))
(.right true 315937500000000000000000000
(.stop 95 t31115 t30878)
(.left true 326440429687500000000000000
(.stop 159 t31135 t30879)
(.stop 127 t31136 t30879))))))
(.right true 298750000000000000000000000
(.stop 95 t31109 t30875)
(.left true 303417968750000000000000000
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31120 t30876)
(.right false 296484375000000000000000000
(.stop 191 t31120 t30894)
(.stop 159 t31120 t30895)))
(.right true 315937500000000000000000000
(.stop 95 t31121 t30876)
(.right false 296484375000000000000000000
(.stop 191 t31121 t30894)
(.stop 159 t31121 t30895))))
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31114 t30876)
(.stop 191 t31114 t30877))
(.right true 315937500000000000000000000
(.stop 95 t31115 t30876)
(.stop 191 t31115 t30877))))))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t31124 t30769)
(.stop 95 t31125 t30769))
(.left true 400112304687500000000000000
(.right false 232031250000000000000000000
(.stop 127 t31122 t30807)
(.stop 127 t31122 t30809))
(.stop 95 t31123 t30769)))
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t31124 t30770)
(.stop 95 t31125 t30770))
(.left true 400112304687500000000000000
(.right false 283593750000000000000000000
(.stop 127 t31122 t30813)
(.stop 127 t31122 t30814))
(.stop 127 t31123 t30770))))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31021 t30769)
(.stop 95 t31022 t30769))
(.left false 937500000000000000000000000
(.stop 95 t31021 t30770)
(.stop 95 t31022 t30770))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31102 t30818)
(.right false 335156250000000000000000000
(.left true 303417968750000000000000000
(.left false 781250000000000000000000000
(.stop 159 t31130 t30820)
(.stop 159 t31131 t30820))
(.stop 191 t31105 t30820))
(.left true 303417968750000000000000000
(.stop 255 t31104 t30821)
(.stop 191 t31105 t30821))))
(.right true 298750000000000000000000000
(.stop 95 t31103 t30818)
(.right false 335156250000000000000000000
(.left true 303417968750000000000000000
(.left false 843750000000000000000000000
(.stop 191 t31126 t30820)
(.stop 319 t31127 t30820))
(.left false 843750000000000000000000000
(.stop 159 t31128 t30820)
(.stop 191 t31129 t30820)))
(.left true 303417968750000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31106 t30904)
(.stop 191 t31106 t30905))
(.stop 255 t31107 t30821)))))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31102 t30822)
(.left true 303417968750000000000000000
(.right false 386718750000000000000000000
(.stop 191 t31104 t30824)
(.stop 159 t31104 t30825))
(.right false 386718750000000000000000000
(.stop 159 t31105 t30824)
(.stop 159 t31105 t30825))))
(.right true 298750000000000000000000000
(.stop 95 t31103 t30822)
(.right false 386718750000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t31106 t30824)
(.stop 191 t31107 t30824))
(.left true 303417968750000000000000000
(.stop 159 t31106 t30825)
(.stop 159 t31107 t30825))))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t31014 t30771)
(.left true 400112304687500000000000000
(.stop 127 t31133 t30771)
(.stop 95 t31134 t30771)))
(.left false 812500000000000000000000000
(.stop 159 t31014 t30772)
(.stop 159 t31015 t30772)))
(.left false 812500000000000000000000000
(.stop 127 t31016 t30764)
(.right false 360937500000000000000000000
(.stop 95 t31017 t30771)
(.stop 95 t31017 t30772)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31108 t30818)
(.right false 335156250000000000000000000
(.left true 303417968750000000000000000
(.left false 906250000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31118 t30902)
(.stop 191 t31118 t30903))
(.right true 315937500000000000000000000
(.stop 95 t31119 t30902)
(.stop 191 t31119 t30903)))
(.left false 906250000000000000000000000
(.stop 191 t31116 t30820)
(.stop 255 t31117 t30820)))
(.left true 303417968750000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31110 t30904)
(.stop 191 t31110 t30905))
(.stop 319 t31111 t30821))))
(.right true 298750000000000000000000000
(.stop 95 t31109 t30818)
(.right false 335156250000000000000000000
(.left true 303417968750000000000000000
(.left false 968750000000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31120 t30902)
(.stop 191 t31120 t30903))
(.right true 315937500000000000000000000
(.stop 95 t31121 t30902)
(.stop 191 t31121 t30903)))
(.left false 968750000000000000000000000
(.stop 255 t31114 t30820)
(.stop 255 t31115 t30820)))
(.left true 303417968750000000000000000
(.right true 315937500000000000000000000
(.stop 95 t31112 t30904)
(.stop 255 t31112 t30905))
(.left false 968750000000000000000000000
(.stop 191 t31114 t30821)
(.stop 191 t31115 t30821))))))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31108 t30822)
(.right false 386718750000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t31110 t30824)
(.stop 191 t31111 t30824))
(.stop 359 t31108 t30825)))
(.right true 298750000000000000000000000
(.stop 95 t31109 t30822)
(.right false 386718750000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t31112 t30824)
(.stop 191 t31113 t30824))
(.stop 255 t31109 t30825)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t31124 t30771)
(.stop 127 t31125 t30771))
(.left true 400112304687500000000000000
(.stop 191 t31122 t30771)
(.stop 127 t31123 t30771)))
(.left false 937500000000000000000000000
(.stop 191 t31019 t30772)
(.stop 191 t31020 t30772)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t31021 t30771)
(.stop 95 t31021 t30772))
(.right false 360937500000000000000000000
(.stop 95 t31022 t30771)
(.stop 95 t31022 t30772))))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t31026 t30765)
(.stop 95 t31026 t30766))
(.stop 63 t31029 t30762))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t31027 t30763)
(.stop 63 t31028 t30763))
(.stop 63 t31029 t30763))
(.left true 745449218750000000000000000
(.stop 127 t31026 t30764)
(.stop 63 t31029 t30764))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t31030 t30765)
(.stop 63 t31031 t30765))
(.left false 937500000000000000000000000
(.stop 63 t31030 t30766)
(.stop 95 t31031 t30766)))
(.left false 937500000000000000000000000
(.stop 63 t31032 t30762)
(.stop 63 t31033 t30762)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30763)
(.stop 95 t31031 t30763))
(.stop 95 t31049 t30763))
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30764)
(.stop 95 t31031 t30764))
(.stop 95 t31049 t30764)))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t31034 t30762)
(.stop 31 t31035 t30762))
(.left true 1187480468750000000000000000
(.stop 47 t31034 t31069)
(.stop 31 t31035 t31069)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t31036 t30762)
(.stop 31 t31037 t30762))
(.left true 1187480468750000000000000000
(.stop 63 t31036 t31069)
(.stop 31 t31037 t31069))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31102 t30912)
(.left true 303417968750000000000000000
(.stop 191 t31104 t30913)
(.stop 159 t31105 t30913)))
(.right true 298750000000000000000000000
(.stop 95 t31103 t30912)
(.left true 303417968750000000000000000
(.stop 191 t31106 t30913)
(.stop 191 t31107 t30913))))
(.left false 812500000000000000000000000
(.stop 255 t31102 t30784)
(.stop 255 t31103 t30784)))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t31014 t30783)
(.stop 127 t31015 t30783))
(.left false 812500000000000000000000000
(.stop 127 t31014 t30784)
(.stop 127 t31015 t30784)))
(.left false 812500000000000000000000000
(.stop 127 t31016 t30775)
(.stop 127 t31017 t30775))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t31102 t30785)
(.stop 159 t31103 t30785))
(.stop 191 t31011 t30786))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t31014 t30778)
(.stop 159 t31015 t30778))
(.left false 812500000000000000000000000
(.stop 127 t31016 t30778)
(.stop 127 t31017 t30778)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t31108 t30912)
(.left true 303417968750000000000000000
(.stop 191 t31110 t30913)
(.stop 191 t31111 t30913)))
(.right true 298750000000000000000000000
(.stop 95 t31109 t30912)
(.left true 303417968750000000000000000
(.stop 191 t31112 t30913)
(.stop 191 t31113 t30913))))
(.left false 937500000000000000000000000
(.stop 255 t31108 t30784)
(.stop 191 t31109 t30784)))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t31019 t30783)
(.stop 159 t31020 t30783))
(.left false 937500000000000000000000000
(.stop 127 t31019 t30784)
(.stop 127 t31020 t30784)))
(.left false 937500000000000000000000000
(.stop 127 t31021 t30775)
(.stop 127 t31022 t30775))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t31108 t30785)
(.stop 159 t31109 t30785))
(.stop 159 t31018 t30786))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t31019 t30778)
(.stop 159 t31020 t30778))
(.left false 937500000000000000000000000
(.stop 127 t31021 t30778)
(.stop 127 t31022 t30778))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 255 t31011 t30789)
(.stop 159 t31011 t30791))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 191 t31012 t30789)
(.stop 159 t31013 t30789))
(.left true 450761718750000000000000000
(.stop 159 t31012 t30791)
(.stop 159 t31013 t30791))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 191 t31018 t30789)
(.stop 127 t31018 t30791))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t31025 t30789)
(.stop 127 t31040 t30789))
(.left true 450761718750000000000000000
(.stop 127 t31025 t30791)
(.stop 127 t31040 t30791))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 127 t31026 t30775)
(.stop 127 t31026 t30778))
(.right false 515625000000000000000000000
(.stop 63 t31029 t30775)
(.stop 63 t31029 t30778)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t31030 t30775)
(.stop 95 t31031 t30775))
(.stop 127 t31050 t30778))
(.right false 515625000000000000000000000
(.stop 95 t31049 t30775)
(.stop 95 t31049 t30778))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t31026 t30789)
(.stop 159 t31026 t30791))
(.right false 721875000000000000000000000
(.stop 63 t31029 t30789)
(.stop 95 t31029 t30791)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t31050 t30789)
(.stop 127 t31050 t30791))
(.right false 721875000000000000000000000
(.stop 95 t31049 t30789)
(.stop 95 t31049 t30791)))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t31034 t31081)
(.stop 31 t31035 t31081))
(.left true 1187480468750000000000000000
(.stop 47 t31034 t31082)
(.stop 31 t31035 t31082)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t31036 t31081)
(.stop 47 t31037 t31081))
(.left true 1187480468750000000000000000
(.stop 63 t31036 t31082)
(.stop 47 t31037 t31082))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t31051 t31070)
(.stop 23 t31052 t31070))
(.left false 625000000000000000000000000
(.stop 31 t31051 t31085)
(.stop 31 t31052 t31085)))
(.right false 412500000000000000000000000
(.stop 31 t31139 t31070)
(.stop 31 t31139 t31085)))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t31055 t31088)
(.stop 23 t31056 t31088))
(.left false 625000000000000000000000000
(.stop 15 t31057 t31088)
(.stop 15 t31058 t31088))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t31059 t31070)
(.right false 618750000000000000000000000
(.stop 31 t31059 t31081)
(.stop 31 t31059 t31082)))
(.right false 412500000000000000000000000
(.stop 23 t31060 t31070)
(.stop 23 t31060 t31085)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t31061 t31070)
(.stop 23 t31062 t31070))
(.right false 618750000000000000000000000
(.stop 31 t31140 t31081)
(.stop 31 t31140 t31082)))
(.right false 412500000000000000000000000
(.stop 23 t31063 t31070)
(.stop 23 t31063 t31085))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t31064 t31088)
(.stop 23 t31065 t31088))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t31066 t31070)
(.stop 15 t31066 t31085))
(.left true 4429042968750000000000000000
(.stop 15 t31067 t31088)
(.stop 15 t31068 t31088))))))))

theorem tree00_ok : Route.test 92 359 61013501549030 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R059
