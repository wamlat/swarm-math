import Subthree.CheckedTree
import Subthree.Sides.Part331
import Subthree.Sides.Part332
import Subthree.Sides.Part333
import Subthree.Sides.Part334
import Subthree.Sides.Part335
import Subthree.Sides.Part336
import Subthree.Sides.Part337
import Subthree.Sides.Part338
import Subthree.Sides.Part339

/-! All 3354 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R053
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,9,4,-9,82151156,57808740237742⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨180,92,0,90⟩
def gy : Grid := ⟨80,92,0,0⟩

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

def t26671 : Card gx false := ⟨Group331.side26671,Group331.side26671_sound⟩
def t26672 : Card gy true := ⟨Group331.side26672,Group331.side26672_sound⟩
def t26673 : Card gy true := ⟨Group331.side26673,Group331.side26673_sound⟩
def t26674 : Card gx false := ⟨Group331.side26674,Group331.side26674_sound⟩
def t26675 : Card gx false := ⟨Group331.side26675,Group331.side26675_sound⟩
def t26676 : Card gx false := ⟨Group331.side26676,Group331.side26676_sound⟩
def t26677 : Card gy true := ⟨Group331.side26677,Group331.side26677_sound⟩
def t26678 : Card gy true := ⟨Group331.side26678,Group331.side26678_sound⟩
def t26679 : Card gy true := ⟨Group331.side26679,Group331.side26679_sound⟩
def t26680 : Card gy true := ⟨Group331.side26680,Group331.side26680_sound⟩
def t26681 : Card gy true := ⟨Group331.side26681,Group331.side26681_sound⟩
def t26682 : Card gx false := ⟨Group331.side26682,Group331.side26682_sound⟩
def t26683 : Card gx false := ⟨Group331.side26683,Group331.side26683_sound⟩
def t26684 : Card gx false := ⟨Group331.side26684,Group331.side26684_sound⟩
def t26685 : Card gy true := ⟨Group331.side26685,Group331.side26685_sound⟩
def t26686 : Card gx false := ⟨Group331.side26686,Group331.side26686_sound⟩
def t26687 : Card gy true := ⟨Group331.side26687,Group331.side26687_sound⟩
def t26688 : Card gx false := ⟨Group331.side26688,Group331.side26688_sound⟩
def t26689 : Card gx false := ⟨Group331.side26689,Group331.side26689_sound⟩
def t26690 : Card gx false := ⟨Group331.side26690,Group331.side26690_sound⟩
def t26691 : Card gx false := ⟨Group331.side26691,Group331.side26691_sound⟩
def t26692 : Card gy true := ⟨Group331.side26692,Group331.side26692_sound⟩
def t26693 : Card gy true := ⟨Group331.side26693,Group331.side26693_sound⟩
def t26694 : Card gx false := ⟨Group331.side26694,Group331.side26694_sound⟩
def t26695 : Card gx false := ⟨Group331.side26695,Group331.side26695_sound⟩
def t26696 : Card gx false := ⟨Group331.side26696,Group331.side26696_sound⟩
def t26697 : Card gx false := ⟨Group331.side26697,Group331.side26697_sound⟩
def t26698 : Card gx false := ⟨Group331.side26698,Group331.side26698_sound⟩
def t26699 : Card gy true := ⟨Group331.side26699,Group331.side26699_sound⟩
def t26700 : Card gx false := ⟨Group331.side26700,Group331.side26700_sound⟩
def t26701 : Card gy true := ⟨Group331.side26701,Group331.side26701_sound⟩
def t26702 : Card gx false := ⟨Group331.side26702,Group331.side26702_sound⟩
def t26703 : Card gx false := ⟨Group331.side26703,Group331.side26703_sound⟩
def t26704 : Card gy true := ⟨Group331.side26704,Group331.side26704_sound⟩
def t26705 : Card gy true := ⟨Group331.side26705,Group331.side26705_sound⟩
def t26706 : Card gy true := ⟨Group331.side26706,Group331.side26706_sound⟩
def t26707 : Card gy true := ⟨Group331.side26707,Group331.side26707_sound⟩
def t26708 : Card gy true := ⟨Group331.side26708,Group331.side26708_sound⟩
def t26709 : Card gy true := ⟨Group331.side26709,Group331.side26709_sound⟩
def t26710 : Card gx false := ⟨Group331.side26710,Group331.side26710_sound⟩
def t26711 : Card gy true := ⟨Group331.side26711,Group331.side26711_sound⟩
def t26712 : Card gx false := ⟨Group331.side26712,Group331.side26712_sound⟩
def t26713 : Card gx false := ⟨Group331.side26713,Group331.side26713_sound⟩
def t26714 : Card gx false := ⟨Group331.side26714,Group331.side26714_sound⟩
def t26715 : Card gy true := ⟨Group331.side26715,Group331.side26715_sound⟩
def t26716 : Card gy true := ⟨Group331.side26716,Group331.side26716_sound⟩
def t26717 : Card gx false := ⟨Group331.side26717,Group331.side26717_sound⟩
def t26718 : Card gx false := ⟨Group331.side26718,Group331.side26718_sound⟩
def t26719 : Card gx false := ⟨Group331.side26719,Group331.side26719_sound⟩
def t26720 : Card gx false := ⟨Group331.side26720,Group331.side26720_sound⟩
def t26721 : Card gx false := ⟨Group331.side26721,Group331.side26721_sound⟩
def t26722 : Card gx false := ⟨Group331.side26722,Group331.side26722_sound⟩
def t26723 : Card gx false := ⟨Group331.side26723,Group331.side26723_sound⟩
def t26724 : Card gx false := ⟨Group331.side26724,Group331.side26724_sound⟩
def t26725 : Card gx false := ⟨Group331.side26725,Group331.side26725_sound⟩
def t26726 : Card gx false := ⟨Group331.side26726,Group331.side26726_sound⟩
def t26727 : Card gx false := ⟨Group331.side26727,Group331.side26727_sound⟩
def t26728 : Card gx false := ⟨Group331.side26728,Group331.side26728_sound⟩
def t26729 : Card gy true := ⟨Group331.side26729,Group331.side26729_sound⟩
def t26730 : Card gx false := ⟨Group331.side26730,Group331.side26730_sound⟩
def t26731 : Card gx false := ⟨Group331.side26731,Group331.side26731_sound⟩
def t26732 : Card gx false := ⟨Group331.side26732,Group331.side26732_sound⟩
def t26733 : Card gy true := ⟨Group331.side26733,Group331.side26733_sound⟩
def t26734 : Card gx false := ⟨Group331.side26734,Group331.side26734_sound⟩
def t26735 : Card gx false := ⟨Group331.side26735,Group331.side26735_sound⟩
def t26736 : Card gx false := ⟨Group331.side26736,Group331.side26736_sound⟩
def t26737 : Card gx false := ⟨Group331.side26737,Group331.side26737_sound⟩
def t26738 : Card gx false := ⟨Group331.side26738,Group331.side26738_sound⟩
def t26739 : Card gx false := ⟨Group331.side26739,Group331.side26739_sound⟩
def t26740 : Card gx false := ⟨Group331.side26740,Group331.side26740_sound⟩
def t26741 : Card gx false := ⟨Group331.side26741,Group331.side26741_sound⟩
def t26742 : Card gx false := ⟨Group331.side26742,Group331.side26742_sound⟩
def t26743 : Card gx false := ⟨Group331.side26743,Group331.side26743_sound⟩
def t26744 : Card gx false := ⟨Group331.side26744,Group331.side26744_sound⟩
def t26745 : Card gx false := ⟨Group331.side26745,Group331.side26745_sound⟩
def t26746 : Card gx false := ⟨Group331.side26746,Group331.side26746_sound⟩
def t26747 : Card gx false := ⟨Group331.side26747,Group331.side26747_sound⟩
def t26748 : Card gx false := ⟨Group331.side26748,Group331.side26748_sound⟩
def t26749 : Card gx false := ⟨Group331.side26749,Group331.side26749_sound⟩
def t26750 : Card gx false := ⟨Group331.side26750,Group331.side26750_sound⟩
def t26751 : Card gx false := ⟨Group331.side26751,Group331.side26751_sound⟩
def t26752 : Card gx false := ⟨Group331.side26752,Group331.side26752_sound⟩
def t26753 : Card gx false := ⟨Group331.side26753,Group331.side26753_sound⟩
def t26754 : Card gx false := ⟨Group331.side26754,Group331.side26754_sound⟩
def t26755 : Card gx false := ⟨Group331.side26755,Group331.side26755_sound⟩
def t26756 : Card gx false := ⟨Group331.side26756,Group331.side26756_sound⟩
def t26757 : Card gx false := ⟨Group331.side26757,Group331.side26757_sound⟩
def t26758 : Card gx false := ⟨Group331.side26758,Group331.side26758_sound⟩
def t26759 : Card gx false := ⟨Group331.side26759,Group331.side26759_sound⟩
def t26760 : Card gx false := ⟨Group331.side26760,Group331.side26760_sound⟩
def t26761 : Card gx false := ⟨Group331.side26761,Group331.side26761_sound⟩
def t26762 : Card gx false := ⟨Group331.side26762,Group331.side26762_sound⟩
def t26763 : Card gx false := ⟨Group331.side26763,Group331.side26763_sound⟩
def t26764 : Card gx false := ⟨Group331.side26764,Group331.side26764_sound⟩
def t26765 : Card gx false := ⟨Group331.side26765,Group331.side26765_sound⟩
def t26766 : Card gx false := ⟨Group331.side26766,Group331.side26766_sound⟩
def t26767 : Card gx false := ⟨Group331.side26767,Group331.side26767_sound⟩
def t26768 : Card gx false := ⟨Group331.side26768,Group331.side26768_sound⟩
def t26769 : Card gx false := ⟨Group331.side26769,Group331.side26769_sound⟩
def t26770 : Card gy true := ⟨Group331.side26770,Group331.side26770_sound⟩
def t26771 : Card gy true := ⟨Group331.side26771,Group331.side26771_sound⟩
def t26772 : Card gx false := ⟨Group331.side26772,Group331.side26772_sound⟩
def t26773 : Card gy true := ⟨Group331.side26773,Group331.side26773_sound⟩
def t26774 : Card gy true := ⟨Group332.side26774,Group332.side26774_sound⟩
def t26775 : Card gx false := ⟨Group332.side26775,Group332.side26775_sound⟩
def t26776 : Card gx false := ⟨Group332.side26776,Group332.side26776_sound⟩
def t26777 : Card gx false := ⟨Group332.side26777,Group332.side26777_sound⟩
def t26778 : Card gx false := ⟨Group332.side26778,Group332.side26778_sound⟩
def t26779 : Card gx false := ⟨Group332.side26779,Group332.side26779_sound⟩
def t26780 : Card gx false := ⟨Group332.side26780,Group332.side26780_sound⟩
def t26781 : Card gy true := ⟨Group332.side26781,Group332.side26781_sound⟩
def t26782 : Card gy true := ⟨Group332.side26782,Group332.side26782_sound⟩
def t26783 : Card gx false := ⟨Group332.side26783,Group332.side26783_sound⟩
def t26784 : Card gy true := ⟨Group332.side26784,Group332.side26784_sound⟩
def t26785 : Card gy true := ⟨Group332.side26785,Group332.side26785_sound⟩
def t26786 : Card gx false := ⟨Group332.side26786,Group332.side26786_sound⟩
def t26787 : Card gx false := ⟨Group332.side26787,Group332.side26787_sound⟩
def t26788 : Card gx false := ⟨Group332.side26788,Group332.side26788_sound⟩
def t26789 : Card gx false := ⟨Group332.side26789,Group332.side26789_sound⟩
def t26790 : Card gx false := ⟨Group332.side26790,Group332.side26790_sound⟩
def t26791 : Card gx false := ⟨Group332.side26791,Group332.side26791_sound⟩
def t26792 : Card gx false := ⟨Group332.side26792,Group332.side26792_sound⟩
def t26793 : Card gx false := ⟨Group332.side26793,Group332.side26793_sound⟩
def t26794 : Card gx false := ⟨Group332.side26794,Group332.side26794_sound⟩
def t26795 : Card gx false := ⟨Group332.side26795,Group332.side26795_sound⟩
def t26796 : Card gx false := ⟨Group332.side26796,Group332.side26796_sound⟩
def t26797 : Card gx false := ⟨Group332.side26797,Group332.side26797_sound⟩
def t26798 : Card gx false := ⟨Group332.side26798,Group332.side26798_sound⟩
def t26799 : Card gx false := ⟨Group332.side26799,Group332.side26799_sound⟩
def t26800 : Card gx false := ⟨Group332.side26800,Group332.side26800_sound⟩
def t26801 : Card gx false := ⟨Group332.side26801,Group332.side26801_sound⟩
def t26802 : Card gx false := ⟨Group332.side26802,Group332.side26802_sound⟩
def t26803 : Card gx false := ⟨Group332.side26803,Group332.side26803_sound⟩
def t26804 : Card gy true := ⟨Group332.side26804,Group332.side26804_sound⟩
def t26805 : Card gx false := ⟨Group332.side26805,Group332.side26805_sound⟩
def t26806 : Card gx false := ⟨Group332.side26806,Group332.side26806_sound⟩
def t26807 : Card gx false := ⟨Group332.side26807,Group332.side26807_sound⟩
def t26808 : Card gx false := ⟨Group332.side26808,Group332.side26808_sound⟩
def t26809 : Card gx false := ⟨Group332.side26809,Group332.side26809_sound⟩
def t26810 : Card gx false := ⟨Group332.side26810,Group332.side26810_sound⟩
def t26811 : Card gx false := ⟨Group332.side26811,Group332.side26811_sound⟩
def t26812 : Card gx false := ⟨Group332.side26812,Group332.side26812_sound⟩
def t26813 : Card gx false := ⟨Group332.side26813,Group332.side26813_sound⟩
def t26814 : Card gx false := ⟨Group332.side26814,Group332.side26814_sound⟩
def t26815 : Card gy true := ⟨Group332.side26815,Group332.side26815_sound⟩
def t26816 : Card gx false := ⟨Group332.side26816,Group332.side26816_sound⟩
def t26817 : Card gx false := ⟨Group332.side26817,Group332.side26817_sound⟩
def t26818 : Card gx false := ⟨Group332.side26818,Group332.side26818_sound⟩
def t26819 : Card gx false := ⟨Group332.side26819,Group332.side26819_sound⟩
def t26820 : Card gx false := ⟨Group332.side26820,Group332.side26820_sound⟩
def t26821 : Card gx false := ⟨Group332.side26821,Group332.side26821_sound⟩
def t26822 : Card gx false := ⟨Group332.side26822,Group332.side26822_sound⟩
def t26823 : Card gx false := ⟨Group332.side26823,Group332.side26823_sound⟩
def t26824 : Card gx false := ⟨Group332.side26824,Group332.side26824_sound⟩
def t26825 : Card gx false := ⟨Group332.side26825,Group332.side26825_sound⟩
def t26826 : Card gx false := ⟨Group332.side26826,Group332.side26826_sound⟩
def t26827 : Card gy true := ⟨Group332.side26827,Group332.side26827_sound⟩
def t26828 : Card gy true := ⟨Group332.side26828,Group332.side26828_sound⟩
def t26829 : Card gx false := ⟨Group332.side26829,Group332.side26829_sound⟩
def t26830 : Card gx false := ⟨Group332.side26830,Group332.side26830_sound⟩
def t26831 : Card gx false := ⟨Group332.side26831,Group332.side26831_sound⟩
def t26832 : Card gx false := ⟨Group332.side26832,Group332.side26832_sound⟩
def t26833 : Card gx false := ⟨Group332.side26833,Group332.side26833_sound⟩
def t26834 : Card gx false := ⟨Group332.side26834,Group332.side26834_sound⟩
def t26835 : Card gx false := ⟨Group332.side26835,Group332.side26835_sound⟩
def t26836 : Card gx false := ⟨Group332.side26836,Group332.side26836_sound⟩
def t26837 : Card gx false := ⟨Group332.side26837,Group332.side26837_sound⟩
def t26838 : Card gx false := ⟨Group332.side26838,Group332.side26838_sound⟩
def t26839 : Card gx false := ⟨Group332.side26839,Group332.side26839_sound⟩
def t26840 : Card gx false := ⟨Group332.side26840,Group332.side26840_sound⟩
def t26841 : Card gx false := ⟨Group332.side26841,Group332.side26841_sound⟩
def t26842 : Card gx false := ⟨Group332.side26842,Group332.side26842_sound⟩
def t26843 : Card gx false := ⟨Group332.side26843,Group332.side26843_sound⟩
def t26844 : Card gx false := ⟨Group332.side26844,Group332.side26844_sound⟩
def t26845 : Card gy true := ⟨Group332.side26845,Group332.side26845_sound⟩
def t26846 : Card gy true := ⟨Group332.side26846,Group332.side26846_sound⟩
def t26847 : Card gx false := ⟨Group332.side26847,Group332.side26847_sound⟩
def t26848 : Card gx false := ⟨Group332.side26848,Group332.side26848_sound⟩
def t26849 : Card gy true := ⟨Group332.side26849,Group332.side26849_sound⟩
def t26850 : Card gy true := ⟨Group332.side26850,Group332.side26850_sound⟩
def t26851 : Card gx false := ⟨Group332.side26851,Group332.side26851_sound⟩
def t26852 : Card gx false := ⟨Group332.side26852,Group332.side26852_sound⟩
def t26853 : Card gx false := ⟨Group332.side26853,Group332.side26853_sound⟩
def t26854 : Card gx false := ⟨Group332.side26854,Group332.side26854_sound⟩
def t26855 : Card gx false := ⟨Group332.side26855,Group332.side26855_sound⟩
def t26856 : Card gx false := ⟨Group332.side26856,Group332.side26856_sound⟩
def t26857 : Card gx false := ⟨Group332.side26857,Group332.side26857_sound⟩
def t26858 : Card gx false := ⟨Group332.side26858,Group332.side26858_sound⟩
def t26859 : Card gx false := ⟨Group332.side26859,Group332.side26859_sound⟩
def t26860 : Card gx false := ⟨Group332.side26860,Group332.side26860_sound⟩
def t26861 : Card gx false := ⟨Group332.side26861,Group332.side26861_sound⟩
def t26862 : Card gx false := ⟨Group332.side26862,Group332.side26862_sound⟩
def t26863 : Card gx false := ⟨Group332.side26863,Group332.side26863_sound⟩
def t26864 : Card gx false := ⟨Group332.side26864,Group332.side26864_sound⟩
def t26865 : Card gx false := ⟨Group332.side26865,Group332.side26865_sound⟩
def t26866 : Card gx false := ⟨Group332.side26866,Group332.side26866_sound⟩
def t26867 : Card gx false := ⟨Group332.side26867,Group332.side26867_sound⟩
def t26868 : Card gx false := ⟨Group332.side26868,Group332.side26868_sound⟩
def t26869 : Card gx false := ⟨Group332.side26869,Group332.side26869_sound⟩
def t26870 : Card gx false := ⟨Group332.side26870,Group332.side26870_sound⟩
def t26871 : Card gy true := ⟨Group332.side26871,Group332.side26871_sound⟩
def t26872 : Card gy true := ⟨Group332.side26872,Group332.side26872_sound⟩
def t26873 : Card gx false := ⟨Group332.side26873,Group332.side26873_sound⟩
def t26874 : Card gx false := ⟨Group332.side26874,Group332.side26874_sound⟩
def t26875 : Card gy true := ⟨Group332.side26875,Group332.side26875_sound⟩
def t26876 : Card gy true := ⟨Group332.side26876,Group332.side26876_sound⟩
def t26877 : Card gx false := ⟨Group332.side26877,Group332.side26877_sound⟩
def t26878 : Card gx false := ⟨Group332.side26878,Group332.side26878_sound⟩
def t26879 : Card gy true := ⟨Group332.side26879,Group332.side26879_sound⟩
def t26880 : Card gy true := ⟨Group332.side26880,Group332.side26880_sound⟩
def t26881 : Card gx false := ⟨Group332.side26881,Group332.side26881_sound⟩
def t26882 : Card gx false := ⟨Group332.side26882,Group332.side26882_sound⟩
def t26883 : Card gx false := ⟨Group332.side26883,Group332.side26883_sound⟩
def t26884 : Card gx false := ⟨Group332.side26884,Group332.side26884_sound⟩
def t26885 : Card gx false := ⟨Group332.side26885,Group332.side26885_sound⟩
def t26886 : Card gx false := ⟨Group332.side26886,Group332.side26886_sound⟩
def t26887 : Card gx false := ⟨Group332.side26887,Group332.side26887_sound⟩
def t26888 : Card gx false := ⟨Group332.side26888,Group332.side26888_sound⟩
def t26889 : Card gx false := ⟨Group332.side26889,Group332.side26889_sound⟩
def t26890 : Card gx false := ⟨Group332.side26890,Group332.side26890_sound⟩
def t26891 : Card gx false := ⟨Group332.side26891,Group332.side26891_sound⟩
def t26892 : Card gx false := ⟨Group332.side26892,Group332.side26892_sound⟩
def t26893 : Card gx false := ⟨Group332.side26893,Group332.side26893_sound⟩
def t26894 : Card gx false := ⟨Group332.side26894,Group332.side26894_sound⟩
def t26895 : Card gx false := ⟨Group332.side26895,Group332.side26895_sound⟩
def t26896 : Card gx false := ⟨Group332.side26896,Group332.side26896_sound⟩
def t26897 : Card gx false := ⟨Group332.side26897,Group332.side26897_sound⟩
def t26898 : Card gx false := ⟨Group332.side26898,Group332.side26898_sound⟩
def t26899 : Card gx false := ⟨Group332.side26899,Group332.side26899_sound⟩
def t26900 : Card gx false := ⟨Group332.side26900,Group332.side26900_sound⟩
def t26901 : Card gx false := ⟨Group332.side26901,Group332.side26901_sound⟩
def t26902 : Card gx false := ⟨Group332.side26902,Group332.side26902_sound⟩
def t26903 : Card gx false := ⟨Group332.side26903,Group332.side26903_sound⟩
def t26904 : Card gx false := ⟨Group332.side26904,Group332.side26904_sound⟩
def t26905 : Card gx false := ⟨Group332.side26905,Group332.side26905_sound⟩
def t26906 : Card gx false := ⟨Group332.side26906,Group332.side26906_sound⟩
def t26907 : Card gx false := ⟨Group332.side26907,Group332.side26907_sound⟩
def t26908 : Card gx false := ⟨Group332.side26908,Group332.side26908_sound⟩
def t26909 : Card gx false := ⟨Group332.side26909,Group332.side26909_sound⟩
def t26910 : Card gx false := ⟨Group332.side26910,Group332.side26910_sound⟩
def t26911 : Card gy true := ⟨Group333.side26911,Group333.side26911_sound⟩
def t26912 : Card gy true := ⟨Group333.side26912,Group333.side26912_sound⟩
def t26913 : Card gx false := ⟨Group333.side26913,Group333.side26913_sound⟩
def t26914 : Card gx false := ⟨Group333.side26914,Group333.side26914_sound⟩
def t26915 : Card gx false := ⟨Group333.side26915,Group333.side26915_sound⟩
def t26916 : Card gx false := ⟨Group333.side26916,Group333.side26916_sound⟩
def t26917 : Card gx false := ⟨Group333.side26917,Group333.side26917_sound⟩
def t26918 : Card gx false := ⟨Group333.side26918,Group333.side26918_sound⟩
def t26919 : Card gx false := ⟨Group333.side26919,Group333.side26919_sound⟩
def t26920 : Card gx false := ⟨Group333.side26920,Group333.side26920_sound⟩
def t26921 : Card gx false := ⟨Group333.side26921,Group333.side26921_sound⟩
def t26922 : Card gx false := ⟨Group333.side26922,Group333.side26922_sound⟩
def t26923 : Card gy true := ⟨Group333.side26923,Group333.side26923_sound⟩
def t26924 : Card gy true := ⟨Group333.side26924,Group333.side26924_sound⟩
def t26925 : Card gx false := ⟨Group333.side26925,Group333.side26925_sound⟩
def t26926 : Card gx false := ⟨Group333.side26926,Group333.side26926_sound⟩
def t26927 : Card gy true := ⟨Group333.side26927,Group333.side26927_sound⟩
def t26928 : Card gy true := ⟨Group333.side26928,Group333.side26928_sound⟩
def t26929 : Card gx false := ⟨Group333.side26929,Group333.side26929_sound⟩
def t26930 : Card gx false := ⟨Group333.side26930,Group333.side26930_sound⟩
def t26931 : Card gy true := ⟨Group333.side26931,Group333.side26931_sound⟩
def t26932 : Card gy true := ⟨Group333.side26932,Group333.side26932_sound⟩
def t26933 : Card gx false := ⟨Group333.side26933,Group333.side26933_sound⟩
def t26934 : Card gx false := ⟨Group333.side26934,Group333.side26934_sound⟩
def t26935 : Card gx false := ⟨Group333.side26935,Group333.side26935_sound⟩
def t26936 : Card gx false := ⟨Group333.side26936,Group333.side26936_sound⟩
def t26937 : Card gx false := ⟨Group333.side26937,Group333.side26937_sound⟩
def t26938 : Card gx false := ⟨Group333.side26938,Group333.side26938_sound⟩
def t26939 : Card gx false := ⟨Group333.side26939,Group333.side26939_sound⟩
def t26940 : Card gx false := ⟨Group333.side26940,Group333.side26940_sound⟩
def t26941 : Card gx false := ⟨Group333.side26941,Group333.side26941_sound⟩
def t26942 : Card gx false := ⟨Group333.side26942,Group333.side26942_sound⟩
def t26943 : Card gx false := ⟨Group333.side26943,Group333.side26943_sound⟩
def t26944 : Card gx false := ⟨Group333.side26944,Group333.side26944_sound⟩
def t26945 : Card gx false := ⟨Group333.side26945,Group333.side26945_sound⟩
def t26946 : Card gy true := ⟨Group333.side26946,Group333.side26946_sound⟩
def t26947 : Card gy true := ⟨Group333.side26947,Group333.side26947_sound⟩
def t26948 : Card gx false := ⟨Group333.side26948,Group333.side26948_sound⟩
def t26949 : Card gx false := ⟨Group333.side26949,Group333.side26949_sound⟩
def t26950 : Card gx false := ⟨Group333.side26950,Group333.side26950_sound⟩
def t26951 : Card gx false := ⟨Group333.side26951,Group333.side26951_sound⟩
def t26952 : Card gx false := ⟨Group333.side26952,Group333.side26952_sound⟩
def t26953 : Card gx false := ⟨Group333.side26953,Group333.side26953_sound⟩
def t26954 : Card gx false := ⟨Group333.side26954,Group333.side26954_sound⟩
def t26955 : Card gx false := ⟨Group333.side26955,Group333.side26955_sound⟩
def t26956 : Card gx false := ⟨Group333.side26956,Group333.side26956_sound⟩
def t26957 : Card gx false := ⟨Group333.side26957,Group333.side26957_sound⟩
def t26958 : Card gx false := ⟨Group333.side26958,Group333.side26958_sound⟩
def t26959 : Card gx false := ⟨Group333.side26959,Group333.side26959_sound⟩
def t26960 : Card gx false := ⟨Group333.side26960,Group333.side26960_sound⟩
def t26961 : Card gx false := ⟨Group333.side26961,Group333.side26961_sound⟩
def t26962 : Card gx false := ⟨Group333.side26962,Group333.side26962_sound⟩
def t26963 : Card gx false := ⟨Group333.side26963,Group333.side26963_sound⟩
def t26964 : Card gx false := ⟨Group333.side26964,Group333.side26964_sound⟩
def t26965 : Card gx false := ⟨Group333.side26965,Group333.side26965_sound⟩
def t26966 : Card gx false := ⟨Group333.side26966,Group333.side26966_sound⟩
def t26967 : Card gx false := ⟨Group333.side26967,Group333.side26967_sound⟩
def t26968 : Card gy true := ⟨Group333.side26968,Group333.side26968_sound⟩
def t26969 : Card gy true := ⟨Group333.side26969,Group333.side26969_sound⟩
def t26970 : Card gy true := ⟨Group333.side26970,Group333.side26970_sound⟩
def t26971 : Card gy true := ⟨Group333.side26971,Group333.side26971_sound⟩
def t26972 : Card gy true := ⟨Group333.side26972,Group333.side26972_sound⟩
def t26973 : Card gy true := ⟨Group333.side26973,Group333.side26973_sound⟩
def t26974 : Card gx false := ⟨Group333.side26974,Group333.side26974_sound⟩
def t26975 : Card gx false := ⟨Group333.side26975,Group333.side26975_sound⟩
def t26976 : Card gy true := ⟨Group333.side26976,Group333.side26976_sound⟩
def t26977 : Card gy true := ⟨Group333.side26977,Group333.side26977_sound⟩
def t26978 : Card gx false := ⟨Group333.side26978,Group333.side26978_sound⟩
def t26979 : Card gx false := ⟨Group333.side26979,Group333.side26979_sound⟩
def t26980 : Card gy true := ⟨Group333.side26980,Group333.side26980_sound⟩
def t26981 : Card gy true := ⟨Group333.side26981,Group333.side26981_sound⟩
def t26982 : Card gx false := ⟨Group333.side26982,Group333.side26982_sound⟩
def t26983 : Card gx false := ⟨Group333.side26983,Group333.side26983_sound⟩
def t26984 : Card gx false := ⟨Group333.side26984,Group333.side26984_sound⟩
def t26985 : Card gx false := ⟨Group333.side26985,Group333.side26985_sound⟩
def t26986 : Card gx false := ⟨Group333.side26986,Group333.side26986_sound⟩
def t26987 : Card gx false := ⟨Group333.side26987,Group333.side26987_sound⟩
def t26988 : Card gx false := ⟨Group333.side26988,Group333.side26988_sound⟩
def t26989 : Card gx false := ⟨Group333.side26989,Group333.side26989_sound⟩
def t26990 : Card gx false := ⟨Group333.side26990,Group333.side26990_sound⟩
def t26991 : Card gx false := ⟨Group333.side26991,Group333.side26991_sound⟩
def t26992 : Card gx false := ⟨Group333.side26992,Group333.side26992_sound⟩
def t26993 : Card gx false := ⟨Group333.side26993,Group333.side26993_sound⟩
def t26994 : Card gx false := ⟨Group333.side26994,Group333.side26994_sound⟩
def t26995 : Card gx false := ⟨Group334.side26995,Group334.side26995_sound⟩
def t26996 : Card gx false := ⟨Group334.side26996,Group334.side26996_sound⟩
def t26997 : Card gx false := ⟨Group334.side26997,Group334.side26997_sound⟩
def t26998 : Card gx false := ⟨Group334.side26998,Group334.side26998_sound⟩
def t26999 : Card gx false := ⟨Group334.side26999,Group334.side26999_sound⟩
def t27000 : Card gx false := ⟨Group334.side27000,Group334.side27000_sound⟩
def t27001 : Card gx false := ⟨Group334.side27001,Group334.side27001_sound⟩
def t27002 : Card gx false := ⟨Group334.side27002,Group334.side27002_sound⟩
def t27003 : Card gx false := ⟨Group334.side27003,Group334.side27003_sound⟩
def t27004 : Card gx false := ⟨Group334.side27004,Group334.side27004_sound⟩
def t27005 : Card gx false := ⟨Group334.side27005,Group334.side27005_sound⟩
def t27006 : Card gx false := ⟨Group334.side27006,Group334.side27006_sound⟩
def t27007 : Card gx false := ⟨Group334.side27007,Group334.side27007_sound⟩
def t27008 : Card gy true := ⟨Group334.side27008,Group334.side27008_sound⟩
def t27009 : Card gy true := ⟨Group334.side27009,Group334.side27009_sound⟩
def t27010 : Card gy true := ⟨Group334.side27010,Group334.side27010_sound⟩
def t27011 : Card gx false := ⟨Group334.side27011,Group334.side27011_sound⟩
def t27012 : Card gy true := ⟨Group334.side27012,Group334.side27012_sound⟩
def t27013 : Card gx false := ⟨Group334.side27013,Group334.side27013_sound⟩
def t27014 : Card gx false := ⟨Group334.side27014,Group334.side27014_sound⟩
def t27015 : Card gy true := ⟨Group334.side27015,Group334.side27015_sound⟩
def t27016 : Card gy true := ⟨Group334.side27016,Group334.side27016_sound⟩
def t27017 : Card gy true := ⟨Group334.side27017,Group334.side27017_sound⟩
def t27018 : Card gy true := ⟨Group334.side27018,Group334.side27018_sound⟩
def t27019 : Card gy true := ⟨Group334.side27019,Group334.side27019_sound⟩
def t27020 : Card gy true := ⟨Group334.side27020,Group334.side27020_sound⟩
def t27021 : Card gy true := ⟨Group334.side27021,Group334.side27021_sound⟩
def t27022 : Card gy true := ⟨Group334.side27022,Group334.side27022_sound⟩
def t27023 : Card gy true := ⟨Group334.side27023,Group334.side27023_sound⟩
def t27024 : Card gy true := ⟨Group334.side27024,Group334.side27024_sound⟩
def t27025 : Card gy true := ⟨Group334.side27025,Group334.side27025_sound⟩
def t27026 : Card gy true := ⟨Group334.side27026,Group334.side27026_sound⟩
def t27027 : Card gx false := ⟨Group334.side27027,Group334.side27027_sound⟩
def t27028 : Card gx false := ⟨Group334.side27028,Group334.side27028_sound⟩
def t27029 : Card gy true := ⟨Group334.side27029,Group334.side27029_sound⟩
def t27030 : Card gy true := ⟨Group334.side27030,Group334.side27030_sound⟩
def t27031 : Card gx false := ⟨Group334.side27031,Group334.side27031_sound⟩
def t27032 : Card gx false := ⟨Group334.side27032,Group334.side27032_sound⟩
def t27033 : Card gx false := ⟨Group334.side27033,Group334.side27033_sound⟩
def t27034 : Card gx false := ⟨Group334.side27034,Group334.side27034_sound⟩
def t27035 : Card gx false := ⟨Group334.side27035,Group334.side27035_sound⟩
def t27036 : Card gx false := ⟨Group334.side27036,Group334.side27036_sound⟩
def t27037 : Card gx false := ⟨Group334.side27037,Group334.side27037_sound⟩
def t27038 : Card gx false := ⟨Group334.side27038,Group334.side27038_sound⟩
def t27039 : Card gx false := ⟨Group334.side27039,Group334.side27039_sound⟩
def t27040 : Card gx false := ⟨Group334.side27040,Group334.side27040_sound⟩
def t27041 : Card gx false := ⟨Group334.side27041,Group334.side27041_sound⟩
def t27042 : Card gx false := ⟨Group334.side27042,Group334.side27042_sound⟩
def t27043 : Card gy true := ⟨Group334.side27043,Group334.side27043_sound⟩
def t27044 : Card gy true := ⟨Group334.side27044,Group334.side27044_sound⟩
def t27045 : Card gy true := ⟨Group334.side27045,Group334.side27045_sound⟩
def t27046 : Card gy true := ⟨Group334.side27046,Group334.side27046_sound⟩
def t27047 : Card gx false := ⟨Group334.side27047,Group334.side27047_sound⟩
def t27048 : Card gx false := ⟨Group334.side27048,Group334.side27048_sound⟩
def t27049 : Card gx false := ⟨Group334.side27049,Group334.side27049_sound⟩
def t27050 : Card gx false := ⟨Group334.side27050,Group334.side27050_sound⟩
def t27051 : Card gx false := ⟨Group334.side27051,Group334.side27051_sound⟩
def t27052 : Card gx false := ⟨Group334.side27052,Group334.side27052_sound⟩
def t27053 : Card gx false := ⟨Group334.side27053,Group334.side27053_sound⟩
def t27054 : Card gx false := ⟨Group334.side27054,Group334.side27054_sound⟩
def t27055 : Card gx false := ⟨Group334.side27055,Group334.side27055_sound⟩
def t27056 : Card gx false := ⟨Group334.side27056,Group334.side27056_sound⟩
def t27057 : Card gx false := ⟨Group334.side27057,Group334.side27057_sound⟩
def t27058 : Card gx false := ⟨Group334.side27058,Group334.side27058_sound⟩
def t27059 : Card gx false := ⟨Group334.side27059,Group334.side27059_sound⟩
def t27060 : Card gx false := ⟨Group334.side27060,Group334.side27060_sound⟩
def t27061 : Card gx false := ⟨Group334.side27061,Group334.side27061_sound⟩
def t27062 : Card gx false := ⟨Group334.side27062,Group334.side27062_sound⟩
def t27063 : Card gx false := ⟨Group334.side27063,Group334.side27063_sound⟩
def t27064 : Card gx false := ⟨Group334.side27064,Group334.side27064_sound⟩
def t27065 : Card gx false := ⟨Group334.side27065,Group334.side27065_sound⟩
def t27066 : Card gx false := ⟨Group334.side27066,Group334.side27066_sound⟩
def t27067 : Card gx false := ⟨Group334.side27067,Group334.side27067_sound⟩
def t27068 : Card gx false := ⟨Group334.side27068,Group334.side27068_sound⟩
def t27069 : Card gx false := ⟨Group334.side27069,Group334.side27069_sound⟩
def t27070 : Card gx false := ⟨Group334.side27070,Group334.side27070_sound⟩
def t27071 : Card gx false := ⟨Group334.side27071,Group334.side27071_sound⟩
def t27072 : Card gy true := ⟨Group334.side27072,Group334.side27072_sound⟩
def t27073 : Card gy true := ⟨Group335.side27073,Group335.side27073_sound⟩
def t27074 : Card gx false := ⟨Group335.side27074,Group335.side27074_sound⟩
def t27075 : Card gx false := ⟨Group335.side27075,Group335.side27075_sound⟩
def t27076 : Card gx false := ⟨Group335.side27076,Group335.side27076_sound⟩
def t27077 : Card gx false := ⟨Group335.side27077,Group335.side27077_sound⟩
def t27078 : Card gx false := ⟨Group335.side27078,Group335.side27078_sound⟩
def t27079 : Card gx false := ⟨Group335.side27079,Group335.side27079_sound⟩
def t27080 : Card gx false := ⟨Group335.side27080,Group335.side27080_sound⟩
def t27081 : Card gx false := ⟨Group335.side27081,Group335.side27081_sound⟩
def t27082 : Card gx false := ⟨Group335.side27082,Group335.side27082_sound⟩
def t27083 : Card gx false := ⟨Group335.side27083,Group335.side27083_sound⟩
def t27084 : Card gx false := ⟨Group335.side27084,Group335.side27084_sound⟩
def t27085 : Card gx false := ⟨Group335.side27085,Group335.side27085_sound⟩
def t27086 : Card gx false := ⟨Group335.side27086,Group335.side27086_sound⟩
def t27087 : Card gx false := ⟨Group335.side27087,Group335.side27087_sound⟩
def t27088 : Card gx false := ⟨Group335.side27088,Group335.side27088_sound⟩
def t27089 : Card gx false := ⟨Group335.side27089,Group335.side27089_sound⟩
def t27090 : Card gx false := ⟨Group335.side27090,Group335.side27090_sound⟩
def t27091 : Card gx false := ⟨Group335.side27091,Group335.side27091_sound⟩
def t27092 : Card gy true := ⟨Group335.side27092,Group335.side27092_sound⟩
def t27093 : Card gy true := ⟨Group335.side27093,Group335.side27093_sound⟩
def t27094 : Card gy true := ⟨Group335.side27094,Group335.side27094_sound⟩
def t27095 : Card gy true := ⟨Group335.side27095,Group335.side27095_sound⟩
def t27096 : Card gx false := ⟨Group335.side27096,Group335.side27096_sound⟩
def t27097 : Card gx false := ⟨Group335.side27097,Group335.side27097_sound⟩
def t27098 : Card gx false := ⟨Group335.side27098,Group335.side27098_sound⟩
def t27099 : Card gx false := ⟨Group335.side27099,Group335.side27099_sound⟩
def t27100 : Card gx false := ⟨Group335.side27100,Group335.side27100_sound⟩
def t27101 : Card gx false := ⟨Group335.side27101,Group335.side27101_sound⟩
def t27102 : Card gx false := ⟨Group335.side27102,Group335.side27102_sound⟩
def t27103 : Card gx false := ⟨Group335.side27103,Group335.side27103_sound⟩
def t27104 : Card gx false := ⟨Group335.side27104,Group335.side27104_sound⟩
def t27105 : Card gx false := ⟨Group335.side27105,Group335.side27105_sound⟩
def t27106 : Card gx false := ⟨Group335.side27106,Group335.side27106_sound⟩
def t27107 : Card gx false := ⟨Group335.side27107,Group335.side27107_sound⟩
def t27108 : Card gx false := ⟨Group335.side27108,Group335.side27108_sound⟩
def t27109 : Card gx false := ⟨Group335.side27109,Group335.side27109_sound⟩
def t27110 : Card gx false := ⟨Group335.side27110,Group335.side27110_sound⟩
def t27111 : Card gx false := ⟨Group335.side27111,Group335.side27111_sound⟩
def t27112 : Card gx false := ⟨Group335.side27112,Group335.side27112_sound⟩
def t27113 : Card gx false := ⟨Group335.side27113,Group335.side27113_sound⟩
def t27114 : Card gx false := ⟨Group335.side27114,Group335.side27114_sound⟩
def t27115 : Card gx false := ⟨Group335.side27115,Group335.side27115_sound⟩
def t27116 : Card gx false := ⟨Group335.side27116,Group335.side27116_sound⟩
def t27117 : Card gx false := ⟨Group335.side27117,Group335.side27117_sound⟩
def t27118 : Card gx false := ⟨Group335.side27118,Group335.side27118_sound⟩
def t27119 : Card gy true := ⟨Group335.side27119,Group335.side27119_sound⟩
def t27120 : Card gy true := ⟨Group335.side27120,Group335.side27120_sound⟩
def t27121 : Card gx false := ⟨Group335.side27121,Group335.side27121_sound⟩
def t27122 : Card gy true := ⟨Group335.side27122,Group335.side27122_sound⟩
def t27123 : Card gy true := ⟨Group335.side27123,Group335.side27123_sound⟩
def t27124 : Card gx false := ⟨Group335.side27124,Group335.side27124_sound⟩
def t27125 : Card gx false := ⟨Group335.side27125,Group335.side27125_sound⟩
def t27126 : Card gx false := ⟨Group335.side27126,Group335.side27126_sound⟩
def t27127 : Card gx false := ⟨Group335.side27127,Group335.side27127_sound⟩
def t27128 : Card gx false := ⟨Group335.side27128,Group335.side27128_sound⟩
def t27129 : Card gy true := ⟨Group335.side27129,Group335.side27129_sound⟩
def t27130 : Card gy true := ⟨Group335.side27130,Group335.side27130_sound⟩
def t27131 : Card gy true := ⟨Group335.side27131,Group335.side27131_sound⟩
def t27132 : Card gy true := ⟨Group335.side27132,Group335.side27132_sound⟩
def t27133 : Card gy true := ⟨Group335.side27133,Group335.side27133_sound⟩
def t27134 : Card gy true := ⟨Group335.side27134,Group335.side27134_sound⟩
def t27135 : Card gx false := ⟨Group335.side27135,Group335.side27135_sound⟩
def t27136 : Card gx false := ⟨Group335.side27136,Group335.side27136_sound⟩
def t27137 : Card gx false := ⟨Group335.side27137,Group335.side27137_sound⟩
def t27138 : Card gx false := ⟨Group335.side27138,Group335.side27138_sound⟩
def t27139 : Card gy true := ⟨Group335.side27139,Group335.side27139_sound⟩
def t27140 : Card gy true := ⟨Group336.side27140,Group336.side27140_sound⟩
def t27141 : Card gy true := ⟨Group336.side27141,Group336.side27141_sound⟩
def t27142 : Card gy true := ⟨Group336.side27142,Group336.side27142_sound⟩
def t27143 : Card gx false := ⟨Group336.side27143,Group336.side27143_sound⟩
def t27144 : Card gx false := ⟨Group336.side27144,Group336.side27144_sound⟩
def t27145 : Card gx false := ⟨Group336.side27145,Group336.side27145_sound⟩
def t27146 : Card gx false := ⟨Group336.side27146,Group336.side27146_sound⟩
def t27147 : Card gy true := ⟨Group336.side27147,Group336.side27147_sound⟩
def t27148 : Card gy true := ⟨Group336.side27148,Group336.side27148_sound⟩
def t27149 : Card gy true := ⟨Group336.side27149,Group336.side27149_sound⟩
def t27150 : Card gy true := ⟨Group336.side27150,Group336.side27150_sound⟩
def t27151 : Card gy true := ⟨Group336.side27151,Group336.side27151_sound⟩
def t27152 : Card gy true := ⟨Group336.side27152,Group336.side27152_sound⟩
def t27153 : Card gy true := ⟨Group336.side27153,Group336.side27153_sound⟩
def t27154 : Card gy true := ⟨Group336.side27154,Group336.side27154_sound⟩
def t27155 : Card gy true := ⟨Group336.side27155,Group336.side27155_sound⟩
def t27156 : Card gy true := ⟨Group336.side27156,Group336.side27156_sound⟩
def t27157 : Card gy true := ⟨Group336.side27157,Group336.side27157_sound⟩
def t27158 : Card gy true := ⟨Group336.side27158,Group336.side27158_sound⟩
def t27159 : Card gy true := ⟨Group336.side27159,Group336.side27159_sound⟩
def t27160 : Card gy true := ⟨Group336.side27160,Group336.side27160_sound⟩
def t27161 : Card gy true := ⟨Group336.side27161,Group336.side27161_sound⟩
def t27162 : Card gy true := ⟨Group336.side27162,Group336.side27162_sound⟩
def t27163 : Card gy true := ⟨Group336.side27163,Group336.side27163_sound⟩
def t27164 : Card gy true := ⟨Group336.side27164,Group336.side27164_sound⟩
def t27165 : Card gy true := ⟨Group336.side27165,Group336.side27165_sound⟩
def t27166 : Card gy true := ⟨Group336.side27166,Group336.side27166_sound⟩
def t27167 : Card gx false := ⟨Group336.side27167,Group336.side27167_sound⟩
def t27168 : Card gx false := ⟨Group336.side27168,Group336.side27168_sound⟩
def t27169 : Card gx false := ⟨Group336.side27169,Group336.side27169_sound⟩
def t27170 : Card gx false := ⟨Group336.side27170,Group336.side27170_sound⟩
def t27171 : Card gy true := ⟨Group336.side27171,Group336.side27171_sound⟩
def t27172 : Card gy true := ⟨Group336.side27172,Group336.side27172_sound⟩
def t27173 : Card gy true := ⟨Group336.side27173,Group336.side27173_sound⟩
def t27174 : Card gy true := ⟨Group336.side27174,Group336.side27174_sound⟩
def t27175 : Card gy true := ⟨Group336.side27175,Group336.side27175_sound⟩
def t27176 : Card gy true := ⟨Group336.side27176,Group336.side27176_sound⟩
def t27177 : Card gy true := ⟨Group336.side27177,Group336.side27177_sound⟩
def t27178 : Card gy true := ⟨Group336.side27178,Group336.side27178_sound⟩
def t27179 : Card gx false := ⟨Group336.side27179,Group336.side27179_sound⟩
def t27180 : Card gx false := ⟨Group336.side27180,Group336.side27180_sound⟩
def t27181 : Card gx false := ⟨Group336.side27181,Group336.side27181_sound⟩
def t27182 : Card gx false := ⟨Group336.side27182,Group336.side27182_sound⟩
def t27183 : Card gx false := ⟨Group336.side27183,Group336.side27183_sound⟩
def t27184 : Card gx false := ⟨Group336.side27184,Group336.side27184_sound⟩
def t27185 : Card gx false := ⟨Group336.side27185,Group336.side27185_sound⟩
def t27186 : Card gx false := ⟨Group336.side27186,Group336.side27186_sound⟩
def t27187 : Card gx false := ⟨Group336.side27187,Group336.side27187_sound⟩
def t27188 : Card gx false := ⟨Group336.side27188,Group336.side27188_sound⟩
def t27189 : Card gx false := ⟨Group336.side27189,Group336.side27189_sound⟩
def t27190 : Card gx false := ⟨Group336.side27190,Group336.side27190_sound⟩
def t27191 : Card gx false := ⟨Group336.side27191,Group336.side27191_sound⟩
def t27192 : Card gx false := ⟨Group336.side27192,Group336.side27192_sound⟩
def t27193 : Card gx false := ⟨Group336.side27193,Group336.side27193_sound⟩
def t27194 : Card gx false := ⟨Group336.side27194,Group336.side27194_sound⟩
def t27195 : Card gx false := ⟨Group336.side27195,Group336.side27195_sound⟩
def t27196 : Card gy true := ⟨Group336.side27196,Group336.side27196_sound⟩
def t27197 : Card gy true := ⟨Group336.side27197,Group336.side27197_sound⟩
def t27198 : Card gy true := ⟨Group336.side27198,Group336.side27198_sound⟩
def t27199 : Card gy true := ⟨Group336.side27199,Group336.side27199_sound⟩
def t27200 : Card gx false := ⟨Group336.side27200,Group336.side27200_sound⟩
def t27201 : Card gx false := ⟨Group336.side27201,Group336.side27201_sound⟩
def t27202 : Card gy true := ⟨Group336.side27202,Group336.side27202_sound⟩
def t27203 : Card gy true := ⟨Group336.side27203,Group336.side27203_sound⟩
def t27204 : Card gy true := ⟨Group336.side27204,Group336.side27204_sound⟩
def t27205 : Card gy true := ⟨Group336.side27205,Group336.side27205_sound⟩
def t27206 : Card gy true := ⟨Group336.side27206,Group336.side27206_sound⟩
def t27207 : Card gy true := ⟨Group336.side27207,Group336.side27207_sound⟩
def t27208 : Card gy true := ⟨Group336.side27208,Group336.side27208_sound⟩
def t27209 : Card gy true := ⟨Group337.side27209,Group337.side27209_sound⟩
def t27210 : Card gx false := ⟨Group337.side27210,Group337.side27210_sound⟩
def t27211 : Card gx false := ⟨Group337.side27211,Group337.side27211_sound⟩
def t27212 : Card gx false := ⟨Group337.side27212,Group337.side27212_sound⟩
def t27213 : Card gx false := ⟨Group337.side27213,Group337.side27213_sound⟩
def t27214 : Card gx false := ⟨Group337.side27214,Group337.side27214_sound⟩
def t27215 : Card gx false := ⟨Group337.side27215,Group337.side27215_sound⟩
def t27216 : Card gx false := ⟨Group337.side27216,Group337.side27216_sound⟩
def t27217 : Card gx false := ⟨Group337.side27217,Group337.side27217_sound⟩
def t27218 : Card gy true := ⟨Group337.side27218,Group337.side27218_sound⟩
def t27219 : Card gy true := ⟨Group337.side27219,Group337.side27219_sound⟩
def t27220 : Card gy true := ⟨Group337.side27220,Group337.side27220_sound⟩
def t27221 : Card gy true := ⟨Group337.side27221,Group337.side27221_sound⟩
def t27222 : Card gy true := ⟨Group337.side27222,Group337.side27222_sound⟩
def t27223 : Card gy true := ⟨Group337.side27223,Group337.side27223_sound⟩
def t27224 : Card gy true := ⟨Group337.side27224,Group337.side27224_sound⟩
def t27225 : Card gy true := ⟨Group337.side27225,Group337.side27225_sound⟩
def t27226 : Card gy true := ⟨Group337.side27226,Group337.side27226_sound⟩
def t27227 : Card gy true := ⟨Group337.side27227,Group337.side27227_sound⟩
def t27228 : Card gy true := ⟨Group337.side27228,Group337.side27228_sound⟩
def t27229 : Card gy true := ⟨Group337.side27229,Group337.side27229_sound⟩
def t27230 : Card gy true := ⟨Group337.side27230,Group337.side27230_sound⟩
def t27231 : Card gy true := ⟨Group337.side27231,Group337.side27231_sound⟩
def t27232 : Card gy true := ⟨Group337.side27232,Group337.side27232_sound⟩
def t27233 : Card gy true := ⟨Group337.side27233,Group337.side27233_sound⟩
def t27234 : Card gx false := ⟨Group337.side27234,Group337.side27234_sound⟩
def t27235 : Card gx false := ⟨Group337.side27235,Group337.side27235_sound⟩
def t27236 : Card gx false := ⟨Group337.side27236,Group337.side27236_sound⟩
def t27237 : Card gx false := ⟨Group337.side27237,Group337.side27237_sound⟩
def t27238 : Card gx false := ⟨Group337.side27238,Group337.side27238_sound⟩
def t27239 : Card gx false := ⟨Group337.side27239,Group337.side27239_sound⟩
def t27240 : Card gx false := ⟨Group337.side27240,Group337.side27240_sound⟩
def t27241 : Card gx false := ⟨Group337.side27241,Group337.side27241_sound⟩
def t27242 : Card gx false := ⟨Group337.side27242,Group337.side27242_sound⟩
def t27243 : Card gx false := ⟨Group337.side27243,Group337.side27243_sound⟩
def t27244 : Card gx false := ⟨Group337.side27244,Group337.side27244_sound⟩
def t27245 : Card gx false := ⟨Group337.side27245,Group337.side27245_sound⟩
def t27246 : Card gx false := ⟨Group337.side27246,Group337.side27246_sound⟩
def t27247 : Card gx false := ⟨Group337.side27247,Group337.side27247_sound⟩
def t27248 : Card gx false := ⟨Group337.side27248,Group337.side27248_sound⟩
def t27249 : Card gx false := ⟨Group337.side27249,Group337.side27249_sound⟩
def t27250 : Card gx false := ⟨Group337.side27250,Group337.side27250_sound⟩
def t27251 : Card gx false := ⟨Group337.side27251,Group337.side27251_sound⟩
def t27252 : Card gx false := ⟨Group337.side27252,Group337.side27252_sound⟩
def t27253 : Card gx false := ⟨Group337.side27253,Group337.side27253_sound⟩
def t27254 : Card gx false := ⟨Group337.side27254,Group337.side27254_sound⟩
def t27255 : Card gx false := ⟨Group337.side27255,Group337.side27255_sound⟩
def t27256 : Card gx false := ⟨Group337.side27256,Group337.side27256_sound⟩
def t27257 : Card gx false := ⟨Group337.side27257,Group337.side27257_sound⟩
def t27258 : Card gx false := ⟨Group337.side27258,Group337.side27258_sound⟩
def t27259 : Card gx false := ⟨Group337.side27259,Group337.side27259_sound⟩
def t27260 : Card gx false := ⟨Group337.side27260,Group337.side27260_sound⟩
def t27261 : Card gx false := ⟨Group337.side27261,Group337.side27261_sound⟩
def t27262 : Card gx false := ⟨Group337.side27262,Group337.side27262_sound⟩
def t27263 : Card gx false := ⟨Group337.side27263,Group337.side27263_sound⟩
def t27264 : Card gx false := ⟨Group337.side27264,Group337.side27264_sound⟩
def t27265 : Card gx false := ⟨Group337.side27265,Group337.side27265_sound⟩
def t27266 : Card gx false := ⟨Group337.side27266,Group337.side27266_sound⟩
def t27267 : Card gx false := ⟨Group337.side27267,Group337.side27267_sound⟩
def t27268 : Card gx false := ⟨Group337.side27268,Group337.side27268_sound⟩
def t27269 : Card gx false := ⟨Group337.side27269,Group337.side27269_sound⟩
def t27270 : Card gx false := ⟨Group337.side27270,Group337.side27270_sound⟩
def t27271 : Card gx false := ⟨Group337.side27271,Group337.side27271_sound⟩
def t27272 : Card gx false := ⟨Group337.side27272,Group337.side27272_sound⟩
def t27273 : Card gx false := ⟨Group337.side27273,Group337.side27273_sound⟩
def t27274 : Card gx false := ⟨Group337.side27274,Group337.side27274_sound⟩
def t27275 : Card gx false := ⟨Group337.side27275,Group337.side27275_sound⟩
def t27276 : Card gx false := ⟨Group337.side27276,Group337.side27276_sound⟩
def t27277 : Card gx false := ⟨Group337.side27277,Group337.side27277_sound⟩
def t27278 : Card gx false := ⟨Group337.side27278,Group337.side27278_sound⟩
def t27279 : Card gx false := ⟨Group337.side27279,Group337.side27279_sound⟩
def t27280 : Card gx false := ⟨Group337.side27280,Group337.side27280_sound⟩
def t27281 : Card gx false := ⟨Group337.side27281,Group337.side27281_sound⟩
def t27282 : Card gx false := ⟨Group337.side27282,Group337.side27282_sound⟩
def t27283 : Card gx false := ⟨Group337.side27283,Group337.side27283_sound⟩
def t27284 : Card gx false := ⟨Group337.side27284,Group337.side27284_sound⟩
def t27285 : Card gx false := ⟨Group337.side27285,Group337.side27285_sound⟩
def t27286 : Card gx false := ⟨Group337.side27286,Group337.side27286_sound⟩
def t27287 : Card gx false := ⟨Group337.side27287,Group337.side27287_sound⟩
def t27288 : Card gx false := ⟨Group337.side27288,Group337.side27288_sound⟩
def t27289 : Card gx false := ⟨Group337.side27289,Group337.side27289_sound⟩
def t27290 : Card gx false := ⟨Group337.side27290,Group337.side27290_sound⟩
def t27291 : Card gx false := ⟨Group337.side27291,Group337.side27291_sound⟩
def t27292 : Card gx false := ⟨Group337.side27292,Group337.side27292_sound⟩
def t27293 : Card gx false := ⟨Group337.side27293,Group337.side27293_sound⟩
def t27294 : Card gx false := ⟨Group337.side27294,Group337.side27294_sound⟩
def t27295 : Card gx false := ⟨Group337.side27295,Group337.side27295_sound⟩
def t27296 : Card gx false := ⟨Group337.side27296,Group337.side27296_sound⟩
def t27297 : Card gx false := ⟨Group337.side27297,Group337.side27297_sound⟩
def t27298 : Card gx false := ⟨Group337.side27298,Group337.side27298_sound⟩
def t27299 : Card gx false := ⟨Group337.side27299,Group337.side27299_sound⟩
def t27300 : Card gx false := ⟨Group337.side27300,Group337.side27300_sound⟩
def t27301 : Card gx false := ⟨Group337.side27301,Group337.side27301_sound⟩
def t27302 : Card gx false := ⟨Group337.side27302,Group337.side27302_sound⟩
def t27303 : Card gx false := ⟨Group337.side27303,Group337.side27303_sound⟩
def t27304 : Card gx false := ⟨Group337.side27304,Group337.side27304_sound⟩
def t27305 : Card gx false := ⟨Group337.side27305,Group337.side27305_sound⟩
def t27306 : Card gx false := ⟨Group337.side27306,Group337.side27306_sound⟩
def t27307 : Card gx false := ⟨Group337.side27307,Group337.side27307_sound⟩
def t27308 : Card gx false := ⟨Group337.side27308,Group337.side27308_sound⟩
def t27309 : Card gx false := ⟨Group337.side27309,Group337.side27309_sound⟩
def t27310 : Card gx false := ⟨Group337.side27310,Group337.side27310_sound⟩
def t27311 : Card gx false := ⟨Group337.side27311,Group337.side27311_sound⟩
def t27312 : Card gy true := ⟨Group337.side27312,Group337.side27312_sound⟩
def t27313 : Card gx false := ⟨Group337.side27313,Group337.side27313_sound⟩
def t27314 : Card gx false := ⟨Group337.side27314,Group337.side27314_sound⟩
def t27315 : Card gy true := ⟨Group337.side27315,Group337.side27315_sound⟩
def t27316 : Card gx false := ⟨Group337.side27316,Group337.side27316_sound⟩
def t27317 : Card gx false := ⟨Group337.side27317,Group337.side27317_sound⟩
def t27318 : Card gx false := ⟨Group337.side27318,Group337.side27318_sound⟩
def t27319 : Card gx false := ⟨Group337.side27319,Group337.side27319_sound⟩
def t27320 : Card gx false := ⟨Group337.side27320,Group337.side27320_sound⟩
def t27321 : Card gx false := ⟨Group337.side27321,Group337.side27321_sound⟩
def t27322 : Card gy true := ⟨Group337.side27322,Group337.side27322_sound⟩
def t27323 : Card gy true := ⟨Group337.side27323,Group337.side27323_sound⟩
def t27324 : Card gy true := ⟨Group337.side27324,Group337.side27324_sound⟩
def t27325 : Card gy true := ⟨Group337.side27325,Group337.side27325_sound⟩
def t27326 : Card gx false := ⟨Group337.side27326,Group337.side27326_sound⟩
def t27327 : Card gx false := ⟨Group337.side27327,Group337.side27327_sound⟩
def t27328 : Card gx false := ⟨Group337.side27328,Group337.side27328_sound⟩
def t27329 : Card gx false := ⟨Group337.side27329,Group337.side27329_sound⟩
def t27330 : Card gx false := ⟨Group337.side27330,Group337.side27330_sound⟩
def t27331 : Card gx false := ⟨Group337.side27331,Group337.side27331_sound⟩
def t27332 : Card gx false := ⟨Group337.side27332,Group337.side27332_sound⟩
def t27333 : Card gx false := ⟨Group337.side27333,Group337.side27333_sound⟩
def t27334 : Card gy true := ⟨Group338.side27334,Group338.side27334_sound⟩
def t27335 : Card gy true := ⟨Group338.side27335,Group338.side27335_sound⟩
def t27336 : Card gx false := ⟨Group338.side27336,Group338.side27336_sound⟩
def t27337 : Card gy true := ⟨Group338.side27337,Group338.side27337_sound⟩
def t27338 : Card gy true := ⟨Group338.side27338,Group338.side27338_sound⟩
def t27339 : Card gy true := ⟨Group338.side27339,Group338.side27339_sound⟩
def t27340 : Card gy true := ⟨Group338.side27340,Group338.side27340_sound⟩
def t27341 : Card gy true := ⟨Group338.side27341,Group338.side27341_sound⟩
def t27342 : Card gy true := ⟨Group338.side27342,Group338.side27342_sound⟩
def t27343 : Card gy true := ⟨Group338.side27343,Group338.side27343_sound⟩
def t27344 : Card gy true := ⟨Group338.side27344,Group338.side27344_sound⟩
def t27345 : Card gy true := ⟨Group338.side27345,Group338.side27345_sound⟩
def t27346 : Card gy true := ⟨Group338.side27346,Group338.side27346_sound⟩
def t27347 : Card gy true := ⟨Group338.side27347,Group338.side27347_sound⟩
def t27348 : Card gy true := ⟨Group338.side27348,Group338.side27348_sound⟩
def t27349 : Card gy true := ⟨Group338.side27349,Group338.side27349_sound⟩
def t27350 : Card gy true := ⟨Group338.side27350,Group338.side27350_sound⟩
def t27351 : Card gy true := ⟨Group338.side27351,Group338.side27351_sound⟩
def t27352 : Card gy true := ⟨Group338.side27352,Group338.side27352_sound⟩
def t27353 : Card gy true := ⟨Group338.side27353,Group338.side27353_sound⟩
def t27354 : Card gy true := ⟨Group338.side27354,Group338.side27354_sound⟩
def t27355 : Card gy true := ⟨Group338.side27355,Group338.side27355_sound⟩
def t27356 : Card gy true := ⟨Group338.side27356,Group338.side27356_sound⟩
def t27357 : Card gx false := ⟨Group338.side27357,Group338.side27357_sound⟩
def t27358 : Card gx false := ⟨Group338.side27358,Group338.side27358_sound⟩
def t27359 : Card gy true := ⟨Group338.side27359,Group338.side27359_sound⟩
def t27360 : Card gy true := ⟨Group338.side27360,Group338.side27360_sound⟩
def t27361 : Card gy true := ⟨Group338.side27361,Group338.side27361_sound⟩
def t27362 : Card gy true := ⟨Group338.side27362,Group338.side27362_sound⟩
def t27363 : Card gy true := ⟨Group338.side27363,Group338.side27363_sound⟩
def t27364 : Card gy true := ⟨Group338.side27364,Group338.side27364_sound⟩
def t27365 : Card gy true := ⟨Group338.side27365,Group338.side27365_sound⟩
def t27366 : Card gy true := ⟨Group338.side27366,Group338.side27366_sound⟩
def t27367 : Card gy true := ⟨Group338.side27367,Group338.side27367_sound⟩
def t27368 : Card gy true := ⟨Group338.side27368,Group338.side27368_sound⟩
def t27369 : Card gy true := ⟨Group338.side27369,Group338.side27369_sound⟩
def t27370 : Card gy true := ⟨Group338.side27370,Group338.side27370_sound⟩
def t27371 : Card gx false := ⟨Group338.side27371,Group338.side27371_sound⟩
def t27372 : Card gx false := ⟨Group338.side27372,Group338.side27372_sound⟩
def t27373 : Card gx false := ⟨Group338.side27373,Group338.side27373_sound⟩
def t27374 : Card gx false := ⟨Group338.side27374,Group338.side27374_sound⟩
def t27375 : Card gx false := ⟨Group338.side27375,Group338.side27375_sound⟩
def t27376 : Card gx false := ⟨Group338.side27376,Group338.side27376_sound⟩
def t27377 : Card gx false := ⟨Group338.side27377,Group338.side27377_sound⟩
def t27378 : Card gx false := ⟨Group338.side27378,Group338.side27378_sound⟩
def t27379 : Card gy true := ⟨Group338.side27379,Group338.side27379_sound⟩
def t27380 : Card gy true := ⟨Group338.side27380,Group338.side27380_sound⟩
def t27381 : Card gx false := ⟨Group338.side27381,Group338.side27381_sound⟩
def t27382 : Card gx false := ⟨Group338.side27382,Group338.side27382_sound⟩
def t27383 : Card gy true := ⟨Group338.side27383,Group338.side27383_sound⟩
def t27384 : Card gy true := ⟨Group338.side27384,Group338.side27384_sound⟩
def t27385 : Card gx false := ⟨Group338.side27385,Group338.side27385_sound⟩
def t27386 : Card gx false := ⟨Group338.side27386,Group338.side27386_sound⟩
def t27387 : Card gx false := ⟨Group338.side27387,Group338.side27387_sound⟩
def t27388 : Card gx false := ⟨Group338.side27388,Group338.side27388_sound⟩
def t27389 : Card gx false := ⟨Group338.side27389,Group338.side27389_sound⟩
def t27390 : Card gx false := ⟨Group338.side27390,Group338.side27390_sound⟩
def t27391 : Card gx false := ⟨Group338.side27391,Group338.side27391_sound⟩
def t27392 : Card gx false := ⟨Group338.side27392,Group338.side27392_sound⟩
def t27393 : Card gx false := ⟨Group338.side27393,Group338.side27393_sound⟩
def t27394 : Card gx false := ⟨Group338.side27394,Group338.side27394_sound⟩
def t27395 : Card gx false := ⟨Group338.side27395,Group338.side27395_sound⟩
def t27396 : Card gx false := ⟨Group338.side27396,Group338.side27396_sound⟩
def t27397 : Card gx false := ⟨Group338.side27397,Group338.side27397_sound⟩
def t27398 : Card gx false := ⟨Group338.side27398,Group338.side27398_sound⟩
def t27399 : Card gx false := ⟨Group338.side27399,Group338.side27399_sound⟩
def t27400 : Card gy true := ⟨Group338.side27400,Group338.side27400_sound⟩
def t27401 : Card gy true := ⟨Group338.side27401,Group338.side27401_sound⟩
def t27402 : Card gy true := ⟨Group338.side27402,Group338.side27402_sound⟩
def t27403 : Card gy true := ⟨Group338.side27403,Group338.side27403_sound⟩
def t27404 : Card gy true := ⟨Group338.side27404,Group338.side27404_sound⟩
def t27405 : Card gy true := ⟨Group338.side27405,Group338.side27405_sound⟩
def t27406 : Card gx false := ⟨Group339.side27406,Group339.side27406_sound⟩
def t27407 : Card gx false := ⟨Group339.side27407,Group339.side27407_sound⟩
def t27408 : Card gx false := ⟨Group339.side27408,Group339.side27408_sound⟩
def t27409 : Card gx false := ⟨Group339.side27409,Group339.side27409_sound⟩
def t27410 : Card gx false := ⟨Group339.side27410,Group339.side27410_sound⟩
def t27411 : Card gx false := ⟨Group339.side27411,Group339.side27411_sound⟩
def t27412 : Card gx false := ⟨Group339.side27412,Group339.side27412_sound⟩
def t27413 : Card gx false := ⟨Group339.side27413,Group339.side27413_sound⟩
def t27414 : Card gx false := ⟨Group339.side27414,Group339.side27414_sound⟩
def t27415 : Card gx false := ⟨Group339.side27415,Group339.side27415_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26671 t26672)
(.stop 47 t26671 t26673))
(.right false 206250000000000000000000000
(.stop 47 t26674 t26672)
(.left false 375000000000000000000000000
(.stop 47 t26675 t26673)
(.stop 47 t26676 t26673))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t26671 t26677)
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26675 t26679)
(.stop 47 t26675 t26678))
(.right true 213750000000000000000000000
(.stop 47 t26676 t26679)
(.stop 63 t26676 t26678))))
(.left false 250000000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26671 t26681)
(.stop 63 t26671 t26680))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26675 t26681)
(.stop 63 t26675 t26680))
(.right true 213750000000000000000000000
(.stop 47 t26676 t26681)
(.left true 213750000000000000000000000
(.stop 63 t26683 t26680)
(.stop 63 t26682 t26680)))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26684 t26672)
(.right false 309375000000000000000000000
(.stop 47 t26684 t26685)
(.left true 213750000000000000000000000
(.stop 47 t26688 t26687)
(.stop 63 t26686 t26687))))
(.right false 206250000000000000000000000
(.stop 47 t26689 t26672)
(.right false 309375000000000000000000000
(.stop 63 t26689 t26685)
(.left true 213750000000000000000000000
(.stop 47 t26691 t26687)
(.stop 63 t26690 t26687)))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26684 t26679)
(.left true 213750000000000000000000000
(.stop 95 t26688 t26678)
(.right false 515625000000000000000000000
(.stop 63 t26686 t26692)
(.stop 63 t26686 t26693))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.stop 47 t26688 t26681)
(.stop 63 t26686 t26681))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t26697 t26680)
(.stop 63 t26696 t26680))
(.left false 625000000000000000000000000
(.stop 63 t26694 t26680)
(.stop 63 t26695 t26680)))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t26689 t26679)
(.left true 213750000000000000000000000
(.stop 95 t26691 t26678)
(.right false 515625000000000000000000000
(.stop 63 t26690 t26692)
(.stop 63 t26690 t26693))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26691 t26681)
(.stop 63 t26690 t26681))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t26703 t26680)
(.stop 63 t26702 t26680))
(.right true 267187500000000000000000000
(.stop 95 t26690 t26701)
(.left true 267187500000000000000000000
(.stop 95 t26700 t26699)
(.stop 95 t26698 t26699)))))))))

theorem tree11_ok : Route.test 92 359 57808740237742 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26671 t26704)
(.stop 47 t26671 t26705))
(.right false 206250000000000000000000000
(.stop 47 t26674 t26704)
(.left false 375000000000000000000000000
(.stop 47 t26675 t26705)
(.right false 309375000000000000000000000
(.stop 47 t26676 t26706)
(.stop 47 t26676 t26707)))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26671 t26708)
(.stop 63 t26671 t26709))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26675 t26708)
(.stop 63 t26675 t26709))
(.right false 515625000000000000000000000
(.stop 63 t26676 t26708)
(.stop 63 t26676 t26709))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t26710 t26711)
(.stop 63 t26712 t26711))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t26714 t26711)
(.stop 95 t26713 t26711))
(.left true 213750000000000000000000000
(.stop 95 t26683 t26711)
(.stop 95 t26682 t26711))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t26684 t26704)
(.right false 309375000000000000000000000
(.stop 63 t26684 t26706)
(.left true 213750000000000000000000000
(.stop 63 t26688 t26707)
(.stop 63 t26686 t26707))))
(.right false 206250000000000000000000000
(.stop 63 t26689 t26704)
(.right false 309375000000000000000000000
(.stop 63 t26689 t26706)
(.left true 213750000000000000000000000
(.stop 63 t26691 t26707)
(.stop 63 t26690 t26707)))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26688 t26708)
(.stop 95 t26688 t26709))
(.right false 515625000000000000000000000
(.stop 95 t26686 t26708)
(.left false 625000000000000000000000000
(.stop 63 t26694 t26709)
(.stop 63 t26695 t26709))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26697 t26711)
(.left false 625000000000000000000000000
(.stop 95 t26717 t26711)
(.stop 95 t26718 t26711)))
(.left false 625000000000000000000000000
(.stop 95 t26694 t26711)
(.right false 721875000000000000000000000
(.stop 63 t26695 t26715)
(.stop 95 t26695 t26716)))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26691 t26708)
(.stop 95 t26691 t26709))
(.right false 515625000000000000000000000
(.stop 95 t26690 t26708)
(.stop 95 t26690 t26709)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26703 t26711)
(.stop 95 t26702 t26711))
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26719 t26715)
(.stop 95 t26720 t26715))
(.left true 267187500000000000000000000
(.stop 95 t26700 t26716)
(.stop 95 t26698 t26716))))))))

theorem tree10_ok : Route.test 92 359 57808740237742 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26721 t26672)
(.left false 125000000000000000000000000
(.stop 47 t26722 t26673)
(.left true 358671875000000000000000000
(.stop 47 t26723 t26673)
(.stop 47 t26724 t26673))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26725 t26672)
(.left false 125000000000000000000000000
(.stop 47 t26726 t26673)
(.stop 47 t26727 t26673)))
(.left false 125000000000000000000000000
(.stop 31 t26728 t26729)
(.stop 47 t26730 t26729))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26731 t26677)
(.stop 95 t26732 t26677))
(.left true 358671875000000000000000000
(.stop 63 t26723 t26677)
(.right true 213750000000000000000000000
(.stop 47 t26724 t26679)
(.stop 95 t26724 t26678))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26731 t26733)
(.right true 213750000000000000000000000
(.stop 47 t26732 t26681)
(.stop 95 t26732 t26680)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26723 t26681)
(.stop 63 t26723 t26680))
(.right true 213750000000000000000000000
(.stop 47 t26724 t26681)
(.left true 450761718750000000000000000
(.stop 63 t26734 t26680)
(.stop 63 t26735 t26680))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t26726 t26677)
(.left true 745449218750000000000000000
(.stop 47 t26736 t26677)
(.stop 47 t26737 t26677)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26738 t26733)
(.stop 47 t26739 t26733))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26736 t26681)
(.stop 95 t26736 t26680))
(.left false 187500000000000000000000000
(.stop 47 t26740 t26733)
(.stop 63 t26741 t26733)))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t26728 t26677)
(.left true 1187480468750000000000000000
(.stop 47 t26742 t26677)
(.stop 31 t26743 t26677)))
(.left false 125000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26744 t26733)
(.stop 31 t26745 t26733))
(.left true 1187480468750000000000000000
(.left false 187500000000000000000000000
(.stop 47 t26746 t26733)
(.stop 47 t26747 t26733))
(.stop 31 t26743 t26733)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t26748 t26672)
(.stop 47 t26749 t26672))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26748 t26685)
(.left true 358671875000000000000000000
(.stop 47 t26750 t26687)
(.stop 47 t26751 t26687)))
(.right false 309375000000000000000000000
(.stop 63 t26749 t26685)
(.left true 358671875000000000000000000
(.stop 47 t26752 t26687)
(.stop 63 t26753 t26687)))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26754 t26672)
(.stop 95 t26754 t26673))
(.right false 206250000000000000000000000
(.stop 47 t26755 t26672)
(.left true 745449218750000000000000000
(.stop 63 t26756 t26673)
(.stop 47 t26757 t26673))))
(.left false 375000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26758 t26729)
(.stop 31 t26759 t26729))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 31 t26760 t26672)
(.stop 47 t26760 t26673))
(.stop 47 t26761 t26729)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26750 t26679)
(.stop 63 t26750 t26678))
(.right true 213750000000000000000000000
(.stop 63 t26751 t26679)
(.right false 515625000000000000000000000
(.stop 63 t26751 t26692)
(.stop 95 t26751 t26693))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26752 t26679)
(.stop 95 t26753 t26679))
(.left true 358671875000000000000000000
(.stop 63 t26752 t26678)
(.right false 515625000000000000000000000
(.stop 63 t26753 t26692)
(.left true 450761718750000000000000000
(.stop 63 t26762 t26693)
(.stop 63 t26763 t26693))))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26750 t26681)
(.stop 95 t26751 t26681))
(.left true 358671875000000000000000000
(.stop 63 t26750 t26680)
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26764 t26680)
(.stop 63 t26765 t26680))
(.left true 450761718750000000000000000
(.stop 63 t26766 t26680)
(.stop 63 t26767 t26680)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26752 t26681)
(.right true 124687500000000000000000000
(.stop 47 t26753 t26771)
(.stop 63 t26753 t26770)))
(.left true 358671875000000000000000000
(.stop 63 t26752 t26680)
(.left true 450761718750000000000000000
(.stop 95 t26762 t26680)
(.left false 437500000000000000000000000
(.stop 95 t26768 t26680)
(.stop 95 t26769 t26680)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26772 t26773)
(.stop 63 t26772 t26774))
(.left false 312500000000000000000000000
(.stop 47 t26775 t26677)
(.stop 47 t26776 t26677)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26756 t26679)
(.right false 515625000000000000000000000
(.stop 47 t26756 t26692)
(.stop 63 t26756 t26693)))
(.left false 437500000000000000000000000
(.stop 63 t26777 t26677)
(.right false 515625000000000000000000000
(.stop 47 t26778 t26773)
(.stop 63 t26778 t26774)))))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26772 t26681)
(.left false 312500000000000000000000000
(.stop 63 t26779 t26680)
(.stop 95 t26780 t26680)))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26775 t26781)
(.stop 47 t26775 t26782))
(.right true 213750000000000000000000000
(.stop 47 t26776 t26681)
(.stop 63 t26776 t26680))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26756 t26681)
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26783 t26784)
(.stop 63 t26783 t26785))
(.right false 721875000000000000000000000
(.stop 63 t26786 t26784)
(.stop 95 t26786 t26785))))
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t26777 t26681)
(.stop 47 t26778 t26681))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26777 t26784)
(.stop 63 t26777 t26785))
(.right false 721875000000000000000000000
(.stop 63 t26778 t26784)
(.left true 842143554687500000000000000
(.stop 63 t26787 t26785)
(.stop 63 t26788 t26785))))))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26758 t26677)
(.stop 31 t26759 t26677))
(.left true 1187480468750000000000000000
(.left false 312500000000000000000000000
(.stop 47 t26789 t26733)
(.right false 721875000000000000000000000
(.stop 47 t26790 t26781)
(.stop 47 t26790 t26782)))
(.stop 47 t26759 t26733)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 437500000000000000000000000
(.stop 47 t26791 t26677)
(.stop 95 t26792 t26677))
(.stop 47 t26761 t26677))
(.left true 1187480468750000000000000000
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26791 t26781)
(.left true 1063159179687500000000000000
(.stop 47 t26793 t26782)
(.stop 47 t26794 t26782)))
(.right true 213750000000000000000000000
(.stop 47 t26792 t26681)
(.right false 721875000000000000000000000
(.stop 47 t26792 t26784)
(.left true 1063159179687500000000000000
(.stop 63 t26795 t26785)
(.stop 47 t26796 t26785)))))
(.left false 437500000000000000000000000
(.stop 47 t26797 t26733)
(.left true 1321010742187500000000000000
(.stop 47 t26798 t26733)
(.stop 47 t26799 t26733))))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t26800 t26729)
(.stop 31 t26801 t26729))
(.stop 23 t26802 t26729))
(.left true 2126796875000000000000000000
(.left false 125000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t26800 t26677)
(.stop 31 t26800 t26733))
(.right false 618750000000000000000000000
(.stop 31 t26801 t26677)
(.stop 31 t26801 t26733)))
(.left false 125000000000000000000000000
(.stop 23 t26803 t26804)
(.stop 23 t26805 t26804))))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t26806 t26729)
(.left true 1776855468750000000000000000
(.stop 31 t26807 t26729)
(.stop 23 t26808 t26729)))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t26806 t26677)
(.left true 1776855468750000000000000000
(.stop 31 t26809 t26733)
(.stop 23 t26810 t26733)))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26807 t26677)
(.stop 23 t26808 t26677))
(.left true 1776855468750000000000000000
(.stop 31 t26807 t26733)
(.stop 23 t26808 t26733)))))
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t26811 t26729)
(.stop 23 t26812 t26729))
(.left false 375000000000000000000000000
(.stop 23 t26811 t26804)
(.stop 31 t26812 t26804)))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26813 t26729)
(.stop 23 t26813 t26804))
(.stop 23 t26814 t26815))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t26816 t26729)
(.left false 375000000000000000000000000
(.stop 23 t26817 t26804)
(.stop 23 t26818 t26804)))
(.left false 375000000000000000000000000
(.stop 15 t26819 t26815)
(.stop 23 t26820 t26815))))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t26821 t26672)
(.stop 95 t26822 t26672))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.stop 95 t26821 t26685)
(.left true 358671875000000000000000000
(.stop 47 t26823 t26687)
(.stop 95 t26824 t26687)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26825 t26685)
(.stop 63 t26826 t26685))
(.right true 213750000000000000000000000
(.stop 63 t26822 t26828)
(.stop 95 t26822 t26827)))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26829 t26672)
(.stop 47 t26830 t26672))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26829 t26685)
(.stop 63 t26829 t26687))
(.right false 309375000000000000000000000
(.stop 47 t26830 t26685)
(.stop 63 t26830 t26687))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26831 t26672)
(.stop 95 t26832 t26672))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26831 t26685)
(.left false 687500000000000000000000000
(.stop 47 t26833 t26685)
(.stop 63 t26834 t26685)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26831 t26828)
(.stop 63 t26831 t26827))
(.left false 687500000000000000000000000
(.stop 63 t26833 t26687)
(.right true 213750000000000000000000000
(.stop 63 t26834 t26828)
(.stop 63 t26834 t26827)))))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26835 t26672)
(.left false 562500000000000000000000000
(.stop 47 t26836 t26673)
(.stop 47 t26837 t26673)))
(.right false 206250000000000000000000000
(.stop 47 t26838 t26672)
(.stop 47 t26838 t26673)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t26839 t26672)
(.stop 47 t26840 t26672))
(.left false 687500000000000000000000000
(.stop 47 t26841 t26672)
(.stop 47 t26842 t26672)))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t26839 t26685)
(.stop 47 t26840 t26685))
(.left false 687500000000000000000000000
(.stop 47 t26839 t26687)
(.stop 95 t26840 t26687)))
(.left false 687500000000000000000000000
(.stop 47 t26841 t26673)
(.right false 309375000000000000000000000
(.stop 47 t26842 t26685)
(.stop 63 t26842 t26687))))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26823 t26679)
(.right true 124687500000000000000000000
(.stop 47 t26824 t26846)
(.stop 63 t26824 t26845)))
(.left true 358671875000000000000000000
(.stop 63 t26823 t26678)
(.right false 515625000000000000000000000
(.stop 95 t26824 t26692)
(.left true 450761718750000000000000000
(.stop 63 t26843 t26693)
(.stop 63 t26844 t26693)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26822 t26846)
(.left true 358671875000000000000000000
(.stop 47 t26825 t26845)
(.stop 95 t26826 t26845)))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26825 t26692)
(.stop 95 t26826 t26692))
(.left true 358671875000000000000000000
(.stop 63 t26825 t26693)
(.left true 450761718750000000000000000
(.stop 63 t26847 t26693)
(.stop 63 t26848 t26693))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26823 t26681)
(.right true 124687500000000000000000000
(.stop 47 t26824 t26771)
(.stop 95 t26824 t26770)))
(.left true 358671875000000000000000000
(.stop 63 t26823 t26680)
(.left true 450761718750000000000000000
(.stop 95 t26843 t26680)
(.right false 721875000000000000000000000
(.stop 95 t26844 t26784)
(.stop 95 t26844 t26785)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26822 t26771)
(.left true 358671875000000000000000000
(.stop 63 t26825 t26770)
(.stop 95 t26826 t26770)))
(.left true 358671875000000000000000000
(.stop 95 t26825 t26680)
(.left true 450761718750000000000000000
(.stop 95 t26847 t26680)
(.right false 721875000000000000000000000
(.stop 95 t26848 t26784)
(.stop 95 t26848 t26785)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26829 t26849)
(.stop 63 t26829 t26850))
(.right false 515625000000000000000000000
(.stop 63 t26829 t26692)
(.stop 95 t26829 t26693)))
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t26851 t26679)
(.stop 63 t26852 t26679))
(.right false 515625000000000000000000000
(.stop 95 t26830 t26692)
(.left false 562500000000000000000000000
(.stop 63 t26851 t26693)
(.stop 95 t26852 t26693)))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 47 t26831 t26846)
(.stop 95 t26831 t26845))
(.left false 687500000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26833 t26849)
(.stop 63 t26833 t26850))
(.right false 515625000000000000000000000
(.stop 63 t26834 t26849)
(.stop 95 t26834 t26850))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26831 t26692)
(.left false 687500000000000000000000000
(.stop 95 t26853 t26693)
(.stop 95 t26854 t26693)))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t26833 t26692)
(.stop 95 t26834 t26692))
(.left false 687500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26855 t26693)
(.stop 63 t26856 t26693))
(.left true 842143554687500000000000000
(.stop 63 t26857 t26693)
(.stop 95 t26858 t26693)))))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t26829 t26771)
(.stop 95 t26829 t26770))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26859 t26784)
(.stop 95 t26859 t26785))
(.right false 721875000000000000000000000
(.stop 95 t26860 t26784)
(.left true 657963867187500000000000000
(.stop 63 t26861 t26785)
(.stop 95 t26862 t26785)))))
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26851 t26681)
(.right true 124687500000000000000000000
(.stop 47 t26852 t26771)
(.stop 95 t26852 t26770)))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26851 t26784)
(.left true 842143554687500000000000000
(.stop 95 t26863 t26785)
(.stop 95 t26864 t26785)))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26865 t26784)
(.stop 63 t26866 t26784))
(.left true 842143554687500000000000000
(.stop 95 t26865 t26785)
(.left false 593750000000000000000000000
(.stop 95 t26867 t26785)
(.stop 127 t26868 t26785)))))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26831 t26771)
(.stop 95 t26831 t26770))
(.right true 124687500000000000000000000
(.stop 95 t26832 t26771)
(.left false 687500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26833 t26879)
(.stop 63 t26833 t26880))
(.right false 721875000000000000000000000
(.stop 95 t26834 t26879)
(.stop 95 t26834 t26880)))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26853 t26784)
(.stop 95 t26854 t26784))
(.left false 687500000000000000000000000
(.left true 657963867187500000000000000
(.stop 63 t26869 t26785)
(.stop 95 t26870 t26785))
(.right true 267187500000000000000000000
(.stop 95 t26854 t26872)
(.stop 127 t26854 t26871))))
(.left false 687500000000000000000000000
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26855 t26784)
(.stop 95 t26856 t26784))
(.left true 842143554687500000000000000
(.stop 159 t26855 t26785)
(.right true 267187500000000000000000000
(.stop 95 t26856 t26872)
(.left false 656250000000000000000000000
(.stop 127 t26873 t26871)
(.stop 127 t26874 t26871)))))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26857 t26784)
(.right true 267187500000000000000000000
(.stop 95 t26858 t26876)
(.stop 127 t26858 t26875)))
(.left true 842143554687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t26857 t26872)
(.stop 127 t26857 t26871))
(.right true 267187500000000000000000000
(.stop 127 t26858 t26872)
(.left false 718750000000000000000000000
(.stop 159 t26877 t26871)
(.stop 255 t26878 t26871))))))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26836 t26773)
(.stop 63 t26836 t26774))
(.right false 515625000000000000000000000
(.stop 63 t26837 t26773)
(.left true 1063159179687500000000000000
(.stop 63 t26881 t26774)
(.stop 47 t26882 t26774))))
(.left false 562500000000000000000000000
(.stop 47 t26883 t26677)
(.left true 1321010742187500000000000000
(.stop 47 t26884 t26677)
(.stop 47 t26885 t26677))))
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26836 t26681)
(.right false 721875000000000000000000000
(.stop 63 t26836 t26784)
(.left true 1063159179687500000000000000
(.stop 63 t26886 t26785)
(.stop 63 t26887 t26785))))
(.right true 213750000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26881 t26681)
(.stop 47 t26882 t26681))
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.stop 63 t26881 t26784)
(.left false 593750000000000000000000000
(.stop 95 t26888 t26785)
(.stop 95 t26889 t26785)))
(.right false 721875000000000000000000000
(.stop 63 t26882 t26784)
(.stop 127 t26882 t26785)))))
(.left false 562500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t26890 t26781)
(.stop 47 t26890 t26782))
(.stop 47 t26891 t26733))
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.stop 47 t26884 t26681)
(.right false 721875000000000000000000000
(.stop 47 t26884 t26784)
(.stop 47 t26884 t26785)))
(.stop 47 t26885 t26733)))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26839 t26679)
(.left true 1063159179687500000000000000
(.right false 515625000000000000000000000
(.stop 47 t26894 t26849)
(.stop 63 t26894 t26850))
(.stop 95 t26895 t26679)))
(.left false 687500000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26839 t26692)
(.left true 1063159179687500000000000000
(.stop 63 t26892 t26693)
(.stop 63 t26893 t26693)))
(.right false 515625000000000000000000000
(.stop 95 t26840 t26692)
(.left true 1063159179687500000000000000
(.stop 95 t26894 t26693)
(.stop 95 t26895 t26693)))))
(.left false 687500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 515625000000000000000000000
(.stop 47 t26896 t26773)
(.stop 47 t26896 t26774))
(.stop 47 t26897 t26677))
(.left true 1321010742187500000000000000
(.right false 515625000000000000000000000
(.stop 63 t26898 t26773)
(.right true 213750000000000000000000000
(.stop 47 t26898 t26850)
(.stop 63 t26898 t26693)))
(.right false 515625000000000000000000000
(.stop 47 t26899 t26773)
(.stop 47 t26899 t26774)))))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.left true 1063159179687500000000000000
(.right true 124687500000000000000000000
(.stop 47 t26892 t26771)
(.stop 63 t26892 t26770))
(.stop 95 t26893 t26681))
(.left true 1063159179687500000000000000
(.right true 124687500000000000000000000
(.stop 47 t26894 t26771)
(.right false 721875000000000000000000000
(.stop 63 t26894 t26879)
(.stop 63 t26894 t26880)))
(.right true 124687500000000000000000000
(.stop 47 t26895 t26771)
(.stop 95 t26895 t26770))))
(.left false 687500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.stop 95 t26892 t26784)
(.left false 656250000000000000000000000
(.stop 159 t26900 t26785)
(.left true 1004451904296875000000000000
(.right true 267187500000000000000000000
(.stop 95 t26901 t26872)
(.stop 127 t26901 t26871))
(.stop 127 t26902 t26785))))
(.right false 721875000000000000000000000
(.stop 95 t26893 t26784)
(.left false 656250000000000000000000000
(.stop 95 t26903 t26785)
(.left true 1124168701171875000000000000
(.stop 95 t26904 t26785)
(.stop 95 t26905 t26785)))))
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t26906 t26784)
(.left true 1004451904296875000000000000
(.stop 95 t26907 t26784)
(.stop 95 t26908 t26784)))
(.right true 267187500000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t26906 t26872)
(.stop 159 t26913 t26872))
(.left false 718750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t26909 t26871)
(.stop 127 t26910 t26871))
(.left true 1004451904296875000000000000
(.stop 159 t26907 t26871)
(.right false 773437500000000000000000000
(.stop 95 t26908 t26911)
(.stop 127 t26908 t26912))))))
(.right false 721875000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t26914 t26784)
(.stop 127 t26915 t26784))
(.left false 718750000000000000000000000
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 95 t26916 t26872)
(.stop 127 t26916 t26871))
(.stop 95 t26917 t26785))
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 95 t26918 t26872)
(.stop 255 t26918 t26871))
(.right true 267187500000000000000000000
(.stop 95 t26919 t26872)
(.stop 127 t26919 t26871))))))))
(.left false 687500000000000000000000000
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.stop 63 t26896 t26681)
(.right false 721875000000000000000000000
(.stop 63 t26896 t26784)
(.stop 95 t26896 t26785)))
(.right true 213750000000000000000000000
(.stop 47 t26897 t26681)
(.stop 63 t26897 t26680)))
(.right true 213750000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t26898 t26923)
(.stop 63 t26898 t26924))
(.stop 47 t26899 t26681))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 95 t26898 t26784)
(.left false 718750000000000000000000000
(.stop 95 t26920 t26785)
(.left true 1253094482421875000000000000
(.stop 95 t26921 t26785)
(.stop 63 t26922 t26785))))
(.right false 721875000000000000000000000
(.stop 47 t26899 t26784)
(.stop 63 t26899 t26785)))))))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t26925 t26672)
(.right false 103125000000000000000000000
(.stop 47 t26926 t26927)
(.stop 63 t26926 t26928)))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26929 t26685)
(.stop 63 t26930 t26685))
(.right true 213750000000000000000000000
(.stop 63 t26926 t26932)
(.stop 95 t26926 t26931)))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26925 t26828)
(.stop 95 t26925 t26827))
(.right true 213750000000000000000000000
(.stop 95 t26926 t26828)
(.stop 95 t26926 t26827)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26933 t26672)
(.right false 103125000000000000000000000
(.stop 63 t26934 t26927)
(.left false 812500000000000000000000000
(.stop 47 t26935 t26928)
(.stop 63 t26936 t26928))))
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26937 t26927)
(.stop 63 t26937 t26928))
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26938 t26927)
(.stop 63 t26939 t26927))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26928)
(.stop 63 t26941 t26928))
(.left true 842143554687500000000000000
(.stop 63 t26942 t26928)
(.stop 95 t26943 t26928))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t26933 t26685)
(.left false 812500000000000000000000000
(.stop 95 t26935 t26685)
(.right true 213750000000000000000000000
(.stop 63 t26936 t26932)
(.stop 95 t26936 t26931))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26933 t26828)
(.stop 95 t26933 t26827))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26935 t26828)
(.stop 95 t26936 t26828))
(.left false 812500000000000000000000000
(.stop 95 t26935 t26827)
(.left true 842143554687500000000000000
(.stop 63 t26944 t26827)
(.stop 63 t26945 t26827))))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26937 t26932)
(.stop 63 t26937 t26931))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26932)
(.stop 63 t26941 t26932))
(.left true 842143554687500000000000000
(.stop 63 t26940 t26931)
(.stop 63 t26941 t26931)))
(.right true 213750000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26942 t26932)
(.stop 95 t26943 t26932))
(.left true 842143554687500000000000000
(.stop 63 t26942 t26931)
(.stop 95 t26943 t26931)))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26937 t26828)
(.stop 95 t26937 t26827))
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26828)
(.stop 95 t26941 t26828))
(.right true 124687500000000000000000000
(.stop 95 t26939 t26947)
(.left true 842143554687500000000000000
(.stop 63 t26942 t26946)
(.stop 63 t26943 t26946))))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26827)
(.stop 95 t26941 t26827))
(.left true 842143554687500000000000000
(.stop 63 t26942 t26827)
(.stop 95 t26943 t26827))))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26948 t26672)
(.right false 103125000000000000000000000
(.stop 63 t26949 t26927)
(.left true 1063159179687500000000000000
(.stop 63 t26950 t26928)
(.stop 47 t26951 t26928))))
(.left false 812500000000000000000000000
(.stop 63 t26952 t26672)
(.left true 1321010742187500000000000000
(.stop 63 t26953 t26672)
(.stop 47 t26954 t26672))))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26955 t26685)
(.stop 47 t26956 t26685))
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 63 t26950 t26932)
(.stop 63 t26950 t26931))
(.right true 213750000000000000000000000
(.stop 63 t26951 t26932)
(.stop 63 t26951 t26931))))
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 63 t26955 t26828)
(.stop 63 t26955 t26827))
(.stop 95 t26956 t26687))
(.right true 213750000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26950 t26828)
(.stop 63 t26951 t26828))
(.left true 1063159179687500000000000000
(.stop 95 t26950 t26827)
(.stop 95 t26951 t26827)))))
(.left false 812500000000000000000000000
(.right false 309375000000000000000000000
(.stop 95 t26952 t26685)
(.left true 1321010742187500000000000000
(.stop 63 t26957 t26687)
(.stop 47 t26958 t26687)))
(.right false 309375000000000000000000000
(.left true 1321010742187500000000000000
(.stop 95 t26953 t26685)
(.stop 47 t26954 t26685))
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.stop 63 t26953 t26828)
(.stop 95 t26953 t26827))
(.stop 95 t26954 t26687))))))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26959 t26927)
(.stop 63 t26960 t26927))
(.left true 1063159179687500000000000000
(.stop 95 t26959 t26928)
(.left false 906250000000000000000000000
(.stop 63 t26961 t26928)
(.stop 95 t26962 t26928))))
(.right false 103125000000000000000000000
(.left true 1063159179687500000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t26927)
(.stop 63 t26964 t26927))
(.left false 968750000000000000000000000
(.stop 63 t26965 t26927)
(.left true 1124168701171875000000000000
(.stop 63 t26966 t26927)
(.right false 51562500000000000000000000
(.stop 63 t26967 t26968)
(.stop 63 t26967 t26969)))))
(.left true 1063159179687500000000000000
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t26970)
(.stop 63 t26964 t26970))
(.left false 968750000000000000000000000
(.stop 63 t26963 t26971)
(.right true 213750000000000000000000000
(.stop 63 t26964 t26973)
(.stop 95 t26964 t26972))))
(.left false 968750000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t26965 t26970)
(.left true 1124168701171875000000000000
(.stop 63 t26974 t26971)
(.stop 95 t26975 t26971)))
(.right false 154687500000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26966 t26970)
(.right true 213750000000000000000000000
(.stop 95 t26967 t26977)
(.stop 95 t26967 t26976)))
(.left true 1124168701171875000000000000
(.right true 213750000000000000000000000
(.stop 63 t26966 t26973)
(.stop 95 t26966 t26972))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26967 t26981)
(.stop 95 t26967 t26980))
(.left false 984375000000000000000000000
(.stop 63 t26978 t26972)
(.stop 95 t26979 t26972)))))))))
(.left false 937500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 103125000000000000000000000
(.stop 63 t26982 t26927)
(.left false 906250000000000000000000000
(.stop 63 t26983 t26928)
(.stop 63 t26984 t26928)))
(.right false 103125000000000000000000000
(.stop 63 t26985 t26927)
(.left false 906250000000000000000000000
(.stop 47 t26986 t26928)
(.stop 63 t26987 t26928))))
(.left true 1321010742187500000000000000
(.right false 103125000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t26988 t26927)
(.left true 1253094482421875000000000000
(.right false 51562500000000000000000000
(.stop 63 t26989 t26968)
(.left false 984375000000000000000000000
(.stop 63 t26990 t26969)
(.stop 95 t26991 t26969)))
(.right false 51562500000000000000000000
(.stop 63 t26992 t26968)
(.left false 984375000000000000000000000
(.stop 63 t26993 t26969)
(.stop 63 t26994 t26969)))))
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 154687500000000000000000000
(.stop 63 t26995 t26970)
(.stop 63 t26995 t26971))
(.right false 154687500000000000000000000
(.stop 63 t26996 t26970)
(.stop 63 t26996 t26971)))
(.left true 1253094482421875000000000000
(.right false 154687500000000000000000000
(.right true 213750000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t26990 t26977)
(.stop 95 t26991 t26977))
(.left false 984375000000000000000000000
(.stop 63 t26990 t26976)
(.stop 95 t26991 t26976)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26989 t26981)
(.left false 984375000000000000000000000
(.stop 63 t26990 t26980)
(.stop 95 t26991 t26980)))
(.left false 984375000000000000000000000
(.stop 63 t26990 t26972)
(.left true 1219999694824218750000000000
(.stop 95 t26997 t26972)
(.stop 95 t26998 t26972)))))
(.right false 154687500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t26993 t26970)
(.right true 213750000000000000000000000
(.stop 95 t26994 t26977)
(.stop 95 t26994 t26976)))
(.right true 213750000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t26993 t26973)
(.right true 124687500000000000000000000
(.stop 63 t26994 t26981)
(.stop 95 t26994 t26980)))
(.left false 984375000000000000000000000
(.stop 63 t26993 t26972)
(.left true 1286764831542968750000000000
(.stop 95 t26999 t26972)
(.stop 95 t27000 t26972))))))))
(.right false 103125000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27001 t26927)
(.left true 1391229248046875000000000000
(.right false 51562500000000000000000000
(.stop 63 t27002 t26968)
(.stop 95 t27002 t26969))
(.stop 63 t27003 t26927)))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 63 t27004 t26928)
(.stop 63 t27005 t26928))
(.left true 1391229248046875000000000000
(.right false 154687500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t26970)
(.stop 127 t27007 t26970))
(.right true 213750000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t26973)
(.stop 95 t27007 t26973))
(.left false 984375000000000000000000000
(.stop 63 t27006 t26972)
(.stop 95 t27007 t26972))))
(.right false 154687500000000000000000000
(.stop 63 t27003 t26970)
(.stop 95 t27003 t26971))))))))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 95 t26959 t26932)
(.right false 257812500000000000000000000
(.stop 63 t26959 t27008)
(.stop 95 t26959 t27009)))
(.right true 213750000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26961 t26932)
(.stop 95 t26962 t26932))
(.right false 257812500000000000000000000
(.stop 95 t26960 t27008)
(.left false 906250000000000000000000000
(.stop 63 t26961 t27009)
(.stop 95 t26962 t27009)))))
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27011 t27012)
(.left false 968750000000000000000000000
(.stop 63 t26963 t27010)
(.stop 95 t26964 t27010)))
(.right false 257812500000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t27008)
(.stop 95 t26964 t27008))
(.left false 968750000000000000000000000
(.stop 95 t26963 t27009)
(.stop 95 t26964 t27009))))
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26965 t27012)
(.left true 1124168701171875000000000000
(.stop 63 t26974 t27010)
(.stop 95 t26975 t27010)))
(.right true 124687500000000000000000000
(.left true 1124168701171875000000000000
(.stop 63 t26966 t27012)
(.stop 95 t26967 t27012))
(.left true 1124168701171875000000000000
(.right false 257812500000000000000000000
(.stop 63 t26966 t27015)
(.stop 95 t26966 t27016))
(.right false 257812500000000000000000000
(.stop 95 t26967 t27015)
(.left false 984375000000000000000000000
(.stop 95 t26978 t27016)
(.stop 95 t26979 t27016))))))
(.right false 257812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26965 t27008)
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27008)
(.left false 984375000000000000000000000
(.stop 95 t26978 t27008)
(.left true 1155536804199218750000000000
(.stop 95 t27013 t27008)
(.stop 95 t27014 t27008)))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27009)
(.stop 95 t26975 t27009))
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27009)
(.left false 984375000000000000000000000
(.stop 95 t26978 t27009)
(.left true 1155536804199218750000000000
(.stop 95 t27013 t27009)
(.stop 127 t27014 t27009)))))))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 1063159179687500000000000000
(.right true 124687500000000000000000000
(.stop 63 t26959 t26947)
(.stop 95 t26959 t26946))
(.right true 124687500000000000000000000
(.stop 63 t26960 t26947)
(.left false 906250000000000000000000000
(.stop 63 t26961 t26946)
(.stop 95 t26962 t26946))))
(.left true 1063159179687500000000000000
(.right false 360937500000000000000000000
(.stop 95 t26959 t27017)
(.stop 127 t26959 t27018))
(.left false 906250000000000000000000000
(.stop 95 t26961 t26827)
(.right false 360937500000000000000000000
(.stop 95 t26962 t27017)
(.stop 127 t26962 t27018)))))
(.right true 213750000000000000000000000
(.left true 1063159179687500000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t26947)
(.stop 63 t26964 t26947))
(.left false 968750000000000000000000000
(.stop 95 t26963 t26946)
(.stop 127 t26964 t26946)))
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26965 t26947)
(.left true 1124168701171875000000000000
(.stop 95 t26966 t26947)
(.right true 66796875000000000000000000
(.stop 63 t26967 t27026)
(.stop 95 t26967 t27025))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t26946)
(.stop 95 t26975 t26946))
(.left true 1124168701171875000000000000
(.right false 360937500000000000000000000
(.stop 95 t26966 t27023)
(.stop 95 t26966 t27024))
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26978 t27023)
(.stop 95 t26979 t27023))
(.left false 984375000000000000000000000
(.stop 95 t26978 t27024)
(.stop 127 t26979 t27024)))))))
(.left true 1063159179687500000000000000
(.right false 360937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26963 t27017)
(.stop 127 t26964 t27017))
(.left false 968750000000000000000000000
(.stop 95 t26963 t27018)
(.stop 159 t26964 t27018)))
(.left false 968750000000000000000000000
(.right false 360937500000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27017)
(.stop 95 t26975 t27017))
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27018)
(.stop 127 t26975 t27018)))
(.right false 360937500000000000000000000
(.left true 1124168701171875000000000000
(.stop 127 t26966 t27017)
(.left false 984375000000000000000000000
(.stop 127 t26978 t27017)
(.right true 267187500000000000000000000
(.left true 1155536804199218750000000000
(.stop 95 t27013 t27020)
(.stop 95 t27014 t27020))
(.left true 1155536804199218750000000000
(.stop 95 t27013 t27019)
(.stop 127 t27014 t27019)))))
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 127 t26966 t27022)
(.stop 127 t26966 t27021))
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26978 t27022)
(.left true 1155536804199218750000000000
(.stop 95 t27013 t27022)
(.stop 127 t27014 t27022)))
(.left false 984375000000000000000000000
(.stop 127 t26978 t27021)
(.left true 1155536804199218750000000000
(.stop 127 t27013 t27021)
(.stop 127 t27014 t27021)))))))))))
(.left false 937500000000000000000000000
(.right false 309375000000000000000000000
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26983 t26932)
(.stop 95 t26984 t26932))
(.left false 906250000000000000000000000
(.stop 63 t26983 t26931)
(.right false 257812500000000000000000000
(.stop 63 t26984 t27008)
(.stop 63 t26984 t27009))))
(.left false 906250000000000000000000000
(.stop 63 t26986 t26685)
(.right true 213750000000000000000000000
(.stop 63 t26987 t26932)
(.stop 63 t26987 t26931))))
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26983 t26828)
(.right true 124687500000000000000000000
(.stop 63 t26984 t26947)
(.stop 95 t26984 t26946)))
(.left false 906250000000000000000000000
(.stop 95 t26983 t26827)
(.left true 1253094482421875000000000000
(.stop 95 t27027 t26827)
(.stop 95 t27028 t26827))))
(.right true 213750000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26986 t26828)
(.stop 95 t26987 t26828))
(.left false 906250000000000000000000000
(.stop 63 t26986 t26827)
(.stop 95 t26987 t26827)))))
(.right false 309375000000000000000000000
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right true 124687500000000000000000000
(.stop 63 t26995 t27012)
(.stop 95 t26995 t27010))
(.right true 124687500000000000000000000
(.stop 63 t26996 t27012)
(.stop 63 t26996 t27010)))
(.left true 1253094482421875000000000000
(.right true 124687500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t26990 t27012)
(.stop 95 t26991 t27012))
(.right false 257812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t26990 t27015)
(.stop 95 t26991 t27015))
(.left false 984375000000000000000000000
(.stop 95 t26990 t27016)
(.stop 127 t26991 t27016))))
(.right true 124687500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t26993 t27012)
(.stop 95 t26994 t27012))
(.right false 257812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t26993 t27015)
(.stop 95 t26994 t27015))
(.left false 984375000000000000000000000
(.stop 63 t26993 t27016)
(.stop 127 t26994 t27016))))))
(.left false 968750000000000000000000000
(.right false 257812500000000000000000000
(.stop 159 t26988 t27008)
(.left true 1253094482421875000000000000
(.stop 95 t26995 t27009)
(.stop 95 t26996 t27009)))
(.right false 257812500000000000000000000
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27008)
(.left true 1219999694824218750000000000
(.stop 127 t26997 t27008)
(.stop 127 t26998 t27008)))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27008)
(.left true 1286764831542968750000000000
(.stop 127 t26999 t27008)
(.stop 95 t27000 t27008))))
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27009)
(.left true 1219999694824218750000000000
(.right false 283593750000000000000000000
(.stop 95 t26997 t27029)
(.stop 127 t26997 t27030))
(.right false 283593750000000000000000000
(.stop 95 t26998 t27029)
(.stop 127 t26998 t27030))))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27009)
(.left true 1286764831542968750000000000
(.right false 283593750000000000000000000
(.stop 95 t26999 t27029)
(.stop 95 t26999 t27030))
(.stop 127 t27000 t27009)))))))
(.left false 968750000000000000000000000
(.right true 213750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 63 t27004 t26932)
(.stop 63 t27005 t26932))
(.left true 1391229248046875000000000000
(.stop 95 t27004 t26931)
(.stop 63 t27005 t26931)))
(.right true 213750000000000000000000000
(.left true 1391229248046875000000000000
(.right true 124687500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t27012)
(.stop 95 t27007 t27012))
(.right false 257812500000000000000000000
(.stop 95 t27002 t27015)
(.left false 984375000000000000000000000
(.stop 63 t27006 t27016)
(.stop 95 t27007 t27016))))
(.right true 124687500000000000000000000
(.stop 63 t27003 t27012)
(.stop 95 t27003 t27010)))
(.left true 1391229248046875000000000000
(.right false 257812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t27008)
(.stop 95 t27007 t27008))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27009)
(.stop 127 t27007 t27009)))
(.right false 257812500000000000000000000
(.stop 63 t27003 t27008)
(.stop 95 t27003 t27009))))))
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26988 t26947)
(.left true 1253094482421875000000000000
(.stop 95 t26995 t26946)
(.stop 95 t26996 t26946)))
(.right true 124687500000000000000000000
(.left true 1253094482421875000000000000
(.right true 66796875000000000000000000
(.stop 95 t26989 t27026)
(.left false 984375000000000000000000000
(.stop 63 t26990 t27025)
(.stop 95 t26991 t27025)))
(.right true 66796875000000000000000000
(.stop 63 t26992 t27026)
(.left false 984375000000000000000000000
(.stop 63 t26993 t27025)
(.stop 95 t26994 t27025))))
(.left true 1253094482421875000000000000
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27023)
(.left true 1219999694824218750000000000
(.stop 95 t26997 t27023)
(.stop 95 t26998 t27023)))
(.left false 984375000000000000000000000
(.stop 95 t26990 t27024)
(.left true 1219999694824218750000000000
(.stop 95 t26997 t27024)
(.stop 95 t26998 t27024))))
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27023)
(.left true 1286764831542968750000000000
(.stop 95 t26999 t27023)
(.stop 95 t27000 t27023)))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27024)
(.left true 1286764831542968750000000000
(.stop 95 t26999 t27024)
(.stop 95 t27000 t27024)))))))
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 360937500000000000000000000
(.stop 95 t26995 t27017)
(.stop 127 t26995 t27018))
(.right false 360937500000000000000000000
(.stop 95 t26996 t27017)
(.stop 95 t26996 t27018)))
(.left true 1253094482421875000000000000
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26990 t27017)
(.left true 1219999694824218750000000000
(.right true 267187500000000000000000000
(.stop 127 t26997 t27020)
(.stop 127 t26997 t27019))
(.right true 267187500000000000000000000
(.stop 127 t26998 t27020)
(.stop 127 t26998 t27019))))
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27022)
(.left true 1219999694824218750000000000
(.stop 159 t26997 t27022)
(.stop 159 t26998 t27022)))
(.left false 984375000000000000000000000
(.stop 127 t26990 t27021)
(.left true 1219999694824218750000000000
(.stop 159 t26997 t27021)
(.stop 159 t26998 t27021)))))
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27017)
(.left true 1286764831542968750000000000
(.right true 267187500000000000000000000
(.stop 127 t26999 t27020)
(.stop 127 t26999 t27019))
(.right true 267187500000000000000000000
(.stop 95 t27000 t27020)
(.stop 127 t27000 t27019))))
(.left false 984375000000000000000000000
(.stop 255 t26993 t27018)
(.right true 267187500000000000000000000
(.left true 1286764831542968750000000000
(.stop 159 t26999 t27022)
(.stop 127 t27000 t27022))
(.left true 1286764831542968750000000000
(.stop 159 t26999 t27021)
(.stop 127 t27000 t27021))))))))
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right true 124687500000000000000000000
(.stop 63 t27004 t26947)
(.stop 63 t27004 t26946))
(.stop 63 t27005 t26828))
(.left true 1391229248046875000000000000
(.right true 124687500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t26947)
(.stop 95 t27007 t26947))
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t27023)
(.stop 95 t27007 t27023))
(.left false 984375000000000000000000000
(.stop 63 t27006 t27024)
(.stop 95 t27007 t27024))))
(.right true 124687500000000000000000000
(.stop 63 t27003 t26947)
(.stop 95 t27003 t26946))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 127 t27004 t26827)
(.stop 63 t27005 t26827))
(.left true 1391229248046875000000000000
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27017)
(.stop 319 t27007 t27017))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27018)
(.left true 1355832214355468750000000000
(.stop 127 t27031 t27018)
(.stop 95 t27032 t27018))))
(.right false 360937500000000000000000000
(.stop 95 t27003 t27017)
(.stop 95 t27003 t27018)))))))))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26925 t26846)
(.left true 358671875000000000000000000
(.stop 47 t26929 t26845)
(.stop 95 t26930 t26845)))
(.right true 124687500000000000000000000
(.stop 63 t26926 t26846)
(.left true 358671875000000000000000000
(.stop 63 t27035 t26845)
(.stop 95 t27036 t26845))))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26929 t26692)
(.stop 95 t26930 t26692))
(.left true 358671875000000000000000000
(.stop 63 t26929 t26693)
(.left true 450761718750000000000000000
(.stop 63 t27033 t26693)
(.stop 95 t27034 t26693))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t27035 t26692)
(.stop 95 t27036 t26692))
(.left true 358671875000000000000000000
(.stop 63 t27035 t26693)
(.stop 95 t27036 t26693)))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26925 t26771)
(.stop 127 t26925 t26770))
(.right true 124687500000000000000000000
(.stop 63 t26926 t26771)
(.stop 95 t26926 t26770)))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26929 t26680)
(.left true 450761718750000000000000000
(.stop 95 t27033 t26680)
(.right true 267187500000000000000000000
(.stop 95 t27034 t26701)
(.stop 95 t27034 t26699))))
(.left true 358671875000000000000000000
(.stop 95 t27035 t26680)
(.right true 267187500000000000000000000
(.stop 127 t27036 t26701)
(.left true 450761718750000000000000000
(.stop 95 t27037 t26699)
(.stop 95 t27038 t26699)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26933 t26846)
(.stop 95 t26933 t26845))
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26935 t26846)
(.stop 95 t26936 t26846))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26935 t27045)
(.stop 95 t26935 t27046))
(.right false 515625000000000000000000000
(.stop 95 t26936 t27045)
(.stop 95 t26936 t27046)))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26933 t26692)
(.left false 812500000000000000000000000
(.stop 95 t27039 t26693)
(.stop 95 t27040 t26693)))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t27041 t26692)
(.stop 95 t27042 t26692))
(.left true 842143554687500000000000000
(.stop 63 t26944 t26692)
(.stop 95 t26945 t26692)))
(.left false 812500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t27041 t26693)
(.stop 95 t27042 t26693))
(.left true 842143554687500000000000000
(.stop 95 t26944 t26693)
(.right true 267187500000000000000000000
(.stop 95 t26945 t27044)
(.stop 95 t26945 t27043)))))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26937 t26846)
(.right false 515625000000000000000000000
(.stop 63 t26937 t27045)
(.stop 95 t26937 t27046)))
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26846)
(.stop 63 t26941 t26846))
(.left true 842143554687500000000000000
(.stop 63 t26942 t26846)
(.stop 95 t26943 t26846)))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26938 t27045)
(.stop 127 t26938 t27046))
(.right false 515625000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26942 t27045)
(.stop 95 t26943 t27045))
(.left true 842143554687500000000000000
(.stop 63 t26942 t27046)
(.stop 95 t26943 t27046))))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26937 t26692)
(.right true 267187500000000000000000000
(.stop 95 t26937 t27044)
(.stop 127 t26937 t27043)))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26940 t26692)
(.stop 95 t26941 t26692))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26692)
(.stop 127 t26943 t26692)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26940 t26693)
(.right true 267187500000000000000000000
(.stop 95 t26941 t27044)
(.stop 127 t26941 t27043)))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26693)
(.right true 267187500000000000000000000
(.stop 95 t26943 t27044)
(.stop 127 t26943 t27043))))))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26933 t26771)
(.stop 95 t26933 t26770))
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26935 t26771)
(.stop 95 t26936 t26771))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26935 t26879)
(.left true 842143554687500000000000000
(.stop 63 t27041 t26880)
(.stop 63 t27042 t26880)))
(.right false 721875000000000000000000000
(.stop 127 t26936 t26879)
(.left true 842143554687500000000000000
(.stop 63 t26944 t26880)
(.stop 95 t26945 t26880))))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t27039 t26784)
(.stop 95 t27040 t26784))
(.right true 267187500000000000000000000
(.stop 191 t26933 t26872)
(.left false 812500000000000000000000000
(.stop 95 t27039 t26871)
(.stop 95 t27040 t26871))))
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t27041 t26784)
(.right true 267187500000000000000000000
(.stop 95 t27042 t26876)
(.stop 159 t27042 t26875)))
(.left true 842143554687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t27041 t26872)
(.stop 127 t27041 t26871))
(.right true 267187500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t27050 t26872)
(.stop 127 t27051 t26872))
(.left true 893944091796875000000000000
(.stop 127 t27047 t26871)
(.left false 781250000000000000000000000
(.stop 127 t27048 t26871)
(.stop 127 t27049 t26871))))))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26944 t26784)
(.right true 267187500000000000000000000
(.stop 127 t26945 t26876)
(.stop 159 t26945 t26875)))
(.left true 842143554687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t26944 t26872)
(.stop 95 t26944 t26871))
(.right true 267187500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t27054 t26872)
(.stop 127 t27055 t26872))
(.left true 893944091796875000000000000
(.stop 127 t27052 t26871)
(.stop 191 t27053 t26871))))))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26937 t26771)
(.stop 95 t26937 t26770))
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26771)
(.stop 63 t26941 t26771))
(.left true 842143554687500000000000000
(.stop 63 t26942 t26771)
(.stop 95 t26943 t26771)))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26879)
(.stop 95 t26941 t26879))
(.left true 842143554687500000000000000
(.stop 63 t26940 t26880)
(.stop 95 t26941 t26880)))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26942 t26879)
(.stop 95 t26943 t26879))
(.left true 842143554687500000000000000
(.stop 63 t26942 t26880)
(.stop 95 t26943 t26880))))))
(.left true 745449218750000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26937 t26876)
(.stop 127 t26937 t26872))
(.right false 721875000000000000000000000
(.stop 127 t26937 t26875)
(.left false 937500000000000000000000000
(.stop 95 t27056 t26871)
(.stop 95 t27057 t26871))))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26940 t26784)
(.right true 267187500000000000000000000
(.stop 127 t26941 t26876)
(.stop 159 t26941 t26875)))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26784)
(.right true 267187500000000000000000000
(.stop 127 t26943 t26876)
(.stop 127 t26943 t26875))))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 127 t26940 t26785)
(.right true 267187500000000000000000000
(.stop 159 t26941 t26872)
(.left true 893944091796875000000000000
(.stop 95 t27058 t26871)
(.stop 159 t27059 t26871))))
(.right true 267187500000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26942 t26872)
(.stop 127 t26943 t26872))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26871)
(.stop 159 t26943 t26871)))))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 515625000000000000000000000
(.stop 63 t26955 t26849)
(.stop 95 t26955 t26850))
(.right false 515625000000000000000000000
(.stop 63 t26956 t26849)
(.stop 63 t26956 t26850)))
(.right false 515625000000000000000000000
(.left true 1063159179687500000000000000
(.right true 124687500000000000000000000
(.stop 63 t26950 t27072)
(.stop 63 t26950 t27045))
(.right true 124687500000000000000000000
(.stop 63 t26951 t27072)
(.stop 63 t26951 t27045)))
(.left true 1063159179687500000000000000
(.right true 124687500000000000000000000
(.stop 63 t26950 t27073)
(.stop 95 t26950 t27046))
(.right true 124687500000000000000000000
(.stop 63 t26951 t27073)
(.stop 95 t26951 t27046)))))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 95 t26955 t26692)
(.stop 95 t26956 t26692))
(.left true 1063159179687500000000000000
(.left false 843750000000000000000000000
(.stop 95 t27060 t26692)
(.stop 127 t27061 t26692))
(.left false 843750000000000000000000000
(.stop 95 t27062 t26692)
(.stop 127 t27063 t26692))))
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.left false 781250000000000000000000000
(.stop 95 t27064 t26693)
(.stop 127 t27065 t26693))
(.left false 781250000000000000000000000
(.stop 95 t27066 t26693)
(.stop 95 t27067 t26693)))
(.left true 1063159179687500000000000000
(.right true 267187500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t27060 t27044)
(.stop 127 t27061 t27044))
(.left false 843750000000000000000000000
(.stop 127 t27060 t27043)
(.stop 159 t27061 t27043)))
(.left false 843750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t27068 t26693)
(.stop 95 t27069 t26693))
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27070 t27044)
(.stop 127 t27070 t27043))
(.stop 159 t27071 t26693)))))))
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.left true 1321010742187500000000000000
(.right false 515625000000000000000000000
(.stop 47 t26957 t26849)
(.stop 63 t26957 t26850))
(.stop 63 t26958 t26679))
(.left true 1321010742187500000000000000
(.right false 515625000000000000000000000
(.stop 63 t26957 t26692)
(.stop 127 t26957 t26693))
(.right false 515625000000000000000000000
(.stop 47 t26958 t26692)
(.stop 63 t26958 t26693))))
(.right true 213750000000000000000000000
(.left true 1321010742187500000000000000
(.right false 515625000000000000000000000
(.stop 95 t26953 t26849)
(.right true 124687500000000000000000000
(.stop 47 t26953 t27073)
(.stop 95 t26953 t27046)))
(.right false 515625000000000000000000000
(.stop 63 t26954 t26849)
(.stop 63 t26954 t26850)))
(.right false 515625000000000000000000000
(.left true 1321010742187500000000000000
(.left false 843750000000000000000000000
(.stop 63 t27074 t26692)
(.stop 95 t27075 t26692))
(.stop 63 t26954 t26692))
(.left true 1321010742187500000000000000
(.left false 843750000000000000000000000
(.stop 127 t27074 t26693)
(.left true 1253094482421875000000000000
(.stop 127 t27076 t26693)
(.stop 95 t27077 t26693)))
(.stop 95 t26954 t26693))))))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26948 t26771)
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.stop 63 t26955 t26879)
(.stop 95 t26955 t26880))
(.right false 721875000000000000000000000
(.stop 63 t26956 t26879)
(.stop 95 t26956 t26880))))
(.right true 124687500000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26950 t26771)
(.stop 95 t26951 t26771))
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.stop 95 t26950 t26879)
(.left false 843750000000000000000000000
(.stop 95 t27060 t26880)
(.stop 95 t27061 t26880)))
(.right false 721875000000000000000000000
(.stop 127 t26951 t26879)
(.left false 843750000000000000000000000
(.stop 95 t27062 t26880)
(.stop 95 t27063 t26880))))))
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t27064 t26876)
(.stop 127 t27065 t26876))
(.left false 781250000000000000000000000
(.stop 159 t27064 t26875)
(.left true 1004451904296875000000000000
(.stop 95 t27078 t26875)
(.stop 127 t27079 t26875))))
(.right true 267187500000000000000000000
(.left false 781250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 95 t27080 t26872)
(.stop 127 t27081 t26872))
(.left true 1004451904296875000000000000
(.stop 127 t27078 t26872)
(.stop 127 t27079 t26872)))
(.left false 781250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 191 t27080 t26871)
(.right false 773437500000000000000000000
(.stop 127 t27081 t26911)
(.stop 159 t27081 t26912)))
(.left true 1004451904296875000000000000
(.stop 255 t27078 t26871)
(.right false 773437500000000000000000000
(.stop 127 t27079 t26911)
(.stop 191 t27079 t26912))))))
(.right false 721875000000000000000000000
(.left false 781250000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t27082 t26784)
(.stop 95 t27083 t26784))
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27084 t26876)
(.stop 127 t27084 t26875))
(.stop 159 t27085 t26784)))
(.left false 781250000000000000000000000
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27082 t26872)
(.right false 773437500000000000000000000
(.stop 95 t27082 t26911)
(.stop 159 t27082 t26912)))
(.right true 267187500000000000000000000
(.stop 95 t27083 t26872)
(.right false 773437500000000000000000000
(.stop 95 t27083 t26911)
(.stop 127 t27083 t26912))))
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 127 t27084 t26872)
(.right false 773437500000000000000000000
(.stop 127 t27084 t26911)
(.stop 255 t27084 t26912)))
(.right true 267187500000000000000000000
(.stop 127 t27085 t26872)
(.right false 773437500000000000000000000
(.stop 127 t27085 t26911)
(.stop 191 t27085 t26912)))))))
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t27060 t26876)
(.left true 1004451904296875000000000000
(.stop 95 t27088 t26876)
(.stop 127 t27089 t26876)))
(.left false 843750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27086 t26875)
(.stop 127 t27087 t26875))
(.left true 1004451904296875000000000000
(.stop 127 t27088 t26875)
(.stop 159 t27089 t26875))))
(.right true 267187500000000000000000000
(.left false 843750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27086 t26872)
(.stop 255 t27087 t26872))
(.left true 1004451904296875000000000000
(.stop 127 t27088 t26872)
(.right false 773437500000000000000000000
(.stop 127 t27089 t27092)
(.stop 127 t27089 t27093))))
(.left false 843750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 255 t27086 t26871)
(.right false 773437500000000000000000000
(.stop 127 t27087 t26911)
(.stop 255 t27087 t26912)))
(.left true 1004451904296875000000000000
(.stop 191 t27088 t26871)
(.right false 773437500000000000000000000
(.stop 159 t27089 t26911)
(.left true 1033517761230468750000000000
(.stop 159 t27090 t26912)
(.stop 159 t27091 t26912)))))))
(.right false 721875000000000000000000000
(.left false 843750000000000000000000000
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27068 t26876)
(.stop 159 t27068 t26875))
(.right true 267187500000000000000000000
(.stop 95 t27069 t26876)
(.stop 127 t27069 t26875)))
(.right true 267187500000000000000000000
(.left true 1124168701171875000000000000
(.stop 127 t27070 t26876)
(.stop 127 t27071 t26876))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 127 t27070 t27094)
(.stop 127 t27070 t27095))
(.right false 670312500000000000000000000
(.stop 95 t27071 t27094)
(.stop 127 t27071 t27095)))))
(.right true 267187500000000000000000000
(.left false 843750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 95 t27068 t27092)
(.stop 127 t27068 t27093))
(.right false 773437500000000000000000000
(.stop 95 t27069 t27092)
(.stop 127 t27069 t27093)))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27070 t27092)
(.stop 191 t27070 t27093))
(.right false 773437500000000000000000000
(.stop 127 t27071 t27092)
(.stop 159 t27071 t27093))))
(.left false 843750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 159 t27068 t26911)
(.left true 1093376159667968750000000000
(.stop 191 t27096 t26912)
(.stop 191 t27097 t26912)))
(.right false 773437500000000000000000000
(.stop 127 t27069 t26911)
(.left true 1155536804199218750000000000
(.stop 191 t27098 t26912)
(.stop 159 t27099 t26912))))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 191 t27070 t26911)
(.left true 1093376159667968750000000000
(.stop 255 t27100 t26912)
(.left false 859375000000000000000000000
(.stop 159 t27101 t26912)
(.stop 159 t27102 t26912))))
(.right false 773437500000000000000000000
(.stop 159 t27071 t26911)
(.left true 1155536804199218750000000000
(.left false 859375000000000000000000000
(.stop 159 t27103 t26912)
(.stop 159 t27104 t26912))
(.stop 255 t27105 t26912))))))))))
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.left true 1321010742187500000000000000
(.right true 124687500000000000000000000
(.stop 47 t26957 t26771)
(.right false 721875000000000000000000000
(.stop 63 t26957 t26879)
(.stop 63 t26957 t26880)))
(.right false 721875000000000000000000000
(.stop 47 t26958 t26923)
(.stop 63 t26958 t26924)))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t27106 t26784)
(.left true 1253094482421875000000000000
(.stop 95 t27107 t26784)
(.stop 63 t27108 t26784)))
(.left false 781250000000000000000000000
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27109 t26872)
(.stop 127 t27109 t26871))
(.stop 95 t27110 t26785))
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27107 t26872)
(.stop 159 t27107 t26871))
(.stop 95 t27108 t26785))))
(.right false 721875000000000000000000000
(.stop 63 t26958 t26784)
(.stop 127 t26958 t26785))))
(.right true 213750000000000000000000000
(.left true 1321010742187500000000000000
(.right true 124687500000000000000000000
(.stop 63 t26953 t26771)
(.right false 721875000000000000000000000
(.left false 843750000000000000000000000
(.stop 63 t27074 t26879)
(.stop 95 t27075 t26879))
(.left false 843750000000000000000000000
(.stop 63 t27074 t26880)
(.stop 95 t27075 t26880))))
(.right false 721875000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t26954 t27119)
(.stop 63 t26954 t26879))
(.right true 124687500000000000000000000
(.stop 47 t26954 t27120)
(.stop 95 t26954 t26880))))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 843750000000000000000000000
(.left true 1253094482421875000000000000
(.stop 255 t27111 t26784)
(.stop 95 t27112 t26784))
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27076 t26876)
(.stop 159 t27076 t26875))
(.stop 127 t27077 t26784)))
(.left false 843750000000000000000000000
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.stop 127 t27111 t26872)
(.right false 773437500000000000000000000
(.stop 127 t27111 t26911)
(.stop 159 t27111 t26912)))
(.right true 267187500000000000000000000
(.stop 95 t27112 t26872)
(.stop 127 t27112 t26871)))
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t27076 t27092)
(.stop 127 t27076 t27093))
(.right false 773437500000000000000000000
(.stop 159 t27076 t26911)
(.left true 1219999694824218750000000000
(.stop 159 t27113 t26912)
(.stop 127 t27114 t26912))))
(.right true 267187500000000000000000000
(.stop 95 t27077 t26872)
(.stop 159 t27077 t26871)))))
(.right false 721875000000000000000000000
(.left false 843750000000000000000000000
(.stop 63 t27115 t26784)
(.stop 95 t27116 t26784))
(.left false 843750000000000000000000000
(.stop 95 t27115 t26785)
(.left true 1391229248046875000000000000
(.stop 95 t27117 t26785)
(.stop 63 t27118 t26785)))))))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 1063159179687500000000000000
(.right false 515625000000000000000000000
(.stop 63 t26959 t27072)
(.stop 63 t26959 t27073))
(.right false 515625000000000000000000000
(.stop 95 t26960 t27072)
(.stop 95 t26960 t27073)))
(.right false 515625000000000000000000000
(.left true 1063159179687500000000000000
(.stop 95 t26959 t27045)
(.left false 906250000000000000000000000
(.stop 95 t26961 t27045)
(.stop 95 t26962 t27045)))
(.left true 1063159179687500000000000000
(.left false 906250000000000000000000000
(.stop 95 t27121 t27046)
(.stop 95 t27124 t27046))
(.left false 906250000000000000000000000
(.stop 95 t26961 t27046)
(.left true 1124168701171875000000000000
(.stop 95 t27127 t27046)
(.stop 95 t27128 t27046))))))
(.right true 124687500000000000000000000
(.left true 1063159179687500000000000000
(.right false 515625000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t27072)
(.stop 95 t26964 t27072))
(.left false 968750000000000000000000000
(.stop 63 t26963 t27073)
(.stop 95 t26964 t27073)))
(.right false 515625000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26965 t27072)
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27072)
(.right true 66796875000000000000000000
(.stop 63 t26967 t27164)
(.stop 95 t26967 t27163))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 63 t26974 t27073)
(.stop 63 t26975 t27073))
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27073)
(.right true 66796875000000000000000000
(.stop 63 t26967 t27166)
(.stop 95 t26967 t27165))))))
(.right false 515625000000000000000000000
(.left true 1063159179687500000000000000
(.left false 968750000000000000000000000
(.stop 95 t26963 t27045)
(.left true 1004451904296875000000000000
(.stop 95 t27145 t27045)
(.stop 95 t27146 t27045)))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27045)
(.stop 127 t26975 t27045))
(.left true 1124168701171875000000000000
(.right false 464062500000000000000000000
(.stop 95 t26966 t27151)
(.stop 95 t26966 t27152))
(.right false 464062500000000000000000000
(.right true 173671875000000000000000000
(.stop 95 t26967 t27154)
(.stop 127 t26967 t27153))
(.right true 173671875000000000000000000
(.stop 95 t26967 t27156)
(.stop 127 t26967 t27155))))))
(.left true 1063159179687500000000000000
(.left false 968750000000000000000000000
(.stop 95 t26963 t27046)
(.left true 1004451904296875000000000000
(.stop 95 t27145 t27046)
(.stop 95 t27146 t27046)))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27046)
(.right true 173671875000000000000000000
(.stop 95 t26975 t27158)
(.stop 95 t26975 t27157)))
(.left true 1124168701171875000000000000
(.right true 173671875000000000000000000
(.stop 95 t26966 t27158)
(.stop 127 t26966 t27157))
(.right true 173671875000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t26967 t27161)
(.stop 95 t26967 t27162))
(.right false 567187500000000000000000000
(.stop 127 t26967 t27159)
(.stop 127 t26967 t27160)))))))))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.left false 906250000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t27121 t27122)
(.stop 95 t27121 t27123))
(.right false 464062500000000000000000000
(.stop 95 t27124 t27122)
(.stop 127 t27124 t27123)))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.stop 127 t27125 t26692)
(.stop 127 t27126 t26692))
(.left true 1124168701171875000000000000
(.right false 464062500000000000000000000
(.stop 95 t27127 t27122)
(.stop 95 t27127 t27123))
(.right false 464062500000000000000000000
(.stop 95 t27128 t27122)
(.stop 127 t27128 t27123)))))
(.left true 1063159179687500000000000000
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t26963 t27131)
(.stop 95 t26963 t27132))
(.right false 464062500000000000000000000
(.stop 127 t26964 t27131)
(.stop 127 t26964 t27132)))
(.left false 968750000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t26963 t27129)
(.stop 127 t26963 t27130))
(.right false 464062500000000000000000000
(.stop 127 t26964 t27129)
(.stop 127 t26964 t27130))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 464062500000000000000000000
(.stop 127 t26974 t27122)
(.right true 267187500000000000000000000
(.stop 95 t26974 t27132)
(.stop 127 t26974 t27130)))
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26975 t27131)
(.stop 127 t26975 t27129))
(.right true 267187500000000000000000000
(.stop 127 t26975 t27132)
(.stop 159 t26975 t27130))))
(.left true 1124168701171875000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26966 t27131)
(.stop 127 t26966 t27129))
(.right true 267187500000000000000000000
(.stop 127 t26966 t27132)
(.stop 159 t26966 t27130)))
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26978 t27131)
(.left true 1155536804199218750000000000
(.stop 127 t27013 t27131)
(.stop 127 t27014 t27131)))
(.left false 984375000000000000000000000
(.stop 127 t26978 t27129)
(.left true 1155536804199218750000000000
(.stop 127 t27013 t27129)
(.stop 159 t27014 t27129))))
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26978 t27132)
(.right true 244921875000000000000000000
(.stop 127 t26979 t27134)
(.stop 159 t26979 t27133)))
(.left false 984375000000000000000000000
(.stop 159 t26978 t27130)
(.left true 1155536804199218750000000000
(.stop 127 t27013 t27130)
(.stop 159 t27014 t27130)))))))))
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.right true 267187500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t27121 t27044)
(.left true 1004451904296875000000000000
(.stop 95 t27137 t27044)
(.stop 95 t27138 t27044)))
(.left false 906250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 95 t27135 t27043)
(.stop 127 t27136 t27043))
(.left true 1004451904296875000000000000
(.stop 95 t27137 t27043)
(.stop 127 t27138 t27043))))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right true 267187500000000000000000000
(.stop 127 t27125 t27044)
(.stop 159 t27125 t27043))
(.right true 267187500000000000000000000
(.stop 95 t27126 t27044)
(.stop 159 t27126 t27043)))
(.right true 267187500000000000000000000
(.left true 1124168701171875000000000000
(.stop 159 t27127 t27044)
(.right false 567187500000000000000000000
(.stop 95 t27128 t27141)
(.stop 127 t27128 t27142)))
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 127 t27127 t27139)
(.stop 127 t27127 t27140))
(.right false 567187500000000000000000000
(.stop 127 t27128 t27139)
(.stop 159 t27128 t27140))))))
(.left true 1063159179687500000000000000
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 95 t27143 t27044)
(.stop 127 t27144 t27044))
(.left true 1004451904296875000000000000
(.stop 95 t27145 t27044)
(.stop 127 t27146 t27044)))
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 95 t27143 t27043)
(.stop 127 t27144 t27043))
(.left true 1004451904296875000000000000
(.stop 95 t27145 t27043)
(.stop 159 t27146 t27043))))
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 127 t26974 t27141)
(.stop 127 t26974 t27142))
(.right false 567187500000000000000000000
(.stop 159 t26975 t27141)
(.right true 244921875000000000000000000
(.stop 95 t26975 t27148)
(.stop 127 t26975 t27147))))
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 159 t26966 t27141)
(.stop 159 t26966 t27142))
(.right false 567187500000000000000000000
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26978 t27150)
(.stop 127 t26979 t27150))
(.left false 984375000000000000000000000
(.stop 127 t26978 t27149)
(.stop 159 t26979 t27149)))
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26978 t27148)
(.stop 127 t26979 t27148))
(.left false 984375000000000000000000000
(.stop 127 t26978 t27147)
(.stop 159 t26979 t27147))))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 127 t26974 t27139)
(.stop 159 t26974 t27140))
(.right false 567187500000000000000000000
(.stop 191 t26975 t27139)
(.stop 255 t26975 t27140)))
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 159 t26966 t27139)
(.stop 159 t26966 t27140))
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 191 t26978 t27139)
(.left true 1155536804199218750000000000
(.stop 127 t27013 t27139)
(.stop 159 t27014 t27139)))
(.left false 984375000000000000000000000
(.stop 191 t26978 t27140)
(.left true 1155536804199218750000000000
(.stop 159 t27013 t27140)
(.stop 191 t27014 t27140)))))))))))
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.left true 1321010742187500000000000000
(.right false 515625000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26982 t27072)
(.left false 906250000000000000000000000
(.stop 63 t26983 t27045)
(.stop 95 t26984 t27045)))
(.right true 124687500000000000000000000
(.stop 95 t26982 t27073)
(.left false 906250000000000000000000000
(.stop 95 t26983 t27046)
(.left true 1253094482421875000000000000
(.stop 95 t27027 t27046)
(.stop 95 t27028 t27046)))))
(.right false 515625000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26986 t26849)
(.right true 124687500000000000000000000
(.stop 63 t26987 t27072)
(.stop 63 t26987 t27045)))
(.right true 124687500000000000000000000
(.stop 95 t26985 t27073)
(.left false 906250000000000000000000000
(.stop 63 t26986 t27046)
(.stop 95 t26987 t27046)))))
(.right false 515625000000000000000000000
(.left true 1321010742187500000000000000
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.stop 95 t27167 t26692)
(.stop 95 t27168 t26692))
(.left true 1253094482421875000000000000
(.right false 464062500000000000000000000
(.stop 95 t27027 t27122)
(.stop 95 t27027 t27123))
(.stop 191 t27028 t26692)))
(.left false 906250000000000000000000000
(.stop 63 t26986 t26692)
(.left true 1391229248046875000000000000
(.stop 95 t27169 t26692)
(.stop 63 t27170 t26692))))
(.left true 1321010742187500000000000000
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27167 t27044)
(.stop 127 t27167 t27043))
(.stop 127 t27168 t26693))
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t27027 t27141)
(.stop 127 t27027 t27142))
(.right false 567187500000000000000000000
(.stop 127 t27027 t27139)
(.stop 127 t27027 t27140)))
(.right true 267187500000000000000000000
(.stop 127 t27028 t27044)
(.stop 159 t27028 t27043))))
(.left false 906250000000000000000000000
(.stop 95 t26986 t26693)
(.left true 1391229248046875000000000000
(.stop 95 t27169 t26693)
(.stop 63 t27170 t26693))))))
(.right true 213750000000000000000000000
(.left true 1321010742187500000000000000
(.right false 515625000000000000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26988 t27072)
(.left true 1253094482421875000000000000
(.right true 66796875000000000000000000
(.stop 95 t26989 t27164)
(.left false 984375000000000000000000000
(.stop 63 t26990 t27163)
(.stop 95 t26991 t27163)))
(.right true 66796875000000000000000000
(.stop 95 t26992 t27164)
(.left false 984375000000000000000000000
(.stop 63 t26993 t27163)
(.stop 95 t26994 t27163)))))
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.stop 127 t26995 t27045)
(.stop 95 t26996 t27045))
(.left true 1253094482421875000000000000
(.right false 464062500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27151)
(.right true 173671875000000000000000000
(.stop 95 t26991 t27154)
(.stop 127 t26991 t27153)))
(.right true 173671875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27156)
(.stop 95 t26991 t27156))
(.left false 984375000000000000000000000
(.stop 95 t26990 t27155)
(.stop 127 t26991 t27155))))
(.right false 464062500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27151)
(.right true 173671875000000000000000000
(.stop 95 t26994 t27154)
(.stop 127 t26994 t27153)))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27152)
(.right true 173671875000000000000000000
(.stop 95 t26994 t27156)
(.stop 127 t26994 t27155)))))))
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.stop 63 t26995 t27073)
(.stop 63 t26996 t27073))
(.left true 1253094482421875000000000000
(.right true 66796875000000000000000000
(.stop 95 t26989 t27166)
(.left false 984375000000000000000000000
(.stop 63 t26990 t27165)
(.stop 95 t26991 t27165)))
(.right true 66796875000000000000000000
(.stop 95 t26992 t27166)
(.left false 984375000000000000000000000
(.stop 63 t26993 t27165)
(.stop 95 t26994 t27165)))))
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 567187500000000000000000000
(.stop 95 t26995 t27173)
(.stop 95 t26995 t27174))
(.stop 159 t26996 t27046))
(.left true 1253094482421875000000000000
(.right true 173671875000000000000000000
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27161)
(.stop 95 t26991 t27161))
(.stop 127 t26989 t27162))
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27159)
(.stop 127 t26991 t27159))
(.left false 984375000000000000000000000
(.stop 95 t26990 t27160)
(.stop 127 t26991 t27160))))
(.right false 567187500000000000000000000
(.right true 173671875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27161)
(.stop 95 t26994 t27161))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27159)
(.stop 127 t26994 t27159)))
(.right true 173671875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27162)
(.stop 95 t26994 t27162))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27160)
(.stop 127 t26994 t27160))))))))
(.right false 515625000000000000000000000
(.left false 968750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t27001 t27072)
(.left true 1391229248046875000000000000
(.stop 95 t27004 t27045)
(.stop 63 t27005 t27045)))
(.right true 124687500000000000000000000
(.left true 1391229248046875000000000000
(.right true 66796875000000000000000000
(.stop 63 t27002 t27164)
(.stop 95 t27002 t27163))
(.stop 95 t27003 t27072))
(.left true 1391229248046875000000000000
(.right false 464062500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27151)
(.stop 95 t27007 t27151))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27152)
(.stop 95 t27007 t27152)))
(.stop 95 t27003 t27045))))
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t27001 t27073)
(.left true 1391229248046875000000000000
(.right true 66796875000000000000000000
(.stop 63 t27002 t27166)
(.stop 95 t27002 t27165))
(.stop 95 t27003 t27073)))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 95 t27004 t27046)
(.stop 63 t27005 t27046))
(.left true 1391229248046875000000000000
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27173)
(.stop 95 t27007 t27173))
(.right true 173671875000000000000000000
(.stop 95 t27002 t27162)
(.stop 95 t27002 t27160)))
(.stop 95 t27003 t27046))))))
(.right false 515625000000000000000000000
(.left true 1321010742187500000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26995 t27131)
(.stop 127 t26995 t27129))
(.right true 267187500000000000000000000
(.stop 127 t26995 t27132)
(.stop 159 t26995 t27130)))
(.right false 464062500000000000000000000
(.stop 191 t26996 t27122)
(.right true 267187500000000000000000000
(.stop 127 t26996 t27132)
(.stop 127 t26996 t27130))))
(.left true 1253094482421875000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26990 t27131)
(.left true 1219999694824218750000000000
(.right true 244921875000000000000000000
(.stop 127 t26997 t27172)
(.stop 127 t26997 t27171))
(.right true 244921875000000000000000000
(.stop 127 t26998 t27172)
(.stop 127 t26998 t27171))))
(.left false 984375000000000000000000000
(.stop 127 t26990 t27129)
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27129)
(.stop 191 t26998 t27129))))
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26990 t27132)
(.left true 1219999694824218750000000000
(.right true 244921875000000000000000000
(.stop 127 t26997 t27134)
(.stop 127 t26997 t27133))
(.right true 244921875000000000000000000
(.stop 127 t26998 t27134)
(.stop 127 t26998 t27133))))
(.left false 984375000000000000000000000
(.stop 159 t26990 t27130)
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27130)
(.stop 191 t26998 t27130)))))
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26993 t27131)
(.left true 1286764831542968750000000000
(.right true 244921875000000000000000000
(.stop 95 t26999 t27172)
(.stop 127 t26999 t27171))
(.stop 127 t27000 t27131)))
(.left false 984375000000000000000000000
(.stop 127 t26993 t27129)
(.left true 1286764831542968750000000000
(.stop 159 t26999 t27129)
(.stop 127 t27000 t27129))))
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26993 t27132)
(.left true 1286764831542968750000000000
(.right true 244921875000000000000000000
(.stop 127 t26999 t27134)
(.stop 127 t26999 t27133))
(.stop 127 t27000 t27132)))
(.left false 984375000000000000000000000
(.stop 159 t26993 t27130)
(.left true 1286764831542968750000000000
(.stop 191 t26999 t27130)
(.stop 127 t27000 t27130)))))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right false 464062500000000000000000000
(.stop 95 t27004 t27122)
(.stop 95 t27004 t27123))
(.stop 95 t27005 t26692))
(.left true 1391229248046875000000000000
(.right false 464062500000000000000000000
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27131)
(.stop 127 t27007 t27131))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27129)
(.stop 127 t27007 t27129)))
(.right true 267187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27132)
(.stop 127 t27007 t27132))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27130)
(.stop 127 t27007 t27130))))
(.right false 464062500000000000000000000
(.stop 95 t27003 t27122)
(.stop 95 t27003 t27123)))))
(.left true 1321010742187500000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t26995 t27141)
(.stop 255 t26995 t27142))
(.right false 567187500000000000000000000
(.stop 159 t26995 t27139)
(.stop 255 t26995 t27140)))
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t26996 t27141)
(.stop 127 t26996 t27142))
(.right false 567187500000000000000000000
(.stop 159 t26996 t27139)
(.stop 159 t26996 t27140))))
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t26990 t27141)
(.right true 244921875000000000000000000
(.stop 159 t26991 t27150)
(.left true 1219999694824218750000000000
(.stop 127 t26997 t27149)
(.stop 127 t26998 t27149))))
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27148)
(.stop 127 t26991 t27148))
(.left false 984375000000000000000000000
(.stop 127 t26990 t27147)
(.stop 191 t26991 t27147))))
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t26990 t27139)
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27139)
(.stop 191 t26998 t27139)))
(.left false 984375000000000000000000000
(.stop 191 t26990 t27140)
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27140)
(.stop 191 t26998 t27140)))))
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26993 t27141)
(.left true 1286764831542968750000000000
(.right true 244921875000000000000000000
(.stop 127 t26999 t27150)
(.stop 127 t26999 t27149))
(.stop 127 t27000 t27141)))
(.left false 984375000000000000000000000
(.stop 159 t26993 t27142)
(.right true 244921875000000000000000000
(.stop 127 t26994 t27148)
(.stop 159 t26994 t27147))))
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t26993 t27139)
(.left true 1286764831542968750000000000
(.stop 191 t26999 t27139)
(.stop 159 t27000 t27139)))
(.left false 984375000000000000000000000
(.stop 159 t26993 t27140)
(.left true 1286764831542968750000000000
(.stop 159 t26999 t27140)
(.stop 159 t27000 t27140)))))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right true 267187500000000000000000000
(.stop 127 t27004 t27044)
(.stop 127 t27004 t27043))
(.stop 95 t27005 t26693))
(.left true 1391229248046875000000000000
(.right true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27141)
(.stop 127 t27007 t27141))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27142)
(.stop 127 t27007 t27142)))
(.right false 567187500000000000000000000
(.stop 191 t27002 t27139)
(.stop 191 t27002 t27140)))
(.right true 267187500000000000000000000
(.stop 127 t27003 t27044)
(.stop 127 t27003 t27043)))))))))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.stop 63 t26959 t27119)
(.stop 95 t26959 t27120))
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26961 t27119)
(.stop 63 t26962 t27119))
(.left false 906250000000000000000000000
(.stop 63 t26961 t27120)
(.stop 95 t26962 t27120))))
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t27121 t26879)
(.stop 95 t27124 t26879))
(.left false 906250000000000000000000000
(.stop 95 t27121 t26880)
(.stop 127 t27124 t26880)))
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t26961 t26879)
(.left true 1124168701171875000000000000
(.stop 95 t27127 t26879)
(.stop 95 t27128 t26879)))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t27125 t26880)
(.stop 95 t27126 t26880))
(.left true 1124168701171875000000000000
(.stop 95 t27127 t26880)
(.stop 127 t27128 t26880))))))
(.right true 124687500000000000000000000
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t27119)
(.stop 95 t26964 t27119))
(.left false 968750000000000000000000000
(.stop 95 t26963 t27120)
(.stop 95 t26964 t27120)))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 63 t26974 t27119)
(.stop 95 t26975 t27119))
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27119)
(.right true 66796875000000000000000000
(.stop 63 t26967 t27231)
(.stop 95 t26967 t27230))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 63 t26974 t27120)
(.stop 95 t26975 t27120))
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27120)
(.right true 66796875000000000000000000
(.stop 63 t26967 t27233)
(.stop 95 t26967 t27232))))))
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t26963 t26879)
(.left true 1004451904296875000000000000
(.stop 95 t27145 t26879)
(.stop 95 t27146 t26879)))
(.left false 968750000000000000000000000
(.stop 127 t26963 t26880)
(.right true 173671875000000000000000000
(.stop 95 t26964 t27219)
(.stop 95 t26964 t27218))))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 127 t26974 t26879)
(.right true 173671875000000000000000000
(.stop 95 t26975 t27221)
(.stop 95 t26975 t27220)))
(.left true 1124168701171875000000000000
(.right true 173671875000000000000000000
(.stop 95 t26966 t27221)
(.stop 95 t26966 t27220))
(.right true 173671875000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26967 t27224)
(.stop 95 t26967 t27225))
(.right false 670312500000000000000000000
(.stop 127 t26967 t27222)
(.stop 127 t26967 t27223)))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right true 173671875000000000000000000
(.stop 95 t26974 t27219)
(.stop 95 t26974 t27218))
(.right true 173671875000000000000000000
(.stop 95 t26975 t27219)
(.stop 127 t26975 t27218)))
(.left true 1124168701171875000000000000
(.right true 173671875000000000000000000
(.stop 95 t26966 t27219)
(.stop 95 t26966 t27218))
(.right true 173671875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26967 t27228)
(.stop 95 t26967 t27229))
(.right false 773437500000000000000000000
(.stop 127 t26967 t27226)
(.stop 127 t26967 t27227)))))))))
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 906250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 95 t27135 t26876)
(.stop 127 t27136 t26876))
(.left true 1004451904296875000000000000
(.stop 95 t27137 t26876)
(.stop 127 t27138 t26876)))
(.left false 906250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27135 t26875)
(.stop 159 t27136 t26875))
(.left true 1004451904296875000000000000
(.stop 127 t27137 t26875)
(.stop 191 t27138 t26875))))
(.right true 267187500000000000000000000
(.left false 906250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27135 t26872)
(.right true 244921875000000000000000000
(.stop 95 t27136 t27176)
(.stop 127 t27136 t27175)))
(.left true 1004451904296875000000000000
(.stop 127 t27137 t26872)
(.right true 244921875000000000000000000
(.stop 95 t27138 t27176)
(.stop 127 t27138 t27175))))
(.left false 906250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 159 t27135 t26871)
(.right false 773437500000000000000000000
(.stop 159 t27136 t26911)
(.stop 255 t27136 t26912)))
(.left true 1004451904296875000000000000
(.stop 159 t27137 t26871)
(.right false 773437500000000000000000000
(.stop 159 t27138 t26911)
(.stop 191 t27138 t26912))))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 95 t27125 t27177)
(.stop 127 t27125 t27178))
(.right false 670312500000000000000000000
(.stop 95 t27126 t27177)
(.stop 127 t27126 t27178)))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 127 t27127 t27177)
(.stop 127 t27127 t27178))
(.right false 670312500000000000000000000
(.stop 127 t27128 t27177)
(.stop 159 t27128 t27178))))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 127 t27125 t27094)
(.stop 159 t27125 t27095))
(.right false 670312500000000000000000000
(.stop 127 t27126 t27094)
(.stop 159 t27126 t27095)))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 159 t27127 t27094)
(.stop 159 t27127 t27095))
(.right false 670312500000000000000000000
(.stop 159 t27128 t27094)
(.stop 319 t27128 t27095)))))
(.right true 267187500000000000000000000
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 159 t27125 t27092)
(.right true 244921875000000000000000000
(.stop 95 t27125 t27197)
(.stop 127 t27125 t27196)))
(.right false 773437500000000000000000000
(.stop 159 t27126 t27092)
(.right true 244921875000000000000000000
(.stop 95 t27126 t27197)
(.stop 127 t27126 t27196))))
(.left true 1124168701171875000000000000
(.right true 244921875000000000000000000
(.stop 127 t27127 t27176)
(.right false 773437500000000000000000000
(.stop 127 t27127 t27198)
(.stop 159 t27127 t27196)))
(.right false 773437500000000000000000000
(.right true 244921875000000000000000000
(.stop 95 t27128 t27199)
(.stop 127 t27128 t27198))
(.right true 244921875000000000000000000
(.stop 127 t27128 t27197)
(.stop 159 t27128 t27196)))))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 255 t27125 t26911)
(.left true 1093376159667968750000000000
(.stop 255 t27179 t26912)
(.left false 890625000000000000000000000
(.stop 191 t27180 t26912)
(.stop 191 t27181 t26912))))
(.right false 773437500000000000000000000
(.stop 359 t27126 t26911)
(.left true 1155536804199218750000000000
(.left false 890625000000000000000000000
(.stop 159 t27182 t26912)
(.stop 191 t27183 t26912))
(.left false 890625000000000000000000000
(.stop 159 t27184 t26912)
(.stop 159 t27185 t26912)))))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.left true 1093376159667968750000000000
(.stop 159 t27186 t26911)
(.stop 191 t27187 t26911))
(.left true 1093376159667968750000000000
(.stop 191 t27186 t26912)
(.left false 921875000000000000000000000
(.stop 191 t27188 t26912)
(.stop 159 t27189 t26912))))
(.right false 773437500000000000000000000
(.left true 1155536804199218750000000000
(.stop 191 t27190 t26911)
(.stop 191 t27191 t26911))
(.left true 1155536804199218750000000000
(.left false 921875000000000000000000000
(.stop 191 t27192 t26912)
(.stop 191 t27193 t26912))
(.left false 921875000000000000000000000
(.stop 191 t27194 t26912)
(.stop 191 t27195 t26912)))))))))
(.left true 1063159179687500000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 95 t27143 t26876)
(.stop 127 t27144 t26876))
(.left true 1004451904296875000000000000
(.stop 95 t27145 t26876)
(.stop 127 t27146 t26876)))
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27143 t26875)
(.stop 191 t27144 t26875))
(.left true 1004451904296875000000000000
(.stop 127 t27145 t26875)
(.stop 159 t27146 t26875))))
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27143 t26872)
(.stop 191 t27144 t26872))
(.left true 1004451904296875000000000000
(.stop 95 t27145 t26872)
(.stop 159 t27146 t26872)))
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27143 t26871)
(.right false 773437500000000000000000000
(.stop 159 t27144 t26911)
(.stop 159 t27144 t26912)))
(.left true 1004451904296875000000000000
(.stop 127 t27145 t26871)
(.stop 191 t27146 t26871)))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 127 t26974 t27177)
(.stop 159 t26974 t27178))
(.right false 670312500000000000000000000
(.right true 244921875000000000000000000
(.stop 127 t26975 t27203)
(.stop 159 t26975 t27202))
(.right true 244921875000000000000000000
(.stop 127 t26975 t27205)
(.stop 159 t26975 t27204))))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 159 t26966 t27177)
(.stop 191 t26966 t27178))
(.right false 670312500000000000000000000
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26978 t27203)
(.stop 127 t26979 t27203))
(.left false 984375000000000000000000000
(.stop 127 t26978 t27202)
(.stop 159 t26979 t27202)))
(.right true 244921875000000000000000000
(.stop 159 t26967 t27205)
(.left false 984375000000000000000000000
(.stop 127 t26978 t27204)
(.stop 159 t26979 t27204))))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 159 t26974 t27094)
(.stop 191 t26974 t27095))
(.right false 670312500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t27200 t27094)
(.stop 191 t27201 t27094))
(.left false 953125000000000000000000000
(.stop 191 t27200 t27095)
(.stop 191 t27201 t27095))))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 191 t26966 t27094)
(.stop 191 t26966 t27095))
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t26978 t27094)
(.left true 1155536804199218750000000000
(.stop 159 t27013 t27094)
(.stop 191 t27014 t27094)))
(.left false 984375000000000000000000000
(.stop 255 t26978 t27095)
(.left true 1155536804199218750000000000
(.stop 159 t27013 t27095)
(.stop 191 t27014 t27095)))))))
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right true 244921875000000000000000000
(.stop 127 t26974 t27176)
(.right false 773437500000000000000000000
(.stop 127 t26974 t27198)
(.stop 159 t26974 t27196)))
(.right true 244921875000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26975 t27199)
(.stop 127 t26975 t27197))
(.right false 773437500000000000000000000
(.stop 159 t26975 t27198)
(.stop 159 t26975 t27196))))
(.left true 1124168701171875000000000000
(.right true 244921875000000000000000000
(.stop 127 t26966 t27176)
(.stop 191 t26966 t27175))
(.right true 244921875000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t26967 t27199)
(.stop 127 t26967 t27197))
(.right false 773437500000000000000000000
(.stop 191 t26967 t27198)
(.stop 191 t26967 t27196)))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.right true 280546875000000000000000000
(.stop 191 t26974 t27207)
(.stop 191 t26974 t27206))
(.right true 280546875000000000000000000
(.stop 191 t26974 t27209)
(.stop 255 t26974 t27208)))
(.right false 773437500000000000000000000
(.left false 953125000000000000000000000
(.stop 255 t27200 t26911)
(.left true 1155536804199218750000000000
(.stop 159 t27210 t26911)
(.stop 159 t27211 t26911)))
(.left true 1155536804199218750000000000
(.left false 953125000000000000000000000
(.stop 191 t27212 t26912)
(.stop 191 t27210 t26912))
(.left false 953125000000000000000000000
(.stop 191 t27213 t26912)
(.stop 191 t27211 t26912)))))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 255 t26966 t26911)
(.right true 280546875000000000000000000
(.stop 159 t26966 t27209)
(.stop 191 t26966 t27208)))
(.right false 773437500000000000000000000
(.left false 984375000000000000000000000
(.left true 1155536804199218750000000000
(.stop 159 t27214 t26911)
(.stop 159 t27215 t26911))
(.left true 1155536804199218750000000000
(.stop 159 t27013 t26911)
(.stop 191 t27014 t26911)))
(.right true 280546875000000000000000000
(.left false 984375000000000000000000000
(.stop 191 t26978 t27209)
(.stop 191 t26979 t27209))
(.left true 1155536804199218750000000000
(.stop 191 t27216 t27208)
(.stop 255 t27217 t27208)))))))))))
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1321010742187500000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26983 t27119)
(.stop 63 t26984 t27119))
(.left false 906250000000000000000000000
(.stop 63 t26983 t27120)
(.stop 63 t26984 t27120)))
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t26983 t26879)
(.left true 1253094482421875000000000000
(.stop 95 t27027 t26879)
(.stop 95 t27028 t26879)))
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.stop 95 t27167 t26880)
(.stop 95 t27168 t26880))
(.left true 1253094482421875000000000000
(.stop 127 t27027 t26880)
(.stop 95 t27028 t26880)))))
(.right true 124687500000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26986 t26771)
(.stop 95 t26987 t26771))
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26986 t26879)
(.stop 95 t26987 t26879))
(.left false 906250000000000000000000000
(.stop 63 t26986 t26880)
(.stop 95 t26987 t26880)))))
(.left true 1321010742187500000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.right false 721875000000000000000000000
(.left true 1253094482421875000000000000
(.stop 95 t26995 t27119)
(.stop 63 t26996 t27119))
(.left true 1253094482421875000000000000
(.stop 95 t26995 t27120)
(.stop 95 t26996 t27120)))
(.right false 721875000000000000000000000
(.left true 1253094482421875000000000000
(.right true 66796875000000000000000000
(.stop 95 t26989 t27231)
(.left false 984375000000000000000000000
(.stop 63 t26990 t27230)
(.stop 95 t26991 t27230)))
(.right true 66796875000000000000000000
(.stop 95 t26992 t27231)
(.left false 984375000000000000000000000
(.stop 63 t26993 t27230)
(.stop 95 t26994 t27230))))
(.left true 1253094482421875000000000000
(.right true 66796875000000000000000000
(.stop 95 t26989 t27233)
(.stop 95 t26989 t27232))
(.right true 66796875000000000000000000
(.stop 95 t26992 t27233)
(.stop 127 t26992 t27232)))))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right true 173671875000000000000000000
(.stop 95 t26995 t27221)
(.stop 95 t26995 t27220))
(.right true 173671875000000000000000000
(.stop 95 t26996 t27221)
(.stop 95 t26996 t27220)))
(.left true 1253094482421875000000000000
(.right true 173671875000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t26989 t27224)
(.stop 127 t26989 t27225))
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27222)
(.stop 127 t26991 t27222))
(.left false 984375000000000000000000000
(.stop 95 t26990 t27223)
(.stop 95 t26991 t27223))))
(.right true 173671875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27221)
(.right false 670312500000000000000000000
(.stop 95 t26994 t27224)
(.stop 95 t26994 t27225)))
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27222)
(.stop 95 t26994 t27222))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27223)
(.stop 95 t26994 t27223))))))
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right true 173671875000000000000000000
(.stop 95 t26995 t27219)
(.stop 127 t26995 t27218))
(.right true 173671875000000000000000000
(.stop 95 t26996 t27219)
(.stop 95 t26996 t27218)))
(.left true 1253094482421875000000000000
(.right true 173671875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26989 t27228)
(.stop 95 t26989 t27229))
(.right false 773437500000000000000000000
(.stop 127 t26989 t27226)
(.stop 127 t26989 t27227)))
(.right true 173671875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27219)
(.stop 95 t26994 t27219))
(.right false 773437500000000000000000000
(.stop 127 t26992 t27226)
(.stop 127 t26992 t27227)))))))
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27001 t27119)
(.stop 95 t27001 t27120))
(.right false 721875000000000000000000000
(.left true 1391229248046875000000000000
(.right true 66796875000000000000000000
(.stop 63 t27002 t27231)
(.stop 95 t27002 t27230))
(.stop 95 t27003 t27119))
(.left true 1391229248046875000000000000
(.right true 66796875000000000000000000
(.stop 63 t27002 t27233)
(.stop 95 t27002 t27232))
(.stop 95 t27003 t27120))))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 95 t27004 t26879)
(.stop 63 t27005 t26879))
(.left true 1391229248046875000000000000
(.right true 173671875000000000000000000
(.stop 127 t27002 t27221)
(.right false 670312500000000000000000000
(.stop 95 t27002 t27222)
(.stop 95 t27002 t27223)))
(.stop 95 t27003 t26879)))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 95 t27004 t26880)
(.stop 63 t27005 t26880))
(.left true 1391229248046875000000000000
(.right true 173671875000000000000000000
(.stop 95 t27002 t27219)
(.stop 127 t27002 t27218))
(.stop 95 t27003 t26880)))))))
(.left false 937500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.stop 191 t27167 t26876)
(.right false 670312500000000000000000000
(.stop 127 t27167 t27094)
(.stop 159 t27167 t27095)))
(.right true 267187500000000000000000000
(.stop 95 t27168 t26876)
(.stop 127 t27168 t26875)))
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t27027 t27177)
(.stop 159 t27027 t27178))
(.right false 670312500000000000000000000
(.stop 159 t27027 t27094)
(.stop 255 t27027 t27095)))
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t27028 t27177)
(.stop 127 t27028 t27178))
(.right false 670312500000000000000000000
(.stop 127 t27028 t27094)
(.stop 127 t27028 t27095)))))
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t27167 t27092)
(.right true 244921875000000000000000000
(.stop 95 t27167 t27197)
(.stop 127 t27167 t27196)))
(.right false 773437500000000000000000000
(.stop 255 t27167 t26911)
(.left false 890625000000000000000000000
(.stop 191 t27234 t26912)
(.stop 255 t27235 t26912))))
(.right true 267187500000000000000000000
(.stop 159 t27168 t26872)
(.right false 773437500000000000000000000
(.stop 127 t27168 t26911)
(.stop 127 t27168 t26912))))
(.right true 267187500000000000000000000
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.right true 244921875000000000000000000
(.stop 95 t27027 t27199)
(.stop 127 t27027 t27198))
(.right true 244921875000000000000000000
(.stop 127 t27027 t27197)
(.stop 159 t27027 t27196)))
(.right false 773437500000000000000000000
(.stop 127 t27028 t27092)
(.stop 127 t27028 t27093)))
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.left false 921875000000000000000000000
(.stop 159 t27236 t26911)
(.stop 191 t27237 t26911))
(.left false 921875000000000000000000000
(.left true 1219999694824218750000000000
(.stop 159 t27238 t26912)
(.stop 159 t27239 t26912))
(.left true 1219999694824218750000000000
(.stop 159 t27240 t26912)
(.stop 159 t27241 t26912))))
(.right false 773437500000000000000000000
(.stop 159 t27028 t26911)
(.stop 191 t27028 t26912))))))
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.left true 1391229248046875000000000000
(.stop 95 t27242 t26784)
(.stop 63 t27243 t26784))
(.left true 1391229248046875000000000000
(.stop 127 t27169 t26784)
(.stop 63 t27170 t26784)))
(.left false 906250000000000000000000000
(.left true 1391229248046875000000000000
(.stop 127 t27242 t26785)
(.stop 63 t27243 t26785))
(.left true 1391229248046875000000000000
(.right true 267187500000000000000000000
(.stop 95 t27169 t26872)
(.stop 127 t27169 t26871))
(.stop 95 t27170 t26785)))))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.right true 267187500000000000000000000
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.right true 244921875000000000000000000
(.stop 127 t26995 t27203)
(.stop 127 t26995 t27202))
(.right true 244921875000000000000000000
(.stop 127 t26995 t27205)
(.stop 159 t26995 t27204)))
(.right false 670312500000000000000000000
(.stop 159 t26996 t27177)
(.right true 244921875000000000000000000
(.stop 95 t26996 t27205)
(.stop 127 t26996 t27204))))
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t27244 t27094)
(.stop 159 t27245 t27094))
(.left false 953125000000000000000000000
(.stop 159 t27244 t27095)
(.stop 191 t27245 t27095)))
(.right false 670312500000000000000000000
(.stop 191 t26996 t27094)
(.stop 191 t26996 t27095))))
(.right true 267187500000000000000000000
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26990 t27203)
(.stop 127 t26991 t27203))
(.left false 984375000000000000000000000
(.stop 127 t26990 t27202)
(.stop 159 t26991 t27202)))
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26990 t27205)
(.stop 127 t26991 t27205))
(.left false 984375000000000000000000000
(.stop 127 t26990 t27204)
(.stop 159 t26991 t27204))))
(.right false 670312500000000000000000000
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27203)
(.stop 127 t26994 t27203))
(.left false 984375000000000000000000000
(.stop 127 t26993 t27202)
(.stop 159 t26994 t27202)))
(.right true 244921875000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t26993 t27205)
(.stop 127 t26994 t27205))
(.left false 984375000000000000000000000
(.stop 127 t26993 t27204)
(.stop 159 t26994 t27204)))))
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.stop 191 t26990 t27094)
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27094)
(.stop 191 t26998 t27094)))
(.left false 984375000000000000000000000
(.stop 191 t26990 t27095)
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27095)
(.stop 191 t26998 t27095))))
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t26993 t27094)
(.left true 1286764831542968750000000000
(.stop 159 t26999 t27094)
(.stop 159 t27000 t27094)))
(.left false 984375000000000000000000000
(.stop 159 t26993 t27095)
(.left true 1286764831542968750000000000
(.stop 159 t26999 t27095)
(.stop 127 t27000 t27095)))))))
(.right true 267187500000000000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.right true 244921875000000000000000000
(.stop 127 t26995 t27199)
(.stop 159 t26995 t27198))
(.right true 244921875000000000000000000
(.stop 127 t26995 t27197)
(.stop 159 t26995 t27196)))
(.right false 773437500000000000000000000
(.right true 244921875000000000000000000
(.stop 127 t26996 t27199)
(.stop 127 t26996 t27198))
(.right true 244921875000000000000000000
(.stop 127 t26996 t27197)
(.stop 127 t26996 t27196))))
(.left true 1253094482421875000000000000
(.right true 244921875000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t26989 t27199)
(.stop 159 t26989 t27197))
(.right false 773437500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t26990 t27198)
(.stop 159 t26991 t27198))
(.stop 191 t26989 t27196)))
(.right false 773437500000000000000000000
(.right true 244921875000000000000000000
(.stop 191 t26992 t27199)
(.left false 984375000000000000000000000
(.stop 127 t26993 t27198)
(.stop 159 t26994 t27198)))
(.right true 244921875000000000000000000
(.stop 159 t26992 t27197)
(.stop 191 t26992 t27196)))))
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t27244 t26911)
(.stop 255 t27245 t26911))
(.left false 953125000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27246 t26912)
(.stop 159 t27247 t26912))
(.left true 1219999694824218750000000000
(.stop 159 t27248 t26912)
(.stop 159 t27249 t26912))))
(.right false 773437500000000000000000000
(.stop 255 t26996 t26911)
(.left false 953125000000000000000000000
(.stop 159 t27250 t26912)
(.stop 159 t27251 t26912))))
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t26990 t26911)
(.stop 359 t26991 t26911))
(.left false 984375000000000000000000000
(.left true 1219999694824218750000000000
(.stop 159 t27252 t26912)
(.stop 159 t27253 t26912))
(.stop 319 t26991 t26912)))
(.right false 773437500000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t26993 t26911)
(.stop 255 t26994 t26911))
(.left false 984375000000000000000000000
(.stop 159 t26993 t26912)
(.stop 191 t26994 t26912)))))))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right true 267187500000000000000000000
(.stop 127 t27004 t26876)
(.stop 159 t27004 t26875))
(.stop 95 t27005 t26784))
(.left true 1391229248046875000000000000
(.right true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 319 t27002 t27177)
(.stop 191 t27002 t27178))
(.right false 670312500000000000000000000
(.stop 159 t27002 t27094)
(.stop 159 t27002 t27095)))
(.right true 267187500000000000000000000
(.stop 127 t27003 t26876)
(.stop 127 t27003 t26875))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right true 267187500000000000000000000
(.stop 127 t27004 t26872)
(.stop 159 t27004 t26871))
(.stop 95 t27005 t26785))
(.left true 1391229248046875000000000000
(.right true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t27002 t27092)
(.stop 159 t27002 t27093))
(.right false 773437500000000000000000000
(.stop 159 t27002 t26911)
(.stop 159 t27002 t26912)))
(.right true 267187500000000000000000000
(.stop 95 t27003 t26872)
(.stop 127 t27003 t26871)))))))))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t27254 t26729)
(.stop 31 t27255 t26729))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t27256 t26672)
(.left false 687500000000000000000000000
(.stop 31 t27257 t26673)
(.stop 47 t27258 t26673)))
(.stop 31 t27259 t26729)))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t27254 t26677)
(.stop 23 t27255 t26677))
(.left true 1776855468750000000000000000
(.left false 562500000000000000000000000
(.stop 31 t27260 t26733)
(.stop 47 t27261 t26733))
(.stop 31 t27255 t26733)))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t27257 t26677)
(.stop 47 t27258 t26677))
(.stop 31 t27259 t26677))
(.left true 1776855468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t27257 t26733)
(.left true 1615698242187500000000000000
(.stop 47 t27262 t26733)
(.stop 31 t27263 t26733)))
(.stop 31 t27259 t26733)))))
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t27264 t26729)
(.left true 2513574218750000000000000000
(.stop 23 t27265 t26804)
(.stop 23 t27266 t26804)))
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.stop 23 t27267 t26729)
(.stop 23 t27268 t26729))
(.left true 2513574218750000000000000000
(.stop 31 t27267 t26804)
(.stop 23 t27268 t26804)))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t27269 t26729)
(.stop 23 t27269 t26804))
(.right false 412500000000000000000000000
(.stop 23 t27270 t26729)
(.stop 31 t27270 t26804)))
(.left false 625000000000000000000000000
(.stop 23 t27271 t26815)
(.left true 4429042968750000000000000000
(.stop 15 t27272 t26815)
(.stop 15 t27273 t26815)))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 875000000000000000000000000
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t27274 t26672)
(.stop 63 t27275 t26672))
(.left false 812500000000000000000000000
(.stop 47 t27274 t26673)
(.left true 1615698242187500000000000000
(.stop 63 t27276 t26673)
(.stop 47 t27277 t26673))))
(.left false 812500000000000000000000000
(.stop 31 t27278 t26729)
(.stop 63 t27279 t26729)))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 63 t27280 t26672)
(.stop 47 t27281 t26672))
(.left true 1615698242187500000000000000
(.right false 103125000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t27282 t26927)
(.stop 95 t27283 t26927))
(.left false 968750000000000000000000000
(.stop 47 t27282 t26928)
(.left true 1538572998046875000000000000
(.stop 63 t27284 t26928)
(.stop 47 t27285 t26928))))
(.left false 968750000000000000000000000
(.stop 47 t27286 t26672)
(.stop 63 t27287 t26672))))
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.right false 309375000000000000000000000
(.stop 63 t27280 t26685)
(.stop 95 t27280 t26687))
(.stop 47 t27281 t26673))
(.left true 1615698242187500000000000000
(.right false 309375000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26685)
(.left true 1538572998046875000000000000
(.right true 213750000000000000000000000
(.stop 63 t27284 t26932)
(.stop 63 t27284 t26931))
(.stop 63 t27285 t26685)))
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26828)
(.left true 1538572998046875000000000000
(.stop 95 t27284 t26828)
(.stop 63 t27285 t26828)))
(.left false 968750000000000000000000000
(.stop 63 t27282 t26827)
(.left true 1538572998046875000000000000
(.stop 63 t27284 t26827)
(.stop 63 t27285 t26827)))))
(.right false 309375000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t27286 t26685)
(.stop 47 t27287 t26685))
(.left false 968750000000000000000000000
(.stop 47 t27286 t26687)
(.stop 63 t27287 t26687))))))
(.left false 937500000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t27288 t26672)
(.stop 63 t27288 t26673))
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t27289 t26672)
(.stop 31 t27290 t26672))
(.left true 1947221679687500000000000000
(.stop 63 t27289 t26673)
(.stop 31 t27290 t26673))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t27291 t26677)
(.stop 31 t27292 t26677))
(.left true 1615698242187500000000000000
(.right false 515625000000000000000000000
(.stop 47 t27276 t26773)
(.stop 63 t27276 t26774))
(.stop 47 t27277 t26677)))
(.left false 812500000000000000000000000
(.stop 31 t27278 t26677)
(.stop 47 t27279 t26677)))
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.left true 1615698242187500000000000000
(.right true 213750000000000000000000000
(.stop 47 t27291 t26681)
(.stop 63 t27291 t26680))
(.stop 47 t27292 t26733))
(.left true 1615698242187500000000000000
(.right true 213750000000000000000000000
(.stop 63 t27276 t26681)
(.stop 95 t27276 t26680))
(.stop 47 t27277 t26733)))
(.left false 812500000000000000000000000
(.stop 31 t27278 t26733)
(.stop 47 t27279 t26733))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t27280 t26849)
(.stop 63 t27280 t26850))
(.right false 515625000000000000000000000
(.stop 63 t27280 t26692)
(.stop 63 t27280 t26693)))
(.right false 515625000000000000000000000
(.stop 47 t27281 t26773)
(.stop 47 t27281 t26774)))
(.left true 1615698242187500000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26849)
(.left true 1538572998046875000000000000
(.right true 124687500000000000000000000
(.stop 63 t27284 t27072)
(.stop 63 t27284 t27045))
(.stop 63 t27285 t26849)))
(.left false 968750000000000000000000000
(.stop 63 t27282 t26850)
(.right true 124687500000000000000000000
(.stop 95 t27283 t27073)
(.stop 95 t27283 t27046))))
(.right false 515625000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26692)
(.left true 1538572998046875000000000000
(.stop 95 t27284 t26692)
(.stop 63 t27285 t26692)))
(.left false 968750000000000000000000000
(.stop 63 t27282 t26693)
(.stop 159 t27283 t26693))))
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t27286 t26849)
(.stop 63 t27287 t26849))
(.left false 968750000000000000000000000
(.stop 47 t27286 t26850)
(.stop 63 t27287 t26850)))
(.right false 515625000000000000000000000
(.stop 63 t27293 t26692)
(.stop 63 t27293 t26693)))))
(.left false 937500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t27294 t26677)
(.stop 31 t27295 t26677))
(.left true 1947221679687500000000000000
(.right false 515625000000000000000000000
(.stop 47 t27289 t26773)
(.stop 47 t27289 t26774))
(.stop 47 t27290 t26677))))
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t27280 t26923)
(.stop 95 t27280 t26924))
(.right false 721875000000000000000000000
(.stop 95 t27280 t26784)
(.stop 95 t27280 t26785)))
(.right true 213750000000000000000000000
(.stop 63 t27281 t26681)
(.stop 47 t27281 t26680)))
(.right true 213750000000000000000000000
(.left true 1615698242187500000000000000
(.right true 124687500000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26771)
(.left true 1538572998046875000000000000
(.right false 721875000000000000000000000
(.stop 63 t27284 t27119)
(.stop 63 t27284 t27120))
(.stop 63 t27285 t26771)))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26879)
(.stop 95 t27283 t26879))
(.left false 968750000000000000000000000
(.stop 63 t27282 t26880)
(.stop 95 t27283 t26880))))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t27286 t26923)
(.stop 63 t27287 t26923))
(.left false 968750000000000000000000000
(.stop 47 t27286 t26924)
(.stop 63 t27287 t26924))))
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t27282 t26784)
(.stop 127 t27283 t26784))
(.left false 968750000000000000000000000
(.stop 95 t27282 t26785)
(.stop 127 t27283 t26785)))
(.right false 721875000000000000000000000
(.stop 63 t27293 t26784)
(.stop 63 t27293 t26785)))))
(.left false 937500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t27294 t26733)
(.stop 31 t27295 t26733))
(.left true 1947221679687500000000000000
(.right true 213750000000000000000000000
(.stop 63 t27289 t26681)
(.stop 47 t27289 t26680))
(.stop 47 t27290 t26733)))))))
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.stop 31 t27296 t26729)
(.stop 23 t27297 t26729))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t27296 t26677)
(.stop 31 t27296 t26733))
(.stop 31 t27297 t26804)))
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 937500000000000000000000000
(.stop 31 t27298 t26729)
(.stop 47 t27299 t26729))
(.left false 937500000000000000000000000
(.stop 23 t27300 t26729)
(.stop 23 t27301 t26729)))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t27298 t26677)
(.stop 31 t27299 t26677))
(.left false 937500000000000000000000000
(.stop 31 t27298 t26733)
(.stop 47 t27299 t26733)))
(.left false 937500000000000000000000000
(.stop 23 t27300 t26804)
(.stop 31 t27301 t26804))))))
(.left true 3894921875000000000000000000
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t27302 t26729)
(.stop 15 t27303 t26729))
(.left true 3397636718750000000000000000
(.stop 23 t27302 t26804)
(.stop 15 t27303 t26804)))
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t27304 t26729)
(.stop 23 t27305 t26729))
(.left true 3397636718750000000000000000
(.stop 31 t27304 t26804)
(.stop 23 t27305 t26804))))
(.left false 875000000000000000000000000
(.left true 4429042968750000000000000000
(.stop 15 t27306 t26815)
(.stop 15 t27307 t26815))
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.stop 15 t27308 t26729)
(.stop 15 t27308 t26804))
(.left false 937500000000000000000000000
(.stop 15 t27309 t26815)
(.stop 15 t27310 t26815)))))))))

theorem tree01_ok : Route.test 92 359 57808740237742 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26721 t26704)
(.left false 125000000000000000000000000
(.stop 47 t26722 t26705)
(.right false 309375000000000000000000000
(.stop 47 t27311 t26706)
(.stop 47 t27311 t26707))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26725 t26704)
(.left false 125000000000000000000000000
(.stop 47 t26726 t26705)
(.stop 47 t26727 t26705)))
(.left false 125000000000000000000000000
(.stop 47 t26728 t27312)
(.right false 206250000000000000000000000
(.stop 31 t26730 t26704)
(.stop 31 t26730 t26705)))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t26748 t26704)
(.stop 47 t26749 t26704))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26748 t26706)
(.stop 63 t26748 t26707))
(.right false 309375000000000000000000000
(.stop 63 t26749 t26706)
(.left true 358671875000000000000000000
(.stop 47 t26752 t26707)
(.stop 63 t26753 t26707)))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26754 t26704)
(.stop 63 t26754 t26705))
(.right false 206250000000000000000000000
(.stop 47 t26755 t26704)
(.left true 745449218750000000000000000
(.stop 63 t26756 t26705)
(.stop 47 t26757 t26705))))
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t27313 t26704)
(.stop 47 t27313 t26705))
(.right false 206250000000000000000000000
(.stop 47 t27314 t26704)
(.left true 1187480468750000000000000000
(.stop 47 t26760 t26705)
(.stop 31 t26761 t26705)))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26731 t27315)
(.stop 63 t26732 t27315))
(.left true 358671875000000000000000000
(.stop 63 t26723 t27315)
(.right false 515625000000000000000000000
(.stop 47 t26724 t26708)
(.stop 63 t26724 t26709))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26731 t26711)
(.right false 721875000000000000000000000
(.stop 63 t26732 t26715)
(.stop 95 t26732 t26716)))
(.left true 358671875000000000000000000
(.stop 95 t26723 t26711)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26734 t26715)
(.stop 63 t26734 t26716))
(.right false 721875000000000000000000000
(.stop 63 t26735 t26715)
(.stop 63 t26735 t26716))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t26726 t27315)
(.left true 745449218750000000000000000
(.stop 47 t26736 t27315)
(.stop 47 t26737 t27315)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26738 t26711)
(.stop 47 t26739 t26711))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26736 t26715)
(.stop 63 t26736 t26716))
(.right false 721875000000000000000000000
(.stop 47 t26737 t26715)
(.stop 47 t26737 t26716)))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t26728 t27315)
(.left true 1187480468750000000000000000
(.stop 31 t26742 t27315)
(.stop 31 t26743 t27315)))
(.left false 125000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26744 t26711)
(.stop 31 t26745 t26711))
(.left true 1187480468750000000000000000
(.stop 47 t26742 t26711)
(.stop 31 t26743 t26711))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26750 t26708)
(.stop 63 t26750 t26709))
(.right false 515625000000000000000000000
(.stop 63 t26751 t26708)
(.left false 312500000000000000000000000
(.stop 63 t27316 t26709)
(.stop 63 t27317 t26709))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26752 t26708)
(.stop 63 t26752 t26709))
(.right false 515625000000000000000000000
(.stop 95 t26753 t26708)
(.left true 450761718750000000000000000
(.stop 63 t26762 t26709)
(.stop 63 t26763 t26709)))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t27318 t26711)
(.stop 95 t27319 t26711))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26764 t26711)
(.stop 127 t26765 t26711))
(.left true 450761718750000000000000000
(.stop 95 t26766 t26711)
(.right false 721875000000000000000000000
(.stop 63 t26767 t26715)
(.stop 63 t26767 t26716)))))
(.left true 358671875000000000000000000
(.stop 127 t26752 t26711)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26762 t26715)
(.stop 95 t26762 t26716))
(.right false 721875000000000000000000000
(.stop 95 t26763 t26715)
(.left false 437500000000000000000000000
(.stop 95 t26768 t26716)
(.stop 95 t26769 t26716)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 127 t26772 t27315)
(.stop 47 t27320 t27315))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26756 t26708)
(.stop 63 t26756 t26709))
(.right false 515625000000000000000000000
(.stop 47 t26757 t26708)
(.stop 63 t26757 t26709))))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26779 t26711)
(.right false 721875000000000000000000000
(.stop 47 t26780 t26715)
(.stop 63 t26780 t26716)))
(.left false 312500000000000000000000000
(.stop 63 t26775 t26711)
(.right false 721875000000000000000000000
(.stop 47 t26776 t26715)
(.stop 47 t26776 t26716))))
(.left true 745449218750000000000000000
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26783 t26715)
(.stop 63 t26783 t26716))
(.right false 721875000000000000000000000
(.stop 63 t26786 t26715)
(.stop 95 t26786 t26716)))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26777 t26715)
(.stop 63 t26777 t26716))
(.right false 721875000000000000000000000
(.stop 63 t26778 t26715)
(.left true 842143554687500000000000000
(.stop 63 t26787 t26716)
(.stop 63 t26788 t26716)))))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26758 t27315)
(.stop 31 t26759 t27315))
(.left true 1187480468750000000000000000
(.left false 312500000000000000000000000
(.stop 47 t26789 t26711)
(.stop 63 t26790 t26711))
(.stop 47 t26759 t26711)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 437500000000000000000000000
(.stop 47 t26791 t27315)
(.stop 47 t26792 t27315))
(.stop 47 t26761 t27315))
(.left true 1187480468750000000000000000
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26791 t26715)
(.stop 63 t26791 t26716))
(.right false 721875000000000000000000000
(.stop 47 t26792 t26715)
(.left true 1063159179687500000000000000
(.stop 63 t26795 t26716)
(.stop 47 t26796 t26716))))
(.left false 437500000000000000000000000
(.stop 47 t26797 t26711)
(.stop 63 t27321 t26711)))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t26800 t27312)
(.stop 31 t26801 t27312))
(.stop 23 t26802 t27312))
(.left true 2126796875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t26800 t27315)
(.stop 31 t26801 t27315))
(.left false 125000000000000000000000000
(.stop 31 t26800 t26711)
(.stop 31 t26801 t26711)))
(.left false 125000000000000000000000000
(.stop 23 t26803 t27322)
(.stop 23 t26805 t27322))))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t26806 t27312)
(.left true 1776855468750000000000000000
(.stop 31 t26807 t27312)
(.stop 23 t26808 t27312)))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t26806 t27315)
(.left true 1776855468750000000000000000
(.stop 31 t26809 t26711)
(.stop 23 t26810 t26711)))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26807 t27315)
(.stop 23 t26808 t27315))
(.left true 1776855468750000000000000000
(.stop 31 t26807 t26711)
(.stop 23 t26808 t26711)))))
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t26811 t27312)
(.stop 23 t26812 t27312))
(.left false 375000000000000000000000000
(.stop 23 t26811 t27322)
(.stop 31 t26812 t27322)))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26813 t27312)
(.stop 23 t26813 t27322))
(.right false 412500000000000000000000000
(.stop 23 t26814 t27312)
(.stop 15 t26814 t27322)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t26817 t27312)
(.stop 23 t26818 t27312))
(.stop 31 t26816 t27322))
(.left false 375000000000000000000000000
(.stop 23 t26819 t27323)
(.stop 23 t26820 t27323))))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.stop 63 t26821 t26704)
(.right false 103125000000000000000000000
(.stop 47 t26822 t27324)
(.stop 63 t26822 t27325)))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26821 t26706)
(.left true 358671875000000000000000000
(.stop 63 t26823 t26707)
(.stop 63 t26824 t26707)))
(.right false 309375000000000000000000000
(.stop 95 t26822 t26706)
(.left true 358671875000000000000000000
(.stop 63 t26825 t26707)
(.stop 95 t26826 t26707)))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26829 t26704)
(.stop 47 t26830 t26704))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26829 t26706)
(.stop 47 t26830 t26706))
(.left true 745449218750000000000000000
(.stop 63 t26829 t26707)
(.stop 63 t26830 t26707))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26831 t26704)
(.right false 103125000000000000000000000
(.stop 47 t26832 t27324)
(.stop 47 t26832 t27325)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26831 t26706)
(.stop 95 t26832 t26706))
(.left true 745449218750000000000000000
(.stop 63 t26831 t26707)
(.left false 687500000000000000000000000
(.stop 63 t26833 t26707)
(.stop 63 t26834 t26707))))))
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26835 t26704)
(.stop 47 t26838 t26704))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26835 t26706)
(.stop 47 t26835 t26707))
(.stop 47 t26838 t26705)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t26839 t26704)
(.stop 47 t26840 t26704))
(.left false 687500000000000000000000000
(.stop 47 t26841 t26704)
(.stop 47 t26842 t26704)))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t27326 t26706)
(.left false 687500000000000000000000000
(.stop 47 t26839 t26707)
(.stop 63 t26840 t26707)))
(.left false 687500000000000000000000000
(.stop 47 t26841 t26705)
(.right false 309375000000000000000000000
(.stop 47 t26842 t26706)
(.stop 47 t26842 t26707))))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26823 t26708)
(.stop 95 t26824 t26708))
(.left true 358671875000000000000000000
(.stop 63 t26823 t26709)
(.left true 450761718750000000000000000
(.stop 63 t26843 t26709)
(.stop 95 t26844 t26709))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26825 t26708)
(.stop 95 t26826 t26708))
(.left true 358671875000000000000000000
(.stop 63 t26825 t26709)
(.left true 450761718750000000000000000
(.stop 95 t26847 t26709)
(.stop 95 t26848 t26709)))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26823 t26711)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26843 t26715)
(.stop 95 t26843 t26716))
(.right false 721875000000000000000000000
(.stop 95 t26844 t26715)
(.left false 562500000000000000000000000
(.stop 95 t27327 t26716)
(.stop 95 t27328 t26716)))))
(.left true 358671875000000000000000000
(.stop 127 t26825 t26711)
(.left true 450761718750000000000000000
(.stop 127 t26847 t26711)
(.right false 721875000000000000000000000
(.stop 95 t26848 t26715)
(.stop 127 t26848 t26716))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26829 t26708)
(.stop 95 t26829 t26709))
(.right false 515625000000000000000000000
(.stop 127 t26830 t26708)
(.left false 562500000000000000000000000
(.stop 63 t26851 t26709)
(.stop 95 t26852 t26709))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26831 t26708)
(.stop 127 t26831 t26709))
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t26833 t26708)
(.stop 95 t26834 t26708))
(.left false 687500000000000000000000000
(.stop 159 t26833 t26709)
(.left true 842143554687500000000000000
(.stop 63 t26857 t26709)
(.stop 95 t26858 t26709))))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26859 t26715)
(.stop 95 t26860 t26715))
(.left false 562500000000000000000000000
(.stop 95 t26859 t26716)
(.stop 127 t26860 t26716)))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26851 t26715)
(.left true 842143554687500000000000000
(.stop 95 t26863 t26716)
(.stop 95 t26864 t26716)))
(.right false 721875000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26865 t26715)
(.stop 95 t26866 t26715))
(.left true 842143554687500000000000000
(.stop 95 t26865 t26716)
(.left false 593750000000000000000000000
(.stop 95 t26867 t26716)
(.stop 95 t26868 t26716))))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26853 t26715)
(.stop 95 t26854 t26715))
(.left false 687500000000000000000000000
(.stop 127 t26853 t26716)
(.stop 127 t26854 t26716)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26855 t26715)
(.stop 95 t26856 t26715))
(.left true 842143554687500000000000000
(.stop 95 t26857 t26715)
(.stop 159 t26858 t26715)))
(.left false 687500000000000000000000000
(.left true 842143554687500000000000000
(.stop 127 t26855 t26716)
(.left false 656250000000000000000000000
(.stop 127 t26873 t26716)
(.stop 255 t26874 t26716)))
(.left true 842143554687500000000000000
(.stop 127 t26857 t26716)
(.left false 718750000000000000000000000
(.left true 893944091796875000000000000
(.stop 95 t27329 t26716)
(.stop 127 t27330 t26716))
(.left true 893944091796875000000000000
(.stop 95 t27331 t26716)
(.stop 127 t27332 t26716)))))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26836 t26708)
(.stop 47 t26836 t26709))
(.right false 515625000000000000000000000
(.stop 47 t26837 t26708)
(.stop 63 t26837 t26709)))
(.left false 562500000000000000000000000
(.stop 47 t26883 t27315)
(.stop 63 t27333 t27315)))
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26836 t26715)
(.left true 1063159179687500000000000000
(.stop 95 t26886 t26716)
(.stop 63 t26887 t26716)))
(.right false 721875000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26881 t26715)
(.stop 63 t26882 t26715))
(.left true 1063159179687500000000000000
(.left false 593750000000000000000000000
(.stop 95 t26888 t26716)
(.stop 95 t26889 t26716))
(.stop 127 t26882 t26716))))
(.left false 562500000000000000000000000
(.left true 1321010742187500000000000000
(.stop 63 t26890 t26711)
(.stop 47 t26891 t26711))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t26884 t26715)
(.stop 47 t26884 t26716))
(.stop 47 t26885 t26711)))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right false 515625000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t26839 t26708)
(.stop 95 t26840 t26708))
(.left false 687500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26892 t26709)
(.stop 63 t26893 t26709))
(.left true 1063159179687500000000000000
(.stop 95 t26894 t26709)
(.stop 95 t26895 t26709))))
(.left false 687500000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26841 t26708)
(.stop 63 t26841 t26709))
(.right false 515625000000000000000000000
(.stop 95 t26842 t26708)
(.left true 1321010742187500000000000000
(.stop 63 t26898 t26709)
(.stop 47 t26899 t26709)))))
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.right false 721875000000000000000000000
(.left true 1063159179687500000000000000
(.stop 95 t26892 t26715)
(.stop 95 t26893 t26715))
(.left true 1063159179687500000000000000
(.left false 656250000000000000000000000
(.stop 127 t26900 t26716)
(.left true 1004451904296875000000000000
(.stop 127 t26901 t26716)
(.stop 127 t26902 t26716)))
(.left false 656250000000000000000000000
(.stop 95 t26903 t26716)
(.left true 1124168701171875000000000000
(.stop 95 t26904 t26716)
(.stop 95 t26905 t26716)))))
(.right false 721875000000000000000000000
(.left true 1063159179687500000000000000
(.left false 718750000000000000000000000
(.stop 95 t26906 t26715)
(.stop 127 t26913 t26715))
(.left false 718750000000000000000000000
(.stop 95 t26914 t26715)
(.stop 127 t26915 t26715)))
(.left true 1063159179687500000000000000
(.left false 718750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 191 t26909 t26716)
(.stop 255 t26910 t26716))
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 95 t26907 t27334)
(.stop 127 t26907 t27335))
(.right false 773437500000000000000000000
(.stop 95 t26908 t27334)
(.stop 127 t26908 t27335))))
(.left false 718750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 159 t26916 t26716)
(.stop 95 t26917 t26716))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 95 t26918 t27334)
(.stop 127 t26918 t27335))
(.stop 255 t26919 t26716))))))
(.left false 687500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 63 t26896 t26715)
(.stop 95 t26896 t26716))
(.stop 63 t26897 t26711))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 95 t26898 t26715)
(.left false 718750000000000000000000000
(.stop 95 t26920 t26716)
(.stop 191 t27336 t26716)))
(.right false 721875000000000000000000000
(.stop 47 t26899 t26715)
(.stop 63 t26899 t26716))))))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.stop 47 t26925 t27324)
(.stop 63 t26925 t27325))
(.right false 103125000000000000000000000
(.stop 63 t26926 t27324)
(.stop 63 t26926 t27325)))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26929 t26706)
(.stop 63 t26930 t26706))
(.left true 358671875000000000000000000
(.stop 47 t27035 t26706)
(.stop 63 t27036 t26706)))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26929 t26707)
(.stop 95 t26930 t26707))
(.left true 358671875000000000000000000
(.stop 63 t27035 t26707)
(.stop 95 t27036 t26707)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t26933 t26704)
(.right false 103125000000000000000000000
(.stop 63 t26934 t27324)
(.left false 812500000000000000000000000
(.stop 47 t26935 t27325)
(.stop 63 t26936 t27325))))
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26937 t27324)
(.stop 63 t26937 t27325))
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26938 t27324)
(.stop 95 t26939 t27324))
(.left false 937500000000000000000000000
(.stop 95 t26938 t27325)
(.left true 842143554687500000000000000
(.stop 63 t26942 t27325)
(.stop 63 t26943 t27325))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26933 t26706)
(.left false 812500000000000000000000000
(.stop 63 t26935 t26706)
(.stop 95 t26936 t26706)))
(.left true 745449218750000000000000000
(.stop 95 t26933 t26707)
(.left false 812500000000000000000000000
(.stop 95 t26935 t26707)
(.left true 842143554687500000000000000
(.stop 63 t26944 t26707)
(.stop 95 t26945 t26707)))))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t26937 t26706)
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26706)
(.stop 95 t26941 t26706))
(.right false 257812500000000000000000000
(.stop 95 t26939 t27337)
(.stop 127 t26939 t27338))))
(.left true 745449218750000000000000000
(.stop 95 t26937 t26707)
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t26940 t26707)
(.stop 95 t26941 t26707))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26707)
(.stop 127 t26943 t26707)))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26948 t26704)
(.right false 103125000000000000000000000
(.stop 63 t26949 t27324)
(.left true 1063159179687500000000000000
(.stop 63 t26950 t27325)
(.stop 47 t26951 t27325))))
(.left false 812500000000000000000000000
(.stop 63 t26952 t26704)
(.left true 1321010742187500000000000000
(.stop 95 t26953 t26704)
(.stop 47 t26954 t26704))))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26948 t26706)
(.left true 1063159179687500000000000000
(.stop 63 t26950 t26706)
(.stop 63 t26951 t26706)))
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26955 t26707)
(.stop 63 t26956 t26707))
(.left true 1063159179687500000000000000
(.stop 95 t26950 t26707)
(.stop 127 t26951 t26707))))
(.left false 812500000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26952 t26706)
(.left true 1321010742187500000000000000
(.stop 63 t26957 t26707)
(.stop 47 t26958 t26707)))
(.right false 309375000000000000000000000
(.left true 1321010742187500000000000000
(.stop 63 t26953 t26706)
(.stop 47 t26954 t26706))
(.left true 1321010742187500000000000000
(.stop 95 t26953 t26707)
(.stop 63 t26954 t26707))))))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.left true 1063159179687500000000000000
(.stop 63 t26959 t27324)
(.stop 63 t26960 t27324))
(.left true 1063159179687500000000000000
(.stop 95 t26959 t27325)
(.left false 906250000000000000000000000
(.stop 63 t26961 t27325)
(.stop 63 t26962 t27325))))
(.right false 103125000000000000000000000
(.left true 1063159179687500000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t27324)
(.stop 63 t26964 t27324))
(.left false 968750000000000000000000000
(.stop 95 t26965 t27324)
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27324)
(.right false 51562500000000000000000000
(.stop 63 t26967 t27339)
(.stop 95 t26967 t27340)))))
(.left true 1063159179687500000000000000
(.right false 154687500000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t26963 t27341)
(.stop 63 t26964 t27341))
(.left false 968750000000000000000000000
(.stop 63 t26963 t27342)
(.stop 95 t26964 t27342)))
(.left false 968750000000000000000000000
(.right false 154687500000000000000000000
(.stop 63 t26965 t27341)
(.stop 95 t26965 t27342))
(.right false 154687500000000000000000000
(.left true 1124168701171875000000000000
(.stop 63 t26966 t27341)
(.left false 984375000000000000000000000
(.stop 63 t26978 t27341)
(.stop 95 t26979 t27341)))
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27342)
(.left false 984375000000000000000000000
(.stop 95 t26978 t27342)
(.right false 180468750000000000000000000
(.stop 95 t26979 t27343)
(.stop 95 t26979 t27344)))))))))
(.left false 937500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 103125000000000000000000000
(.stop 63 t26982 t27324)
(.left false 906250000000000000000000000
(.stop 63 t26983 t27325)
(.stop 63 t26984 t27325)))
(.right false 103125000000000000000000000
(.stop 63 t26985 t27324)
(.left false 906250000000000000000000000
(.stop 47 t26986 t27325)
(.stop 63 t26987 t27325))))
(.left true 1321010742187500000000000000
(.right false 103125000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26988 t27324)
(.left true 1253094482421875000000000000
(.right false 51562500000000000000000000
(.stop 95 t26989 t27339)
(.left false 984375000000000000000000000
(.stop 63 t26990 t27340)
(.stop 95 t26991 t27340)))
(.right false 51562500000000000000000000
(.stop 95 t26992 t27339)
(.left false 984375000000000000000000000
(.stop 63 t26993 t27340)
(.stop 95 t26994 t27340)))))
(.left false 968750000000000000000000000
(.right false 154687500000000000000000000
(.stop 63 t26988 t27341)
(.stop 95 t26988 t27342))
(.right false 154687500000000000000000000
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 63 t26990 t27341)
(.left true 1219999694824218750000000000
(.stop 95 t26997 t27341)
(.stop 95 t26998 t27341)))
(.left false 984375000000000000000000000
(.stop 63 t26993 t27341)
(.left true 1286764831542968750000000000
(.stop 95 t26999 t27341)
(.stop 95 t27000 t27341))))
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27342)
(.left true 1219999694824218750000000000
(.right false 180468750000000000000000000
(.stop 95 t26997 t27343)
(.stop 95 t26997 t27344))
(.right false 180468750000000000000000000
(.stop 95 t26998 t27343)
(.stop 95 t26998 t27344))))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27342)
(.left true 1286764831542968750000000000
(.right false 180468750000000000000000000
(.stop 95 t26999 t27343)
(.stop 95 t26999 t27344))
(.stop 127 t27000 t27342)))))))
(.right false 103125000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27001 t27324)
(.left true 1391229248046875000000000000
(.right false 51562500000000000000000000
(.stop 63 t27002 t27339)
(.left false 984375000000000000000000000
(.stop 63 t27006 t27340)
(.stop 63 t27007 t27340)))
(.right false 51562500000000000000000000
(.stop 63 t27003 t27339)
(.stop 63 t27003 t27340))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 63 t27004 t27325)
(.stop 63 t27005 t27325))
(.left true 1391229248046875000000000000
(.right false 154687500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t27341)
(.stop 95 t27007 t27341))
(.left false 984375000000000000000000000
(.stop 63 t27006 t27342)
(.left true 1355832214355468750000000000
(.stop 95 t27031 t27342)
(.stop 63 t27032 t27342))))
(.right false 154687500000000000000000000
(.stop 63 t27003 t27341)
(.stop 63 t27003 t27342))))))))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 257812500000000000000000000
(.stop 63 t26959 t27337)
(.stop 95 t26959 t27338))
(.right false 257812500000000000000000000
(.stop 95 t26960 t27337)
(.left false 906250000000000000000000000
(.stop 63 t26961 t27338)
(.stop 95 t26962 t27338))))
(.left true 1063159179687500000000000000
(.right false 257812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26963 t27337)
(.stop 95 t26964 t27337))
(.left false 968750000000000000000000000
(.stop 95 t26963 t27338)
(.stop 95 t26964 t27338)))
(.right false 257812500000000000000000000
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 63 t26974 t27337)
(.stop 95 t26975 t27337))
(.left true 1124168701171875000000000000
(.stop 95 t26966 t27337)
(.left false 984375000000000000000000000
(.stop 95 t26978 t27337)
(.right false 232031250000000000000000000
(.stop 127 t26979 t27345)
(.left true 1155536804199218750000000000
(.stop 95 t27013 t27346)
(.stop 95 t27014 t27346))))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27338)
(.stop 95 t26975 t27338))
(.left true 1124168701171875000000000000
(.stop 127 t26966 t27338)
(.left false 984375000000000000000000000
(.stop 95 t26978 t27338)
(.right true 298750000000000000000000000
(.stop 191 t26979 t27347)
(.stop 63 t26979 t27348))))))))
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 360937500000000000000000000
(.stop 95 t26959 t27349)
(.stop 127 t26959 t27350))
(.right false 360937500000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t26961 t27349)
(.stop 95 t26962 t27349))
(.left false 906250000000000000000000000
(.stop 95 t26961 t27350)
(.stop 127 t26962 t27350))))
(.left true 1063159179687500000000000000
(.right false 360937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t26963 t27349)
(.stop 127 t26964 t27349))
(.left false 968750000000000000000000000
(.stop 95 t26963 t27350)
(.stop 127 t26964 t27350)))
(.right false 360937500000000000000000000
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27349)
(.stop 95 t26975 t27349))
(.left true 1124168701171875000000000000
(.stop 159 t26966 t27349)
(.left false 984375000000000000000000000
(.stop 127 t26978 t27349)
(.right true 298750000000000000000000000
(.left true 1155536804199218750000000000
(.stop 95 t27013 t27351)
(.stop 127 t27014 t27351))
(.stop 63 t26979 t27352)))))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t26974 t27350)
(.stop 127 t26975 t27350))
(.left true 1124168701171875000000000000
(.stop 255 t26966 t27350)
(.left false 984375000000000000000000000
(.stop 255 t26978 t27350)
(.right true 298750000000000000000000000
(.left true 1155536804199218750000000000
(.stop 127 t27013 t27353)
(.stop 127 t27014 t27353))
(.stop 63 t26979 t27354)))))))))
(.left false 937500000000000000000000000
(.right false 309375000000000000000000000
(.left true 1321010742187500000000000000
(.left false 906250000000000000000000000
(.stop 63 t26983 t26706)
(.right false 257812500000000000000000000
(.stop 63 t26984 t27337)
(.stop 95 t26984 t27338)))
(.left false 906250000000000000000000000
(.stop 63 t26986 t26706)
(.stop 63 t26987 t26706)))
(.left true 1321010742187500000000000000
(.left false 906250000000000000000000000
(.stop 95 t26983 t26707)
(.right false 360937500000000000000000000
(.stop 95 t26984 t27349)
(.stop 127 t26984 t27350)))
(.left false 906250000000000000000000000
(.stop 63 t26986 t26707)
(.stop 95 t26987 t26707))))
(.right false 309375000000000000000000000
(.left true 1321010742187500000000000000
(.left false 968750000000000000000000000
(.right false 257812500000000000000000000
(.left true 1253094482421875000000000000
(.stop 95 t26995 t27337)
(.stop 63 t26996 t27337))
(.left true 1253094482421875000000000000
(.stop 95 t26995 t27338)
(.stop 95 t26996 t27338)))
(.right false 257812500000000000000000000
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27337)
(.left true 1219999694824218750000000000
(.right false 232031250000000000000000000
(.stop 95 t26997 t27345)
(.stop 127 t26997 t27346))
(.right false 232031250000000000000000000
(.stop 95 t26998 t27345)
(.stop 127 t26998 t27346))))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27337)
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 95 t26999 t27355)
(.stop 47 t26999 t27356))
(.right true 298750000000000000000000000
(.stop 95 t27000 t27355)
(.stop 47 t27000 t27356)))))
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 95 t26990 t27338)
(.left true 1219999694824218750000000000
(.right true 298750000000000000000000000
(.stop 127 t26997 t27347)
(.stop 63 t26997 t27348))
(.right true 298750000000000000000000000
(.stop 127 t26998 t27347)
(.stop 63 t26998 t27348))))
(.left false 984375000000000000000000000
(.stop 95 t26993 t27338)
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 127 t26999 t27347)
(.stop 63 t26999 t27348))
(.right true 298750000000000000000000000
(.stop 95 t27000 t27347)
(.stop 63 t27000 t27348)))))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right false 257812500000000000000000000
(.stop 63 t27004 t27337)
(.stop 63 t27004 t27338))
(.stop 63 t27005 t26706))
(.right false 257812500000000000000000000
(.left true 1391229248046875000000000000
(.left false 984375000000000000000000000
(.stop 63 t27006 t27337)
(.left true 1355832214355468750000000000
(.stop 95 t27031 t27337)
(.stop 95 t27032 t27337)))
(.stop 95 t27003 t27337))
(.left true 1391229248046875000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27338)
(.left true 1355832214355468750000000000
(.stop 95 t27031 t27338)
(.stop 95 t27032 t27338)))
(.stop 95 t27003 t27338)))))
(.left true 1321010742187500000000000000
(.left false 968750000000000000000000000
(.right false 360937500000000000000000000
(.left true 1253094482421875000000000000
(.stop 95 t26995 t27349)
(.stop 95 t26996 t27349))
(.left true 1253094482421875000000000000
(.stop 127 t26995 t27350)
(.stop 127 t26996 t27350)))
(.right false 360937500000000000000000000
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 159 t26990 t27349)
(.left true 1219999694824218750000000000
(.right true 298750000000000000000000000
(.stop 159 t26997 t27351)
(.stop 63 t26997 t27352))
(.right true 298750000000000000000000000
(.stop 159 t26998 t27351)
(.stop 63 t26998 t27352))))
(.left false 984375000000000000000000000
(.stop 127 t26993 t27349)
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 127 t26999 t27351)
(.stop 63 t26999 t27352))
(.right true 298750000000000000000000000
(.stop 127 t27000 t27351)
(.stop 63 t27000 t27352)))))
(.left true 1253094482421875000000000000
(.left false 984375000000000000000000000
(.stop 255 t26990 t27350)
(.right true 298750000000000000000000000
(.left true 1219999694824218750000000000
(.stop 159 t26997 t27353)
(.stop 159 t26998 t27353))
(.stop 63 t26991 t27354)))
(.left false 984375000000000000000000000
(.stop 191 t26993 t27350)
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 159 t26999 t27353)
(.stop 63 t26999 t27354))
(.right true 298750000000000000000000000
(.stop 127 t27000 t27353)
(.stop 63 t27000 t27354)))))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right false 360937500000000000000000000
(.stop 95 t27004 t27349)
(.stop 95 t27004 t27350))
(.stop 63 t27005 t26707))
(.left true 1391229248046875000000000000
(.right false 360937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27349)
(.left true 1355832214355468750000000000
(.stop 127 t27031 t27349)
(.stop 95 t27032 t27349)))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27350)
(.left true 1355832214355468750000000000
(.stop 127 t27031 t27350)
(.stop 95 t27032 t27350))))
(.right false 360937500000000000000000000
(.stop 95 t27003 t27349)
(.stop 95 t27003 t27350))))))))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26929 t26708)
(.stop 127 t26930 t26708))
(.left true 358671875000000000000000000
(.stop 63 t27035 t26708)
(.stop 127 t27036 t26708)))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26929 t26709)
(.left true 450761718750000000000000000
(.stop 95 t27033 t26709)
(.stop 95 t27034 t26709)))
(.left true 358671875000000000000000000
(.stop 95 t27035 t26709)
(.left true 450761718750000000000000000
(.stop 95 t27037 t26709)
(.stop 95 t27038 t26709)))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t26929 t26711)
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t27033 t26715)
(.stop 95 t27034 t26715))
(.left true 450761718750000000000000000
(.stop 95 t27033 t26716)
(.stop 95 t27034 t26716))))
(.left true 358671875000000000000000000
(.stop 127 t27035 t26711)
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t27037 t26715)
(.stop 95 t27038 t26715))
(.stop 159 t27036 t26716)))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26933 t26708)
(.stop 127 t26933 t26709))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 842143554687500000000000000
(.stop 63 t27041 t26708)
(.stop 95 t27042 t26708))
(.left true 842143554687500000000000000
(.stop 95 t26944 t26708)
(.stop 95 t26945 t26708)))
(.left false 812500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t27041 t26709)
(.stop 95 t27042 t26709))
(.left true 842143554687500000000000000
(.stop 95 t26944 t26709)
(.stop 127 t26945 t26709)))))
(.right false 515625000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t26937 t26708)
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26940 t26708)
(.stop 95 t26941 t26708))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26708)
(.stop 127 t26943 t26708))))
(.left true 745449218750000000000000000
(.stop 127 t26937 t26709)
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26940 t26709)
(.stop 127 t26941 t26709))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26709)
(.stop 127 t26943 t26709))))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t27039 t26715)
(.stop 95 t27040 t26715))
(.left false 812500000000000000000000000
(.stop 127 t27039 t26716)
(.stop 95 t27040 t26716)))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t27041 t26715)
(.stop 191 t27042 t26715))
(.left true 842143554687500000000000000
(.stop 95 t26944 t26715)
(.left true 893944091796875000000000000
(.stop 95 t27052 t26715)
(.stop 127 t27053 t26715))))
(.left false 812500000000000000000000000
(.left true 842143554687500000000000000
(.stop 127 t27041 t26716)
(.left true 893944091796875000000000000
(.stop 127 t27047 t26716)
(.left false 781250000000000000000000000
(.stop 159 t27048 t26716)
(.stop 159 t27049 t26716))))
(.left true 842143554687500000000000000
(.stop 127 t26944 t26716)
(.left true 893944091796875000000000000
(.stop 127 t27052 t26716)
(.left false 843750000000000000000000000
(.stop 127 t27357 t26716)
(.stop 127 t27358 t26716)))))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26937 t26715)
(.stop 159 t26937 t26716))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26940 t26715)
(.stop 255 t26941 t26715))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26715)
(.stop 159 t26943 t26715)))
(.left false 937500000000000000000000000
(.left true 842143554687500000000000000
(.stop 95 t26940 t26716)
(.left true 893944091796875000000000000
(.stop 95 t27058 t26716)
(.stop 159 t27059 t26716)))
(.left true 842143554687500000000000000
(.stop 95 t26942 t26716)
(.stop 191 t26943 t26716)))))))
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 1187480468750000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.stop 95 t26955 t26708)
(.stop 95 t26956 t26708))
(.left true 1063159179687500000000000000
(.right false 464062500000000000000000000
(.stop 95 t26950 t27359)
(.stop 127 t26950 t27360))
(.left false 843750000000000000000000000
(.stop 95 t27062 t26708)
(.stop 127 t27063 t26708))))
(.left false 812500000000000000000000000
(.left true 1063159179687500000000000000
(.left false 781250000000000000000000000
(.stop 95 t27064 t26709)
(.stop 127 t27065 t26709))
(.left false 781250000000000000000000000
(.stop 95 t27066 t26709)
(.stop 95 t27067 t26709)))
(.left true 1063159179687500000000000000
(.left false 843750000000000000000000000
(.stop 159 t27060 t26709)
(.right false 567187500000000000000000000
(.stop 95 t27061 t27361)
(.stop 127 t27061 t27362)))
(.left false 843750000000000000000000000
(.stop 127 t27062 t26709)
(.left true 1124168701171875000000000000
(.stop 159 t27070 t26709)
(.stop 127 t27071 t26709))))))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.left true 1321010742187500000000000000
(.stop 63 t26957 t26708)
(.stop 47 t26958 t26708))
(.left true 1321010742187500000000000000
(.stop 127 t26957 t26709)
(.stop 63 t26958 t26709)))
(.right false 515625000000000000000000000
(.left true 1321010742187500000000000000
(.left false 843750000000000000000000000
(.stop 63 t27074 t26708)
(.stop 95 t27075 t26708))
(.stop 63 t26954 t26708))
(.left true 1321010742187500000000000000
(.left false 843750000000000000000000000
(.stop 127 t27074 t26709)
(.left true 1253094482421875000000000000
(.stop 127 t27076 t26709)
(.stop 95 t27077 t26709)))
(.stop 127 t26954 t26709)))))
(.left true 1187480468750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 464062500000000000000000000
(.stop 255 t26959 t27359)
(.left false 906250000000000000000000000
(.stop 95 t27121 t27360)
(.stop 127 t27124 t27360)))
(.left false 906250000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t26961 t27359)
(.stop 127 t26961 t27360))
(.right false 464062500000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t27127 t27359)
(.stop 95 t27128 t27359))
(.left true 1124168701171875000000000000
(.stop 95 t27127 t27360)
(.stop 127 t27128 t27360)))))
(.left true 1063159179687500000000000000
(.right false 464062500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t26963 t27359)
(.stop 159 t26964 t27359))
(.left false 968750000000000000000000000
(.stop 127 t26963 t27360)
(.stop 159 t26964 t27360)))
(.left false 968750000000000000000000000
(.right false 464062500000000000000000000
(.left true 1124168701171875000000000000
(.stop 127 t26974 t27359)
(.stop 191 t26975 t27359))
(.left true 1124168701171875000000000000
(.stop 127 t26974 t27360)
(.left false 953125000000000000000000000
(.stop 127 t27200 t27360)
(.stop 159 t27201 t27360))))
(.right false 464062500000000000000000000
(.left true 1124168701171875000000000000
(.stop 255 t26966 t27359)
(.left false 984375000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t26978 t27363)
(.stop 63 t26978 t27364))
(.right true 298750000000000000000000000
(.left true 1155536804199218750000000000
(.stop 127 t27013 t27363)
(.stop 159 t27014 t27363))
(.stop 63 t26979 t27364))))
(.left true 1124168701171875000000000000
(.stop 255 t26966 t27360)
(.left false 984375000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t26978 t27365)
(.stop 63 t26978 t27366))
(.right true 298750000000000000000000000
(.stop 319 t26979 t27365)
(.stop 95 t26979 t27366))))))))
(.left false 937500000000000000000000000
(.left true 1063159179687500000000000000
(.left false 906250000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t27121 t27361)
(.stop 159 t27121 t27362))
(.right false 567187500000000000000000000
(.stop 127 t27124 t27361)
(.stop 159 t27124 t27362)))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 95 t27125 t27361)
(.stop 127 t27125 t27362))
(.right false 567187500000000000000000000
(.stop 95 t27126 t27361)
(.stop 127 t27126 t27362)))
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 127 t27127 t27361)
(.stop 159 t27127 t27362))
(.right false 567187500000000000000000000
(.stop 127 t27128 t27361)
(.stop 159 t27128 t27362)))))
(.left true 1063159179687500000000000000
(.right false 567187500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t26963 t27361)
(.stop 159 t26964 t27361))
(.left false 968750000000000000000000000
(.stop 191 t26963 t27362)
(.stop 191 t26964 t27362)))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 159 t26974 t27361)
(.stop 191 t26974 t27362))
(.right false 567187500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t27200 t27361)
(.stop 191 t27201 t27361))
(.left false 953125000000000000000000000
(.stop 159 t27200 t27362)
(.stop 255 t27201 t27362))))
(.left true 1124168701171875000000000000
(.right false 567187500000000000000000000
(.stop 255 t26966 t27361)
(.stop 255 t26966 t27362))
(.right false 567187500000000000000000000
(.right true 298750000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t26978 t27367)
(.stop 255 t26979 t27367))
(.stop 95 t26967 t27368))
(.left false 984375000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t26978 t27369)
(.stop 95 t26978 t27370))
(.right true 298750000000000000000000000
(.stop 255 t26979 t27369)
(.stop 95 t26979 t27370)))))))))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.left true 1321010742187500000000000000
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.stop 95 t27167 t26708)
(.stop 95 t27168 t26708))
(.left true 1253094482421875000000000000
(.right false 464062500000000000000000000
(.stop 95 t27027 t27359)
(.stop 95 t27027 t27360))
(.stop 191 t27028 t26708)))
(.left false 906250000000000000000000000
(.stop 95 t26986 t26708)
(.left true 1391229248046875000000000000
(.stop 95 t27169 t26708)
(.stop 63 t27170 t26708))))
(.left true 1321010742187500000000000000
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.right false 567187500000000000000000000
(.stop 95 t27167 t27361)
(.stop 127 t27167 t27362))
(.stop 127 t27168 t26709))
(.left true 1253094482421875000000000000
(.right false 567187500000000000000000000
(.stop 127 t27027 t27361)
(.stop 159 t27027 t27362))
(.right false 567187500000000000000000000
(.stop 95 t27028 t27361)
(.stop 127 t27028 t27362))))
(.left false 906250000000000000000000000
(.stop 95 t26986 t26709)
(.left true 1391229248046875000000000000
(.stop 95 t27169 t26709)
(.stop 63 t27170 t26709)))))
(.right false 515625000000000000000000000
(.left true 1321010742187500000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 464062500000000000000000000
(.stop 191 t26995 t27359)
(.left false 953125000000000000000000000
(.stop 127 t27244 t27360)
(.stop 159 t27245 t27360)))
(.right false 464062500000000000000000000
(.stop 159 t26996 t27359)
(.stop 191 t26996 t27360)))
(.left true 1253094482421875000000000000
(.right false 464062500000000000000000000
(.left false 984375000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t26990 t27363)
(.stop 63 t26990 t27364))
(.right true 298750000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27363)
(.stop 191 t26998 t27363))
(.stop 63 t26991 t27364)))
(.left false 984375000000000000000000000
(.right true 298750000000000000000000000
(.stop 159 t26990 t27365)
(.stop 63 t26990 t27366))
(.right true 298750000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27365)
(.stop 191 t26998 t27365))
(.stop 63 t26991 t27366))))
(.right false 464062500000000000000000000
(.left false 984375000000000000000000000
(.stop 319 t26993 t27359)
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 159 t26999 t27363)
(.stop 63 t26999 t27364))
(.right true 298750000000000000000000000
(.stop 127 t27000 t27363)
(.stop 63 t27000 t27364))))
(.left false 984375000000000000000000000
(.left true 1286764831542968750000000000
(.stop 159 t27371 t27360)
(.stop 127 t27372 t27360))
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 159 t26999 t27365)
(.stop 63 t26999 t27366))
(.stop 319 t27000 t27360))))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right false 464062500000000000000000000
(.stop 95 t27004 t27359)
(.stop 95 t27004 t27360))
(.stop 95 t27005 t26708))
(.left true 1391229248046875000000000000
(.right false 464062500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t27006 t27359)
(.left true 1355832214355468750000000000
(.stop 127 t27031 t27359)
(.stop 95 t27032 t27359)))
(.left false 984375000000000000000000000
(.stop 95 t27006 t27360)
(.stop 191 t27007 t27360)))
(.right false 464062500000000000000000000
(.stop 95 t27003 t27359)
(.stop 95 t27003 t27360)))))
(.left true 1321010742187500000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 567187500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t27244 t27361)
(.stop 159 t27245 t27361))
(.left false 953125000000000000000000000
(.stop 159 t27244 t27362)
(.stop 191 t27245 t27362)))
(.right false 567187500000000000000000000
(.stop 319 t26996 t27361)
(.left false 953125000000000000000000000
(.stop 127 t27250 t27362)
(.stop 159 t27251 t27362))))
(.left true 1253094482421875000000000000
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27252 t27361)
(.stop 191 t27253 t27361))
(.right true 298750000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t26997 t27367)
(.stop 191 t26998 t27367))
(.stop 95 t26991 t27368)))
(.left false 984375000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27252 t27362)
(.stop 191 t27253 t27362))
(.left true 1219999694824218750000000000
(.right true 298750000000000000000000000
(.stop 191 t26997 t27369)
(.stop 95 t26997 t27370))
(.right true 298750000000000000000000000
(.stop 191 t26998 t27369)
(.stop 95 t26998 t27370)))))
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.left true 1286764831542968750000000000
(.stop 159 t27371 t27361)
(.stop 127 t27372 t27361))
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 159 t26999 t27367)
(.stop 63 t26999 t27368))
(.stop 191 t27000 t27361)))
(.left false 984375000000000000000000000
(.left true 1286764831542968750000000000
(.stop 159 t27371 t27362)
(.stop 127 t27372 t27362))
(.left true 1286764831542968750000000000
(.right true 298750000000000000000000000
(.stop 159 t26999 t27369)
(.stop 63 t26999 t27370))
(.stop 191 t27000 t27362))))))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right false 567187500000000000000000000
(.stop 95 t27004 t27361)
(.stop 127 t27004 t27362))
(.stop 95 t27005 t26709))
(.left true 1391229248046875000000000000
(.right false 567187500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t27006 t27361)
(.stop 159 t27007 t27361))
(.left false 984375000000000000000000000
(.stop 127 t27006 t27362)
(.stop 159 t27007 t27362)))
(.stop 159 t27003 t26709))))))))
(.left false 875000000000000000000000000
(.left true 1187480468750000000000000000
(.left false 812500000000000000000000000
(.right false 721875000000000000000000000
(.left true 1063159179687500000000000000
(.left false 781250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 95 t27080 t26715)
(.stop 127 t27081 t26715))
(.left true 1004451904296875000000000000
(.stop 127 t27078 t26715)
(.stop 159 t27079 t26715)))
(.left false 781250000000000000000000000
(.left true 1124168701171875000000000000
(.stop 95 t27082 t26715)
(.stop 95 t27083 t26715))
(.left true 1124168701171875000000000000
(.stop 127 t27084 t26715)
(.stop 127 t27085 t26715))))
(.left true 1063159179687500000000000000
(.left false 781250000000000000000000000
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27080 t27334)
(.stop 159 t27080 t27335))
(.right false 773437500000000000000000000
(.stop 127 t27081 t27334)
(.stop 255 t27081 t27335)))
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27078 t27334)
(.stop 159 t27078 t27335))
(.right false 773437500000000000000000000
(.stop 127 t27079 t27334)
(.left true 1033517761230468750000000000
(.stop 159 t27373 t27335)
(.stop 159 t27374 t27335)))))
(.left false 781250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27082 t27334)
(.stop 191 t27082 t27335))
(.right false 773437500000000000000000000
(.stop 95 t27083 t27334)
(.stop 159 t27083 t27335)))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27084 t27334)
(.left true 1093376159667968750000000000
(.stop 255 t27375 t27335)
(.stop 191 t27376 t27335)))
(.right false 773437500000000000000000000
(.stop 127 t27085 t27334)
(.left true 1155536804199218750000000000
(.stop 159 t27377 t27335)
(.stop 127 t27378 t27335)))))))
(.right false 721875000000000000000000000
(.left true 1063159179687500000000000000
(.left false 843750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27086 t26715)
(.stop 191 t27087 t26715))
(.left true 1004451904296875000000000000
(.stop 127 t27088 t26715)
(.right false 670312500000000000000000000
(.stop 127 t27089 t27379)
(.stop 127 t27089 t27380))))
(.left false 843750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 95 t27068 t27379)
(.stop 127 t27068 t27380))
(.stop 319 t27069 t26715))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 127 t27070 t27379)
(.stop 159 t27070 t27380))
(.right false 670312500000000000000000000
(.stop 127 t27071 t27379)
(.stop 159 t27071 t27380)))))
(.left true 1063159179687500000000000000
(.left false 843750000000000000000000000
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27086 t27334)
(.stop 159 t27086 t27335))
(.right false 773437500000000000000000000
(.stop 159 t27087 t27334)
(.left true 1033517761230468750000000000
(.stop 159 t27381 t27335)
(.stop 191 t27382 t27335))))
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27088 t27334)
(.stop 159 t27088 t27335))
(.right false 773437500000000000000000000
(.stop 159 t27089 t27334)
(.right true 298750000000000000000000000
(.stop 191 t27089 t27383)
(.stop 95 t27089 t27384)))))
(.left false 843750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 191 t27068 t27334)
(.left true 1093376159667968750000000000
(.stop 359 t27096 t27335)
(.left false 828125000000000000000000000
(.stop 159 t27385 t27335)
(.stop 191 t27386 t27335))))
(.right false 773437500000000000000000000
(.stop 159 t27069 t27334)
(.left true 1155536804199218750000000000
(.left false 828125000000000000000000000
(.stop 159 t27387 t27335)
(.stop 191 t27388 t27335))
(.stop 255 t27099 t27335))))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.left true 1093376159667968750000000000
(.stop 159 t27100 t27334)
(.stop 159 t27389 t27334))
(.left true 1093376159667968750000000000
(.left false 859375000000000000000000000
(.stop 191 t27390 t27335)
(.stop 191 t27391 t27335))
(.left false 859375000000000000000000000
(.stop 255 t27101 t27335)
(.stop 255 t27102 t27335))))
(.right false 773437500000000000000000000
(.stop 319 t27071 t27334)
(.left true 1155536804199218750000000000
(.left false 859375000000000000000000000
(.stop 191 t27103 t27335)
(.stop 255 t27104 t27335))
(.left false 859375000000000000000000000
(.stop 159 t27392 t27335)
(.stop 255 t27393 t27335)))))))))
(.left false 812500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t27106 t26715)
(.stop 159 t27394 t26715))
(.left false 781250000000000000000000000
(.left true 1253094482421875000000000000
(.stop 127 t27109 t26716)
(.stop 95 t27110 t26716))
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.stop 95 t27107 t27334)
(.stop 127 t27107 t27335))
(.stop 95 t27108 t26716))))
(.right false 721875000000000000000000000
(.stop 63 t26958 t26715)
(.stop 95 t26958 t26716)))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 843750000000000000000000000
(.left true 1253094482421875000000000000
(.stop 127 t27111 t26715)
(.stop 95 t27112 t26715))
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.stop 95 t27076 t27379)
(.stop 127 t27076 t27380))
(.stop 127 t27077 t26715)))
(.left false 843750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.stop 127 t27111 t27334)
(.stop 255 t27111 t27335))
(.stop 127 t27112 t26716))
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.stop 159 t27076 t27334)
(.left true 1219999694824218750000000000
(.stop 255 t27113 t27335)
(.stop 159 t27114 t27335)))
(.right false 773437500000000000000000000
(.stop 95 t27077 t27334)
(.stop 127 t27077 t27335)))))
(.right false 721875000000000000000000000
(.left false 843750000000000000000000000
(.stop 63 t27115 t26715)
(.stop 95 t27116 t26715))
(.left false 843750000000000000000000000
(.stop 95 t27115 t26716)
(.stop 127 t27116 t26716))))))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.left true 1063159179687500000000000000
(.left false 906250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27135 t26715)
(.right false 670312500000000000000000000
(.stop 127 t27136 t27379)
(.stop 159 t27136 t27380)))
(.left true 1004451904296875000000000000
(.stop 127 t27137 t26715)
(.right false 670312500000000000000000000
(.stop 127 t27138 t27379)
(.stop 159 t27138 t27380))))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 159 t27125 t27379)
(.stop 191 t27125 t27380))
(.right false 670312500000000000000000000
(.stop 159 t27126 t27379)
(.stop 191 t27126 t27380)))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 191 t27127 t27379)
(.stop 255 t27127 t27380))
(.right false 670312500000000000000000000
(.stop 319 t27128 t27379)
(.left false 921875000000000000000000000
(.stop 159 t27395 t27380)
(.stop 255 t27396 t27380))))))
(.left true 1063159179687500000000000000
(.left false 906250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 191 t27135 t26716)
(.right false 773437500000000000000000000
(.stop 191 t27136 t27334)
(.stop 319 t27136 t27335)))
(.left true 1004451904296875000000000000
(.stop 159 t27137 t26716)
(.right false 773437500000000000000000000
(.stop 159 t27138 t27334)
(.stop 255 t27138 t27335))))
(.left false 906250000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.left true 1093376159667968750000000000
(.stop 159 t27179 t27334)
(.stop 191 t27397 t27334))
(.left true 1093376159667968750000000000
(.right true 298750000000000000000000000
(.stop 191 t27179 t27383)
(.stop 95 t27179 t27384))
(.left false 890625000000000000000000000
(.stop 255 t27180 t27335)
(.stop 255 t27181 t27335))))
(.right false 773437500000000000000000000
(.left true 1155536804199218750000000000
(.stop 255 t27398 t27334)
(.stop 255 t27399 t27334))
(.left true 1155536804199218750000000000
(.left false 890625000000000000000000000
(.stop 255 t27182 t27335)
(.stop 255 t27183 t27335))
(.left false 890625000000000000000000000
(.stop 255 t27184 t27335)
(.stop 255 t27185 t27335)))))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.right true 298750000000000000000000000
(.stop 255 t27127 t27400)
(.stop 95 t27127 t27401))
(.left true 1093376159667968750000000000
(.stop 255 t27186 t27335)
(.left false 921875000000000000000000000
(.stop 255 t27188 t27335)
(.stop 255 t27189 t27335))))
(.right false 773437500000000000000000000
(.left true 1155536804199218750000000000
(.stop 319 t27190 t27334)
(.left false 921875000000000000000000000
(.stop 159 t27194 t27334)
(.stop 191 t27195 t27334)))
(.left true 1155536804199218750000000000
(.left false 921875000000000000000000000
(.stop 319 t27192 t27335)
(.stop 255 t27193 t27335))
(.left false 921875000000000000000000000
(.stop 255 t27194 t27335)
(.stop 255 t27195 t27335))))))))
(.right false 721875000000000000000000000
(.left true 1063159179687500000000000000
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 127 t27143 t26715)
(.right false 670312500000000000000000000
(.stop 127 t27144 t27379)
(.stop 159 t27144 t27380)))
(.left true 1004451904296875000000000000
(.stop 127 t27145 t26715)
(.stop 255 t27146 t26715)))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 191 t26974 t27379)
(.stop 319 t26974 t27380))
(.right false 670312500000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t27200 t27379)
(.stop 319 t27201 t27379))
(.left false 953125000000000000000000000
(.stop 319 t27200 t27380)
(.left true 1155536804199218750000000000
(.stop 159 t27210 t27380)
(.stop 191 t27211 t27380)))))
(.left true 1124168701171875000000000000
(.right false 670312500000000000000000000
(.stop 255 t26966 t27379)
(.stop 255 t26966 t27380))
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t26978 t27402)
(.stop 95 t26978 t27403))
(.right true 298750000000000000000000000
(.stop 255 t26979 t27402)
(.stop 95 t26979 t27403)))
(.left false 984375000000000000000000000
(.right true 298750000000000000000000000
(.stop 191 t26978 t27404)
(.stop 95 t26978 t27405))
(.right true 298750000000000000000000000
(.stop 255 t26979 t27404)
(.stop 95 t26979 t27405)))))))
(.left true 1063159179687500000000000000
(.left false 968750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 159 t27143 t26716)
(.right false 773437500000000000000000000
(.stop 159 t27144 t27334)
(.stop 191 t27144 t27335)))
(.left true 1004451904296875000000000000
(.stop 127 t27145 t26716)
(.stop 255 t27146 t26716)))
(.left false 968750000000000000000000000
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.right true 298750000000000000000000000
(.stop 255 t26974 t27400)
(.stop 95 t26974 t27401))
(.left true 1093376159667968750000000000
(.stop 191 t27406 t27335)
(.stop 319 t27407 t27335)))
(.right false 773437500000000000000000000
(.left false 953125000000000000000000000
(.left true 1155536804199218750000000000
(.stop 191 t27212 t27334)
(.stop 191 t27213 t27334))
(.left true 1155536804199218750000000000
(.stop 191 t27210 t27334)
(.stop 191 t27211 t27334)))
(.left true 1155536804199218750000000000
(.left false 953125000000000000000000000
(.stop 255 t27212 t27335)
(.stop 255 t27210 t27335))
(.left false 953125000000000000000000000
(.stop 255 t27213 t27335)
(.stop 255 t27211 t27335)))))
(.left true 1124168701171875000000000000
(.right false 773437500000000000000000000
(.stop 319 t26966 t27334)
(.stop 359 t26966 t27335))
(.right false 773437500000000000000000000
(.left false 984375000000000000000000000
(.left true 1155536804199218750000000000
(.stop 191 t27214 t27334)
(.stop 191 t27215 t27334))
(.left true 1155536804199218750000000000
(.stop 191 t27013 t27334)
(.stop 255 t27014 t27334)))
(.left false 984375000000000000000000000
(.left true 1155536804199218750000000000
(.stop 191 t27214 t27335)
(.stop 255 t27215 t27335))
(.left true 1155536804199218750000000000
(.stop 191 t27013 t27335)
(.stop 255 t27014 t27335)))))))))
(.left false 937500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.stop 127 t27167 t27379)
(.stop 159 t27167 t27380))
(.stop 255 t27168 t26715))
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.stop 255 t27027 t27379)
(.left false 921875000000000000000000000
(.stop 159 t27236 t27380)
(.stop 191 t27237 t27380)))
(.right false 670312500000000000000000000
(.stop 127 t27028 t27379)
(.stop 159 t27028 t27380))))
(.left false 906250000000000000000000000
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.left false 890625000000000000000000000
(.stop 159 t27234 t27334)
(.stop 191 t27235 t27334))
(.left false 890625000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27408 t27335)
(.stop 127 t27409 t27335))
(.left true 1219999694824218750000000000
(.stop 191 t27410 t27335)
(.stop 159 t27411 t27335))))
(.right false 773437500000000000000000000
(.stop 127 t27168 t27334)
(.stop 159 t27168 t27335)))
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.left false 921875000000000000000000000
(.stop 255 t27236 t27334)
(.stop 319 t27237 t27334))
(.left false 921875000000000000000000000
(.left true 1219999694824218750000000000
(.stop 255 t27238 t27335)
(.stop 159 t27239 t27335))
(.left true 1219999694824218750000000000
(.stop 255 t27240 t27335)
(.stop 159 t27241 t27335))))
(.right false 773437500000000000000000000
(.stop 191 t27028 t27334)
(.stop 359 t27028 t27335)))))
(.right false 721875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t26986 t26715)
(.left true 1391229248046875000000000000
(.stop 127 t27169 t26715)
(.stop 95 t27170 t26715)))
(.left false 906250000000000000000000000
(.left true 1391229248046875000000000000
(.stop 127 t27242 t26716)
(.stop 63 t27243 t26716))
(.left true 1391229248046875000000000000
(.stop 127 t27169 t26716)
(.stop 95 t27170 t26716)))))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t27244 t27379)
(.stop 255 t27245 t27379))
(.left false 953125000000000000000000000
(.stop 255 t27244 t27380)
(.stop 319 t27245 t27380)))
(.right false 670312500000000000000000000
(.left false 953125000000000000000000000
(.stop 127 t27250 t27379)
(.stop 159 t27251 t27379))
(.left false 953125000000000000000000000
(.stop 159 t27250 t27380)
(.stop 159 t27251 t27380))))
(.left true 1253094482421875000000000000
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27252 t27379)
(.stop 191 t27253 t27379))
(.left true 1219999694824218750000000000
(.right true 298750000000000000000000000
(.stop 191 t26997 t27402)
(.stop 95 t26997 t27403))
(.right true 298750000000000000000000000
(.stop 159 t26998 t27402)
(.stop 95 t26998 t27403))))
(.left false 984375000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27252 t27380)
(.stop 191 t27253 t27380))
(.left true 1219999694824218750000000000
(.stop 319 t26997 t27380)
(.stop 255 t26998 t27380))))
(.right false 670312500000000000000000000
(.left false 984375000000000000000000000
(.left true 1286764831542968750000000000
(.stop 159 t27371 t27379)
(.stop 127 t27372 t27379))
(.left true 1286764831542968750000000000
(.stop 255 t26999 t27379)
(.stop 159 t27000 t27379)))
(.left false 984375000000000000000000000
(.stop 319 t26993 t27380)
(.left true 1286764831542968750000000000
(.stop 191 t26999 t27380)
(.stop 159 t27000 t27380))))))
(.left false 968750000000000000000000000
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.left false 953125000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27246 t27334)
(.stop 159 t27247 t27334))
(.left true 1219999694824218750000000000
(.stop 191 t27248 t27334)
(.stop 159 t27249 t27334)))
(.left false 953125000000000000000000000
(.left true 1219999694824218750000000000
(.stop 255 t27246 t27335)
(.stop 191 t27247 t27335))
(.left true 1219999694824218750000000000
(.stop 255 t27248 t27335)
(.stop 191 t27249 t27335))))
(.right false 773437500000000000000000000
(.left false 953125000000000000000000000
(.stop 159 t27250 t27334)
(.stop 191 t27251 t27334))
(.left false 953125000000000000000000000
(.stop 191 t27250 t27335)
(.stop 191 t27251 t27335))))
(.left true 1253094482421875000000000000
(.right false 773437500000000000000000000
(.left false 984375000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27252 t27334)
(.stop 191 t27253 t27334))
(.left true 1219999694824218750000000000
(.stop 255 t26997 t27334)
(.stop 255 t26998 t27334)))
(.left false 984375000000000000000000000
(.left true 1219999694824218750000000000
(.stop 191 t27252 t27335)
(.stop 191 t27253 t27335))
(.left true 1219999694824218750000000000
(.stop 255 t26997 t27335)
(.stop 191 t26998 t27335))))
(.right false 773437500000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t26993 t27334)
(.left true 1286764831542968750000000000
(.stop 191 t26999 t27334)
(.stop 159 t27000 t27334)))
(.left false 984375000000000000000000000
(.stop 255 t26993 t27335)
(.stop 255 t26994 t27335))))))
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.right false 670312500000000000000000000
(.stop 127 t27004 t27379)
(.stop 127 t27004 t27380))
(.stop 95 t27005 t26715))
(.left true 1391229248046875000000000000
(.right false 670312500000000000000000000
(.stop 319 t27002 t27379)
(.stop 191 t27002 t27380))
(.stop 127 t27003 t26715)))
(.left false 968750000000000000000000000
(.left true 1391229248046875000000000000
(.stop 319 t27004 t26716)
(.stop 95 t27005 t26716))
(.left true 1391229248046875000000000000
(.right false 773437500000000000000000000
(.stop 159 t27002 t27334)
(.stop 159 t27002 t27335))
(.stop 127 t27003 t26716)))))))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t27254 t27312)
(.stop 31 t27255 t27312))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t27256 t26704)
(.left false 687500000000000000000000000
(.stop 31 t27257 t26705)
(.stop 47 t27258 t26705)))
(.stop 31 t27259 t27312)))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t27254 t27315)
(.stop 23 t27255 t27315))
(.left true 1776855468750000000000000000
(.stop 95 t27254 t26711)
(.stop 31 t27255 t26711)))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t27257 t27315)
(.stop 47 t27258 t27315))
(.stop 31 t27259 t27315))
(.left true 1776855468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t27257 t26711)
(.stop 127 t27258 t26711))
(.stop 31 t27259 t26711)))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t27264 t27312)
(.left true 2513574218750000000000000000
(.stop 23 t27267 t27312)
(.stop 23 t27268 t27312)))
(.left false 625000000000000000000000000
(.left true 2513574218750000000000000000
(.stop 23 t27265 t27322)
(.stop 23 t27266 t27322))
(.left true 2513574218750000000000000000
(.stop 31 t27267 t27322)
(.stop 23 t27268 t27322)))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t27269 t27312)
(.stop 23 t27269 t27322))
(.right false 412500000000000000000000000
(.stop 23 t27270 t27312)
(.stop 23 t27270 t27322)))
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t27271 t27312)
(.stop 15 t27271 t27322))
(.right false 412500000000000000000000000
(.stop 15 t27412 t27312)
(.stop 15 t27412 t27322)))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 875000000000000000000000000
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t27274 t26704)
(.stop 95 t27275 t26704))
(.left false 812500000000000000000000000
(.stop 47 t27274 t26705)
(.left true 1615698242187500000000000000
(.stop 47 t27276 t26705)
(.stop 47 t27277 t26705))))
(.right false 206250000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t27278 t26704)
(.stop 31 t27279 t26704))
(.left false 812500000000000000000000000
(.stop 31 t27278 t26705)
(.stop 31 t27279 t26705))))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 95 t27280 t26704)
(.stop 47 t27281 t26704))
(.left true 1615698242187500000000000000
(.right false 103125000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t27282 t27324)
(.left true 1538572998046875000000000000
(.stop 63 t27284 t27324)
(.stop 47 t27285 t27324)))
(.left false 968750000000000000000000000
(.stop 47 t27282 t27325)
(.left true 1538572998046875000000000000
(.stop 63 t27284 t27325)
(.stop 47 t27285 t27325))))
(.right false 103125000000000000000000000
(.stop 63 t27293 t27324)
(.stop 63 t27293 t27325))))
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.right false 309375000000000000000000000
(.stop 47 t27280 t26706)
(.stop 63 t27280 t26707))
(.stop 47 t27281 t26705))
(.right false 309375000000000000000000000
(.left true 1615698242187500000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26706)
(.left true 1538572998046875000000000000
(.stop 63 t27284 t26706)
(.stop 47 t27285 t26706)))
(.stop 63 t27293 t26706))
(.left true 1615698242187500000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26707)
(.left true 1538572998046875000000000000
(.stop 95 t27284 t26707)
(.stop 63 t27285 t26707)))
(.stop 63 t27293 t26707)))))
(.left false 937500000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t27288 t26704)
(.stop 47 t27288 t26705))
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t27289 t26704)
(.stop 31 t27290 t26704))
(.left true 1947221679687500000000000000
(.stop 47 t27289 t26705)
(.stop 31 t27290 t26705))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t27291 t27315)
(.stop 31 t27292 t27315))
(.left true 1615698242187500000000000000
(.stop 95 t27276 t27315)
(.stop 47 t27277 t27315)))
(.left false 812500000000000000000000000
(.stop 31 t27278 t27315)
(.stop 31 t27279 t27315)))
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 63 t27291 t26711)
(.stop 47 t27292 t26711))
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t27276 t26715)
(.stop 63 t27276 t26716))
(.stop 47 t27277 t26711)))
(.left false 812500000000000000000000000
(.stop 31 t27278 t26711)
(.stop 47 t27279 t26711))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.right false 515625000000000000000000000
(.stop 63 t27280 t26708)
(.stop 63 t27280 t26709))
(.stop 47 t27281 t27315))
(.left true 1615698242187500000000000000
(.right false 515625000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t27282 t26708)
(.stop 127 t27283 t26708))
(.left false 968750000000000000000000000
(.stop 63 t27282 t26709)
(.stop 127 t27283 t26709)))
(.right false 515625000000000000000000000
(.stop 63 t27293 t26708)
(.stop 63 t27293 t26709))))
(.left false 937500000000000000000000000
(.stop 47 t27288 t27315)
(.left true 1947221679687500000000000000
(.stop 47 t27289 t27315)
(.stop 31 t27290 t27315))))
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.stop 95 t27280 t26715)
(.stop 95 t27280 t26716))
(.stop 47 t27281 t26711))
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t27282 t26715)
(.stop 95 t27283 t26715))
(.left false 968750000000000000000000000
(.stop 95 t27282 t26716)
(.stop 95 t27283 t26716)))
(.stop 127 t27293 t26711)))
(.left false 937500000000000000000000000
(.stop 47 t27288 t26711)
(.stop 95 t27413 t26711))))))
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.stop 31 t27296 t27312)
(.stop 23 t27297 t27312))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t27296 t27315)
(.stop 31 t27296 t26711))
(.stop 23 t27297 t27322)))
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 937500000000000000000000000
(.stop 31 t27298 t27312)
(.right false 206250000000000000000000000
(.stop 31 t27299 t26704)
(.stop 31 t27299 t26705)))
(.left false 937500000000000000000000000
(.stop 23 t27300 t27312)
(.stop 23 t27301 t27312)))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t27298 t27315)
(.stop 31 t27299 t27315))
(.stop 47 t27414 t26711))
(.left false 937500000000000000000000000
(.stop 23 t27300 t27322)
(.stop 23 t27301 t27322))))))
(.left true 3894921875000000000000000000
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t27302 t27312)
(.stop 15 t27303 t27312))
(.left true 3397636718750000000000000000
(.stop 23 t27302 t27322)
(.stop 15 t27303 t27322)))
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t27304 t27312)
(.stop 23 t27305 t27312))
(.left true 3397636718750000000000000000
(.stop 23 t27304 t27322)
(.stop 15 t27305 t27322))))
(.left false 875000000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t27306 t27323)
(.stop 15 t27307 t27323))
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.stop 15 t27308 t27312)
(.stop 15 t27308 t27322))
(.right false 412500000000000000000000000
(.stop 15 t27415 t27312)
(.stop 15 t27415 t27322)))))))))

theorem tree00_ok : Route.test 92 359 57808740237742 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R053
