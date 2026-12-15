import Subthree.CheckedTree
import Subthree.Sides.Part190
import Subthree.Sides.Part191
import Subthree.Sides.Part192
import Subthree.Sides.Part193
import Subthree.Sides.Part194
import Subthree.Sides.Part195
import Subthree.Sides.Part196
import Subthree.Sides.Part197
import Subthree.Sides.Part198
import Subthree.Sides.Part199
import Subthree.Sides.Part200
import Subthree.Sides.Part201
import Subthree.Sides.Part202
import Subthree.Sides.Part220
import Subthree.Sides.Part221
import Subthree.Sides.Part222
import Subthree.Sides.Part223
import Subthree.Sides.Part224
import Subthree.Sides.Part225
import Subthree.Sides.Part226
import Subthree.Sides.Part228
import Subthree.Sides.Part229
import Subthree.Sides.Part230
import Subthree.Sides.Part231
import Subthree.Sides.Part233
import Subthree.Sides.Part234
import Subthree.Sides.Part272
import Subthree.Sides.Part273
import Subthree.Sides.Part274
import Subthree.Sides.Part275
import Subthree.Sides.Part276

/-! All 4688 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R041
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,13,8,-3,87199804,61361412722342⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,30⟩
def gy : Grid := ⟨160,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,140000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨140000000000000000000000000,0,0,140000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,140000000000000000000000000,0,235000000000000000000000000,0,686000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨140000000000000000000000000,0,0,140000000000000000000000000,0,686000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t14660 : Card gx false := ⟨Group190.side14660,Group190.side14660_sound⟩
def t17100 : Card gy true := ⟨Group220.side17100,Group220.side17100_sound⟩
def t17101 : Card gy true := ⟨Group220.side17101,Group220.side17101_sound⟩
def t14663 : Card gx false := ⟨Group190.side14663,Group190.side14663_sound⟩
def t14664 : Card gx false := ⟨Group190.side14664,Group190.side14664_sound⟩
def t14665 : Card gx false := ⟨Group190.side14665,Group190.side14665_sound⟩
def t17105 : Card gy true := ⟨Group220.side17105,Group220.side17105_sound⟩
def t17106 : Card gy true := ⟨Group220.side17106,Group220.side17106_sound⟩
def t17107 : Card gy true := ⟨Group220.side17107,Group220.side17107_sound⟩
def t14667 : Card gx false := ⟨Group190.side14667,Group190.side14667_sound⟩
def t17109 : Card gy true := ⟨Group220.side17109,Group220.side17109_sound⟩
def t14669 : Card gx false := ⟨Group190.side14669,Group190.side14669_sound⟩
def t17111 : Card gy true := ⟨Group220.side17111,Group220.side17111_sound⟩
def t17112 : Card gy true := ⟨Group220.side17112,Group220.side17112_sound⟩
def t17113 : Card gy true := ⟨Group220.side17113,Group220.side17113_sound⟩
def t17114 : Card gy true := ⟨Group220.side17114,Group220.side17114_sound⟩
def t14674 : Card gx false := ⟨Group190.side14674,Group190.side14674_sound⟩
def t14675 : Card gx false := ⟨Group190.side14675,Group190.side14675_sound⟩
def t14676 : Card gx false := ⟨Group190.side14676,Group190.side14676_sound⟩
def t14678 : Card gx false := ⟨Group190.side14678,Group190.side14678_sound⟩
def t14680 : Card gx false := ⟨Group190.side14680,Group190.side14680_sound⟩
def t14681 : Card gx false := ⟨Group190.side14681,Group190.side14681_sound⟩
def t17121 : Card gy true := ⟨Group221.side17121,Group221.side17121_sound⟩
def t17122 : Card gy true := ⟨Group221.side17122,Group221.side17122_sound⟩
def t17123 : Card gy true := ⟨Group221.side17123,Group221.side17123_sound⟩
def t17124 : Card gy true := ⟨Group221.side17124,Group221.side17124_sound⟩
def t14686 : Card gx false := ⟨Group190.side14686,Group190.side14686_sound⟩
def t14687 : Card gx false := ⟨Group190.side14687,Group190.side14687_sound⟩
def t14682 : Card gx false := ⟨Group190.side14682,Group190.side14682_sound⟩
def t14683 : Card gx false := ⟨Group190.side14683,Group190.side14683_sound⟩
def t17129 : Card gy true := ⟨Group221.side17129,Group221.side17129_sound⟩
def t17130 : Card gy true := ⟨Group221.side17130,Group221.side17130_sound⟩
def t17131 : Card gy true := ⟨Group221.side17131,Group221.side17131_sound⟩
def t17132 : Card gy true := ⟨Group221.side17132,Group221.side17132_sound⟩
def t17133 : Card gy true := ⟨Group221.side17133,Group221.side17133_sound⟩
def t17134 : Card gy true := ⟨Group221.side17134,Group221.side17134_sound⟩
def t17735 : Card gy true := ⟨Group229.side17735,Group229.side17735_sound⟩
def t17731 : Card gy true := ⟨Group229.side17731,Group229.side17731_sound⟩
def t14700 : Card gx false := ⟨Group190.side14700,Group190.side14700_sound⟩
def t14701 : Card gx false := ⟨Group190.side14701,Group190.side14701_sound⟩
def t17137 : Card gy true := ⟨Group221.side17137,Group221.side17137_sound⟩
def t17138 : Card gy true := ⟨Group221.side17138,Group221.side17138_sound⟩
def t17143 : Card gy true := ⟨Group221.side17143,Group221.side17143_sound⟩
def t17144 : Card gy true := ⟨Group221.side17144,Group221.side17144_sound⟩
def t17152 : Card gy true := ⟨Group221.side17152,Group221.side17152_sound⟩
def t14694 : Card gx false := ⟨Group190.side14694,Group190.side14694_sound⟩
def t17151 : Card gy true := ⟨Group221.side17151,Group221.side17151_sound⟩
def t14697 : Card gx false := ⟨Group190.side14697,Group190.side14697_sound⟩
def t14702 : Card gx false := ⟨Group190.side14702,Group190.side14702_sound⟩
def t14703 : Card gx false := ⟨Group190.side14703,Group190.side14703_sound⟩
def t17141 : Card gy true := ⟨Group221.side17141,Group221.side17141_sound⟩
def t17142 : Card gy true := ⟨Group221.side17142,Group221.side17142_sound⟩
def t17166 : Card gy true := ⟨Group221.side17166,Group221.side17166_sound⟩
def t17162 : Card gy true := ⟨Group221.side17162,Group221.side17162_sound⟩
def t14712 : Card gx false := ⟨Group190.side14712,Group190.side14712_sound⟩
def t14714 : Card gx false := ⟨Group190.side14714,Group190.side14714_sound⟩
def t17159 : Card gy true := ⟨Group221.side17159,Group221.side17159_sound⟩
def t17160 : Card gy true := ⟨Group221.side17160,Group221.side17160_sound⟩
def t14715 : Card gx false := ⟨Group190.side14715,Group190.side14715_sound⟩
def t14716 : Card gx false := ⟨Group190.side14716,Group190.side14716_sound⟩
def t17167 : Card gy true := ⟨Group221.side17167,Group221.side17167_sound⟩
def t17168 : Card gy true := ⟨Group221.side17168,Group221.side17168_sound⟩
def t17169 : Card gy true := ⟨Group221.side17169,Group221.side17169_sound⟩
def t17170 : Card gy true := ⟨Group221.side17170,Group221.side17170_sound⟩
def t14708 : Card gx false := ⟨Group190.side14708,Group190.side14708_sound⟩
def t14709 : Card gx false := ⟨Group190.side14709,Group190.side14709_sound⟩
def t17173 : Card gy true := ⟨Group221.side17173,Group221.side17173_sound⟩
def t20886 : Card gx false := ⟨Group272.side20886,Group272.side20886_sound⟩
def t17174 : Card gy true := ⟨Group221.side17174,Group221.side17174_sound⟩
def t20887 : Card gx false := ⟨Group272.side20887,Group272.side20887_sound⟩
def t17179 : Card gy true := ⟨Group221.side17179,Group221.side17179_sound⟩
def t17180 : Card gy true := ⟨Group222.side17180,Group222.side17180_sound⟩
def t17183 : Card gy true := ⟨Group222.side17183,Group222.side17183_sound⟩
def t17184 : Card gy true := ⟨Group222.side17184,Group222.side17184_sound⟩
def t20888 : Card gx false := ⟨Group272.side20888,Group272.side20888_sound⟩
def t20889 : Card gx false := ⟨Group272.side20889,Group272.side20889_sound⟩
def t20890 : Card gx false := ⟨Group272.side20890,Group272.side20890_sound⟩
def t20891 : Card gx false := ⟨Group272.side20891,Group272.side20891_sound⟩
def t14720 : Card gx false := ⟨Group191.side14720,Group191.side14720_sound⟩
def t17190 : Card gy true := ⟨Group222.side17190,Group222.side17190_sound⟩
def t14718 : Card gx false := ⟨Group191.side14718,Group191.side14718_sound⟩
def t17192 : Card gy true := ⟨Group222.side17192,Group222.side17192_sound⟩
def t14721 : Card gx false := ⟨Group191.side14721,Group191.side14721_sound⟩
def t14722 : Card gx false := ⟨Group191.side14722,Group191.side14722_sound⟩
def t20892 : Card gx false := ⟨Group272.side20892,Group272.side20892_sound⟩
def t20893 : Card gx false := ⟨Group272.side20893,Group272.side20893_sound⟩
def t14725 : Card gx false := ⟨Group191.side14725,Group191.side14725_sound⟩
def t14726 : Card gx false := ⟨Group191.side14726,Group191.side14726_sound⟩
def t20894 : Card gx false := ⟨Group272.side20894,Group272.side20894_sound⟩
def t20895 : Card gx false := ⟨Group272.side20895,Group272.side20895_sound⟩
def t14723 : Card gx false := ⟨Group191.side14723,Group191.side14723_sound⟩
def t14724 : Card gx false := ⟨Group191.side14724,Group191.side14724_sound⟩
def t14733 : Card gx false := ⟨Group191.side14733,Group191.side14733_sound⟩
def t20896 : Card gx false := ⟨Group272.side20896,Group272.side20896_sound⟩
def t17149 : Card gy true := ⟨Group221.side17149,Group221.side17149_sound⟩
def t17136 : Card gy true := ⟨Group221.side17136,Group221.side17136_sound⟩
def t14743 : Card gx false := ⟨Group191.side14743,Group191.side14743_sound⟩
def t14727 : Card gx false := ⟨Group191.side14727,Group191.side14727_sound⟩
def t14728 : Card gx false := ⟨Group191.side14728,Group191.side14728_sound⟩
def t14729 : Card gx false := ⟨Group191.side14729,Group191.side14729_sound⟩
def t14732 : Card gx false := ⟨Group191.side14732,Group191.side14732_sound⟩
def t20897 : Card gx false := ⟨Group272.side20897,Group272.side20897_sound⟩
def t14735 : Card gx false := ⟨Group191.side14735,Group191.side14735_sound⟩
def t14736 : Card gx false := ⟨Group191.side14736,Group191.side14736_sound⟩
def t14737 : Card gx false := ⟨Group191.side14737,Group191.side14737_sound⟩
def t14738 : Card gx false := ⟨Group191.side14738,Group191.side14738_sound⟩
def t17175 : Card gy true := ⟨Group221.side17175,Group221.side17175_sound⟩
def t17176 : Card gy true := ⟨Group221.side17176,Group221.side17176_sound⟩
def t14739 : Card gx false := ⟨Group191.side14739,Group191.side14739_sound⟩
def t14740 : Card gx false := ⟨Group191.side14740,Group191.side14740_sound⟩
def t14741 : Card gx false := ⟨Group191.side14741,Group191.side14741_sound⟩
def t14742 : Card gx false := ⟨Group191.side14742,Group191.side14742_sound⟩
def t20898 : Card gx false := ⟨Group272.side20898,Group272.side20898_sound⟩
def t20899 : Card gx false := ⟨Group273.side20899,Group273.side20899_sound⟩
def t14744 : Card gx false := ⟨Group191.side14744,Group191.side14744_sound⟩
def t14747 : Card gx false := ⟨Group191.side14747,Group191.side14747_sound⟩
def t14748 : Card gx false := ⟨Group191.side14748,Group191.side14748_sound⟩
def t14749 : Card gx false := ⟨Group191.side14749,Group191.side14749_sound⟩
def t14750 : Card gx false := ⟨Group191.side14750,Group191.side14750_sound⟩
def t14751 : Card gx false := ⟨Group191.side14751,Group191.side14751_sound⟩
def t14752 : Card gx false := ⟨Group191.side14752,Group191.side14752_sound⟩
def t14753 : Card gx false := ⟨Group191.side14753,Group191.side14753_sound⟩
def t14754 : Card gx false := ⟨Group191.side14754,Group191.side14754_sound⟩
def t14755 : Card gx false := ⟨Group191.side14755,Group191.side14755_sound⟩
def t14756 : Card gx false := ⟨Group191.side14756,Group191.side14756_sound⟩
def t14757 : Card gx false := ⟨Group191.side14757,Group191.side14757_sound⟩
def t14758 : Card gx false := ⟨Group191.side14758,Group191.side14758_sound⟩
def t14759 : Card gx false := ⟨Group191.side14759,Group191.side14759_sound⟩
def t17241 : Card gy true := ⟨Group222.side17241,Group222.side17241_sound⟩
def t14761 : Card gx false := ⟨Group191.side14761,Group191.side14761_sound⟩
def t14762 : Card gx false := ⟨Group191.side14762,Group191.side14762_sound⟩
def t14763 : Card gx false := ⟨Group191.side14763,Group191.side14763_sound⟩
def t14764 : Card gx false := ⟨Group191.side14764,Group191.side14764_sound⟩
def t14765 : Card gx false := ⟨Group191.side14765,Group191.side14765_sound⟩
def t14768 : Card gx false := ⟨Group191.side14768,Group191.side14768_sound⟩
def t14769 : Card gx false := ⟨Group191.side14769,Group191.side14769_sound⟩
def t14766 : Card gx false := ⟨Group191.side14766,Group191.side14766_sound⟩
def t14767 : Card gx false := ⟨Group191.side14767,Group191.side14767_sound⟩
def t14770 : Card gx false := ⟨Group191.side14770,Group191.side14770_sound⟩
def t14771 : Card gx false := ⟨Group191.side14771,Group191.side14771_sound⟩
def t14772 : Card gx false := ⟨Group191.side14772,Group191.side14772_sound⟩
def t14773 : Card gx false := ⟨Group191.side14773,Group191.side14773_sound⟩
def t14775 : Card gx false := ⟨Group191.side14775,Group191.side14775_sound⟩
def t17253 : Card gy true := ⟨Group222.side17253,Group222.side17253_sound⟩
def t14776 : Card gx false := ⟨Group191.side14776,Group191.side14776_sound⟩
def t14777 : Card gx false := ⟨Group191.side14777,Group191.side14777_sound⟩
def t14778 : Card gx false := ⟨Group191.side14778,Group191.side14778_sound⟩
def t14779 : Card gx false := ⟨Group191.side14779,Group191.side14779_sound⟩
def t14780 : Card gx false := ⟨Group191.side14780,Group191.side14780_sound⟩
def t14781 : Card gx false := ⟨Group191.side14781,Group191.side14781_sound⟩
def t14782 : Card gx false := ⟨Group191.side14782,Group191.side14782_sound⟩
def t15376 : Card gx false := ⟨Group200.side15376,Group200.side15376_sound⟩
def t14783 : Card gx false := ⟨Group191.side14783,Group191.side14783_sound⟩
def t14784 : Card gx false := ⟨Group191.side14784,Group191.side14784_sound⟩
def t14785 : Card gx false := ⟨Group191.side14785,Group191.side14785_sound⟩
def t14786 : Card gx false := ⟨Group191.side14786,Group191.side14786_sound⟩
def t15374 : Card gx false := ⟨Group200.side15374,Group200.side15374_sound⟩
def t15375 : Card gx false := ⟨Group200.side15375,Group200.side15375_sound⟩
def t14787 : Card gx false := ⟨Group191.side14787,Group191.side14787_sound⟩
def t14788 : Card gx false := ⟨Group191.side14788,Group191.side14788_sound⟩
def t14789 : Card gx false := ⟨Group191.side14789,Group191.side14789_sound⟩
def t14790 : Card gx false := ⟨Group191.side14790,Group191.side14790_sound⟩
def t14791 : Card gx false := ⟨Group191.side14791,Group191.side14791_sound⟩
def t14792 : Card gx false := ⟨Group191.side14792,Group191.side14792_sound⟩
def t14793 : Card gx false := ⟨Group191.side14793,Group191.side14793_sound⟩
def t14794 : Card gx false := ⟨Group191.side14794,Group191.side14794_sound⟩
def t14795 : Card gx false := ⟨Group191.side14795,Group191.side14795_sound⟩
def t14796 : Card gx false := ⟨Group191.side14796,Group191.side14796_sound⟩
def t14797 : Card gx false := ⟨Group191.side14797,Group191.side14797_sound⟩
def t14798 : Card gx false := ⟨Group191.side14798,Group191.side14798_sound⟩
def t14799 : Card gx false := ⟨Group191.side14799,Group191.side14799_sound⟩
def t14800 : Card gx false := ⟨Group191.side14800,Group191.side14800_sound⟩
def t14801 : Card gx false := ⟨Group191.side14801,Group191.side14801_sound⟩
def t14802 : Card gx false := ⟨Group191.side14802,Group191.side14802_sound⟩
def t14803 : Card gx false := ⟨Group191.side14803,Group191.side14803_sound⟩
def t14804 : Card gx false := ⟨Group192.side14804,Group192.side14804_sound⟩
def t14805 : Card gx false := ⟨Group192.side14805,Group192.side14805_sound⟩
def t14806 : Card gx false := ⟨Group192.side14806,Group192.side14806_sound⟩
def t14807 : Card gx false := ⟨Group192.side14807,Group192.side14807_sound⟩
def t14808 : Card gx false := ⟨Group192.side14808,Group192.side14808_sound⟩
def t14809 : Card gx false := ⟨Group192.side14809,Group192.side14809_sound⟩
def t14810 : Card gx false := ⟨Group192.side14810,Group192.side14810_sound⟩
def t14811 : Card gx false := ⟨Group192.side14811,Group192.side14811_sound⟩
def t14812 : Card gx false := ⟨Group192.side14812,Group192.side14812_sound⟩
def t14813 : Card gx false := ⟨Group192.side14813,Group192.side14813_sound⟩
def t14816 : Card gx false := ⟨Group192.side14816,Group192.side14816_sound⟩
def t14817 : Card gx false := ⟨Group192.side14817,Group192.side14817_sound⟩
def t14818 : Card gx false := ⟨Group192.side14818,Group192.side14818_sound⟩
def t14819 : Card gx false := ⟨Group192.side14819,Group192.side14819_sound⟩
def t14820 : Card gx false := ⟨Group192.side14820,Group192.side14820_sound⟩
def t14823 : Card gx false := ⟨Group192.side14823,Group192.side14823_sound⟩
def t14824 : Card gx false := ⟨Group192.side14824,Group192.side14824_sound⟩
def t20900 : Card gy true := ⟨Group273.side20900,Group273.side20900_sound⟩
def t20901 : Card gy true := ⟨Group273.side20901,Group273.side20901_sound⟩
def t17302 : Card gy true := ⟨Group223.side17302,Group223.side17302_sound⟩
def t17303 : Card gy true := ⟨Group223.side17303,Group223.side17303_sound⟩
def t14827 : Card gx false := ⟨Group192.side14827,Group192.side14827_sound⟩
def t14828 : Card gx false := ⟨Group192.side14828,Group192.side14828_sound⟩
def t17276 : Card gy true := ⟨Group223.side17276,Group223.side17276_sound⟩
def t17277 : Card gy true := ⟨Group223.side17277,Group223.side17277_sound⟩
def t14833 : Card gx false := ⟨Group192.side14833,Group192.side14833_sound⟩
def t14834 : Card gx false := ⟨Group192.side14834,Group192.side14834_sound⟩
def t14839 : Card gx false := ⟨Group192.side14839,Group192.side14839_sound⟩
def t14840 : Card gx false := ⟨Group192.side14840,Group192.side14840_sound⟩
def t14841 : Card gx false := ⟨Group192.side14841,Group192.side14841_sound⟩
def t14842 : Card gx false := ⟨Group192.side14842,Group192.side14842_sound⟩
def t14843 : Card gx false := ⟨Group192.side14843,Group192.side14843_sound⟩
def t14844 : Card gx false := ⟨Group192.side14844,Group192.side14844_sound⟩
def t14845 : Card gx false := ⟨Group192.side14845,Group192.side14845_sound⟩
def t14846 : Card gx false := ⟨Group192.side14846,Group192.side14846_sound⟩
def t14847 : Card gx false := ⟨Group192.side14847,Group192.side14847_sound⟩
def t14848 : Card gx false := ⟨Group192.side14848,Group192.side14848_sound⟩
def t14849 : Card gx false := ⟨Group192.side14849,Group192.side14849_sound⟩
def t14850 : Card gx false := ⟨Group192.side14850,Group192.side14850_sound⟩
def t14851 : Card gx false := ⟨Group192.side14851,Group192.side14851_sound⟩
def t14852 : Card gx false := ⟨Group192.side14852,Group192.side14852_sound⟩
def t14853 : Card gx false := ⟨Group192.side14853,Group192.side14853_sound⟩
def t14854 : Card gx false := ⟨Group192.side14854,Group192.side14854_sound⟩
def t17315 : Card gy true := ⟨Group223.side17315,Group223.side17315_sound⟩
def t14856 : Card gx false := ⟨Group192.side14856,Group192.side14856_sound⟩
def t14857 : Card gx false := ⟨Group192.side14857,Group192.side14857_sound⟩
def t14858 : Card gx false := ⟨Group192.side14858,Group192.side14858_sound⟩
def t14859 : Card gx false := ⟨Group192.side14859,Group192.side14859_sound⟩
def t14860 : Card gx false := ⟨Group192.side14860,Group192.side14860_sound⟩
def t14861 : Card gx false := ⟨Group192.side14861,Group192.side14861_sound⟩
def t14862 : Card gx false := ⟨Group192.side14862,Group192.side14862_sound⟩
def t14863 : Card gx false := ⟨Group192.side14863,Group192.side14863_sound⟩
def t14864 : Card gx false := ⟨Group192.side14864,Group192.side14864_sound⟩
def t14865 : Card gx false := ⟨Group192.side14865,Group192.side14865_sound⟩
def t14866 : Card gx false := ⟨Group192.side14866,Group192.side14866_sound⟩
def t14867 : Card gx false := ⟨Group192.side14867,Group192.side14867_sound⟩
def t14868 : Card gx false := ⟨Group192.side14868,Group192.side14868_sound⟩
def t17327 : Card gy true := ⟨Group223.side17327,Group223.side17327_sound⟩
def t17329 : Card gy true := ⟨Group223.side17329,Group223.side17329_sound⟩
def t14871 : Card gx false := ⟨Group192.side14871,Group192.side14871_sound⟩
def t14872 : Card gx false := ⟨Group192.side14872,Group192.side14872_sound⟩
def t14873 : Card gx false := ⟨Group192.side14873,Group192.side14873_sound⟩
def t17336 : Card gy true := ⟨Group223.side17336,Group223.side17336_sound⟩
def t17337 : Card gy true := ⟨Group223.side17337,Group223.side17337_sound⟩
def t14876 : Card gx false := ⟨Group192.side14876,Group192.side14876_sound⟩
def t14878 : Card gx false := ⟨Group192.side14878,Group192.side14878_sound⟩
def t14880 : Card gx false := ⟨Group192.side14880,Group192.side14880_sound⟩
def t14881 : Card gx false := ⟨Group192.side14881,Group192.side14881_sound⟩
def t17268 : Card gy true := ⟨Group223.side17268,Group223.side17268_sound⟩
def t17269 : Card gy true := ⟨Group223.side17269,Group223.side17269_sound⟩
def t14884 : Card gx false := ⟨Group192.side14884,Group192.side14884_sound⟩
def t14885 : Card gx false := ⟨Group192.side14885,Group192.side14885_sound⟩
def t17346 : Card gy true := ⟨Group223.side17346,Group223.side17346_sound⟩
def t17347 : Card gy true := ⟨Group223.side17347,Group223.side17347_sound⟩
def t14890 : Card gx false := ⟨Group192.side14890,Group192.side14890_sound⟩
def t14891 : Card gx false := ⟨Group192.side14891,Group192.side14891_sound⟩
def t14892 : Card gx false := ⟨Group192.side14892,Group192.side14892_sound⟩
def t14893 : Card gx false := ⟨Group192.side14893,Group192.side14893_sound⟩
def t14894 : Card gx false := ⟨Group192.side14894,Group192.side14894_sound⟩
def t14895 : Card gx false := ⟨Group193.side14895,Group193.side14895_sound⟩
def t15424 : Card gx false := ⟨Group201.side15424,Group201.side15424_sound⟩
def t14898 : Card gx false := ⟨Group193.side14898,Group193.side14898_sound⟩
def t14899 : Card gx false := ⟨Group193.side14899,Group193.side14899_sound⟩
def t14900 : Card gx false := ⟨Group193.side14900,Group193.side14900_sound⟩
def t14901 : Card gx false := ⟨Group193.side14901,Group193.side14901_sound⟩
def t14902 : Card gx false := ⟨Group193.side14902,Group193.side14902_sound⟩
def t14903 : Card gx false := ⟨Group193.side14903,Group193.side14903_sound⟩
def t14904 : Card gx false := ⟨Group193.side14904,Group193.side14904_sound⟩
def t14896 : Card gx false := ⟨Group193.side14896,Group193.side14896_sound⟩
def t14897 : Card gx false := ⟨Group193.side14897,Group193.side14897_sound⟩
def t20902 : Card gx false := ⟨Group273.side20902,Group273.side20902_sound⟩
def t14907 : Card gx false := ⟨Group193.side14907,Group193.side14907_sound⟩
def t14908 : Card gx false := ⟨Group193.side14908,Group193.side14908_sound⟩
def t14905 : Card gx false := ⟨Group193.side14905,Group193.side14905_sound⟩
def t14906 : Card gx false := ⟨Group193.side14906,Group193.side14906_sound⟩
def t14911 : Card gx false := ⟨Group193.side14911,Group193.side14911_sound⟩
def t14914 : Card gx false := ⟨Group193.side14914,Group193.side14914_sound⟩
def t14915 : Card gx false := ⟨Group193.side14915,Group193.side14915_sound⟩
def t17368 : Card gy true := ⟨Group224.side17368,Group224.side17368_sound⟩
def t17369 : Card gy true := ⟨Group224.side17369,Group224.side17369_sound⟩
def t15429 : Card gx false := ⟨Group201.side15429,Group201.side15429_sound⟩
def t14919 : Card gx false := ⟨Group193.side14919,Group193.side14919_sound⟩
def t14920 : Card gx false := ⟨Group193.side14920,Group193.side14920_sound⟩
def t17379 : Card gy true := ⟨Group224.side17379,Group224.side17379_sound⟩
def t17381 : Card gy true := ⟨Group224.side17381,Group224.side17381_sound⟩
def t17373 : Card gy true := ⟨Group224.side17373,Group224.side17373_sound⟩
def t17374 : Card gy true := ⟨Group224.side17374,Group224.side17374_sound⟩
def t14916 : Card gx false := ⟨Group193.side14916,Group193.side14916_sound⟩
def t14935 : Card gx false := ⟨Group193.side14935,Group193.side14935_sound⟩
def t14912 : Card gx false := ⟨Group193.side14912,Group193.side14912_sound⟩
def t14913 : Card gx false := ⟨Group193.side14913,Group193.side14913_sound⟩
def t14933 : Card gx false := ⟨Group193.side14933,Group193.side14933_sound⟩
def t14934 : Card gx false := ⟨Group193.side14934,Group193.side14934_sound⟩
def t14917 : Card gx false := ⟨Group193.side14917,Group193.side14917_sound⟩
def t14918 : Card gx false := ⟨Group193.side14918,Group193.side14918_sound⟩
def t17383 : Card gy true := ⟨Group224.side17383,Group224.side17383_sound⟩
def t17384 : Card gy true := ⟨Group224.side17384,Group224.side17384_sound⟩
def t14942 : Card gx false := ⟨Group193.side14942,Group193.side14942_sound⟩
def t14943 : Card gx false := ⟨Group193.side14943,Group193.side14943_sound⟩
def t14944 : Card gx false := ⟨Group194.side14944,Group194.side14944_sound⟩
def t14945 : Card gx false := ⟨Group194.side14945,Group194.side14945_sound⟩
def t17395 : Card gy true := ⟨Group224.side17395,Group224.side17395_sound⟩
def t17396 : Card gy true := ⟨Group224.side17396,Group224.side17396_sound⟩
def t14954 : Card gx false := ⟨Group194.side14954,Group194.side14954_sound⟩
def t14955 : Card gx false := ⟨Group194.side14955,Group194.side14955_sound⟩
def t14956 : Card gx false := ⟨Group194.side14956,Group194.side14956_sound⟩
def t14957 : Card gx false := ⟨Group194.side14957,Group194.side14957_sound⟩
def t14958 : Card gx false := ⟨Group194.side14958,Group194.side14958_sound⟩
def t14959 : Card gx false := ⟨Group194.side14959,Group194.side14959_sound⟩
def t17424 : Card gy true := ⟨Group225.side17424,Group225.side17424_sound⟩
def t14961 : Card gx false := ⟨Group194.side14961,Group194.side14961_sound⟩
def t14962 : Card gx false := ⟨Group194.side14962,Group194.side14962_sound⟩
def t14965 : Card gx false := ⟨Group194.side14965,Group194.side14965_sound⟩
def t14966 : Card gx false := ⟨Group194.side14966,Group194.side14966_sound⟩
def t17403 : Card gy true := ⟨Group225.side17403,Group225.side17403_sound⟩
def t17404 : Card gy true := ⟨Group225.side17404,Group225.side17404_sound⟩
def t14946 : Card gx false := ⟨Group194.side14946,Group194.side14946_sound⟩
def t14947 : Card gx false := ⟨Group194.side14947,Group194.side14947_sound⟩
def t17407 : Card gy true := ⟨Group225.side17407,Group225.side17407_sound⟩
def t17408 : Card gy true := ⟨Group225.side17408,Group225.side17408_sound⟩
def t14971 : Card gx false := ⟨Group194.side14971,Group194.side14971_sound⟩
def t14972 : Card gx false := ⟨Group194.side14972,Group194.side14972_sound⟩
def t14973 : Card gx false := ⟨Group194.side14973,Group194.side14973_sound⟩
def t14974 : Card gx false := ⟨Group194.side14974,Group194.side14974_sound⟩
def t14952 : Card gx false := ⟨Group194.side14952,Group194.side14952_sound⟩
def t14953 : Card gx false := ⟨Group194.side14953,Group194.side14953_sound⟩
def t14975 : Card gx false := ⟨Group194.side14975,Group194.side14975_sound⟩
def t14976 : Card gx false := ⟨Group194.side14976,Group194.side14976_sound⟩
def t17401 : Card gy true := ⟨Group224.side17401,Group224.side17401_sound⟩
def t17402 : Card gy true := ⟨Group224.side17402,Group224.side17402_sound⟩
def t14985 : Card gx false := ⟨Group194.side14985,Group194.side14985_sound⟩
def t14986 : Card gx false := ⟨Group194.side14986,Group194.side14986_sound⟩
def t14963 : Card gx false := ⟨Group194.side14963,Group194.side14963_sound⟩
def t14964 : Card gx false := ⟨Group194.side14964,Group194.side14964_sound⟩
def t14991 : Card gx false := ⟨Group194.side14991,Group194.side14991_sound⟩
def t14992 : Card gx false := ⟨Group194.side14992,Group194.side14992_sound⟩
def t14987 : Card gx false := ⟨Group194.side14987,Group194.side14987_sound⟩
def t14988 : Card gx false := ⟨Group194.side14988,Group194.side14988_sound⟩
def t14927 : Card gx false := ⟨Group193.side14927,Group193.side14927_sound⟩
def t14928 : Card gx false := ⟨Group193.side14928,Group193.side14928_sound⟩
def t17419 : Card gy true := ⟨Group225.side17419,Group225.side17419_sound⟩
def t17420 : Card gy true := ⟨Group225.side17420,Group225.side17420_sound⟩
def t17421 : Card gy true := ⟨Group225.side17421,Group225.side17421_sound⟩
def t17422 : Card gy true := ⟨Group225.side17422,Group225.side17422_sound⟩
def t14993 : Card gx false := ⟨Group194.side14993,Group194.side14993_sound⟩
def t14994 : Card gx false := ⟨Group194.side14994,Group194.side14994_sound⟩
def t14936 : Card gx false := ⟨Group193.side14936,Group193.side14936_sound⟩
def t14937 : Card gx false := ⟨Group193.side14937,Group193.side14937_sound⟩
def t14938 : Card gx false := ⟨Group193.side14938,Group193.side14938_sound⟩
def t14939 : Card gx false := ⟨Group193.side14939,Group193.side14939_sound⟩
def t14940 : Card gx false := ⟨Group193.side14940,Group193.side14940_sound⟩
def t14941 : Card gx false := ⟨Group193.side14941,Group193.side14941_sound⟩
def t15001 : Card gx false := ⟨Group195.side15001,Group195.side15001_sound⟩
def t15002 : Card gx false := ⟨Group195.side15002,Group195.side15002_sound⟩
def t15003 : Card gx false := ⟨Group195.side15003,Group195.side15003_sound⟩
def t15004 : Card gx false := ⟨Group195.side15004,Group195.side15004_sound⟩
def t14921 : Card gx false := ⟨Group193.side14921,Group193.side14921_sound⟩
def t14922 : Card gx false := ⟨Group193.side14922,Group193.side14922_sound⟩
def t14923 : Card gx false := ⟨Group193.side14923,Group193.side14923_sound⟩
def t14924 : Card gx false := ⟨Group193.side14924,Group193.side14924_sound⟩
def t17423 : Card gy true := ⟨Group225.side17423,Group225.side17423_sound⟩
def t15008 : Card gx false := ⟨Group195.side15008,Group195.side15008_sound⟩
def t15009 : Card gx false := ⟨Group195.side15009,Group195.side15009_sound⟩
def t20903 : Card gy true := ⟨Group273.side20903,Group273.side20903_sound⟩
def t20904 : Card gy true := ⟨Group273.side20904,Group273.side20904_sound⟩
def t15022 : Card gx false := ⟨Group195.side15022,Group195.side15022_sound⟩
def t15023 : Card gx false := ⟨Group195.side15023,Group195.side15023_sound⟩
def t15012 : Card gx false := ⟨Group195.side15012,Group195.side15012_sound⟩
def t15013 : Card gx false := ⟨Group195.side15013,Group195.side15013_sound⟩
def t15032 : Card gx false := ⟨Group195.side15032,Group195.side15032_sound⟩
def t15035 : Card gx false := ⟨Group195.side15035,Group195.side15035_sound⟩
def t15036 : Card gx false := ⟨Group195.side15036,Group195.side15036_sound⟩
def t15039 : Card gx false := ⟨Group195.side15039,Group195.side15039_sound⟩
def t15046 : Card gx false := ⟨Group196.side15046,Group196.side15046_sound⟩
def t15047 : Card gx false := ⟨Group196.side15047,Group196.side15047_sound⟩
def t15048 : Card gx false := ⟨Group196.side15048,Group196.side15048_sound⟩
def t15049 : Card gx false := ⟨Group196.side15049,Group196.side15049_sound⟩
def t15054 : Card gx false := ⟨Group196.side15054,Group196.side15054_sound⟩
def t15055 : Card gx false := ⟨Group196.side15055,Group196.side15055_sound⟩
def t15056 : Card gx false := ⟨Group196.side15056,Group196.side15056_sound⟩
def t15057 : Card gx false := ⟨Group196.side15057,Group196.side15057_sound⟩
def t15070 : Card gx false := ⟨Group196.side15070,Group196.side15070_sound⟩
def t20905 : Card gx false := ⟨Group273.side20905,Group273.side20905_sound⟩
def t15073 : Card gx false := ⟨Group196.side15073,Group196.side15073_sound⟩
def t15074 : Card gx false := ⟨Group196.side15074,Group196.side15074_sound⟩
def t15071 : Card gx false := ⟨Group196.side15071,Group196.side15071_sound⟩
def t15072 : Card gx false := ⟨Group196.side15072,Group196.side15072_sound⟩
def t15075 : Card gx false := ⟨Group196.side15075,Group196.side15075_sound⟩
def t15076 : Card gx false := ⟨Group196.side15076,Group196.side15076_sound⟩
def t15077 : Card gx false := ⟨Group196.side15077,Group196.side15077_sound⟩
def t15078 : Card gx false := ⟨Group196.side15078,Group196.side15078_sound⟩
def t15434 : Card gx false := ⟨Group201.side15434,Group201.side15434_sound⟩
def t15079 : Card gx false := ⟨Group196.side15079,Group196.side15079_sound⟩
def t15080 : Card gx false := ⟨Group196.side15080,Group196.side15080_sound⟩
def t15081 : Card gx false := ⟨Group196.side15081,Group196.side15081_sound⟩
def t15084 : Card gx false := ⟨Group196.side15084,Group196.side15084_sound⟩
def t15082 : Card gx false := ⟨Group196.side15082,Group196.side15082_sound⟩
def t15083 : Card gx false := ⟨Group196.side15083,Group196.side15083_sound⟩
def t15085 : Card gx false := ⟨Group196.side15085,Group196.side15085_sound⟩
def t15086 : Card gx false := ⟨Group196.side15086,Group196.side15086_sound⟩
def t15087 : Card gx false := ⟨Group196.side15087,Group196.side15087_sound⟩
def t15088 : Card gx false := ⟨Group196.side15088,Group196.side15088_sound⟩
def t15091 : Card gx false := ⟨Group196.side15091,Group196.side15091_sound⟩
def t15092 : Card gx false := ⟨Group196.side15092,Group196.side15092_sound⟩
def t15089 : Card gx false := ⟨Group196.side15089,Group196.side15089_sound⟩
def t15090 : Card gx false := ⟨Group196.side15090,Group196.side15090_sound⟩
def t15095 : Card gx false := ⟨Group196.side15095,Group196.side15095_sound⟩
def t15096 : Card gx false := ⟨Group196.side15096,Group196.side15096_sound⟩
def t15097 : Card gx false := ⟨Group196.side15097,Group196.side15097_sound⟩
def t15098 : Card gx false := ⟨Group196.side15098,Group196.side15098_sound⟩
def t15099 : Card gx false := ⟨Group196.side15099,Group196.side15099_sound⟩
def t15100 : Card gx false := ⟨Group196.side15100,Group196.side15100_sound⟩
def t15101 : Card gx false := ⟨Group196.side15101,Group196.side15101_sound⟩
def t15102 : Card gx false := ⟨Group196.side15102,Group196.side15102_sound⟩
def t15103 : Card gx false := ⟨Group196.side15103,Group196.side15103_sound⟩
def t15104 : Card gx false := ⟨Group197.side15104,Group197.side15104_sound⟩
def t15105 : Card gx false := ⟨Group197.side15105,Group197.side15105_sound⟩
def t15106 : Card gx false := ⟨Group197.side15106,Group197.side15106_sound⟩
def t15107 : Card gx false := ⟨Group197.side15107,Group197.side15107_sound⟩
def t15108 : Card gx false := ⟨Group197.side15108,Group197.side15108_sound⟩
def t15109 : Card gx false := ⟨Group197.side15109,Group197.side15109_sound⟩
def t15110 : Card gx false := ⟨Group197.side15110,Group197.side15110_sound⟩
def t15457 : Card gx false := ⟨Group201.side15457,Group201.side15457_sound⟩
def t15113 : Card gx false := ⟨Group197.side15113,Group197.side15113_sound⟩
def t15139 : Card gx false := ⟨Group197.side15139,Group197.side15139_sound⟩
def t15458 : Card gx false := ⟨Group201.side15458,Group201.side15458_sound⟩
def t15119 : Card gx false := ⟨Group197.side15119,Group197.side15119_sound⟩
def t15117 : Card gx false := ⟨Group197.side15117,Group197.side15117_sound⟩
def t15120 : Card gx false := ⟨Group197.side15120,Group197.side15120_sound⟩
def t15118 : Card gx false := ⟨Group197.side15118,Group197.side15118_sound⟩
def t15125 : Card gx false := ⟨Group197.side15125,Group197.side15125_sound⟩
def t15127 : Card gx false := ⟨Group197.side15127,Group197.side15127_sound⟩
def t15459 : Card gx false := ⟨Group201.side15459,Group201.side15459_sound⟩
def t17481 : Card gy true := ⟨Group226.side17481,Group226.side17481_sound⟩
def t17482 : Card gy true := ⟨Group226.side17482,Group226.side17482_sound⟩
def t17364 : Card gy true := ⟨Group224.side17364,Group224.side17364_sound⟩
def t20906 : Card gx false := ⟨Group273.side20906,Group273.side20906_sound⟩
def t20907 : Card gx false := ⟨Group273.side20907,Group273.side20907_sound⟩
def t15131 : Card gx false := ⟨Group197.side15131,Group197.side15131_sound⟩
def t15132 : Card gx false := ⟨Group197.side15132,Group197.side15132_sound⟩
def t15133 : Card gx false := ⟨Group197.side15133,Group197.side15133_sound⟩
def t15136 : Card gx false := ⟨Group197.side15136,Group197.side15136_sound⟩
def t17375 : Card gy true := ⟨Group224.side17375,Group224.side17375_sound⟩
def t17376 : Card gy true := ⟨Group224.side17376,Group224.side17376_sound⟩
def t15485 : Card gx false := ⟨Group202.side15485,Group202.side15485_sound⟩
def t15140 : Card gx false := ⟨Group197.side15140,Group197.side15140_sound⟩
def t15141 : Card gx false := ⟨Group197.side15141,Group197.side15141_sound⟩
def t15462 : Card gx false := ⟨Group201.side15462,Group201.side15462_sound⟩
def t15486 : Card gx false := ⟨Group202.side15486,Group202.side15486_sound⟩
def t15487 : Card gx false := ⟨Group202.side15487,Group202.side15487_sound⟩
def t15463 : Card gx false := ⟨Group201.side15463,Group201.side15463_sound⟩
def t15146 : Card gx false := ⟨Group197.side15146,Group197.side15146_sound⟩
def t15147 : Card gx false := ⟨Group197.side15147,Group197.side15147_sound⟩
def t15148 : Card gx false := ⟨Group197.side15148,Group197.side15148_sound⟩
def t15149 : Card gx false := ⟨Group197.side15149,Group197.side15149_sound⟩
def t17363 : Card gy true := ⟨Group224.side17363,Group224.side17363_sound⟩
def t15154 : Card gx false := ⟨Group197.side15154,Group197.side15154_sound⟩
def t15155 : Card gx false := ⟨Group197.side15155,Group197.side15155_sound⟩
def t20908 : Card gx false := ⟨Group273.side20908,Group273.side20908_sound⟩
def t20909 : Card gx false := ⟨Group273.side20909,Group273.side20909_sound⟩
def t15464 : Card gx false := ⟨Group201.side15464,Group201.side15464_sound⟩
def t15152 : Card gx false := ⟨Group197.side15152,Group197.side15152_sound⟩
def t15153 : Card gx false := ⟨Group197.side15153,Group197.side15153_sound⟩
def t15158 : Card gx false := ⟨Group198.side15158,Group198.side15158_sound⟩
def t15161 : Card gx false := ⟨Group198.side15161,Group198.side15161_sound⟩
def t15182 : Card gx false := ⟨Group198.side15182,Group198.side15182_sound⟩
def t15183 : Card gx false := ⟨Group198.side15183,Group198.side15183_sound⟩
def t15170 : Card gx false := ⟨Group198.side15170,Group198.side15170_sound⟩
def t15184 : Card gx false := ⟨Group198.side15184,Group198.side15184_sound⟩
def t15175 : Card gx false := ⟨Group198.side15175,Group198.side15175_sound⟩
def t15185 : Card gx false := ⟨Group198.side15185,Group198.side15185_sound⟩
def t15466 : Card gx false := ⟨Group202.side15466,Group202.side15466_sound⟩
def t15166 : Card gx false := ⟨Group198.side15166,Group198.side15166_sound⟩
def t15167 : Card gx false := ⟨Group198.side15167,Group198.side15167_sound⟩
def t15168 : Card gx false := ⟨Group198.side15168,Group198.side15168_sound⟩
def t15169 : Card gx false := ⟨Group198.side15169,Group198.side15169_sound⟩
def t15469 : Card gx false := ⟨Group202.side15469,Group202.side15469_sound⟩
def t15470 : Card gx false := ⟨Group202.side15470,Group202.side15470_sound⟩
def t15188 : Card gx false := ⟨Group198.side15188,Group198.side15188_sound⟩
def t15240 : Card gx false := ⟨Group199.side15240,Group199.side15240_sound⟩
def t20910 : Card gx false := ⟨Group273.side20910,Group273.side20910_sound⟩
def t15156 : Card gx false := ⟨Group197.side15156,Group197.side15156_sound⟩
def t15157 : Card gx false := ⟨Group198.side15157,Group198.side15157_sound⟩
def t15201 : Card gx false := ⟨Group198.side15201,Group198.side15201_sound⟩
def t15232 : Card gx false := ⟨Group199.side15232,Group199.side15232_sound⟩
def t15114 : Card gx false := ⟨Group197.side15114,Group197.side15114_sound⟩
def t15115 : Card gx false := ⟨Group197.side15115,Group197.side15115_sound⟩
def t15122 : Card gx false := ⟨Group197.side15122,Group197.side15122_sound⟩
def t15124 : Card gx false := ⟨Group197.side15124,Group197.side15124_sound⟩
def t15202 : Card gx false := ⟨Group198.side15202,Group198.side15202_sound⟩
def t15203 : Card gx false := ⟨Group198.side15203,Group198.side15203_sound⟩
def t15204 : Card gx false := ⟨Group198.side15204,Group198.side15204_sound⟩
def t15205 : Card gx false := ⟨Group198.side15205,Group198.side15205_sound⟩
def t20911 : Card gx false := ⟨Group273.side20911,Group273.side20911_sound⟩
def t15241 : Card gx false := ⟨Group199.side15241,Group199.side15241_sound⟩
def t15488 : Card gx false := ⟨Group202.side15488,Group202.side15488_sound⟩
def t15239 : Card gx false := ⟨Group199.side15239,Group199.side15239_sound⟩
def t15150 : Card gx false := ⟨Group197.side15150,Group197.side15150_sound⟩
def t15151 : Card gx false := ⟨Group197.side15151,Group197.side15151_sound⟩
def t17617 : Card gy true := ⟨Group228.side17617,Group228.side17617_sound⟩
def t17618 : Card gy true := ⟨Group228.side17618,Group228.side17618_sound⟩
def t17621 : Card gy true := ⟨Group228.side17621,Group228.side17621_sound⟩
def t17622 : Card gy true := ⟨Group228.side17622,Group228.side17622_sound⟩
def t15473 : Card gx false := ⟨Group202.side15473,Group202.side15473_sound⟩
def t15244 : Card gx false := ⟨Group199.side15244,Group199.side15244_sound⟩
def t15245 : Card gx false := ⟨Group199.side15245,Group199.side15245_sound⟩
def t15248 : Card gx false := ⟨Group199.side15248,Group199.side15248_sound⟩
def t20912 : Card gx false := ⟨Group273.side20912,Group273.side20912_sound⟩
def t20913 : Card gx false := ⟨Group273.side20913,Group273.side20913_sound⟩
def t15251 : Card gx false := ⟨Group199.side15251,Group199.side15251_sound⟩
def t15252 : Card gx false := ⟨Group199.side15252,Group199.side15252_sound⟩
def t15253 : Card gx false := ⟨Group199.side15253,Group199.side15253_sound⟩
def t15263 : Card gx false := ⟨Group199.side15263,Group199.side15263_sound⟩
def t15255 : Card gx false := ⟨Group199.side15255,Group199.side15255_sound⟩
def t15249 : Card gx false := ⟨Group199.side15249,Group199.side15249_sound⟩
def t15491 : Card gx false := ⟨Group202.side15491,Group202.side15491_sound⟩
def t15250 : Card gx false := ⟨Group199.side15250,Group199.side15250_sound⟩
def t15258 : Card gx false := ⟨Group199.side15258,Group199.side15258_sound⟩
def t20914 : Card gx false := ⟨Group273.side20914,Group273.side20914_sound⟩
def t15261 : Card gx false := ⟨Group199.side15261,Group199.side15261_sound⟩
def t15262 : Card gx false := ⟨Group199.side15262,Group199.side15262_sound⟩
def t15254 : Card gx false := ⟨Group199.side15254,Group199.side15254_sound⟩
def t15246 : Card gx false := ⟨Group199.side15246,Group199.side15246_sound⟩
def t15492 : Card gx false := ⟨Group202.side15492,Group202.side15492_sound⟩
def t15259 : Card gx false := ⟨Group199.side15259,Group199.side15259_sound⟩
def t15260 : Card gx false := ⟨Group199.side15260,Group199.side15260_sound⟩
def t20915 : Card gx false := ⟨Group273.side20915,Group273.side20915_sound⟩
def t20916 : Card gx false := ⟨Group273.side20916,Group273.side20916_sound⟩
def t15267 : Card gx false := ⟨Group199.side15267,Group199.side15267_sound⟩
def t15268 : Card gx false := ⟨Group199.side15268,Group199.side15268_sound⟩
def t15269 : Card gx false := ⟨Group199.side15269,Group199.side15269_sound⟩
def t15272 : Card gx false := ⟨Group199.side15272,Group199.side15272_sound⟩
def t15481 : Card gx false := ⟨Group202.side15481,Group202.side15481_sound⟩
def t15281 : Card gx false := ⟨Group199.side15281,Group199.side15281_sound⟩
def t15277 : Card gx false := ⟨Group199.side15277,Group199.side15277_sound⟩
def t15282 : Card gx false := ⟨Group199.side15282,Group199.side15282_sound⟩
def t15280 : Card gx false := ⟨Group199.side15280,Group199.side15280_sound⟩
def t15483 : Card gx false := ⟨Group202.side15483,Group202.side15483_sound⟩
def t15285 : Card gx false := ⟨Group199.side15285,Group199.side15285_sound⟩
def t15302 : Card gx false := ⟨Group200.side15302,Group200.side15302_sound⟩
def t15480 : Card gx false := ⟨Group202.side15480,Group202.side15480_sound⟩
def t15311 : Card gx false := ⟨Group200.side15311,Group200.side15311_sound⟩
def t15303 : Card gx false := ⟨Group200.side15303,Group200.side15303_sound⟩
def t15304 : Card gx false := ⟨Group200.side15304,Group200.side15304_sound⟩
def t15305 : Card gx false := ⟨Group200.side15305,Group200.side15305_sound⟩
def t15306 : Card gx false := ⟨Group200.side15306,Group200.side15306_sound⟩
def t15493 : Card gx false := ⟨Group202.side15493,Group202.side15493_sound⟩
def t15310 : Card gx false := ⟨Group200.side15310,Group200.side15310_sound⟩
def t20917 : Card gx false := ⟨Group273.side20917,Group273.side20917_sound⟩
def t15307 : Card gx false := ⟨Group200.side15307,Group200.side15307_sound⟩
def t15308 : Card gx false := ⟨Group200.side15308,Group200.side15308_sound⟩
def t15309 : Card gx false := ⟨Group200.side15309,Group200.side15309_sound⟩
def t15494 : Card gx false := ⟨Group202.side15494,Group202.side15494_sound⟩
def t15312 : Card gx false := ⟨Group200.side15312,Group200.side15312_sound⟩
def t15315 : Card gx false := ⟨Group200.side15315,Group200.side15315_sound⟩
def t15316 : Card gx false := ⟨Group200.side15316,Group200.side15316_sound⟩
def t15317 : Card gx false := ⟨Group200.side15317,Group200.side15317_sound⟩
def t15318 : Card gx false := ⟨Group200.side15318,Group200.side15318_sound⟩
def t15319 : Card gx false := ⟨Group200.side15319,Group200.side15319_sound⟩
def t15320 : Card gx false := ⟨Group200.side15320,Group200.side15320_sound⟩
def t15321 : Card gx false := ⟨Group200.side15321,Group200.side15321_sound⟩
def t15322 : Card gx false := ⟨Group200.side15322,Group200.side15322_sound⟩
def t15323 : Card gx false := ⟨Group200.side15323,Group200.side15323_sound⟩
def t15324 : Card gx false := ⟨Group200.side15324,Group200.side15324_sound⟩
def t15325 : Card gx false := ⟨Group200.side15325,Group200.side15325_sound⟩
def t15326 : Card gx false := ⟨Group200.side15326,Group200.side15326_sound⟩
def t15327 : Card gx false := ⟨Group200.side15327,Group200.side15327_sound⟩
def t15328 : Card gx false := ⟨Group200.side15328,Group200.side15328_sound⟩
def t15329 : Card gx false := ⟨Group200.side15329,Group200.side15329_sound⟩
def t15330 : Card gx false := ⟨Group200.side15330,Group200.side15330_sound⟩
def t15331 : Card gx false := ⟨Group200.side15331,Group200.side15331_sound⟩
def t15332 : Card gx false := ⟨Group200.side15332,Group200.side15332_sound⟩
def t15333 : Card gx false := ⟨Group200.side15333,Group200.side15333_sound⟩
def t15334 : Card gx false := ⟨Group200.side15334,Group200.side15334_sound⟩
def t15335 : Card gx false := ⟨Group200.side15335,Group200.side15335_sound⟩
def t15336 : Card gx false := ⟨Group200.side15336,Group200.side15336_sound⟩
def t15337 : Card gx false := ⟨Group200.side15337,Group200.side15337_sound⟩
def t15338 : Card gx false := ⟨Group200.side15338,Group200.side15338_sound⟩
def t15339 : Card gx false := ⟨Group200.side15339,Group200.side15339_sound⟩
def t15340 : Card gx false := ⟨Group200.side15340,Group200.side15340_sound⟩
def t15341 : Card gx false := ⟨Group200.side15341,Group200.side15341_sound⟩
def t17727 : Card gy true := ⟨Group229.side17727,Group229.side17727_sound⟩
def t15345 : Card gx false := ⟨Group200.side15345,Group200.side15345_sound⟩
def t15346 : Card gx false := ⟨Group200.side15346,Group200.side15346_sound⟩
def t15343 : Card gx false := ⟨Group200.side15343,Group200.side15343_sound⟩
def t15344 : Card gx false := ⟨Group200.side15344,Group200.side15344_sound⟩
def t20918 : Card gx false := ⟨Group273.side20918,Group273.side20918_sound⟩
def t20919 : Card gx false := ⟨Group273.side20919,Group273.side20919_sound⟩
def t15347 : Card gx false := ⟨Group200.side15347,Group200.side15347_sound⟩
def t15348 : Card gx false := ⟨Group200.side15348,Group200.side15348_sound⟩
def t15353 : Card gx false := ⟨Group200.side15353,Group200.side15353_sound⟩
def t15354 : Card gx false := ⟨Group200.side15354,Group200.side15354_sound⟩
def t15349 : Card gx false := ⟨Group200.side15349,Group200.side15349_sound⟩
def t15350 : Card gx false := ⟨Group200.side15350,Group200.side15350_sound⟩
def t15355 : Card gx false := ⟨Group200.side15355,Group200.side15355_sound⟩
def t15356 : Card gx false := ⟨Group200.side15356,Group200.side15356_sound⟩
def t15357 : Card gx false := ⟨Group200.side15357,Group200.side15357_sound⟩
def t15358 : Card gx false := ⟨Group200.side15358,Group200.side15358_sound⟩
def t15359 : Card gx false := ⟨Group200.side15359,Group200.side15359_sound⟩
def t15360 : Card gx false := ⟨Group200.side15360,Group200.side15360_sound⟩
def t20920 : Card gx false := ⟨Group273.side20920,Group273.side20920_sound⟩
def t20921 : Card gx false := ⟨Group273.side20921,Group273.side20921_sound⟩
def t15351 : Card gx false := ⟨Group200.side15351,Group200.side15351_sound⟩
def t15352 : Card gx false := ⟨Group200.side15352,Group200.side15352_sound⟩
def t15361 : Card gx false := ⟨Group200.side15361,Group200.side15361_sound⟩
def t15362 : Card gx false := ⟨Group200.side15362,Group200.side15362_sound⟩
def t20922 : Card gx false := ⟨Group273.side20922,Group273.side20922_sound⟩
def t20923 : Card gx false := ⟨Group273.side20923,Group273.side20923_sound⟩
def t15363 : Card gx false := ⟨Group200.side15363,Group200.side15363_sound⟩
def t15364 : Card gx false := ⟨Group200.side15364,Group200.side15364_sound⟩
def t15365 : Card gx false := ⟨Group200.side15365,Group200.side15365_sound⟩
def t15366 : Card gx false := ⟨Group200.side15366,Group200.side15366_sound⟩
def t20924 : Card gx false := ⟨Group273.side20924,Group273.side20924_sound⟩
def t20925 : Card gx false := ⟨Group273.side20925,Group273.side20925_sound⟩
def t20926 : Card gx false := ⟨Group273.side20926,Group273.side20926_sound⟩
def t20927 : Card gx false := ⟨Group273.side20927,Group273.side20927_sound⟩
def t20928 : Card gx false := ⟨Group273.side20928,Group273.side20928_sound⟩
def t20929 : Card gx false := ⟨Group273.side20929,Group273.side20929_sound⟩
def t17780 : Card gy true := ⟨Group229.side17780,Group229.side17780_sound⟩
def t17781 : Card gy true := ⟨Group229.side17781,Group229.side17781_sound⟩
def t20930 : Card gx false := ⟨Group273.side20930,Group273.side20930_sound⟩
def t20931 : Card gx false := ⟨Group273.side20931,Group273.side20931_sound⟩
def t20932 : Card gx false := ⟨Group273.side20932,Group273.side20932_sound⟩
def t20933 : Card gx false := ⟨Group273.side20933,Group273.side20933_sound⟩
def t20934 : Card gx false := ⟨Group273.side20934,Group273.side20934_sound⟩
def t20935 : Card gx false := ⟨Group273.side20935,Group273.side20935_sound⟩
def t20936 : Card gx false := ⟨Group273.side20936,Group273.side20936_sound⟩
def t20937 : Card gx false := ⟨Group273.side20937,Group273.side20937_sound⟩
def t20938 : Card gx false := ⟨Group273.side20938,Group273.side20938_sound⟩
def t20939 : Card gx false := ⟨Group273.side20939,Group273.side20939_sound⟩
def t20940 : Card gx false := ⟨Group273.side20940,Group273.side20940_sound⟩
def t20941 : Card gx false := ⟨Group273.side20941,Group273.side20941_sound⟩
def t20942 : Card gx false := ⟨Group273.side20942,Group273.side20942_sound⟩
def t20943 : Card gx false := ⟨Group273.side20943,Group273.side20943_sound⟩
def t20944 : Card gx false := ⟨Group273.side20944,Group273.side20944_sound⟩
def t20945 : Card gx false := ⟨Group273.side20945,Group273.side20945_sound⟩
def t20946 : Card gx false := ⟨Group273.side20946,Group273.side20946_sound⟩
def t20947 : Card gx false := ⟨Group273.side20947,Group273.side20947_sound⟩
def t20948 : Card gx false := ⟨Group273.side20948,Group273.side20948_sound⟩
def t17225 : Card gy true := ⟨Group222.side17225,Group222.side17225_sound⟩
def t17226 : Card gy true := ⟨Group222.side17226,Group222.side17226_sound⟩
def t17784 : Card gy true := ⟨Group229.side17784,Group229.side17784_sound⟩
def t17785 : Card gy true := ⟨Group229.side17785,Group229.side17785_sound⟩
def t20949 : Card gx false := ⟨Group273.side20949,Group273.side20949_sound⟩
def t20950 : Card gx false := ⟨Group273.side20950,Group273.side20950_sound⟩
def t20951 : Card gx false := ⟨Group273.side20951,Group273.side20951_sound⟩
def t20952 : Card gx false := ⟨Group273.side20952,Group273.side20952_sound⟩
def t20953 : Card gx false := ⟨Group273.side20953,Group273.side20953_sound⟩
def t20954 : Card gx false := ⟨Group273.side20954,Group273.side20954_sound⟩
def t20955 : Card gx false := ⟨Group273.side20955,Group273.side20955_sound⟩
def t20956 : Card gx false := ⟨Group273.side20956,Group273.side20956_sound⟩
def t20957 : Card gx false := ⟨Group273.side20957,Group273.side20957_sound⟩
def t20958 : Card gx false := ⟨Group273.side20958,Group273.side20958_sound⟩
def t20959 : Card gx false := ⟨Group273.side20959,Group273.side20959_sound⟩
def t20960 : Card gx false := ⟨Group273.side20960,Group273.side20960_sound⟩
def t17782 : Card gy true := ⟨Group229.side17782,Group229.side17782_sound⟩
def t17783 : Card gy true := ⟨Group229.side17783,Group229.side17783_sound⟩
def t20961 : Card gx false := ⟨Group273.side20961,Group273.side20961_sound⟩
def t20962 : Card gx false := ⟨Group273.side20962,Group273.side20962_sound⟩
def t20963 : Card gx false := ⟨Group273.side20963,Group273.side20963_sound⟩
def t20964 : Card gx false := ⟨Group273.side20964,Group273.side20964_sound⟩
def t20965 : Card gx false := ⟨Group273.side20965,Group273.side20965_sound⟩
def t20966 : Card gx false := ⟨Group273.side20966,Group273.side20966_sound⟩
def t17885 : Card gy true := ⟨Group231.side17885,Group231.side17885_sound⟩
def t17886 : Card gy true := ⟨Group231.side17886,Group231.side17886_sound⟩
def t20967 : Card gx false := ⟨Group273.side20967,Group273.side20967_sound⟩
def t20968 : Card gx false := ⟨Group273.side20968,Group273.side20968_sound⟩
def t20969 : Card gx false := ⟨Group273.side20969,Group273.side20969_sound⟩
def t20970 : Card gx false := ⟨Group273.side20970,Group273.side20970_sound⟩
def t20971 : Card gx false := ⟨Group273.side20971,Group273.side20971_sound⟩
def t20972 : Card gx false := ⟨Group273.side20972,Group273.side20972_sound⟩
def t20973 : Card gx false := ⟨Group273.side20973,Group273.side20973_sound⟩
def t20974 : Card gx false := ⟨Group273.side20974,Group273.side20974_sound⟩
def t15367 : Card gx false := ⟨Group200.side15367,Group200.side15367_sound⟩
def t17800 : Card gy true := ⟨Group230.side17800,Group230.side17800_sound⟩
def t17801 : Card gy true := ⟨Group230.side17801,Group230.side17801_sound⟩
def t17802 : Card gy true := ⟨Group230.side17802,Group230.side17802_sound⟩
def t15371 : Card gx false := ⟨Group200.side15371,Group200.side15371_sound⟩
def t20975 : Card gx false := ⟨Group273.side20975,Group273.side20975_sound⟩
def t20976 : Card gx false := ⟨Group273.side20976,Group273.side20976_sound⟩
def t15372 : Card gx false := ⟨Group200.side15372,Group200.side15372_sound⟩
def t20977 : Card gx false := ⟨Group273.side20977,Group273.side20977_sound⟩
def t20978 : Card gx false := ⟨Group273.side20978,Group273.side20978_sound⟩
def t17807 : Card gy true := ⟨Group230.side17807,Group230.side17807_sound⟩
def t20979 : Card gx false := ⟨Group273.side20979,Group273.side20979_sound⟩
def t20980 : Card gx false := ⟨Group273.side20980,Group273.side20980_sound⟩
def t20981 : Card gx false := ⟨Group273.side20981,Group273.side20981_sound⟩
def t20982 : Card gx false := ⟨Group273.side20982,Group273.side20982_sound⟩
def t20983 : Card gx false := ⟨Group273.side20983,Group273.side20983_sound⟩
def t20984 : Card gx false := ⟨Group273.side20984,Group273.side20984_sound⟩
def t20985 : Card gx false := ⟨Group273.side20985,Group273.side20985_sound⟩
def t20986 : Card gx false := ⟨Group273.side20986,Group273.side20986_sound⟩
def t20987 : Card gx false := ⟨Group273.side20987,Group273.side20987_sound⟩
def t20988 : Card gx false := ⟨Group273.side20988,Group273.side20988_sound⟩
def t17812 : Card gy true := ⟨Group230.side17812,Group230.side17812_sound⟩
def t15383 : Card gx false := ⟨Group200.side15383,Group200.side15383_sound⟩
def t15384 : Card gx false := ⟨Group200.side15384,Group200.side15384_sound⟩
def t17147 : Card gy true := ⟨Group221.side17147,Group221.side17147_sound⟩
def t17135 : Card gy true := ⟨Group221.side17135,Group221.side17135_sound⟩
def t15385 : Card gx false := ⟨Group200.side15385,Group200.side15385_sound⟩
def t15386 : Card gx false := ⟨Group200.side15386,Group200.side15386_sound⟩
def t17155 : Card gy true := ⟨Group221.side17155,Group221.side17155_sound⟩
def t17156 : Card gy true := ⟨Group221.side17156,Group221.side17156_sound⟩
def t15391 : Card gx false := ⟨Group200.side15391,Group200.side15391_sound⟩
def t15392 : Card gx false := ⟨Group200.side15392,Group200.side15392_sound⟩
def t15393 : Card gx false := ⟨Group200.side15393,Group200.side15393_sound⟩
def t15394 : Card gx false := ⟨Group200.side15394,Group200.side15394_sound⟩
def t15379 : Card gx false := ⟨Group200.side15379,Group200.side15379_sound⟩
def t15380 : Card gx false := ⟨Group200.side15380,Group200.side15380_sound⟩
def t15381 : Card gx false := ⟨Group200.side15381,Group200.side15381_sound⟩
def t15382 : Card gx false := ⟨Group200.side15382,Group200.side15382_sound⟩
def t17833 : Card gy true := ⟨Group230.side17833,Group230.side17833_sound⟩
def t17834 : Card gy true := ⟨Group230.side17834,Group230.side17834_sound⟩
def t20989 : Card gx false := ⟨Group273.side20989,Group273.side20989_sound⟩
def t20990 : Card gx false := ⟨Group273.side20990,Group273.side20990_sound⟩
def t20991 : Card gx false := ⟨Group273.side20991,Group273.side20991_sound⟩
def t20992 : Card gx false := ⟨Group273.side20992,Group273.side20992_sound⟩
def t17750 : Card gy true := ⟨Group229.side17750,Group229.side17750_sound⟩
def t17751 : Card gy true := ⟨Group229.side17751,Group229.side17751_sound⟩
def t20993 : Card gx false := ⟨Group273.side20993,Group273.side20993_sound⟩
def t20994 : Card gx false := ⟨Group273.side20994,Group273.side20994_sound⟩
def t20995 : Card gx false := ⟨Group274.side20995,Group274.side20995_sound⟩
def t20996 : Card gx false := ⟨Group274.side20996,Group274.side20996_sound⟩
def t20997 : Card gx false := ⟨Group274.side20997,Group274.side20997_sound⟩
def t20998 : Card gx false := ⟨Group274.side20998,Group274.side20998_sound⟩
def t20999 : Card gx false := ⟨Group274.side20999,Group274.side20999_sound⟩
def t21000 : Card gx false := ⟨Group274.side21000,Group274.side21000_sound⟩
def t15389 : Card gx false := ⟨Group200.side15389,Group200.side15389_sound⟩
def t15390 : Card gx false := ⟨Group200.side15390,Group200.side15390_sound⟩
def t15387 : Card gx false := ⟨Group200.side15387,Group200.side15387_sound⟩
def t15388 : Card gx false := ⟨Group200.side15388,Group200.side15388_sound⟩
def t21001 : Card gx false := ⟨Group274.side21001,Group274.side21001_sound⟩
def t21002 : Card gx false := ⟨Group274.side21002,Group274.side21002_sound⟩
def t21003 : Card gx false := ⟨Group274.side21003,Group274.side21003_sound⟩
def t21004 : Card gx false := ⟨Group274.side21004,Group274.side21004_sound⟩
def t21005 : Card gx false := ⟨Group274.side21005,Group274.side21005_sound⟩
def t21006 : Card gx false := ⟨Group274.side21006,Group274.side21006_sound⟩
def t21007 : Card gx false := ⟨Group274.side21007,Group274.side21007_sound⟩
def t21008 : Card gx false := ⟨Group274.side21008,Group274.side21008_sound⟩
def t21009 : Card gx false := ⟨Group274.side21009,Group274.side21009_sound⟩
def t21010 : Card gx false := ⟨Group274.side21010,Group274.side21010_sound⟩
def t21011 : Card gx false := ⟨Group274.side21011,Group274.side21011_sound⟩
def t21012 : Card gx false := ⟨Group274.side21012,Group274.side21012_sound⟩
def t21013 : Card gx false := ⟨Group274.side21013,Group274.side21013_sound⟩
def t21014 : Card gx false := ⟨Group274.side21014,Group274.side21014_sound⟩
def t21015 : Card gx false := ⟨Group274.side21015,Group274.side21015_sound⟩
def t21016 : Card gx false := ⟨Group274.side21016,Group274.side21016_sound⟩
def t21017 : Card gx false := ⟨Group274.side21017,Group274.side21017_sound⟩
def t21018 : Card gx false := ⟨Group274.side21018,Group274.side21018_sound⟩
def t21019 : Card gx false := ⟨Group274.side21019,Group274.side21019_sound⟩
def t21020 : Card gx false := ⟨Group274.side21020,Group274.side21020_sound⟩
def t21021 : Card gx false := ⟨Group274.side21021,Group274.side21021_sound⟩
def t21022 : Card gx false := ⟨Group274.side21022,Group274.side21022_sound⟩
def t21023 : Card gx false := ⟨Group274.side21023,Group274.side21023_sound⟩
def t21024 : Card gx false := ⟨Group274.side21024,Group274.side21024_sound⟩
def t21025 : Card gx false := ⟨Group274.side21025,Group274.side21025_sound⟩
def t21026 : Card gx false := ⟨Group274.side21026,Group274.side21026_sound⟩
def t21027 : Card gx false := ⟨Group274.side21027,Group274.side21027_sound⟩
def t21028 : Card gx false := ⟨Group274.side21028,Group274.side21028_sound⟩
def t21029 : Card gx false := ⟨Group274.side21029,Group274.side21029_sound⟩
def t21030 : Card gx false := ⟨Group274.side21030,Group274.side21030_sound⟩
def t21031 : Card gx false := ⟨Group274.side21031,Group274.side21031_sound⟩
def t21032 : Card gx false := ⟨Group274.side21032,Group274.side21032_sound⟩
def t21033 : Card gx false := ⟨Group274.side21033,Group274.side21033_sound⟩
def t21034 : Card gx false := ⟨Group274.side21034,Group274.side21034_sound⟩
def t21035 : Card gx false := ⟨Group274.side21035,Group274.side21035_sound⟩
def t21036 : Card gx false := ⟨Group274.side21036,Group274.side21036_sound⟩
def t21037 : Card gx false := ⟨Group274.side21037,Group274.side21037_sound⟩
def t21038 : Card gx false := ⟨Group274.side21038,Group274.side21038_sound⟩
def t21039 : Card gx false := ⟨Group274.side21039,Group274.side21039_sound⟩
def t21040 : Card gx false := ⟨Group274.side21040,Group274.side21040_sound⟩
def t21041 : Card gx false := ⟨Group274.side21041,Group274.side21041_sound⟩
def t21042 : Card gx false := ⟨Group274.side21042,Group274.side21042_sound⟩
def t21043 : Card gx false := ⟨Group274.side21043,Group274.side21043_sound⟩
def t21044 : Card gx false := ⟨Group274.side21044,Group274.side21044_sound⟩
def t21045 : Card gx false := ⟨Group274.side21045,Group274.side21045_sound⟩
def t21046 : Card gx false := ⟨Group274.side21046,Group274.side21046_sound⟩
def t21047 : Card gx false := ⟨Group274.side21047,Group274.side21047_sound⟩
def t21048 : Card gx false := ⟨Group274.side21048,Group274.side21048_sound⟩
def t21049 : Card gx false := ⟨Group274.side21049,Group274.side21049_sound⟩
def t21050 : Card gx false := ⟨Group274.side21050,Group274.side21050_sound⟩
def t21051 : Card gx false := ⟨Group274.side21051,Group274.side21051_sound⟩
def t21052 : Card gx false := ⟨Group274.side21052,Group274.side21052_sound⟩
def t21053 : Card gx false := ⟨Group274.side21053,Group274.side21053_sound⟩
def t21054 : Card gx false := ⟨Group274.side21054,Group274.side21054_sound⟩
def t21055 : Card gx false := ⟨Group274.side21055,Group274.side21055_sound⟩
def t21056 : Card gx false := ⟨Group274.side21056,Group274.side21056_sound⟩
def t21057 : Card gx false := ⟨Group274.side21057,Group274.side21057_sound⟩
def t21058 : Card gx false := ⟨Group274.side21058,Group274.side21058_sound⟩
def t21059 : Card gx false := ⟨Group274.side21059,Group274.side21059_sound⟩
def t21060 : Card gx false := ⟨Group274.side21060,Group274.side21060_sound⟩
def t21061 : Card gx false := ⟨Group274.side21061,Group274.side21061_sound⟩
def t21062 : Card gx false := ⟨Group274.side21062,Group274.side21062_sound⟩
def t21063 : Card gx false := ⟨Group274.side21063,Group274.side21063_sound⟩
def t21064 : Card gx false := ⟨Group275.side21064,Group275.side21064_sound⟩
def t21065 : Card gx false := ⟨Group275.side21065,Group275.side21065_sound⟩
def t21066 : Card gx false := ⟨Group275.side21066,Group275.side21066_sound⟩
def t21067 : Card gx false := ⟨Group275.side21067,Group275.side21067_sound⟩
def t21068 : Card gx false := ⟨Group275.side21068,Group275.side21068_sound⟩
def t21069 : Card gx false := ⟨Group275.side21069,Group275.side21069_sound⟩
def t21070 : Card gx false := ⟨Group275.side21070,Group275.side21070_sound⟩
def t21071 : Card gx false := ⟨Group275.side21071,Group275.side21071_sound⟩
def t21072 : Card gx false := ⟨Group275.side21072,Group275.side21072_sound⟩
def t21073 : Card gx false := ⟨Group275.side21073,Group275.side21073_sound⟩
def t21074 : Card gx false := ⟨Group275.side21074,Group275.side21074_sound⟩
def t21075 : Card gx false := ⟨Group275.side21075,Group275.side21075_sound⟩
def t21076 : Card gx false := ⟨Group275.side21076,Group275.side21076_sound⟩
def t21077 : Card gx false := ⟨Group275.side21077,Group275.side21077_sound⟩
def t21078 : Card gx false := ⟨Group275.side21078,Group275.side21078_sound⟩
def t21079 : Card gx false := ⟨Group275.side21079,Group275.side21079_sound⟩
def t21080 : Card gx false := ⟨Group275.side21080,Group275.side21080_sound⟩
def t21081 : Card gx false := ⟨Group275.side21081,Group275.side21081_sound⟩
def t21082 : Card gx false := ⟨Group275.side21082,Group275.side21082_sound⟩
def t21083 : Card gx false := ⟨Group275.side21083,Group275.side21083_sound⟩
def t21084 : Card gx false := ⟨Group275.side21084,Group275.side21084_sound⟩
def t21085 : Card gx false := ⟨Group275.side21085,Group275.side21085_sound⟩
def t21086 : Card gx false := ⟨Group275.side21086,Group275.side21086_sound⟩
def t21087 : Card gx false := ⟨Group275.side21087,Group275.side21087_sound⟩
def t21088 : Card gx false := ⟨Group275.side21088,Group275.side21088_sound⟩
def t21089 : Card gx false := ⟨Group275.side21089,Group275.side21089_sound⟩
def t21090 : Card gx false := ⟨Group275.side21090,Group275.side21090_sound⟩
def t21091 : Card gx false := ⟨Group275.side21091,Group275.side21091_sound⟩
def t21092 : Card gx false := ⟨Group275.side21092,Group275.side21092_sound⟩
def t21093 : Card gx false := ⟨Group275.side21093,Group275.side21093_sound⟩
def t21094 : Card gx false := ⟨Group275.side21094,Group275.side21094_sound⟩
def t21095 : Card gx false := ⟨Group275.side21095,Group275.side21095_sound⟩
def t21096 : Card gx false := ⟨Group275.side21096,Group275.side21096_sound⟩
def t21097 : Card gx false := ⟨Group275.side21097,Group275.side21097_sound⟩
def t21098 : Card gx false := ⟨Group275.side21098,Group275.side21098_sound⟩
def t21099 : Card gx false := ⟨Group275.side21099,Group275.side21099_sound⟩
def t21100 : Card gx false := ⟨Group275.side21100,Group275.side21100_sound⟩
def t21101 : Card gx false := ⟨Group275.side21101,Group275.side21101_sound⟩
def t21102 : Card gx false := ⟨Group275.side21102,Group275.side21102_sound⟩
def t21103 : Card gx false := ⟨Group275.side21103,Group275.side21103_sound⟩
def t21104 : Card gx false := ⟨Group275.side21104,Group275.side21104_sound⟩
def t21105 : Card gx false := ⟨Group275.side21105,Group275.side21105_sound⟩
def t21106 : Card gx false := ⟨Group275.side21106,Group275.side21106_sound⟩
def t21107 : Card gx false := ⟨Group275.side21107,Group275.side21107_sound⟩
def t21108 : Card gx false := ⟨Group275.side21108,Group275.side21108_sound⟩
def t21109 : Card gx false := ⟨Group275.side21109,Group275.side21109_sound⟩
def t21110 : Card gx false := ⟨Group275.side21110,Group275.side21110_sound⟩
def t21111 : Card gx false := ⟨Group275.side21111,Group275.side21111_sound⟩
def t21112 : Card gx false := ⟨Group275.side21112,Group275.side21112_sound⟩
def t21113 : Card gx false := ⟨Group275.side21113,Group275.side21113_sound⟩
def t15395 : Card gx false := ⟨Group200.side15395,Group200.side15395_sound⟩
def t15396 : Card gx false := ⟨Group200.side15396,Group200.side15396_sound⟩
def t21114 : Card gx false := ⟨Group275.side21114,Group275.side21114_sound⟩
def t21115 : Card gx false := ⟨Group275.side21115,Group275.side21115_sound⟩
def t21116 : Card gx false := ⟨Group275.side21116,Group275.side21116_sound⟩
def t21117 : Card gx false := ⟨Group275.side21117,Group275.side21117_sound⟩
def t21118 : Card gx false := ⟨Group275.side21118,Group275.side21118_sound⟩
def t21119 : Card gx false := ⟨Group275.side21119,Group275.side21119_sound⟩
def t21120 : Card gx false := ⟨Group275.side21120,Group275.side21120_sound⟩
def t21121 : Card gx false := ⟨Group275.side21121,Group275.side21121_sound⟩
def t21122 : Card gx false := ⟨Group275.side21122,Group275.side21122_sound⟩
def t21123 : Card gx false := ⟨Group275.side21123,Group275.side21123_sound⟩
def t15397 : Card gx false := ⟨Group200.side15397,Group200.side15397_sound⟩
def t15398 : Card gx false := ⟨Group200.side15398,Group200.side15398_sound⟩
def t14837 : Card gx false := ⟨Group192.side14837,Group192.side14837_sound⟩
def t14838 : Card gx false := ⟨Group192.side14838,Group192.side14838_sound⟩
def t15399 : Card gx false := ⟨Group200.side15399,Group200.side15399_sound⟩
def t15400 : Card gx false := ⟨Group200.side15400,Group200.side15400_sound⟩
def t17976 : Card gy true := ⟨Group233.side17976,Group233.side17976_sound⟩
def t17145 : Card gy true := ⟨Group221.side17145,Group221.side17145_sound⟩
def t17146 : Card gy true := ⟨Group221.side17146,Group221.side17146_sound⟩
def t17194 : Card gy true := ⟨Group222.side17194,Group222.side17194_sound⟩
def t17195 : Card gy true := ⟨Group222.side17195,Group222.side17195_sound⟩
def t15406 : Card gx false := ⟨Group201.side15406,Group201.side15406_sound⟩
def t15407 : Card gx false := ⟨Group201.side15407,Group201.side15407_sound⟩
def t17205 : Card gy true := ⟨Group222.side17205,Group222.side17205_sound⟩
def t17206 : Card gy true := ⟨Group222.side17206,Group222.side17206_sound⟩
def t21124 : Card gx false := ⟨Group275.side21124,Group275.side21124_sound⟩
def t21125 : Card gx false := ⟨Group275.side21125,Group275.side21125_sound⟩
def t17823 : Card gy true := ⟨Group230.side17823,Group230.side17823_sound⟩
def t17824 : Card gy true := ⟨Group230.side17824,Group230.side17824_sound⟩
def t15416 : Card gx false := ⟨Group201.side15416,Group201.side15416_sound⟩
def t15417 : Card gx false := ⟨Group201.side15417,Group201.side15417_sound⟩
def t21126 : Card gx false := ⟨Group275.side21126,Group275.side21126_sound⟩
def t21127 : Card gx false := ⟨Group275.side21127,Group275.side21127_sound⟩
def t15412 : Card gx false := ⟨Group201.side15412,Group201.side15412_sound⟩
def t15413 : Card gx false := ⟨Group201.side15413,Group201.side15413_sound⟩
def t21128 : Card gx false := ⟨Group275.side21128,Group275.side21128_sound⟩
def t21129 : Card gx false := ⟨Group275.side21129,Group275.side21129_sound⟩
def t21130 : Card gx false := ⟨Group275.side21130,Group275.side21130_sound⟩
def t21131 : Card gx false := ⟨Group275.side21131,Group275.side21131_sound⟩
def t15420 : Card gx false := ⟨Group201.side15420,Group201.side15420_sound⟩
def t21132 : Card gx false := ⟨Group275.side21132,Group275.side21132_sound⟩
def t21133 : Card gx false := ⟨Group275.side21133,Group275.side21133_sound⟩
def t21134 : Card gx false := ⟨Group275.side21134,Group275.side21134_sound⟩
def t21135 : Card gx false := ⟨Group275.side21135,Group275.side21135_sound⟩
def t21136 : Card gx false := ⟨Group275.side21136,Group275.side21136_sound⟩
def t21137 : Card gx false := ⟨Group275.side21137,Group275.side21137_sound⟩
def t15422 : Card gx false := ⟨Group201.side15422,Group201.side15422_sound⟩
def t21138 : Card gx false := ⟨Group275.side21138,Group275.side21138_sound⟩
def t15423 : Card gx false := ⟨Group201.side15423,Group201.side15423_sound⟩
def t18036 : Card gy true := ⟨Group234.side18036,Group234.side18036_sound⟩
def t18037 : Card gy true := ⟨Group234.side18037,Group234.side18037_sound⟩
def t18038 : Card gy true := ⟨Group234.side18038,Group234.side18038_sound⟩
def t18039 : Card gy true := ⟨Group234.side18039,Group234.side18039_sound⟩
def t21139 : Card gx false := ⟨Group276.side21139,Group276.side21139_sound⟩
def t21140 : Card gx false := ⟨Group276.side21140,Group276.side21140_sound⟩
def t21141 : Card gx false := ⟨Group276.side21141,Group276.side21141_sound⟩
def t21142 : Card gx false := ⟨Group276.side21142,Group276.side21142_sound⟩
def t21143 : Card gx false := ⟨Group276.side21143,Group276.side21143_sound⟩
def t21144 : Card gx false := ⟨Group276.side21144,Group276.side21144_sound⟩
def t21145 : Card gx false := ⟨Group276.side21145,Group276.side21145_sound⟩
def t21146 : Card gx false := ⟨Group276.side21146,Group276.side21146_sound⟩
def t21147 : Card gx false := ⟨Group276.side21147,Group276.side21147_sound⟩
def t21148 : Card gx false := ⟨Group276.side21148,Group276.side21148_sound⟩
def t14950 : Card gx false := ⟨Group194.side14950,Group194.side14950_sound⟩
def t14951 : Card gx false := ⟨Group194.side14951,Group194.side14951_sound⟩
def t15435 : Card gx false := ⟨Group201.side15435,Group201.side15435_sound⟩
def t15436 : Card gx false := ⟨Group201.side15436,Group201.side15436_sound⟩
def t21149 : Card gy true := ⟨Group276.side21149,Group276.side21149_sound⟩
def t21150 : Card gy true := ⟨Group276.side21150,Group276.side21150_sound⟩
def t15445 : Card gx false := ⟨Group201.side15445,Group201.side15445_sound⟩
def t15446 : Card gx false := ⟨Group201.side15446,Group201.side15446_sound⟩
def t15449 : Card gx false := ⟨Group201.side15449,Group201.side15449_sound⟩
def t15450 : Card gx false := ⟨Group201.side15450,Group201.side15450_sound⟩
def t17202 : Card gy true := ⟨Group222.side17202,Group222.side17202_sound⟩
def t17203 : Card gy true := ⟨Group222.side17203,Group222.side17203_sound⟩
def t15453 : Card gx false := ⟨Group201.side15453,Group201.side15453_sound⟩
def t15454 : Card gx false := ⟨Group201.side15454,Group201.side15454_sound⟩
def t17825 : Card gy true := ⟨Group230.side17825,Group230.side17825_sound⟩
def t17826 : Card gy true := ⟨Group230.side17826,Group230.side17826_sound⟩
def t21151 : Card gx false := ⟨Group276.side21151,Group276.side21151_sound⟩
def t15456 : Card gx false := ⟨Group201.side15456,Group201.side15456_sound⟩
def t21152 : Card gx false := ⟨Group276.side21152,Group276.side21152_sound⟩
def t15455 : Card gx false := ⟨Group201.side15455,Group201.side15455_sound⟩
def t21153 : Card gx false := ⟨Group276.side21153,Group276.side21153_sound⟩
def t21154 : Card gx false := ⟨Group276.side21154,Group276.side21154_sound⟩
def t21155 : Card gx false := ⟨Group276.side21155,Group276.side21155_sound⟩
def t21156 : Card gx false := ⟨Group276.side21156,Group276.side21156_sound⟩
def t21157 : Card gx false := ⟨Group276.side21157,Group276.side21157_sound⟩
def t15116 : Card gx false := ⟨Group197.side15116,Group197.side15116_sound⟩
def t21158 : Card gx false := ⟨Group276.side21158,Group276.side21158_sound⟩
def t15465 : Card gx false := ⟨Group202.side15465,Group202.side15465_sound⟩
def t15471 : Card gx false := ⟨Group202.side15471,Group202.side15471_sound⟩
def t21159 : Card gx false := ⟨Group276.side21159,Group276.side21159_sound⟩
def t15472 : Card gx false := ⟨Group202.side15472,Group202.side15472_sound⟩
def t15474 : Card gx false := ⟨Group202.side15474,Group202.side15474_sound⟩
def t15477 : Card gx false := ⟨Group202.side15477,Group202.side15477_sound⟩
def t15273 : Card gx false := ⟨Group199.side15273,Group199.side15273_sound⟩
def t15274 : Card gx false := ⟨Group199.side15274,Group199.side15274_sound⟩
def t15482 : Card gx false := ⟨Group202.side15482,Group202.side15482_sound⟩
def t15286 : Card gx false := ⟨Group199.side15286,Group199.side15286_sound⟩
def t15287 : Card gx false := ⟨Group199.side15287,Group199.side15287_sound⟩
def t15484 : Card gx false := ⟨Group202.side15484,Group202.side15484_sound⟩
def t15264 : Card gx false := ⟨Group199.side15264,Group199.side15264_sound⟩
def t15265 : Card gx false := ⟨Group199.side15265,Group199.side15265_sound⟩
def t15266 : Card gx false := ⟨Group199.side15266,Group199.side15266_sound⟩
def t15247 : Card gx false := ⟨Group199.side15247,Group199.side15247_sound⟩
def t15495 : Card gx false := ⟨Group202.side15495,Group202.side15495_sound⟩
def t15496 : Card gx false := ⟨Group202.side15496,Group202.side15496_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t14660 t17100)
(.stop 63 t14660 t17101))
(.right false 171500000000000000000000000
(.stop 63 t14663 t17100)
(.left false 375000000000000000000000000
(.stop 63 t14664 t17101)
(.right false 257250000000000000000000000
(.stop 63 t14665 t17105)
(.stop 63 t14665 t17106)))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.stop 95 t14660 t17107)
(.left false 125000000000000000000000000
(.stop 63 t14667 t17109)
(.stop 95 t14669 t17109)))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14664 t17112)
(.stop 95 t14664 t17111))
(.right true 105000000000000000000000000
(.stop 63 t14665 t17112)
(.stop 95 t14665 t17111)))
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14664 t17114)
(.stop 95 t14664 t17113))
(.right true 105000000000000000000000000
(.stop 63 t14665 t17114)
(.left true 105000000000000000000000000
(.stop 95 t14675 t17113)
(.stop 95 t14674 t17113)))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t14676 t17100)
(.right false 257250000000000000000000000
(.stop 95 t14676 t17105)
(.left true 105000000000000000000000000
(.stop 63 t14680 t17106)
(.stop 95 t14678 t17106))))
(.right false 171500000000000000000000000
(.stop 63 t14681 t17100)
(.right false 257250000000000000000000000
(.stop 95 t14681 t17105)
(.right true 105000000000000000000000000
(.stop 95 t14681 t17122)
(.stop 95 t14681 t17121)))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14676 t17112)
(.left true 105000000000000000000000000
(.stop 95 t14680 t17111)
(.right false 428750000000000000000000000
(.stop 95 t14678 t17123)
(.stop 95 t14678 t17124))))
(.right true 105000000000000000000000000
(.stop 95 t14676 t17114)
(.left true 105000000000000000000000000
(.stop 95 t14680 t17113)
(.left false 625000000000000000000000000
(.stop 95 t14686 t17113)
(.stop 95 t14687 t17113)))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14681 t17112)
(.left true 105000000000000000000000000
(.stop 95 t14683 t17111)
(.right false 428750000000000000000000000
(.stop 95 t14682 t17123)
(.stop 95 t14682 t17124))))
(.right true 105000000000000000000000000
(.stop 95 t14681 t17114)
(.left true 105000000000000000000000000
(.stop 95 t14683 t17113)
(.right true 131250000000000000000000000
(.stop 95 t14682 t17130)
(.stop 95 t14682 t17129))))))))

theorem tree11_ok : Route.test 92 359 61361412722342 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14660 t17131)
(.stop 127 t14660 t17132))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t14667 t17133)
(.right true 163750000000000000000000000
(.stop 63 t14669 t17134)
(.stop 95 t14669 t17735)))
(.left false 125000000000000000000000000
(.stop 95 t14667 t17731)
(.left false 187500000000000000000000000
(.stop 95 t14700 t17731)
(.right true 163750000000000000000000000
(.stop 63 t14701 t17137)
(.stop 95 t14701 t17138))))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14664 t17131)
(.stop 95 t14664 t17132))
(.right false 85750000000000000000000000
(.stop 95 t14665 t17131)
(.right true 163750000000000000000000000
(.stop 63 t14665 t17143)
(.stop 95 t14665 t17144))))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14664 t17152)
(.left true 105000000000000000000000000
(.stop 95 t14697 t17151)
(.stop 95 t14694 t17151)))
(.right false 214375000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t14675 t17152)
(.stop 95 t14674 t17152))
(.left true 105000000000000000000000000
(.stop 95 t14675 t17151)
(.stop 127 t14674 t17151))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14697 t17137)
(.stop 127 t14697 t17138))
(.right true 163750000000000000000000000
(.stop 63 t14694 t17137)
(.left false 312500000000000000000000000
(.stop 95 t14702 t17138)
(.stop 127 t14703 t17138))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14675 t17137)
(.stop 127 t14675 t17138))
(.right true 163750000000000000000000000
(.stop 63 t14674 t17137)
(.right false 300125000000000000000000000
(.stop 95 t14674 t17141)
(.stop 127 t14674 t17142))))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t14667 t17166)
(.stop 127 t14667 t17162))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t14700 t17166)
(.left true 105000000000000000000000000
(.stop 127 t14714 t17166)
(.stop 127 t14712 t17166)))
(.left false 187500000000000000000000000
(.stop 191 t14700 t17162)
(.left true 105000000000000000000000000
(.stop 127 t14714 t17162)
(.stop 127 t14712 t17162)))))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14716 t17166)
(.right true 163750000000000000000000000
(.stop 63 t14715 t17159)
(.stop 127 t14715 t17160)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14702 t17159)
(.stop 127 t14702 t17160))
(.right true 163750000000000000000000000
(.stop 63 t14703 t17159)
(.stop 127 t14703 t17160))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14716 t17162)
(.right true 163750000000000000000000000
(.stop 63 t14715 t17167)
(.stop 127 t14715 t17168)))
(.left false 312500000000000000000000000
(.stop 191 t14702 t17162)
(.right true 163750000000000000000000000
(.stop 95 t14703 t17167)
(.stop 159 t14703 t17168)))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14709 t17166)
(.stop 191 t14708 t17166))
(.right true 163750000000000000000000000
(.stop 95 t14674 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14674 t17169)
(.stop 127 t14674 t17170))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14709 t17162)
(.stop 191 t14708 t17162))
(.right true 163750000000000000000000000
(.stop 95 t14674 t17167)
(.right true 193437500000000000000000000
(.stop 95 t14674 t17173)
(.left false 437500000000000000000000000
(.stop 127 t20886 t17174)
(.stop 127 t20887 t17174))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t14667 t17179)
(.stop 159 t14667 t17180))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t14700 t17179)
(.stop 319 t14700 t17180))
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t14714 t17179)
(.stop 127 t14712 t17179))
(.left true 105000000000000000000000000
(.stop 127 t14714 t17180)
(.stop 127 t14712 t17180)))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t14716 t17179)
(.left false 312500000000000000000000000
(.stop 127 t20888 t17179)
(.stop 127 t20889 t17179)))
(.left true 61250000000000000000000000
(.stop 127 t14716 t17180)
(.stop 191 t14715 t17180)))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t14702 t17179)
(.stop 159 t14702 t17180))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14703 t17183)
(.stop 159 t14703 t17184))
(.stop 159 t14703 t17180))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14709 t17179)
(.stop 127 t14709 t17180))
(.right false 600250000000000000000000000
(.stop 159 t14708 t17179)
(.stop 159 t14708 t17180)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14674 t17183)
(.left true 131250000000000000000000000
(.stop 191 t14720 t17184)
(.left false 437500000000000000000000000
(.stop 159 t20890 t17184)
(.stop 159 t20891 t17184))))
(.right true 163750000000000000000000000
(.stop 95 t14674 t17190)
(.left true 131250000000000000000000000
(.stop 159 t14720 t17192)
(.stop 159 t14718 t17192)))))))))
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 750000000000000000000000000
(.right false 85750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t14721 t17131)
(.stop 95 t14722 t17131))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14721 t17143)
(.stop 95 t14721 t17144))
(.right true 163750000000000000000000000
(.stop 63 t14722 t17143)
(.stop 95 t14722 t17144))))
(.right false 85750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t20892 t17131)
(.stop 95 t20893 t17131))
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t20894 t17132)
(.stop 95 t20895 t17132))
(.left false 875000000000000000000000000
(.stop 127 t14725 t17132)
(.stop 159 t14726 t17132)))))
(.left false 750000000000000000000000000
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14723 t17152)
(.stop 95 t14723 t17151))
(.right false 214375000000000000000000000
(.stop 95 t14724 t17152)
(.stop 95 t14724 t17151)))
(.right false 214375000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t14686 t17152)
(.stop 127 t14687 t17152))
(.left false 625000000000000000000000000
(.stop 127 t14686 t17151)
(.stop 127 t14687 t17151))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14723 t17137)
(.stop 159 t14723 t17138))
(.right true 163750000000000000000000000
(.stop 63 t14724 t17137)
(.left true 61250000000000000000000000
(.stop 95 t20896 t17138)
(.stop 127 t14733 t17138))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t17137)
(.right false 300125000000000000000000000
(.stop 127 t14686 t17141)
(.stop 127 t14686 t17142)))
(.right true 163750000000000000000000000
(.stop 95 t14687 t17137)
(.right false 300125000000000000000000000
(.stop 127 t14687 t17141)
(.stop 127 t14687 t17142))))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t20894 t17152)
(.stop 95 t20895 t17152))
(.left false 875000000000000000000000000
(.stop 95 t20894 t17151)
(.stop 95 t20895 t17151)))
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t14725 t17152)
(.stop 127 t14726 t17152))
(.right true 163750000000000000000000000
(.stop 95 t14682 t17149)
(.left false 875000000000000000000000000
(.stop 95 t14725 t17136)
(.stop 95 t14726 t17136)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 159 t14729 t17731)
(.right true 163750000000000000000000000
(.stop 95 t14743 t17137)
(.left false 875000000000000000000000000
(.stop 127 t14727 t17138)
(.stop 127 t14728 t17138))))
(.right true 163750000000000000000000000
(.stop 95 t14682 t17137)
(.left false 875000000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t14725 t17141)
(.stop 127 t14725 t17142))
(.right false 300125000000000000000000000
(.stop 127 t14726 t17141)
(.stop 127 t14726 t17142))))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t20897 t17166)
(.stop 127 t20896 t17166))
(.left false 625000000000000000000000000
(.stop 191 t14732 t17166)
(.stop 191 t14733 t17166)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14686 t17169)
(.stop 159 t14686 t17170)))
(.right true 163750000000000000000000000
(.stop 95 t14687 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14687 t17169)
(.stop 159 t14687 t17170)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t20897 t17162)
(.stop 127 t20896 t17162))
(.left false 625000000000000000000000000
(.stop 159 t14732 t17162)
(.stop 159 t14733 t17162)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t17167)
(.left true 131250000000000000000000000
(.stop 191 t14736 t17168)
(.right true 193437500000000000000000000
(.stop 95 t14735 t17173)
(.stop 159 t14735 t17174))))
(.right true 163750000000000000000000000
(.stop 95 t14687 t17167)
(.left true 131250000000000000000000000
(.stop 191 t14738 t17168)
(.right true 193437500000000000000000000
(.stop 95 t14737 t17173)
(.stop 159 t14737 t17174)))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14729 t17159)
(.stop 127 t14729 t17160))
(.left false 875000000000000000000000000
(.stop 255 t14727 t17166)
(.stop 255 t14728 t17166)))
(.right true 163750000000000000000000000
(.stop 95 t14682 t17159)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t14725 t17169)
(.stop 159 t14725 t17170))
(.right true 193437500000000000000000000
(.stop 95 t14726 t17169)
(.right false 385875000000000000000000000
(.stop 127 t14726 t17175)
(.stop 127 t14726 t17176))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t20898 t17162)
(.stop 127 t20899 t17162))
(.left false 875000000000000000000000000
(.stop 159 t14727 t17162)
(.stop 191 t14728 t17162)))
(.right true 163750000000000000000000000
(.stop 95 t14682 t17167)
(.left false 875000000000000000000000000
(.left true 131250000000000000000000000
(.stop 191 t14740 t17168)
(.right true 193437500000000000000000000
(.stop 95 t14739 t17173)
(.stop 159 t14739 t17174)))
(.left true 131250000000000000000000000
(.stop 191 t14742 t17168)
(.right true 193437500000000000000000000
(.stop 95 t14741 t17173)
(.stop 159 t14741 t17174))))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t20897 t17179)
(.stop 127 t20896 t17179))
(.left false 625000000000000000000000000
(.stop 127 t20897 t17180)
(.stop 127 t20896 t17180)))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t14732 t17179)
(.stop 159 t14732 t17180))
(.right false 600250000000000000000000000
(.stop 159 t14733 t17179)
(.stop 159 t14733 t17180))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14686 t17183)
(.left true 131250000000000000000000000
(.stop 191 t14736 t17184)
(.stop 255 t14735 t17184)))
(.left true 131250000000000000000000000
(.stop 191 t14736 t17180)
(.right true 163750000000000000000000000
(.stop 95 t14735 t17190)
(.stop 159 t14735 t17192))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14687 t17183)
(.left true 131250000000000000000000000
(.stop 191 t14738 t17184)
(.stop 255 t14737 t17184)))
(.left true 131250000000000000000000000
(.stop 191 t14738 t17180)
(.right true 163750000000000000000000000
(.stop 95 t14737 t17190)
(.stop 159 t14737 t17192))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t20898 t17179)
(.stop 127 t20899 t17179))
(.left false 875000000000000000000000000
(.stop 127 t20898 t17180)
(.stop 127 t20899 t17180)))
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.stop 159 t14727 t17179)
(.stop 159 t14728 t17179))
(.left false 875000000000000000000000000
(.stop 159 t14727 t17180)
(.stop 159 t14728 t17180))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14682 t17183)
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 191 t14740 t17184)
(.stop 191 t14742 t17184))
(.left false 875000000000000000000000000
(.stop 255 t14739 t17184)
(.stop 255 t14741 t17184))))
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 191 t14740 t17180)
(.stop 191 t14742 t17180))
(.right true 163750000000000000000000000
(.stop 95 t14744 t17190)
(.left false 875000000000000000000000000
(.stop 159 t14739 t17192)
(.stop 159 t14741 t17192))))))))))

theorem tree10_ok : Route.test 92 359 61361412722342 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14747 t17100)
(.stop 63 t14748 t17100))
(.left true 215937500000000000000000000
(.stop 63 t14747 t17101)
(.left true 310859375000000000000000000
(.stop 63 t14749 t17101)
(.stop 63 t14750 t17101))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14751 t17100)
(.stop 95 t14752 t17100))
(.left true 215937500000000000000000000
(.stop 95 t14751 t17101)
(.left true 310859375000000000000000000
(.stop 95 t14753 t17101)
(.stop 95 t14754 t17101)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14747 t17107)
(.left true 310859375000000000000000000
(.stop 95 t14749 t17107)
(.stop 63 t14750 t17107)))
(.left true 215937500000000000000000000
(.stop 95 t14747 t17109)
(.left true 310859375000000000000000000
(.stop 95 t14749 t17109)
(.stop 95 t14750 t17109))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14751 t17112)
(.stop 95 t14751 t17111))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14755 t17107)
(.stop 95 t14756 t17107))
(.left false 187500000000000000000000000
(.stop 63 t14757 t17107)
(.stop 95 t14758 t17107))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14751 t17114)
(.stop 95 t14751 t17113))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14755 t17109)
(.stop 95 t14756 t17109))
(.left false 187500000000000000000000000
(.stop 95 t14757 t17109)
(.right true 105000000000000000000000000
(.stop 63 t14758 t17114)
(.stop 95 t14758 t17113))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t14759 t17241)
(.stop 47 t14761 t17241))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t14762 t17100)
(.stop 63 t14762 t17101))
(.stop 63 t14763 t17241)))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t14759 t17107)
(.stop 47 t14761 t17107))
(.left true 614609375000000000000000000
(.stop 63 t14759 t17109)
(.stop 63 t14761 t17109)))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t14764 t17107)
(.stop 63 t14765 t17107))
(.left false 187500000000000000000000000
(.stop 47 t14768 t17107)
(.stop 63 t14769 t17107)))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t14764 t17109)
(.left true 524433593750000000000000000
(.stop 95 t14766 t17109)
(.stop 63 t14767 t17109)))
(.left false 187500000000000000000000000
(.stop 63 t14768 t17109)
(.stop 63 t14769 t17109))))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t14770 t17241)
(.left true 1070234375000000000000000000
(.stop 47 t14771 t17241)
(.stop 31 t14772 t17241)))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t14773 t17107)
(.stop 47 t14773 t17109))
(.stop 47 t14775 t17253))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t14771 t17107)
(.stop 47 t14771 t17109))
(.stop 47 t14772 t17253))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14776 t17100)
(.left true 310859375000000000000000000
(.stop 63 t14777 t17100)
(.stop 63 t14778 t17100)))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14776 t17105)
(.stop 95 t14776 t17106))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14777 t17105)
(.stop 95 t14777 t17106))
(.left false 312500000000000000000000000
(.stop 95 t14779 t17101)
(.right false 257250000000000000000000000
(.stop 63 t14780 t17105)
(.stop 95 t14780 t17106))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14781 t17100)
(.left true 310859375000000000000000000
(.stop 95 t14782 t17100)
(.stop 127 t15376 t17100)))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14781 t17105)
(.stop 95 t14781 t17106))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14782 t17105)
(.left false 437500000000000000000000000
(.stop 95 t14783 t17105)
(.stop 95 t14784 t17105)))
(.left true 310859375000000000000000000
(.stop 95 t14782 t17106)
(.left false 437500000000000000000000000
(.stop 95 t14783 t17106)
(.stop 127 t14784 t17106)))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14776 t17112)
(.stop 95 t14776 t17111))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14777 t17112)
(.left false 312500000000000000000000000
(.stop 95 t14785 t17111)
(.stop 95 t14786 t17111)))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14779 t17112)
(.stop 95 t14779 t17111))
(.right true 105000000000000000000000000
(.stop 95 t14780 t17112)
(.right false 428750000000000000000000000
(.stop 95 t14780 t17123)
(.stop 95 t14780 t17124))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14776 t17114)
(.left false 312500000000000000000000000
(.stop 95 t15374 t17113)
(.stop 95 t15375 t17113)))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14777 t17114)
(.left false 312500000000000000000000000
(.stop 95 t14785 t17113)
(.stop 95 t14786 t17113)))
(.left false 312500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14779 t17114)
(.stop 127 t14779 t17113))
(.right true 105000000000000000000000000
(.stop 95 t14780 t17114)
(.left true 372558593750000000000000000
(.stop 95 t14787 t17113)
(.stop 95 t14788 t17113)))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14781 t17112)
(.stop 95 t14781 t17111))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14782 t17112)
(.right false 428750000000000000000000000
(.stop 95 t14782 t17123)
(.stop 95 t14782 t17124)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14783 t17112)
(.stop 127 t14784 t17112))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14783 t17123)
(.stop 95 t14783 t17124))
(.right false 428750000000000000000000000
(.stop 95 t14784 t17123)
(.stop 127 t14784 t17124))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14781 t17114)
(.stop 95 t14781 t17113))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14782 t17114)
(.left false 437500000000000000000000000
(.stop 95 t14789 t17113)
(.stop 95 t14790 t17113)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14783 t17114)
(.stop 127 t14784 t17114))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t14791 t17113)
(.stop 95 t14792 t17113))
(.left true 372558593750000000000000000
(.stop 95 t14793 t17113)
(.stop 127 t14794 t17113)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t14795 t17100)
(.left false 312500000000000000000000000
(.stop 63 t14796 t17101)
(.stop 95 t14797 t17101)))
(.right false 171500000000000000000000000
(.stop 63 t14798 t17100)
(.left false 312500000000000000000000000
(.stop 47 t14799 t17101)
(.stop 63 t14800 t17101))))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14801 t17100)
(.stop 95 t14802 t17100))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14801 t17105)
(.stop 95 t14801 t17106))
(.right false 257250000000000000000000000
(.stop 95 t14802 t17105)
(.left true 524433593750000000000000000
(.stop 95 t14803 t17106)
(.stop 95 t14804 t17106)))))
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14805 t17100)
(.stop 63 t14806 t17100))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14807 t17101)
(.stop 63 t14808 t17101))
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14809 t17105)
(.stop 95 t14809 t17106))
(.stop 63 t14810 t17101))))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14811 t17107)
(.stop 63 t14812 t17107))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14813 t17112)
(.stop 95 t14813 t17111))
(.stop 95 t14816 t17107)))
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14811 t17109)
(.stop 95 t14812 t17109))
(.left true 524433593750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14813 t17114)
(.stop 95 t14813 t17113))
(.right true 105000000000000000000000000
(.stop 63 t14816 t17114)
(.stop 127 t14816 t17113)))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t14799 t17107)
(.left true 714277343750000000000000000
(.stop 63 t14817 t17107)
(.stop 63 t14818 t17107)))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14819 t17109)
(.stop 63 t14820 t17109))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14817 t17114)
(.stop 95 t14817 t17113))
(.stop 63 t14818 t17109)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14823 t17112)
(.stop 95 t14824 t17112))
(.left true 524433593750000000000000000
(.stop 127 t14823 t17111)
(.stop 159 t14824 t17111)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14803 t17112)
(.stop 95 t14804 t17112))
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14803 t17123)
(.stop 95 t14803 t17124))
(.right false 428750000000000000000000000
(.stop 95 t14804 t17123)
(.stop 127 t14804 t17124)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14807 t20900)
(.stop 95 t14807 t20901))
(.stop 95 t14808 t17107))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14809 t17112)
(.right false 428750000000000000000000000
(.stop 95 t14809 t17123)
(.stop 95 t14809 t17124)))
(.right false 428750000000000000000000000
(.stop 63 t14810 t20900)
(.stop 95 t14810 t20901)))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14823 t17114)
(.stop 95 t14824 t17114))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t14823 t17302)
(.stop 95 t14823 t17303))
(.right false 600250000000000000000000000
(.stop 95 t14824 t17302)
(.stop 127 t14824 t17303))))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14803 t17114)
(.right true 61250000000000000000000000
(.stop 63 t14804 t17277)
(.stop 95 t14804 t17276)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14803 t17302)
(.stop 127 t14803 t17303))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 95 t14827 t17302)
(.stop 127 t14828 t17302))
(.left true 568334960937500000000000000
(.stop 127 t14827 t17303)
(.stop 159 t14828 t17303))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t14807 t17114)
(.right false 600250000000000000000000000
(.stop 95 t14807 t17302)
(.stop 127 t14807 t17303)))
(.right true 105000000000000000000000000
(.stop 63 t14808 t17114)
(.stop 127 t14808 t17113)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14809 t17114)
(.right false 600250000000000000000000000
(.stop 159 t14809 t17302)
(.left true 663256835937500000000000000
(.stop 159 t14833 t17303)
(.stop 159 t14834 t17303))))
(.right true 105000000000000000000000000
(.stop 95 t14810 t17114)
(.right false 600250000000000000000000000
(.stop 95 t14810 t17302)
(.left true 767670898437500000000000000
(.stop 95 t14839 t17303)
(.stop 95 t14840 t17303))))))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 63 t14841 t17241)
(.stop 47 t14842 t17241))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t14843 t17107)
(.stop 47 t14844 t17107))
(.left false 312500000000000000000000000
(.stop 47 t14843 t17109)
(.stop 63 t14844 t17109)))
(.stop 47 t14842 t17253)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14845 t17241)
(.right false 171500000000000000000000000
(.stop 47 t14846 t17100)
(.stop 63 t14846 t17101)))
(.stop 47 t14847 t17241))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14845 t17107)
(.left true 942089843750000000000000000
(.stop 63 t14848 t17107)
(.stop 47 t14849 t17107)))
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t14850 t17109)
(.stop 47 t14851 t17109))
(.left true 942089843750000000000000000
(.stop 95 t14848 t17109)
(.stop 47 t14849 t17109))))
(.right false 514500000000000000000000000
(.stop 47 t14847 t17107)
(.stop 47 t14847 t17109))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t14852 t17241)
(.stop 31 t14853 t17241))
(.left false 125000000000000000000000000
(.stop 31 t14852 t17253)
(.stop 31 t14853 t17253)))
(.stop 31 t14854 t17315))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t14856 t17241)
(.stop 47 t14856 t17253))
(.right false 343000000000000000000000000
(.stop 47 t14857 t17241)
(.left true 1677734375000000000000000000
(.stop 31 t14858 t17253)
(.stop 23 t14859 t17253))))
(.left false 375000000000000000000000000
(.stop 23 t14860 t17315)
(.stop 23 t14861 t17315))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t14862 t17315)
(.stop 15 t14863 t17315))
(.left true 3860937500000000000000000000
(.stop 23 t14864 t17315)
(.stop 23 t14865 t17315)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t14866 t17100)
(.left true 310859375000000000000000000
(.stop 95 t14867 t17100)
(.right false 85750000000000000000000000
(.stop 95 t14868 t17327)
(.stop 95 t14868 t17329))))
(.left true 215937500000000000000000000
(.stop 63 t14871 t17100)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t14872 t17327)
(.stop 95 t14873 t17327))
(.left true 310859375000000000000000000
(.stop 95 t14872 t17329)
(.stop 95 t14873 t17329)))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14866 t17105)
(.stop 95 t14866 t17106))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14867 t17105)
(.right true 105000000000000000000000000
(.stop 95 t14868 t17337)
(.stop 127 t14868 t17336)))
(.left true 310859375000000000000000000
(.stop 95 t14867 t17106)
(.right true 105000000000000000000000000
(.stop 127 t14868 t17122)
(.left false 562500000000000000000000000
(.stop 95 t14876 t17121)
(.stop 95 t14878 t17121))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14871 t17105)
(.left true 310859375000000000000000000
(.stop 95 t14872 t17105)
(.right true 105000000000000000000000000
(.stop 95 t14873 t17337)
(.stop 127 t14873 t17336))))
(.left true 215937500000000000000000000
(.stop 95 t14871 t17106)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14872 t17122)
(.stop 127 t14873 t17122))
(.left true 310859375000000000000000000
(.stop 95 t14872 t17121)
(.left false 687500000000000000000000000
(.stop 95 t14880 t17121)
(.stop 95 t14881 t17121))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14866 t17112)
(.stop 95 t14866 t17111))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14867 t17112)
(.right true 61250000000000000000000000
(.stop 95 t14868 t17269)
(.left false 562500000000000000000000000
(.stop 95 t14876 t17268)
(.stop 127 t14878 t17268))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14867 t17123)
(.stop 95 t14867 t17124))
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t14876 t17123)
(.stop 127 t14878 t17123))
(.left false 562500000000000000000000000
(.stop 127 t14876 t17124)
(.stop 127 t14878 t17124))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14871 t17112)
(.left true 310859375000000000000000000
(.stop 95 t14872 t17112)
(.right true 61250000000000000000000000
(.stop 95 t14873 t17269)
(.right false 428750000000000000000000000
(.stop 127 t14873 t17346)
(.stop 127 t14873 t17347)))))
(.left true 215937500000000000000000000
(.stop 95 t14871 t17111)
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14872 t17123)
(.stop 95 t14872 t17124))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t14884 t17123)
(.stop 127 t14885 t17123))
(.left true 372558593750000000000000000
(.stop 95 t14884 t17124)
(.stop 127 t14885 t17124)))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14866 t17114)
(.stop 95 t14866 t17113))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14867 t17114)
(.right true 61250000000000000000000000
(.stop 95 t14868 t17277)
(.left false 562500000000000000000000000
(.stop 95 t14876 t17276)
(.stop 127 t14878 t17276))))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14867 t17130)
(.stop 127 t14867 t17129))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t14890 t17113)
(.stop 127 t14891 t17113))
(.left true 372558593750000000000000000
(.stop 95 t14892 t17113)
(.stop 127 t14893 t17113))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14871 t17114)
(.left true 310859375000000000000000000
(.stop 95 t14872 t17114)
(.right true 61250000000000000000000000
(.stop 95 t14873 t17277)
(.stop 159 t14873 t17276))))
(.left true 215937500000000000000000000
(.stop 95 t14871 t17113)
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14872 t17130)
(.stop 127 t14872 t17129))
(.left true 372558593750000000000000000
(.stop 127 t14884 t17113)
(.right true 131250000000000000000000000
(.stop 159 t14885 t17130)
(.left false 687500000000000000000000000
(.stop 127 t14894 t17129)
(.stop 127 t14895 t17129))))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15424 t17327)
(.stop 95 t15424 t17329))
(.right false 85750000000000000000000000
(.stop 95 t14898 t17327)
(.left true 524433593750000000000000000
(.stop 95 t14899 t17329)
(.stop 95 t14900 t17329))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14901 t17100)
(.stop 63 t14902 t17100))
(.left true 714277343750000000000000000
(.stop 95 t14903 t17100)
(.stop 95 t14904 t17100))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14896 t17105)
(.stop 95 t14897 t17105))
(.left true 524433593750000000000000000
(.stop 95 t14899 t17105)
(.stop 159 t14900 t17105)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14896 t17106)
(.right true 105000000000000000000000000
(.stop 95 t14897 t17122)
(.stop 95 t14897 t17121)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14899 t17122)
(.stop 95 t14900 t17122))
(.left true 524433593750000000000000000
(.stop 95 t14899 t17121)
(.stop 127 t14900 t17121)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14901 t17105)
(.stop 95 t14901 t17106))
(.right false 257250000000000000000000000
(.stop 63 t14902 t17105)
(.stop 95 t14902 t17106)))
(.right false 257250000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14903 t17105)
(.stop 95 t14904 t17105))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14903 t17122)
(.stop 127 t14903 t17121))
(.right true 105000000000000000000000000
(.stop 95 t14904 t17122)
(.stop 95 t14904 t17121)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t20902 t17327)
(.left true 524433593750000000000000000
(.stop 95 t14907 t17327)
(.stop 95 t14908 t17327)))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t17329)
(.stop 95 t14906 t17329))
(.left true 524433593750000000000000000
(.stop 95 t14907 t17329)
(.stop 95 t14908 t17329))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14911 t17327)
(.stop 95 t14911 t17329))
(.right false 85750000000000000000000000
(.stop 63 t14914 t17327)
(.stop 95 t14914 t17329)))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14915 t17327)
(.right false 128625000000000000000000000
(.stop 95 t14915 t17368)
(.stop 127 t14915 t17369)))
(.right false 85750000000000000000000000
(.stop 95 t15429 t17327)
(.left true 767670898437500000000000000
(.stop 95 t14919 t17329)
(.stop 95 t14920 t17329))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t17105)
(.right true 105000000000000000000000000
(.stop 95 t14906 t17337)
(.stop 127 t14906 t17336)))
(.right true 105000000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14907 t17337)
(.stop 95 t14908 t17337))
(.left true 524433593750000000000000000
(.stop 95 t14907 t17336)
(.stop 127 t14908 t17336))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t17122)
(.stop 127 t14906 t17122))
(.left true 524433593750000000000000000
(.stop 95 t14907 t17122)
(.stop 127 t14908 t17122)))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t17121)
(.stop 159 t14906 t17121))
(.left true 524433593750000000000000000
(.stop 95 t14907 t17121)
(.right false 300125000000000000000000000
(.stop 127 t14908 t17379)
(.stop 127 t14908 t17381))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t14911 t17337)
(.stop 127 t14911 t17336))
(.right true 105000000000000000000000000
(.stop 95 t14914 t17337)
(.stop 127 t14914 t17336)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14916 t17337)
(.stop 95 t14935 t17337))
(.right false 214375000000000000000000000
(.stop 127 t14915 t17373)
(.stop 159 t14915 t17374)))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t14919 t17337)
(.stop 95 t14920 t17337))
(.left true 767670898437500000000000000
(.stop 127 t14919 t17336)
(.stop 95 t14920 t17336)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 159 t14911 t17122)
(.left true 663256835937500000000000000
(.stop 127 t14912 t17121)
(.stop 127 t14913 t17121)))
(.right true 105000000000000000000000000
(.stop 127 t14914 t17122)
(.left true 767670898437500000000000000
(.stop 127 t14933 t17121)
(.stop 95 t14934 t17121))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14915 t17384)
(.stop 159 t14915 t17383))
(.left true 663256835937500000000000000
(.stop 159 t14916 t17121)
(.left false 718750000000000000000000000
(.stop 127 t14917 t17121)
(.stop 127 t14918 t17121))))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14919 t17122)
(.stop 127 t14920 t17122))
(.left true 767670898437500000000000000
(.stop 319 t14919 t17121)
(.stop 159 t14920 t17121)))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14896 t17112)
(.right false 428750000000000000000000000
(.stop 95 t14897 t17395)
(.stop 95 t14897 t17396)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14899 t17269)
(.stop 95 t14899 t17268))
(.right true 61250000000000000000000000
(.stop 95 t14900 t17269)
(.right false 428750000000000000000000000
(.stop 95 t14900 t17346)
(.stop 95 t14900 t17347)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14896 t17123)
(.stop 127 t14896 t17124))
(.right false 428750000000000000000000000
(.stop 127 t14897 t17123)
(.left true 568334960937500000000000000
(.stop 95 t14942 t17124)
(.stop 127 t14943 t17124))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14899 t17123)
(.left true 568334960937500000000000000
(.stop 95 t14944 t17123)
(.stop 127 t14945 t17123)))
(.left true 524433593750000000000000000
(.stop 127 t14899 t17124)
(.left true 568334960937500000000000000
(.stop 127 t14944 t17124)
(.stop 159 t14945 t17124))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14901 t17395)
(.stop 95 t14901 t17396))
(.right false 428750000000000000000000000
(.stop 95 t14901 t17123)
(.stop 191 t14901 t17124)))
(.right true 105000000000000000000000000
(.stop 95 t14902 t17112)
(.right false 428750000000000000000000000
(.stop 95 t14902 t17123)
(.stop 127 t14902 t17124))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14903 t17395)
(.right true 61250000000000000000000000
(.stop 95 t14903 t17424)
(.stop 95 t14903 t17347)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14954 t17123)
(.stop 127 t14955 t17123))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 127 t14956 t17124)
(.stop 159 t14957 t17124))
(.left false 593750000000000000000000000
(.stop 127 t14958 t17124)
(.stop 127 t14959 t17124)))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14904 t17395)
(.stop 127 t14904 t17396))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14961 t17123)
(.stop 95 t14962 t17123))
(.left true 767670898437500000000000000
(.stop 191 t14961 t17124)
(.stop 127 t14962 t17124)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t14896 t17114)
(.right true 61250000000000000000000000
(.stop 95 t14897 t17277)
(.stop 159 t14897 t17276)))
(.left true 524433593750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14899 t17277)
(.stop 127 t14899 t17276))
(.right true 61250000000000000000000000
(.stop 95 t14900 t17277)
(.right false 600250000000000000000000000
(.stop 127 t14900 t17407)
(.stop 127 t14900 t17408)))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14896 t17302)
(.stop 159 t14896 t17303))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14942 t17302)
(.stop 191 t14943 t17302))
(.left true 568334960937500000000000000
(.stop 159 t14942 t17303)
(.left false 531250000000000000000000000
(.stop 159 t14965 t17303)
(.stop 159 t14966 t17303)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t14899 t17302)
(.right true 131250000000000000000000000
(.stop 127 t14899 t17404)
(.stop 159 t14899 t17403)))
(.right false 600250000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14944 t17302)
(.left false 593750000000000000000000000
(.stop 159 t14946 t17302)
(.stop 159 t14947 t17302)))
(.left true 568334960937500000000000000
(.right true 131250000000000000000000000
(.stop 127 t14944 t17404)
(.stop 159 t14944 t17403))
(.right true 131250000000000000000000000
(.stop 159 t14945 t17404)
(.left false 593750000000000000000000000
(.stop 159 t14946 t17403)
(.stop 159 t14947 t17403))))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 63 t14901 t17277)
(.stop 127 t14901 t17276))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 531250000000000000000000000
(.stop 127 t14971 t17302)
(.stop 127 t14972 t17302))
(.left false 531250000000000000000000000
(.stop 95 t14973 t17302)
(.stop 127 t14974 t17302)))
(.left true 663256835937500000000000000
(.left false 531250000000000000000000000
(.stop 159 t14971 t17303)
(.right true 131250000000000000000000000
(.stop 127 t14972 t17404)
(.stop 159 t14972 t17403)))
(.left false 531250000000000000000000000
(.stop 127 t14973 t17303)
(.stop 191 t14974 t17303)))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 63 t14902 t17277)
(.stop 127 t14902 t17276))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14952 t17302)
(.stop 95 t14953 t17302))
(.left true 767670898437500000000000000
(.left false 531250000000000000000000000
(.stop 127 t14975 t17303)
(.stop 159 t14976 t17303))
(.stop 127 t14953 t17303)))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14903 t17277)
(.right false 600250000000000000000000000
(.stop 127 t14903 t17407)
(.stop 159 t14903 t17408)))
(.right true 61250000000000000000000000
(.stop 95 t14904 t17277)
(.right false 600250000000000000000000000
(.stop 127 t14904 t17407)
(.stop 159 t14904 t17408))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t14956 t17302)
(.right true 131250000000000000000000000
(.stop 127 t14957 t17402)
(.stop 159 t14957 t17401)))
(.left false 593750000000000000000000000
(.stop 159 t14958 t17302)
(.right true 131250000000000000000000000
(.stop 127 t14959 t17402)
(.stop 159 t14959 t17401))))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14956 t17404)
(.stop 255 t14956 t17403))
(.right true 131250000000000000000000000
(.stop 159 t14957 t17404)
(.stop 255 t14957 t17403)))
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14958 t17404)
(.stop 191 t14958 t17403))
(.right true 131250000000000000000000000
(.stop 159 t14959 t17404)
(.left true 688470458984375000000000000
(.stop 255 t14985 t17403)
(.stop 191 t14986 t17403))))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 593750000000000000000000000
(.stop 127 t14963 t17302)
(.stop 159 t14964 t17302))
(.stop 191 t14962 t17302))
(.left true 767670898437500000000000000
(.left false 593750000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14963 t17404)
(.stop 159 t14963 t17403))
(.right true 131250000000000000000000000
(.stop 159 t14964 t17404)
(.left true 740677490234375000000000000
(.stop 191 t14991 t17403)
(.stop 159 t14992 t17403))))
(.left false 593750000000000000000000000
(.stop 127 t14987 t17303)
(.stop 159 t14988 t17303)))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t17269)
(.stop 95 t14906 t17269))
(.left true 524433593750000000000000000
(.stop 127 t14905 t17268)
(.right false 428750000000000000000000000
(.stop 95 t14906 t17346)
(.stop 127 t14906 t17347))))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14907 t17269)
(.stop 127 t14908 t17269))
(.left true 524433593750000000000000000
(.stop 127 t14907 t17268)
(.right false 428750000000000000000000000
(.stop 127 t14908 t17346)
(.stop 127 t14908 t17347)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t14905 t17123)
(.stop 127 t14907 t17123))
(.left false 687500000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t17123)
(.stop 159 t14928 t17123))
(.right true 131250000000000000000000000
(.stop 159 t14908 t17420)
(.stop 255 t14908 t17419))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t14905 t17124)
(.stop 127 t14907 t17124))
(.left false 687500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t14906 t17422)
(.left true 568334960937500000000000000
(.stop 127 t14927 t17421)
(.stop 159 t14928 t17421)))
(.right true 131250000000000000000000000
(.stop 255 t14908 t17422)
(.left true 568334960937500000000000000
(.stop 127 t14993 t17421)
(.stop 191 t14994 t17421)))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14911 t17269)
(.right false 428750000000000000000000000
(.stop 127 t14911 t17346)
(.stop 159 t14911 t17347)))
(.right false 428750000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t14914 t17423)
(.stop 127 t14914 t17346))
(.right true 61250000000000000000000000
(.stop 95 t14914 t17424)
(.stop 159 t14914 t17347))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t14915 t17423)
(.stop 127 t14915 t17424))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14916 t17346)
(.stop 127 t14935 t17346))
(.left true 663256835937500000000000000
(.stop 127 t14916 t17347)
(.stop 127 t14935 t17347))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t14919 t17269)
(.stop 95 t14920 t17269))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14919 t17346)
(.stop 95 t14920 t17346))
(.left true 767670898437500000000000000
(.stop 127 t14919 t17347)
(.stop 127 t14920 t17347))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 127 t14936 t17123)
(.stop 127 t14937 t17123))
(.left false 656250000000000000000000000
(.stop 127 t14938 t17123)
(.stop 159 t14939 t17123)))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t14936 t17124)
(.stop 191 t14937 t17124))
(.left false 656250000000000000000000000
(.stop 159 t14938 t17124)
(.right true 131250000000000000000000000
(.stop 127 t14939 t17422)
(.stop 159 t14939 t17421)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 95 t14940 t17123)
(.stop 127 t14941 t17123))
(.stop 127 t14934 t17123))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 159 t14940 t17124)
(.stop 191 t14941 t17124))
(.left false 656250000000000000000000000
(.stop 127 t15001 t17124)
(.stop 127 t15002 t17124)))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t15003 t17123)
(.stop 159 t15004 t17123))
(.left false 718750000000000000000000000
(.stop 159 t14917 t17123)
(.stop 191 t14918 t17123)))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 191 t14916 t17422)
(.left false 718750000000000000000000000
(.stop 159 t15003 t17421)
(.stop 159 t15004 t17421)))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14917 t17422)
(.stop 191 t14917 t17421))
(.right true 131250000000000000000000000
(.stop 159 t14918 t17422)
(.stop 191 t14918 t17421)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t14921 t17123)
(.stop 159 t14922 t17123))
(.left false 718750000000000000000000000
(.stop 127 t14923 t17123)
(.stop 127 t14924 t17123)))
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14921 t17422)
(.stop 159 t14921 t17421))
(.right true 131250000000000000000000000
(.stop 159 t14922 t17422)
(.stop 191 t14922 t17421)))
(.left false 718750000000000000000000000
(.stop 159 t14923 t17124)
(.stop 191 t14924 t17124))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t17277)
(.stop 95 t14906 t17277))
(.left true 524433593750000000000000000
(.stop 95 t14907 t17277)
(.stop 95 t14908 t17277)))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14905 t17276)
(.right false 600250000000000000000000000
(.stop 127 t14906 t17407)
(.stop 127 t14906 t17408)))
(.left true 524433593750000000000000000
(.stop 127 t14907 t17276)
(.right false 600250000000000000000000000
(.stop 127 t14908 t17407)
(.stop 127 t14908 t17408)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t14905 t17302)
(.right true 131250000000000000000000000
(.stop 127 t14905 t17404)
(.stop 159 t14905 t17403)))
(.right true 131250000000000000000000000
(.stop 159 t14907 t17130)
(.stop 255 t14907 t17129)))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t17402)
(.stop 159 t14928 t17402))
(.left true 568334960937500000000000000
(.stop 159 t14927 t17401)
(.stop 255 t14928 t17401)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t17404)
(.stop 191 t14928 t17404))
(.left true 568334960937500000000000000
(.stop 159 t14927 t17403)
(.left false 656250000000000000000000000
(.stop 191 t15008 t17403)
(.stop 191 t15009 t17403)))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t17402)
(.stop 159 t14994 t17402))
(.left true 568334960937500000000000000
(.stop 127 t14993 t17401)
(.stop 191 t14994 t17401)))
(.right true 131250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t17404)
(.stop 191 t14994 t17404))
(.left true 568334960937500000000000000
(.stop 159 t14993 t17403)
(.stop 255 t14994 t17403)))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t14911 t17277)
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14912 t17407)
(.stop 127 t14913 t17407))
(.left true 663256835937500000000000000
(.stop 127 t14912 t17408)
(.stop 127 t14913 t17408))))
(.right true 61250000000000000000000000
(.stop 95 t14914 t17277)
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14933 t17407)
(.stop 95 t14934 t17407))
(.left true 767670898437500000000000000
(.stop 127 t14933 t17408)
(.stop 127 t14934 t17408)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t14916 t17277)
(.stop 127 t14935 t17277))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14916 t17407)
(.stop 159 t14935 t17407))
(.left true 663256835937500000000000000
(.stop 127 t14916 t17408)
(.stop 159 t14935 t17408))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14919 t17277)
(.stop 95 t14920 t17277))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14919 t17407)
(.stop 127 t14920 t17407))
(.left true 767670898437500000000000000
(.stop 159 t14919 t17408)
(.stop 159 t14920 t17408))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 359 t14912 t17402)
(.left false 656250000000000000000000000
(.stop 191 t14936 t17401)
(.stop 191 t14937 t17401)))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14938 t17402)
(.stop 191 t14938 t17401))
(.right true 131250000000000000000000000
(.stop 159 t14939 t17402)
(.stop 255 t14939 t17401))))
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t14936 t17404)
(.stop 191 t14937 t17404))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t14936 t20903)
(.stop 255 t14936 t20904))
(.stop 319 t14937 t17403)))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t14938 t17404)
(.left true 688470458984375000000000000
(.stop 255 t15022 t17403)
(.stop 255 t15023 t17403)))
(.right true 131250000000000000000000000
(.stop 255 t14939 t17404)
(.left true 688470458984375000000000000
(.stop 319 t15012 t17403)
(.stop 319 t15013 t17403))))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t14940 t17402)
(.stop 191 t14940 t17401))
(.right true 131250000000000000000000000
(.stop 159 t14941 t17402)
(.stop 191 t14941 t17401)))
(.left false 656250000000000000000000000
(.stop 159 t15001 t17302)
(.stop 191 t15002 t17302)))
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14940 t17404)
(.left true 740677490234375000000000000
(.stop 255 t15032 t17403)
(.stop 191 t15035 t17403)))
(.right true 131250000000000000000000000
(.stop 191 t14941 t17404)
(.left true 740677490234375000000000000
(.stop 319 t15036 t17403)
(.stop 255 t15039 t17403))))
(.left false 656250000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t15001 t17404)
(.stop 159 t15001 t17403))
(.right true 131250000000000000000000000
(.stop 159 t15002 t17404)
(.stop 255 t15002 t17403))))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 159 t15003 t17402)
(.stop 159 t15004 t17402))
(.left false 718750000000000000000000000
(.stop 191 t14917 t17402)
(.stop 191 t14918 t17402)))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t15003 t17401)
(.stop 191 t15004 t17401))
(.left false 718750000000000000000000000
(.stop 319 t14917 t17401)
(.stop 255 t14918 t17401))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t15003 t17404)
(.stop 191 t15004 t17404))
(.left false 718750000000000000000000000
(.stop 319 t14917 t17404)
(.stop 255 t14918 t17404)))
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 255 t15003 t17403)
(.stop 255 t15004 t17403))
(.left false 718750000000000000000000000
(.left true 688470458984375000000000000
(.stop 255 t15046 t17403)
(.stop 319 t15047 t17403))
(.left true 688470458984375000000000000
(.stop 255 t15048 t17403)
(.stop 255 t15049 t17403))))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14921 t17402)
(.stop 255 t14921 t17401))
(.right true 131250000000000000000000000
(.stop 159 t14922 t17402)
(.stop 255 t14922 t17401)))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14923 t17402)
(.stop 159 t14923 t17401))
(.right true 131250000000000000000000000
(.stop 159 t14924 t17402)
(.stop 191 t14924 t17401))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t14921 t17404)
(.stop 191 t14922 t17404))
(.left false 718750000000000000000000000
(.left true 740677490234375000000000000
(.stop 319 t15054 t17403)
(.stop 255 t15055 t17403))
(.left true 740677490234375000000000000
(.stop 255 t15056 t17403)
(.stop 255 t15057 t17403))))
(.left false 718750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t14923 t17404)
(.stop 255 t14923 t17403))
(.right true 131250000000000000000000000
(.stop 191 t14924 t17404)
(.stop 319 t14924 t17403))))))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t15070 t17100)
(.stop 95 t20905 t17100))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15073 t17101)
(.stop 47 t15074 t17101))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15071 t17105)
(.stop 63 t15071 t17106))
(.stop 47 t15072 t17101))))
(.left false 562500000000000000000000000
(.stop 47 t15075 t17241)
(.stop 47 t15076 t17241)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 255 t15073 t17107)
(.stop 47 t15074 t17107))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15071 t17112)
(.right false 428750000000000000000000000
(.stop 95 t15071 t17123)
(.stop 95 t15071 t17124)))
(.stop 63 t15072 t17107)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t15073 t17114)
(.right false 600250000000000000000000000
(.stop 95 t15073 t17302)
(.stop 95 t15073 t17303)))
(.stop 63 t15074 t17109))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t15071 t17114)
(.right false 600250000000000000000000000
(.stop 127 t15071 t17302)
(.left true 881577148437500000000000000
(.stop 127 t15077 t17303)
(.stop 95 t15078 t17303))))
(.stop 63 t15072 t17109))))
(.right false 514500000000000000000000000
(.stop 63 t15434 t17107)
(.left false 562500000000000000000000000
(.stop 47 t15075 t17109)
(.stop 47 t15076 t17109)))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t15079 t17100)
(.stop 47 t15080 t17100))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t15081 t17327)
(.stop 95 t15081 t17329))
(.stop 63 t15084 t17100)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15079 t17105)
(.stop 127 t15079 t17106))
(.stop 63 t15080 t17101))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15082 t17105)
(.stop 63 t15083 t17105))
(.right true 105000000000000000000000000
(.stop 95 t15081 t17122)
(.stop 159 t15081 t17121)))
(.stop 127 t15084 t17101))))
(.left false 687500000000000000000000000
(.stop 63 t15085 t17241)
(.right false 171500000000000000000000000
(.stop 47 t15086 t17100)
(.stop 63 t15086 t17101))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15079 t17395)
(.stop 95 t15079 t17396))
(.right false 428750000000000000000000000
(.stop 127 t15079 t17123)
(.left true 881577148437500000000000000
(.stop 127 t15087 t17124)
(.stop 95 t15088 t17124))))
(.stop 95 t15080 t17107))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15082 t17395)
(.stop 95 t15083 t17395))
(.right true 61250000000000000000000000
(.stop 95 t15081 t17424)
(.stop 127 t15081 t17347)))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15082 t17123)
(.stop 95 t15083 t17123))
(.left true 881577148437500000000000000
(.stop 159 t15082 t17124)
(.stop 95 t15083 t17124))))
(.right true 105000000000000000000000000
(.stop 95 t15084 t17112)
(.stop 95 t15084 t17111))))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15079 t17277)
(.left true 881577148437500000000000000
(.stop 127 t15087 t17276)
(.stop 95 t15088 t17276)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15087 t17302)
(.stop 95 t15088 t17302))
(.left true 881577148437500000000000000
(.left false 656250000000000000000000000
(.stop 127 t15091 t17303)
(.stop 127 t15092 t17303))
(.stop 95 t15088 t17303))))
(.right true 105000000000000000000000000
(.stop 63 t15080 t17114)
(.stop 95 t15080 t17113)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15081 t17277)
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 95 t15082 t17407)
(.stop 127 t15082 t17408))
(.stop 95 t15083 t17276)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 718750000000000000000000000
(.stop 127 t15089 t17302)
(.stop 159 t15090 t17302))
(.stop 127 t15083 t17302))
(.left true 881577148437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t15089 t17303)
(.stop 159 t15090 t17303))
(.stop 127 t15083 t17303))))
(.right true 105000000000000000000000000
(.stop 95 t15084 t17114)
(.stop 127 t15084 t17113)))))
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t15085 t17107)
(.stop 63 t15086 t17107))
(.left false 687500000000000000000000000
(.stop 63 t15085 t17109)
(.stop 95 t15086 t17109))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t15095 t17100)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t15096 t17327)
(.stop 95 t15097 t17327))
(.left true 310859375000000000000000000
(.stop 95 t15096 t17329)
(.stop 95 t15097 t17329))))
(.left true 215937500000000000000000000
(.stop 63 t15098 t17100)
(.right false 85750000000000000000000000
(.stop 95 t15099 t17327)
(.left true 310859375000000000000000000
(.stop 95 t15100 t17329)
(.stop 95 t15101 t17329)))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t17105)
(.left true 310859375000000000000000000
(.stop 95 t15096 t17105)
(.right true 105000000000000000000000000
(.stop 95 t15097 t17337)
(.stop 127 t15097 t17336))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t17105)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t17337)
(.stop 95 t15101 t17337))
(.left true 310859375000000000000000000
(.stop 95 t15100 t17336)
(.stop 127 t15101 t17336)))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t17106)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15096 t17122)
(.stop 127 t15097 t17122))
(.left true 310859375000000000000000000
(.stop 95 t15096 t17121)
(.stop 127 t15097 t17121))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t17106)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t17122)
(.stop 127 t15101 t17122))
(.left true 310859375000000000000000000
(.stop 95 t15100 t17121)
(.stop 127 t15101 t17121)))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t17112)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15096 t17269)
(.stop 95 t15097 t17269))
(.left true 310859375000000000000000000
(.stop 95 t15096 t17268)
(.stop 159 t15097 t17268))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t17112)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t17269)
(.stop 95 t15101 t17269))
(.left true 310859375000000000000000000
(.stop 95 t15100 t17268)
(.stop 127 t15101 t17268)))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15102 t17123)
(.stop 95 t15102 t17124))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15096 t17123)
(.stop 95 t15096 t17124))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t15103 t17123)
(.stop 127 t15104 t17123))
(.right true 131250000000000000000000000
(.stop 127 t15097 t17422)
(.stop 159 t15097 t17421))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t17123)
(.stop 127 t15101 t17123))
(.left true 310859375000000000000000000
(.stop 95 t15100 t17124)
(.right true 131250000000000000000000000
(.stop 127 t15101 t17422)
(.stop 127 t15101 t17421)))))))
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t17114)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15096 t17277)
(.stop 95 t15097 t17277))
(.left true 310859375000000000000000000
(.stop 95 t15096 t17276)
(.stop 127 t15097 t17276))))
(.left true 215937500000000000000000000
(.stop 95 t15098 t17114)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t15100 t17277)
(.stop 95 t15101 t17277))
(.left true 310859375000000000000000000
(.stop 95 t15100 t17276)
(.stop 127 t15101 t17276)))))
(.left true 215937500000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t15102 t17130)
(.stop 127 t15102 t17129))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t15096 t17113)
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t15103 t17130)
(.stop 127 t15104 t17130))
(.left true 372558593750000000000000000
(.stop 127 t15103 t17129)
(.stop 159 t15104 t17129))))
(.left true 310859375000000000000000000
(.stop 127 t15100 t17113)
(.right true 131250000000000000000000000
(.stop 159 t15101 t17130)
(.left true 372558593750000000000000000
(.stop 95 t15105 t17129)
(.stop 127 t15106 t17129)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17327)
(.stop 95 t15108 t17327))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17327)
(.stop 95 t15110 t17327)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17329)
(.stop 127 t15108 t17329))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17329)
(.stop 191 t15110 t17329))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 127 t15457 t17327)
(.right false 128625000000000000000000000
(.stop 127 t15457 t17368)
(.left true 663256835937500000000000000
(.stop 95 t15113 t17369)
(.stop 95 t15139 t17369))))
(.right false 85750000000000000000000000
(.stop 127 t15458 t17327)
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15119 t17329)
(.stop 95 t15117 t17329))
(.left false 781250000000000000000000000
(.stop 95 t15120 t17329)
(.stop 95 t15118 t17329)))))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15125 t17327)
(.stop 95 t15127 t17327))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t15125 t17364)
(.stop 127 t15127 t17364))
(.right false 128625000000000000000000000
(.stop 127 t15459 t17481)
(.stop 127 t15459 t17482))))
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t20906 t17327)
(.stop 95 t20907 t17327))
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t17329)
(.stop 95 t15132 t17329))
(.left true 767670898437500000000000000
(.stop 255 t15133 t17329)
(.stop 127 t15136 t17329)))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17337)
(.stop 127 t15108 t17337))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17337)
(.stop 127 t15110 t17337)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17336)
(.stop 127 t15108 t17336))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17336)
(.stop 159 t15110 t17336))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17122)
(.right true 61250000000000000000000000
(.stop 95 t15108 t17384)
(.stop 127 t15108 t17383)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17122)
(.right true 61250000000000000000000000
(.stop 95 t15110 t17384)
(.stop 127 t15110 t17383))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t17121)
(.right false 300125000000000000000000000
(.stop 127 t15108 t17379)
(.stop 127 t15108 t17381)))
(.left true 524433593750000000000000000
(.stop 127 t15109 t17121)
(.stop 319 t15110 t17121)))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15457 t17376)
(.left true 663256835937500000000000000
(.stop 95 t15113 t17375)
(.stop 127 t15139 t17375)))
(.right false 214375000000000000000000000
(.stop 127 t15457 t17373)
(.stop 191 t15457 t17374)))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 95 t15119 t17337)
(.stop 95 t15117 t17337))
(.stop 159 t15485 t17337))
(.right false 214375000000000000000000000
(.stop 127 t15458 t17373)
(.stop 255 t15458 t17374))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t15459 t17376)
(.left true 663256835937500000000000000
(.stop 127 t15140 t17375)
(.stop 127 t15141 t17375)))
(.right false 214375000000000000000000000
(.stop 159 t15459 t17373)
(.left true 663256835937500000000000000
(.stop 127 t15140 t17374)
(.stop 127 t15141 t17374))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15131 t17337)
(.stop 95 t15132 t17337))
(.left true 767670898437500000000000000
(.stop 127 t15133 t17337)
(.stop 127 t15136 t17337)))
(.right false 214375000000000000000000000
(.stop 191 t15462 t17373)
(.left true 767670898437500000000000000
(.stop 127 t15486 t17374)
(.stop 127 t15487 t17374))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15457 t17384)
(.left true 663256835937500000000000000
(.stop 127 t15113 t17383)
(.stop 127 t15139 t17383)))
(.left true 663256835937500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15113 t17379)
(.stop 127 t15113 t17381))
(.right false 300125000000000000000000000
(.stop 127 t15139 t17379)
(.stop 159 t15139 t17381))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15458 t17384)
(.left true 767670898437500000000000000
(.stop 127 t15463 t17383)
(.stop 127 t15485 t17383)))
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15119 t17121)
(.stop 159 t15117 t17121))
(.left false 781250000000000000000000000
(.stop 127 t15120 t17121)
(.stop 127 t15118 t17121)))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 159 t15459 t17384)
(.left true 663256835937500000000000000
(.stop 127 t15140 t17383)
(.stop 127 t15141 t17383)))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t20906 t17384)
(.stop 95 t20907 t17384))
(.left false 843750000000000000000000000
(.stop 127 t20906 t17383)
(.stop 127 t20907 t17383))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t17379)
(.stop 159 t15141 t17379))
(.left true 663256835937500000000000000
(.stop 127 t15140 t17381)
(.stop 191 t15141 t17381)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t17121)
(.stop 159 t15133 t17121))
(.left false 843750000000000000000000000
(.stop 127 t15132 t17121)
(.stop 159 t15136 t17121)))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17327)
(.stop 95 t15147 t17327))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17327)
(.stop 95 t15149 t17327)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17329)
(.right true 105000000000000000000000000
(.stop 95 t15147 t17364)
(.stop 127 t15147 t17363)))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17329)
(.right true 105000000000000000000000000
(.stop 95 t15149 t17364)
(.stop 95 t15149 t17363)))))
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15154 t17327)
(.stop 127 t15155 t17327))
(.left false 906250000000000000000000000
(.stop 95 t20908 t17327)
(.stop 127 t20909 t17327)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t15154 t17364)
(.left true 663256835937500000000000000
(.stop 95 t15152 t17364)
(.stop 95 t15153 t17364)))
(.right false 128625000000000000000000000
(.stop 127 t15464 t17481)
(.stop 159 t15464 t17482)))
(.left false 906250000000000000000000000
(.right true 105000000000000000000000000
(.stop 159 t20908 t17364)
(.right false 128625000000000000000000000
(.stop 95 t20908 t17481)
(.stop 127 t20908 t17482)))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15158 t17364)
(.stop 127 t15161 t17364))
(.right false 128625000000000000000000000
(.stop 95 t20909 t17481)
(.stop 127 t20909 t17482))))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15182 t17327)
(.stop 127 t15183 t17327))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t15170 t17327)
(.stop 95 t15184 t17327))
(.left true 767670898437500000000000000
(.stop 95 t15175 t17327)
(.stop 95 t15185 t17327))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15166 t17364)
(.stop 127 t15167 t17364))
(.left true 663256835937500000000000000
(.stop 95 t15168 t17364)
(.stop 127 t15169 t17364)))
(.right false 128625000000000000000000000
(.stop 127 t15466 t17481)
(.stop 159 t15466 t17482)))
(.left false 968750000000000000000000000
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15170 t17364)
(.stop 127 t15184 t17364))
(.right false 128625000000000000000000000
(.stop 127 t15469 t17481)
(.stop 127 t15469 t17482)))
(.right true 105000000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15175 t17364)
(.stop 127 t15185 t17364))
(.right false 128625000000000000000000000
(.stop 127 t15470 t17481)
(.stop 127 t15470 t17482))))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17337)
(.stop 159 t15147 t17337))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17337)
(.stop 159 t15149 t17337)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17336)
(.stop 159 t15147 t17336))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17336)
(.stop 127 t15149 t17336))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17122)
(.right true 61250000000000000000000000
(.stop 95 t15147 t17384)
(.stop 127 t15147 t17383)))
(.right true 61250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15148 t17384)
(.stop 95 t15149 t17384))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17383)
(.stop 127 t15149 t17383))))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17121)
(.stop 191 t15147 t17121))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17121)
(.stop 159 t15149 t17121)))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15154 t17376)
(.stop 127 t15155 t17376))
(.left false 906250000000000000000000000
(.stop 127 t15154 t17375)
(.stop 159 t15155 t17375)))
(.right false 214375000000000000000000000
(.stop 191 t15464 t17373)
(.left true 663256835937500000000000000
(.stop 127 t15188 t17374)
(.stop 127 t15240 t17374))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20908 t17376)
(.stop 127 t20908 t17375))
(.right true 61250000000000000000000000
(.stop 127 t20909 t17376)
(.stop 159 t20909 t17375)))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20908 t17373)
(.stop 127 t20909 t17373))
(.left false 906250000000000000000000000
(.stop 127 t20908 t17374)
(.stop 127 t20909 t17374)))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15182 t17376)
(.stop 127 t15183 t17376))
(.left false 968750000000000000000000000
(.stop 127 t15182 t17375)
(.stop 127 t15183 t17375)))
(.right false 214375000000000000000000000
(.stop 159 t15466 t17373)
(.stop 191 t15466 t17374)))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t15469 t17376)
(.left true 767670898437500000000000000
(.stop 127 t15170 t17375)
(.stop 127 t15184 t17375)))
(.right true 61250000000000000000000000
(.stop 159 t15470 t17376)
(.left true 767670898437500000000000000
(.stop 127 t15175 t17375)
(.stop 127 t15185 t17375))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15469 t17373)
(.stop 127 t15470 t17373))
(.left false 968750000000000000000000000
(.stop 159 t15469 t17374)
(.stop 127 t15470 t17374))))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15154 t17384)
(.stop 127 t15155 t17384))
(.left false 906250000000000000000000000
(.stop 159 t15154 t17383)
(.stop 159 t15155 t17383)))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20908 t17384)
(.stop 127 t20909 t17384))
(.left false 906250000000000000000000000
(.stop 127 t20908 t17383)
(.stop 159 t20909 t17383))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15188 t17379)
(.stop 159 t15240 t17379))
(.left true 663256835937500000000000000
(.stop 127 t15188 t17381)
(.stop 159 t15240 t17381)))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 191 t20910 t17379)
(.left false 906250000000000000000000000
(.stop 127 t15156 t17381)
(.stop 127 t15158 t17381)))
(.left false 906250000000000000000000000
(.stop 159 t15157 t17121)
(.stop 159 t15161 t17121)))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15182 t17384)
(.stop 127 t15183 t17384))
(.left false 968750000000000000000000000
(.stop 127 t15182 t17383)
(.stop 127 t15183 t17383)))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15469 t17384)
(.stop 159 t15470 t17384))
(.left false 968750000000000000000000000
(.stop 159 t15469 t17383)
(.stop 159 t15470 t17383))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15182 t17379)
(.stop 127 t15183 t17379))
(.left true 663256835937500000000000000
(.stop 127 t15201 t17381)
(.stop 159 t15232 t17381)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15170 t17121)
(.stop 159 t15184 t17121))
(.right false 300125000000000000000000000
(.stop 159 t15470 t17379)
(.stop 191 t15470 t17381))))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17269)
(.stop 127 t15108 t17269))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17269)
(.stop 127 t15110 t17269)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t17268)
(.right false 428750000000000000000000000
(.stop 127 t15108 t17346)
(.stop 127 t15108 t17347)))
(.left true 524433593750000000000000000
(.stop 127 t15109 t17268)
(.right false 428750000000000000000000000
(.stop 127 t15110 t17346)
(.stop 127 t15110 t17347)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t15107 t17123)
(.stop 127 t15109 t17123))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15108 t17420)
(.stop 191 t15108 t17419))
(.right true 131250000000000000000000000
(.stop 159 t15110 t17420)
(.stop 159 t15110 t17419))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t15107 t17124)
(.stop 127 t15109 t17124))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15108 t17422)
(.stop 255 t15108 t17421))
(.right true 131250000000000000000000000
(.stop 159 t15110 t17422)
(.stop 191 t15110 t17421))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t15457 t17423)
(.stop 127 t15457 t17424))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t17346)
(.stop 127 t15139 t17346))
(.left true 663256835937500000000000000
(.stop 127 t15113 t17347)
(.stop 159 t15139 t17347))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.right false 428750000000000000000000000
(.stop 95 t15463 t17423)
(.stop 95 t15463 t17424))
(.left false 781250000000000000000000000
(.stop 95 t15120 t17269)
(.stop 95 t15118 t17269)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15463 t17346)
(.stop 127 t15485 t17346))
(.left true 767670898437500000000000000
(.stop 159 t15463 t17347)
(.stop 127 t15485 t17347)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 95 t15140 t17423)
(.stop 127 t15141 t17423))
(.left true 663256835937500000000000000
(.stop 95 t15140 t17424)
(.stop 127 t15141 t17424)))
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t17346)
(.stop 127 t15141 t17346))
(.left true 663256835937500000000000000
(.stop 127 t15140 t17347)
(.stop 159 t15141 t17347))))
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t20906 t17423)
(.stop 127 t20907 t17423))
(.left false 843750000000000000000000000
(.stop 95 t20906 t17424)
(.stop 127 t20907 t17424)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15486 t17346)
(.stop 159 t15487 t17346))
(.left true 767670898437500000000000000
(.stop 159 t15486 t17347)
(.stop 159 t15487 t17347))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left true 663256835937500000000000000
(.right true 131250000000000000000000000
(.stop 159 t15113 t17420)
(.stop 191 t15113 t17419))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15114 t17420)
(.stop 159 t15114 t17419))
(.right true 131250000000000000000000000
(.stop 159 t15115 t17420)
(.stop 159 t15115 t17419))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15113 t17422)
(.left false 781250000000000000000000000
(.stop 159 t15114 t17422)
(.stop 159 t15115 t17422)))
(.left true 663256835937500000000000000
(.stop 255 t15113 t17421)
(.left false 781250000000000000000000000
(.stop 191 t15114 t17421)
(.stop 191 t15115 t17421)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15119 t17123)
(.stop 255 t15117 t17123))
(.left false 781250000000000000000000000
(.stop 159 t15120 t17123)
(.stop 191 t15118 t17123)))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t15119 t17422)
(.stop 159 t15117 t17422))
(.left false 781250000000000000000000000
(.stop 191 t15119 t17421)
(.stop 191 t15117 t17421)))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15120 t17422)
(.stop 159 t15120 t17421))
(.right true 131250000000000000000000000
(.stop 159 t15118 t17422)
(.stop 191 t15118 t17421))))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15140 t17420)
(.stop 255 t15141 t17420))
(.left true 663256835937500000000000000
(.stop 159 t15140 t17419)
(.stop 319 t15141 t17419)))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15140 t17422)
(.stop 255 t15141 t17422))
(.left true 663256835937500000000000000
(.stop 191 t15140 t17421)
(.left false 843750000000000000000000000
(.stop 191 t15122 t17421)
(.stop 159 t15124 t17421)))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15131 t17420)
(.stop 159 t15131 t17419))
(.right true 131250000000000000000000000
(.stop 159 t15133 t17420)
(.stop 159 t15133 t17419)))
(.left false 843750000000000000000000000
(.stop 191 t15132 t17123)
(.stop 191 t15136 t17123)))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t17422)
(.stop 159 t15133 t17422))
(.left false 843750000000000000000000000
(.stop 191 t15131 t17421)
(.stop 191 t15133 t17421)))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15132 t17422)
(.stop 191 t15132 t17421))
(.right true 131250000000000000000000000
(.stop 159 t15136 t17422)
(.stop 159 t15136 t17421)))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17277)
(.stop 127 t15108 t17277))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17277)
(.stop 127 t15110 t17277)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t17276)
(.right false 600250000000000000000000000
(.stop 127 t15108 t17407)
(.stop 127 t15108 t17408)))
(.left true 524433593750000000000000000
(.stop 127 t15109 t17276)
(.stop 255 t15110 t17276))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t15107 t17130)
(.stop 159 t15109 t17130))
(.left false 812500000000000000000000000
(.stop 191 t15107 t17129)
(.stop 159 t15109 t17129)))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t15108 t17402)
(.stop 191 t15108 t17404))
(.right false 600250000000000000000000000
(.stop 255 t15108 t17401)
(.left true 568334960937500000000000000
(.stop 127 t15202 t17403)
(.stop 191 t15203 t17403))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t15110 t17402)
(.stop 159 t15110 t17404))
(.right false 600250000000000000000000000
(.stop 191 t15110 t17401)
(.stop 255 t15110 t17403))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t17277)
(.stop 127 t15139 t17277))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t17407)
(.stop 159 t15139 t17407))
(.left true 663256835937500000000000000
(.stop 127 t15113 t17408)
(.stop 191 t15139 t17408))))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15463 t17277)
(.stop 127 t15485 t17277))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15463 t17407)
(.stop 159 t15485 t17407))
(.left true 767670898437500000000000000
(.stop 191 t15463 t17408)
(.stop 159 t15485 t17408)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t17277)
(.left false 843750000000000000000000000
(.stop 127 t15122 t17277)
(.stop 127 t15124 t17277)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t17407)
(.stop 159 t15141 t17407))
(.left true 663256835937500000000000000
(.stop 127 t15140 t17408)
(.stop 159 t15141 t17408))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20906 t17277)
(.left true 767670898437500000000000000
(.stop 127 t15133 t17277)
(.stop 127 t15136 t17277)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t15486 t17407)
(.stop 159 t15487 t17407))
(.left true 767670898437500000000000000
(.stop 191 t15486 t17408)
(.stop 191 t15487 t17408))))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15113 t17402)
(.left false 781250000000000000000000000
(.stop 191 t15114 t17402)
(.stop 191 t15115 t17402)))
(.left true 663256835937500000000000000
(.stop 319 t15113 t17401)
(.left false 781250000000000000000000000
(.stop 255 t15114 t17401)
(.stop 255 t15115 t17401))))
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15113 t17404)
(.left false 781250000000000000000000000
(.stop 191 t15114 t17404)
(.stop 191 t15115 t17404)))
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15204 t17403)
(.stop 191 t15205 t17403))
(.left false 781250000000000000000000000
(.stop 319 t15114 t17403)
(.stop 255 t15115 t17403)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15140 t17402)
(.stop 319 t15141 t17402))
(.left true 663256835937500000000000000
(.stop 191 t15140 t17404)
(.stop 359 t15141 t17404)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15140 t17401)
(.left false 843750000000000000000000000
(.stop 191 t15122 t17401)
(.stop 191 t15124 t17401)))
(.left true 663256835937500000000000000
(.stop 255 t15140 t17403)
(.left false 843750000000000000000000000
(.stop 191 t15122 t17403)
(.stop 191 t15124 t17403))))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t15119 t17402)
(.stop 191 t15117 t17402))
(.left false 781250000000000000000000000
(.stop 255 t15119 t17401)
(.stop 255 t15117 t17401)))
(.left false 781250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15120 t17402)
(.stop 191 t15120 t17401))
(.right true 131250000000000000000000000
(.stop 159 t15118 t17402)
(.stop 191 t15118 t17401))))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t15119 t17404)
(.stop 191 t15117 t17404))
(.left false 781250000000000000000000000
(.stop 319 t15119 t17403)
(.stop 255 t15117 t17403)))
(.right true 131250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t15120 t17404)
(.stop 191 t15118 t17404))
(.left false 781250000000000000000000000
(.stop 255 t15120 t17403)
(.stop 255 t15118 t17403)))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15131 t17402)
(.stop 159 t15133 t17402))
(.left false 843750000000000000000000000
(.stop 159 t15132 t17402)
(.stop 159 t15136 t17402)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t15131 t17401)
(.stop 191 t15133 t17401))
(.left false 843750000000000000000000000
(.stop 191 t15132 t17401)
(.stop 191 t15136 t17401))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t15131 t17404)
(.stop 159 t15133 t17404))
(.left false 843750000000000000000000000
(.stop 159 t15132 t17404)
(.stop 159 t15136 t17404)))
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t15131 t17403)
(.stop 191 t15133 t17403))
(.left false 843750000000000000000000000
(.stop 191 t15132 t17403)
(.stop 191 t15136 t17403))))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17269)
(.stop 127 t15147 t17269))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17269)
(.stop 127 t15149 t17269)))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17346)
(.stop 127 t15147 t17346))
(.left true 524433593750000000000000000
(.stop 95 t15146 t17347)
(.stop 127 t15147 t17347)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15148 t17346)
(.stop 127 t15149 t17346))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17347)
(.stop 127 t15149 t17347)))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t15146 t17123)
(.stop 127 t15148 t17123))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t15147 t17420)
(.stop 159 t15147 t17419))
(.stop 159 t15149 t17123)))
(.left true 524433593750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t15146 t17124)
(.stop 127 t15148 t17124))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t15147 t17422)
(.stop 159 t15147 t17421))
(.right true 131250000000000000000000000
(.stop 127 t15149 t17422)
(.stop 127 t15149 t17421))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15154 t17423)
(.stop 127 t15155 t17423))
(.left false 906250000000000000000000000
(.stop 127 t15154 t17424)
(.stop 127 t15155 t17424)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t15154 t17346)
(.stop 159 t15155 t17346))
(.left true 663256835937500000000000000
(.stop 127 t15188 t17347)
(.stop 159 t15240 t17347))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t20908 t17423)
(.stop 127 t20908 t17424))
(.right false 428750000000000000000000000
(.stop 127 t20909 t17423)
(.stop 127 t20909 t17424)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20908 t17346)
(.stop 159 t20909 t17346))
(.left false 906250000000000000000000000
(.stop 159 t20908 t17347)
(.stop 159 t20909 t17347)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15182 t17423)
(.stop 127 t15183 t17423))
(.left false 968750000000000000000000000
(.stop 127 t15182 t17424)
(.stop 127 t15183 t17424)))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15182 t17346)
(.stop 127 t15183 t17346))
(.left false 968750000000000000000000000
(.stop 159 t15182 t17347)
(.stop 127 t15183 t17347))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.right false 428750000000000000000000000
(.stop 159 t15469 t17423)
(.left true 767670898437500000000000000
(.stop 127 t15170 t17424)
(.stop 127 t15184 t17424)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15175 t17423)
(.stop 127 t15185 t17423))
(.left true 767670898437500000000000000
(.stop 127 t15175 t17424)
(.stop 127 t15185 t17424))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15469 t17346)
(.stop 159 t15470 t17346))
(.left false 968750000000000000000000000
(.stop 159 t15469 t17347)
(.stop 159 t15470 t17347))))))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t17420)
(.stop 191 t15240 t17420))
(.left true 663256835937500000000000000
(.stop 159 t15188 t17419)
(.stop 255 t15240 t17419)))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t15156 t17420)
(.stop 159 t15158 t17420))
(.left false 906250000000000000000000000
(.stop 159 t15156 t17419)
(.stop 159 t15158 t17419)))
(.left false 906250000000000000000000000
(.stop 191 t15157 t17123)
(.stop 191 t15161 t17123))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t17422)
(.stop 191 t15240 t17422))
(.left true 663256835937500000000000000
(.stop 159 t15188 t17421)
(.stop 255 t15240 t17421)))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 319 t20910 t17422)
(.stop 319 t20911 t17422))
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t15156 t17421)
(.stop 159 t15158 t17421))
(.stop 319 t20911 t17421)))))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15201 t17420)
(.stop 159 t15232 t17420))
(.left true 663256835937500000000000000
(.stop 127 t15201 t17419)
(.stop 159 t15232 t17419)))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t15469 t17420)
(.stop 191 t15470 t17420))
(.left true 767670898437500000000000000
(.stop 255 t15241 t17419)
(.stop 255 t15488 t17419))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.stop 319 t15466 t17422)
(.stop 255 t15466 t17421))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t15241 t17422)
(.stop 255 t15488 t17422))
(.left true 767670898437500000000000000
(.stop 255 t15241 t17421)
(.stop 255 t15488 t17421))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17277)
(.stop 127 t15147 t17277))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17277)
(.stop 127 t15149 t17277)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t17276)
(.stop 159 t15147 t17276))
(.left true 524433593750000000000000000
(.stop 127 t15148 t17276)
(.stop 159 t15149 t17276))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 255 t15239 t17130)
(.left false 937500000000000000000000000
(.stop 127 t15146 t17129)
(.stop 127 t15148 t17129)))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t15147 t17402)
(.stop 159 t15147 t17404))
(.right false 600250000000000000000000000
(.stop 159 t15147 t17401)
(.stop 159 t15147 t17403)))
(.right true 131250000000000000000000000
(.stop 191 t15149 t17130)
(.stop 255 t15149 t17129)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15150 t17277)
(.stop 127 t15151 t17277))
(.left true 663256835937500000000000000
(.stop 127 t15152 t17277)
(.stop 127 t15153 t17277)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15188 t17407)
(.stop 159 t15240 t17407))
(.left true 663256835937500000000000000
(.stop 127 t15188 t17408)
(.stop 159 t15240 t17408))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15156 t17277)
(.stop 127 t15157 t17277))
(.left true 767670898437500000000000000
(.stop 191 t15158 t17277)
(.stop 159 t15161 t17277)))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t20908 t17407)
(.stop 159 t20909 t17407))
(.left true 767670898437500000000000000
(.stop 191 t20910 t17408)
(.stop 159 t20911 t17408)))))
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.left false 968750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15166 t17277)
(.stop 127 t15167 t17277))
(.right true 32812500000000000000000000
(.stop 127 t15183 t17618)
(.stop 127 t15183 t17617)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 95 t15170 t17618)
(.stop 127 t15170 t17617))
(.right false 600250000000000000000000000
(.stop 127 t15184 t17621)
(.stop 127 t15184 t17622)))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 95 t15175 t17618)
(.stop 127 t15175 t17617))
(.right false 600250000000000000000000000
(.stop 127 t15185 t17621)
(.stop 127 t15185 t17622)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15182 t17407)
(.stop 127 t15183 t17407))
(.stop 255 t15466 t17408))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15469 t17407)
(.stop 159 t15470 t17407))
(.left false 968750000000000000000000000
(.stop 159 t15469 t17408)
(.stop 159 t15470 t17408))))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t17402)
(.stop 191 t15240 t17402))
(.left true 663256835937500000000000000
(.stop 159 t15188 t17404)
(.stop 191 t15240 t17404)))
(.right false 600250000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t17401)
(.stop 255 t15240 t17401))
(.left true 663256835937500000000000000
(.stop 191 t15188 t17403)
(.stop 255 t15240 t17403))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 255 t15466 t17402)
(.stop 255 t15466 t17404))
(.right false 600250000000000000000000000
(.stop 255 t15466 t17401)
(.stop 255 t15466 t17403))))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 319 t20910 t17402)
(.stop 255 t20911 t17402))
(.left true 767670898437500000000000000
(.stop 319 t20910 t17404)
(.stop 255 t20911 t17404)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 359 t20910 t17401)
(.stop 319 t20911 t17401))
(.left true 767670898437500000000000000
(.stop 319 t20910 t17403)
(.stop 319 t20911 t17403))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t15241 t17402)
(.stop 191 t15488 t17402))
(.left true 767670898437500000000000000
(.stop 191 t15241 t17404)
(.stop 191 t15488 t17404)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15241 t17401)
(.stop 255 t15488 t17401))
(.left true 767670898437500000000000000
(.stop 255 t15241 t17403)
(.stop 255 t15488 t17403)))))))))))
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15473 t17327)
(.left false 781250000000000000000000000
(.stop 95 t15244 t17329)
(.stop 95 t15245 t17329)))
(.stop 63 t15248 t17100))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t20912 t17327)
(.stop 95 t20913 t17327))
(.left false 843750000000000000000000000
(.stop 127 t20912 t17329)
(.left true 881577148437500000000000000
(.stop 95 t15251 t17329)
(.stop 95 t15252 t17329))))
(.stop 127 t15253 t17100)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t17337)
(.stop 95 t15245 t17337))
(.left true 881577148437500000000000000
(.stop 95 t15263 t17336)
(.stop 95 t15255 t17336)))
(.right true 105000000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t17122)
(.stop 127 t15245 t17122))
(.left true 881577148437500000000000000
(.stop 159 t15263 t17121)
(.stop 95 t15255 t17121))))
(.right false 257250000000000000000000000
(.stop 95 t15248 t17105)
(.stop 95 t15248 t17106)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20912 t17337)
(.left true 881577148437500000000000000
(.stop 95 t15251 t17337)
(.stop 95 t15252 t17337)))
(.left false 843750000000000000000000000
(.stop 127 t20912 t17336)
(.left true 881577148437500000000000000
(.stop 95 t15251 t17336)
(.stop 95 t15252 t17336))))
(.stop 95 t15253 t17105))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15249 t17122)
(.stop 95 t15250 t17122))
(.left true 881577148437500000000000000
(.stop 127 t15251 t17122)
(.stop 95 t15252 t17122)))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t15249 t17121)
(.stop 127 t15251 t17121))
(.stop 127 t15491 t17121)))
(.right true 105000000000000000000000000
(.stop 95 t15253 t17122)
(.stop 95 t15253 t17121))))))
(.left false 812500000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t15258 t17100)
(.stop 127 t15258 t17101))
(.right false 171500000000000000000000000
(.stop 95 t20914 t17100)
(.left true 1207871093750000000000000000
(.stop 63 t15261 t17101)
(.stop 47 t15262 t17101)))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t17269)
(.stop 95 t15245 t17269))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15263 t17346)
(.stop 95 t15255 t17346))
(.left true 881577148437500000000000000
(.stop 127 t15263 t17347)
(.stop 95 t15255 t17347))))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t15263 t17123)
(.stop 95 t15255 t17123))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t15254 t17124)
(.stop 159 t15246 t17124))
(.stop 127 t15255 t17124))))
(.right true 105000000000000000000000000
(.stop 127 t15248 t17112)
(.right false 428750000000000000000000000
(.stop 95 t15248 t17123)
(.stop 95 t15248 t17124))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20912 t17269)
(.left true 881577148437500000000000000
(.stop 95 t15251 t17269)
(.stop 95 t15252 t17269)))
(.right false 428750000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20912 t17346)
(.stop 127 t20913 t17346))
(.left false 843750000000000000000000000
(.stop 127 t20912 t17347)
(.stop 127 t20913 t17347))))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t15249 t17123)
(.stop 159 t15251 t17123))
(.stop 127 t15491 t17123))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15249 t17124)
(.stop 159 t15251 t17124))
(.stop 159 t15491 t17124))))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t15253 t17269)
(.stop 127 t15253 t17268))
(.right false 428750000000000000000000000
(.stop 95 t15253 t17123)
(.stop 127 t15253 t17124)))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t17277)
(.stop 95 t15245 t17277))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t15263 t17407)
(.stop 127 t15263 t17408))
(.stop 127 t15255 t17276)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15254 t17302)
(.stop 159 t15246 t17302))
(.stop 127 t15255 t17302))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 255 t15254 t17303)
(.right true 131250000000000000000000000
(.stop 159 t15246 t17404)
(.stop 159 t15246 t17403)))
(.stop 159 t15255 t17303))))
(.right true 105000000000000000000000000
(.stop 127 t15248 t17114)
(.right false 600250000000000000000000000
(.stop 127 t15248 t17302)
(.stop 127 t15248 t17303))))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20912 t17277)
(.stop 127 t20913 t17277))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t15492 t17407)
(.stop 127 t15492 t17408))
(.stop 127 t15491 t17276)))
(.right true 61250000000000000000000000
(.stop 95 t15253 t17277)
(.stop 127 t15253 t17276)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t15249 t17302)
(.stop 191 t15251 t17302))
(.stop 159 t15491 t17302))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 319 t15492 t17404)
(.left false 843750000000000000000000000
(.stop 159 t15249 t17403)
(.stop 159 t15251 t17403)))
(.left false 843750000000000000000000000
(.stop 127 t15250 t17303)
(.stop 127 t15252 t17303))))
(.right false 600250000000000000000000000
(.stop 127 t15253 t17302)
(.stop 127 t15253 t17303))))))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t17107)
(.stop 47 t15260 t17107))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t17107)
(.stop 47 t15262 t17107)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t17109)
(.stop 47 t15260 t17109))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t17109)
(.stop 47 t15262 t17109))))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t20915 t17327)
(.stop 127 t20916 t17327))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t17329)
(.stop 95 t15268 t17329))
(.left true 881577148437500000000000000
(.stop 159 t15269 t17329)
(.stop 95 t15272 t17329))))
(.right false 85750000000000000000000000
(.stop 95 t15481 t17327)
(.stop 127 t15481 t17329)))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15281 t17327)
(.stop 95 t15277 t17327))
(.left true 881577148437500000000000000
(.stop 95 t15282 t17327)
(.stop 95 t15280 t17327)))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t15281 t17368)
(.stop 127 t15281 t17369))
(.stop 95 t15277 t17329))
(.left true 881577148437500000000000000
(.right true 105000000000000000000000000
(.stop 127 t15282 t17364)
(.stop 127 t15282 t17363))
(.stop 127 t15280 t17329))))
(.right false 85750000000000000000000000
(.stop 127 t15483 t17327)
(.left false 968750000000000000000000000
(.stop 95 t15285 t17329)
(.stop 95 t15302 t17329)))))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t17337)
(.stop 95 t15268 t17337))
(.left true 881577148437500000000000000
(.stop 127 t15269 t17337)
(.stop 95 t15272 t17337)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t17336)
(.stop 95 t15268 t17336))
(.left true 881577148437500000000000000
(.stop 127 t15269 t17336)
(.stop 95 t15272 t17336))))
(.right true 105000000000000000000000000
(.stop 127 t15481 t17337)
(.stop 127 t15481 t17336)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t20915 t17384)
(.stop 127 t20915 t17383))
(.right true 61250000000000000000000000
(.stop 127 t20916 t17384)
(.stop 159 t20916 t17383)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t17121)
(.stop 95 t15268 t17121))
(.left true 881577148437500000000000000
(.stop 127 t15269 t17121)
(.stop 127 t15272 t17121))))
(.right true 105000000000000000000000000
(.stop 127 t15481 t17122)
(.stop 127 t15481 t17121))))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t15281 t17376)
(.stop 127 t15281 t17375))
(.stop 95 t15277 t17337))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t15282 t17376)
(.stop 127 t15282 t17375))
(.stop 127 t15280 t17337)))
(.left false 968750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t15480 t17373)
(.stop 127 t15480 t17374))
(.right false 214375000000000000000000000
(.stop 127 t15311 t17373)
(.stop 127 t15311 t17374))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t15285 t17337)
(.stop 95 t15302 t17337))
(.left false 968750000000000000000000000
(.stop 95 t15285 t17336)
(.stop 95 t15302 t17336))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t15480 t17384)
(.stop 159 t15480 t17383))
(.right true 61250000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15282 t17384)
(.stop 95 t15280 t17384))
(.stop 159 t15311 t17383)))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15281 t17121)
(.stop 127 t15277 t17121))
(.left true 881577148437500000000000000
(.stop 159 t15282 t17121)
(.stop 127 t15280 t17121))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t15285 t17122)
(.stop 127 t15302 t17122))
(.stop 255 t15483 t17121))))))
(.left false 937500000000000000000000000
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15303 t17100)
(.stop 47 t15304 t17100))
(.left true 1207871093750000000000000000
(.stop 127 t15303 t17101)
(.stop 47 t15304 t17101)))
(.right false 171500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15305 t17100)
(.stop 47 t15306 t17100))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t15305 t17105)
(.stop 95 t15305 t17106))
(.stop 47 t15306 t17101)))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t17269)
(.stop 95 t15268 t17269))
(.left true 881577148437500000000000000
(.stop 159 t15269 t17269)
(.stop 95 t15272 t17269)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20915 t17346)
(.stop 159 t20916 t17346))
(.left false 906250000000000000000000000
(.stop 127 t20915 t17347)
(.stop 159 t20916 t17347))))
(.right true 61250000000000000000000000
(.stop 127 t15481 t17269)
(.right false 428750000000000000000000000
(.stop 127 t15481 t17346)
(.stop 127 t15481 t17347))))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t15267 t17123)
(.stop 159 t15269 t17123))
(.stop 159 t15493 t17123))
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t15267 t17124)
(.stop 191 t15269 t17124))
(.stop 191 t15493 t17124)))
(.right false 428750000000000000000000000
(.stop 127 t15481 t17123)
(.stop 159 t15481 t17124))))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.stop 95 t15281 t17423)
(.stop 127 t15281 t17424))
(.stop 127 t15277 t17269))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t15282 t17423)
(.stop 127 t15282 t17424))
(.stop 127 t15280 t17269)))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t15480 t17346)
(.stop 159 t15311 t17346))
(.left false 968750000000000000000000000
(.stop 159 t15480 t17347)
(.stop 159 t15311 t17347))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t15285 t17269)
(.stop 127 t15302 t17269))
(.right false 428750000000000000000000000
(.stop 127 t15483 t17346)
(.stop 127 t15483 t17347))))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15281 t17123)
(.stop 127 t15277 t17123))
(.left true 881577148437500000000000000
(.stop 159 t15282 t17123)
(.stop 127 t15280 t17123)))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 191 t15310 t17422)
(.stop 255 t15310 t17421))
(.left false 968750000000000000000000000
(.stop 127 t15277 t17124)
(.stop 127 t15280 t17124))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15285 t17123)
(.stop 127 t15302 t17123))
(.left false 968750000000000000000000000
(.stop 127 t15285 t17124)
(.stop 127 t15302 t17124))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t17277)
(.stop 95 t15268 t17277))
(.left true 881577148437500000000000000
(.stop 127 t15269 t17277)
(.stop 95 t15272 t17277)))
(.left false 906250000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t20915 t17407)
(.stop 127 t20915 t17408))
(.right false 600250000000000000000000000
(.stop 159 t20916 t17407)
(.stop 159 t20916 t17408))))
(.right true 61250000000000000000000000
(.stop 127 t15481 t17277)
(.stop 159 t15481 t17276)))
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15281 t17277)
(.stop 95 t15277 t17277))
(.left true 881577148437500000000000000
(.stop 159 t15282 t17277)
(.stop 127 t15280 t17277)))
(.left false 968750000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t15480 t17407)
(.stop 159 t15480 t17408))
(.right false 600250000000000000000000000
(.stop 159 t15311 t17407)
(.stop 159 t15311 t17408))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t15285 t17277)
(.stop 95 t15302 t17277))
(.left false 968750000000000000000000000
(.stop 127 t15285 t17276)
(.stop 127 t15302 t17276)))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 255 t20917 t17402)
(.stop 255 t20917 t17401))
(.left false 906250000000000000000000000
(.stop 127 t15268 t17302)
(.stop 127 t15272 t17302)))
(.right true 131250000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t20917 t17404)
(.stop 159 t15493 t17404))
(.left true 881577148437500000000000000
(.stop 255 t20917 t17403)
(.stop 159 t15493 t17403))))
(.right false 600250000000000000000000000
(.stop 159 t15481 t17302)
(.left true 1004975585937500000000000000
(.stop 127 t15307 t17303)
(.stop 95 t15308 t17303))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t15480 t17402)
(.stop 159 t15311 t17402))
(.left true 881577148437500000000000000
(.stop 191 t15310 t17401)
(.stop 159 t15309 t17401)))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t15480 t17404)
(.stop 159 t15311 t17404))
(.left true 881577148437500000000000000
(.stop 191 t15310 t17403)
(.stop 159 t15309 t17403))))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15285 t17302)
(.stop 127 t15302 t17302))
(.left true 1004975585937500000000000000
(.stop 159 t15494 t17303)
(.stop 95 t15312 t17303)))))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15303 t17112)
(.stop 95 t15303 t17111))
(.stop 47 t15304 t17107))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15305 t17112)
(.stop 95 t15305 t17111))
(.stop 63 t15306 t17107)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15303 t17114)
(.stop 95 t15303 t17113))
(.stop 63 t15304 t17109))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t15305 t17114)
(.stop 95 t15305 t17113))
(.stop 63 t15306 t17109))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t15315 t17241)
(.stop 23 t15316 t17241))
(.left true 1677734375000000000000000000
(.stop 31 t15315 t17253)
(.stop 23 t15316 t17253)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t15317 t17241)
(.stop 31 t15318 t17241))
(.left true 1677734375000000000000000000
(.stop 47 t15317 t17253)
(.stop 31 t15318 t17253))))
(.left false 625000000000000000000000000
(.stop 23 t15319 t17315)
(.stop 31 t15320 t17315)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t15321 t17315)
(.stop 23 t15322 t17315))
(.left false 625000000000000000000000000
(.stop 15 t15323 t17315)
(.stop 15 t15324 t17315))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t15325 t17241)
(.stop 31 t15326 t17241))
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t15327 t17253)
(.stop 47 t15328 t17253))
(.stop 31 t15326 t17253)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t15329 t17241)
(.stop 47 t15330 t17241))
(.stop 47 t15331 t17241))
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t15329 t17253)
(.right false 514500000000000000000000000
(.stop 47 t15330 t17107)
(.stop 47 t15330 t17109)))
(.stop 47 t15331 t17253))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t15332 t17315)
(.stop 23 t15333 t17315))
(.left true 2437109375000000000000000000
(.stop 31 t15334 t17315)
(.stop 23 t15335 t17315))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t15336 t17315)
(.stop 15 t15337 t17315))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t15338 t17315)
(.stop 15 t15339 t17315))
(.left true 4411484375000000000000000000
(.stop 15 t15340 t17315)
(.stop 11 t15341 t17315))))))))

theorem tree01_ok : Route.test 92 359 61361412722342 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14747 t17727)
(.left true 310859375000000000000000000
(.stop 63 t14749 t17727)
(.stop 63 t14750 t17727)))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14751 t17131)
(.stop 95 t14751 t17132))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t14753 t17131)
(.stop 63 t14753 t17132))
(.stop 63 t14754 t17727))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t14747 t17133)
(.left false 62500000000000000000000000
(.stop 95 t15345 t17731)
(.stop 95 t15346 t17731)))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t14749 t17133)
(.stop 63 t14750 t17133))
(.left true 310859375000000000000000000
(.stop 95 t14749 t17731)
(.stop 95 t14750 t17731))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t15343 t17133)
(.stop 127 t15344 t17133))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15343 t17137)
(.stop 95 t15343 t17138))
(.right true 163750000000000000000000000
(.stop 63 t15344 t17137)
(.stop 159 t15344 t17138))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14755 t17133)
(.stop 95 t14756 t17133))
(.stop 95 t14754 t17133))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t14755 t17731)
(.right true 163750000000000000000000000
(.stop 63 t14756 t17137)
(.stop 95 t14756 t17138)))
(.left false 187500000000000000000000000
(.stop 95 t14757 t17731)
(.stop 95 t14758 t17731)))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t15345 t17166)
(.right true 163750000000000000000000000
(.stop 63 t15346 t17159)
(.stop 127 t15346 t17160)))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15345 t17167)
(.stop 127 t15345 t17168))
(.right true 163750000000000000000000000
(.stop 95 t15346 t17167)
(.left true 158984375000000000000000000
(.stop 95 t20918 t17168)
(.stop 127 t20919 t17168)))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t15347 t17166)
(.stop 95 t15348 t17166))
(.left false 62500000000000000000000000
(.stop 127 t15347 t17162)
(.left true 258652343750000000000000000
(.stop 127 t15353 t17162)
(.stop 95 t15354 t17162))))
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t15349 t17166)
(.stop 95 t15350 t17166))
(.left false 62500000000000000000000000
(.stop 95 t15349 t17162)
(.left true 372558593750000000000000000
(.stop 95 t15355 t17162)
(.stop 63 t15356 t17162))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15343 t17159)
(.left true 158984375000000000000000000
(.stop 95 t15357 t17160)
(.stop 127 t15358 t17160)))
(.right true 163750000000000000000000000
(.stop 95 t15344 t17159)
(.left true 158984375000000000000000000
(.stop 127 t15359 t17160)
(.stop 159 t15360 t17160))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15343 t17167)
(.left true 158984375000000000000000000
(.stop 127 t15357 t17168)
(.left false 156250000000000000000000000
(.stop 127 t20920 t17168)
(.stop 127 t20921 t17168))))
(.right true 163750000000000000000000000
(.stop 95 t15344 t17167)
(.left true 158984375000000000000000000
(.stop 127 t15359 t17168)
(.right true 193437500000000000000000000
(.stop 95 t15360 t17173)
(.stop 127 t15360 t17174))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14755 t17159)
(.stop 127 t14755 t17160))
(.right true 163750000000000000000000000
(.stop 95 t14756 t17159)
(.left true 258652343750000000000000000
(.stop 127 t15351 t17160)
(.stop 95 t15352 t17160))))
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15361 t17167)
(.stop 127 t15361 t17168))
(.right true 163750000000000000000000000
(.stop 63 t15362 t17167)
(.stop 127 t15362 t17168)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15351 t17167)
(.stop 191 t15351 t17168))
(.right true 163750000000000000000000000
(.stop 63 t15352 t17167)
(.left false 218750000000000000000000000
(.stop 127 t20922 t17168)
(.stop 127 t20923 t17168))))))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t15363 t17166)
(.stop 63 t15364 t17166))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15363 t17167)
(.stop 95 t15363 t17168))
(.stop 95 t15364 t17162)))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t15365 t17166)
(.stop 95 t15366 t17166))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15365 t17167)
(.left false 218750000000000000000000000
(.stop 95 t20924 t17168)
(.stop 127 t20925 t17168)))
(.right true 163750000000000000000000000
(.stop 63 t15366 t17167)
(.stop 127 t15366 t17168))))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15345 t17183)
(.left true 158984375000000000000000000
(.stop 95 t20926 t17184)
(.stop 127 t20927 t17184)))
(.left true 158984375000000000000000000
(.stop 95 t20926 t17180)
(.right true 163750000000000000000000000
(.stop 63 t20927 t17190)
(.stop 127 t20927 t17192))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t20918 t17179)
(.right true 163750000000000000000000000
(.stop 63 t20919 t17183)
(.stop 159 t20919 t17184)))
(.left true 158984375000000000000000000
(.stop 127 t20918 t17180)
(.right true 163750000000000000000000000
(.stop 63 t20919 t17190)
(.stop 159 t20919 t17192)))))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t20928 t17179)
(.stop 95 t20929 t17179))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t20928 t17190)
(.stop 127 t20928 t17192))
(.right true 163750000000000000000000000
(.stop 63 t20929 t17190)
(.right true 193437500000000000000000000
(.stop 63 t20929 t17780)
(.stop 95 t20929 t17781)))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15353 t17183)
(.stop 127 t15353 t17184))
(.right true 163750000000000000000000000
(.stop 63 t15354 t17183)
(.left false 93750000000000000000000000
(.stop 95 t20930 t17184)
(.stop 95 t20931 t17184))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15353 t17190)
(.left false 93750000000000000000000000
(.stop 127 t20932 t17192)
(.stop 127 t20933 t17192)))
(.right true 163750000000000000000000000
(.stop 63 t15354 t17190)
(.left false 93750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t20930 t17780)
(.stop 95 t20930 t17781))
(.right true 193437500000000000000000000
(.stop 63 t20931 t17780)
(.stop 127 t20931 t17781)))))))
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t20934 t17179)
(.stop 95 t20935 t17179))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t20934 t17190)
(.left false 31250000000000000000000000
(.stop 95 t20936 t17192)
(.stop 95 t20937 t17192)))
(.stop 95 t20935 t17180)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15355 t17183)
(.stop 127 t15355 t17184))
(.stop 95 t15356 t17179))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15355 t17190)
(.left false 93750000000000000000000000
(.stop 127 t20938 t17192)
(.right true 193437500000000000000000000
(.stop 63 t20939 t17780)
(.stop 127 t20939 t17781))))
(.right true 163750000000000000000000000
(.stop 63 t15356 t17190)
(.left false 93750000000000000000000000
(.stop 95 t20940 t17192)
(.left true 406967773437500000000000000
(.stop 95 t20941 t17192)
(.stop 95 t20942 t17192)))))))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t15357 t17179)
(.right true 163750000000000000000000000
(.stop 95 t15358 t17183)
(.left false 156250000000000000000000000
(.stop 127 t20920 t17184)
(.stop 127 t20921 t17184))))
(.left true 158984375000000000000000000
(.stop 127 t15357 t17180)
(.left false 156250000000000000000000000
(.stop 191 t20920 t17180)
(.right true 163750000000000000000000000
(.stop 95 t20921 t17190)
(.stop 127 t20921 t17192)))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t15359 t17179)
(.right true 163750000000000000000000000
(.stop 95 t15360 t17183)
(.left false 218750000000000000000000000
(.stop 159 t20943 t17184)
(.stop 159 t20944 t17184))))
(.left true 158984375000000000000000000
(.stop 127 t15359 t17180)
(.right true 163750000000000000000000000
(.stop 95 t15360 t17190)
(.left false 218750000000000000000000000
(.stop 159 t20943 t17192)
(.stop 159 t20944 t17192))))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15361 t17183)
(.left false 156250000000000000000000000
(.stop 127 t20945 t17184)
(.stop 127 t20946 t17184)))
(.right true 163750000000000000000000000
(.stop 63 t15362 t17183)
(.left false 156250000000000000000000000
(.stop 127 t20947 t17184)
(.right true 193437500000000000000000000
(.stop 95 t20948 t17225)
(.stop 127 t20948 t17226)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15361 t17190)
(.left false 156250000000000000000000000
(.stop 127 t20945 t17192)
(.stop 127 t20946 t17192)))
(.right true 163750000000000000000000000
(.stop 63 t15362 t17190)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20947 t17780)
(.right false 643125000000000000000000000
(.stop 95 t20947 t17784)
(.stop 127 t20947 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t20948 t17780)
(.right false 643125000000000000000000000
(.stop 127 t20948 t17784)
(.stop 127 t20948 t17785)))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15351 t17183)
(.left false 218750000000000000000000000
(.stop 127 t20949 t17184)
(.stop 159 t20950 t17184)))
(.right true 163750000000000000000000000
(.stop 63 t15352 t17183)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20922 t17225)
(.stop 127 t20922 t17226))
(.right true 193437500000000000000000000
(.stop 95 t20923 t17225)
(.stop 159 t20923 t17226)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15351 t17190)
(.left false 218750000000000000000000000
(.stop 159 t20949 t17192)
(.stop 159 t20950 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t15352 t17190)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20922 t17780)
(.right false 643125000000000000000000000
(.stop 127 t20922 t17784)
(.stop 159 t20922 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t20923 t17780)
(.right false 643125000000000000000000000
(.stop 127 t20923 t17784)
(.stop 191 t20923 t17785))))))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15363 t17183)
(.left false 156250000000000000000000000
(.stop 95 t20951 t17184)
(.right true 193437500000000000000000000
(.stop 63 t20952 t17225)
(.stop 95 t20952 t17226))))
(.right true 163750000000000000000000000
(.stop 63 t15364 t17183)
(.left false 156250000000000000000000000
(.stop 95 t20953 t17184)
(.stop 95 t20954 t17184))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15363 t17190)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t20951 t17780)
(.right false 643125000000000000000000000
(.stop 95 t20951 t17784)
(.stop 95 t20951 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t20952 t17780)
(.right false 643125000000000000000000000
(.stop 95 t20952 t17784)
(.left true 340522460937500000000000000
(.stop 127 t20955 t17785)
(.stop 127 t20956 t17785))))))
(.right true 163750000000000000000000000
(.stop 63 t15364 t17190)
(.left false 156250000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t20957 t17780)
(.stop 95 t20957 t17781))
(.stop 95 t20958 t17192))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t20959 t17780)
(.right false 643125000000000000000000000
(.stop 95 t20959 t17784)
(.stop 95 t20959 t17785)))
(.right true 193437500000000000000000000
(.stop 63 t20960 t17780)
(.stop 95 t20960 t17781)))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15365 t17183)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20924 t17225)
(.stop 127 t20924 t17226))
(.right true 193437500000000000000000000
(.stop 95 t20925 t17225)
(.right false 557375000000000000000000000
(.stop 95 t20925 t17782)
(.stop 127 t20925 t17783)))))
(.right true 163750000000000000000000000
(.stop 63 t15366 t17183)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t20961 t17225)
(.stop 95 t20961 t17226))
(.right true 193437500000000000000000000
(.stop 95 t20962 t17225)
(.left true 406967773437500000000000000
(.stop 95 t20963 t17226)
(.stop 95 t20964 t17226))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15365 t17190)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20924 t17780)
(.right false 643125000000000000000000000
(.stop 159 t20924 t17784)
(.left true 340522460937500000000000000
(.stop 159 t20965 t17785)
(.right true 212734375000000000000000000
(.stop 95 t20966 t17885)
(.stop 127 t20966 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t20925 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 127 t20967 t17784)
(.stop 159 t20967 t17785))
(.right false 643125000000000000000000000
(.stop 127 t20968 t17784)
(.right true 212734375000000000000000000
(.stop 95 t20968 t17885)
(.left false 234375000000000000000000000
(.stop 127 t20969 t17886)
(.stop 159 t20970 t17886))))))))
(.right true 163750000000000000000000000
(.stop 63 t15366 t17190)
(.left false 218750000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t20971 t17780)
(.right false 643125000000000000000000000
(.stop 95 t20971 t17784)
(.right true 212734375000000000000000000
(.stop 95 t20971 t17885)
(.stop 127 t20971 t17886))))
(.right true 193437500000000000000000000
(.stop 63 t20972 t17780)
(.right false 643125000000000000000000000
(.stop 95 t20972 t17784)
(.stop 95 t20972 t17785))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t20963 t17780)
(.right false 643125000000000000000000000
(.stop 127 t20963 t17784)
(.right true 212734375000000000000000000
(.stop 95 t20963 t17885)
(.left false 234375000000000000000000000
(.stop 127 t20973 t17886)
(.stop 159 t20974 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t20964 t17780)
(.right false 643125000000000000000000000
(.stop 95 t20964 t17784)
(.right true 212734375000000000000000000
(.stop 95 t20964 t17885)
(.stop 127 t20964 t17886)))))))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t15367 t17727)
(.left true 614609375000000000000000000
(.stop 63 t14759 t17800)
(.stop 47 t14761 t17800)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t14762 t17727)
(.stop 47 t14763 t17727))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t14764 t17800)
(.stop 95 t14765 t17800))
(.stop 63 t14763 t17800))))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t14773 t17801)
(.stop 31 t14775 t17801))
(.left true 1070234375000000000000000000
(.stop 47 t14771 t17801)
(.stop 31 t14772 t17801))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14759 t17166)
(.stop 95 t14759 t17162))
(.stop 47 t14761 t17802))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14764 t17166)
(.stop 95 t14764 t17162))
(.right false 428750000000000000000000000
(.stop 95 t14765 t17166)
(.left true 524433593750000000000000000
(.stop 95 t14766 t17162)
(.stop 63 t14767 t17162))))
(.left false 187500000000000000000000000
(.stop 47 t14768 t17802)
(.stop 63 t14769 t17802))))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 63 t15371 t17179)
(.left true 524433593750000000000000000
(.stop 63 t20975 t17180)
(.stop 63 t20976 t17180)))
(.right false 600250000000000000000000000
(.stop 95 t15372 t17179)
(.left true 524433593750000000000000000
(.stop 95 t20977 t17180)
(.stop 63 t20978 t17180))))
(.stop 63 t14761 t17807))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t20979 t17179)
(.stop 63 t20980 t17179))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t20979 t17190)
(.left false 156250000000000000000000000
(.stop 95 t20981 t17192)
(.stop 95 t20982 t17192)))
(.stop 63 t20980 t17180)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14766 t17183)
(.stop 127 t14766 t17184))
(.left false 218750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t20983 t17190)
(.left true 482905273437500000000000000
(.stop 95 t20984 t17192)
(.stop 95 t20985 t17192)))
(.right true 163750000000000000000000000
(.stop 63 t20986 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t20987 t17780)
(.stop 127 t20987 t17781))
(.stop 95 t20988 t17192)))))
(.right false 600250000000000000000000000
(.stop 63 t14767 t17179)
(.stop 95 t14767 t17180))))
(.left false 187500000000000000000000000
(.stop 63 t14768 t17807)
(.stop 95 t14769 t17807)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t14773 t17802)
(.stop 31 t14775 t17802))
(.left true 1070234375000000000000000000
(.stop 47 t14773 t17807)
(.stop 31 t14775 t17807)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t14771 t17802)
(.stop 47 t14771 t17807))
(.stop 47 t14772 t17812))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14776 t17131)
(.right true 163750000000000000000000000
(.stop 63 t14776 t17143)
(.stop 95 t14776 t17144)))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14777 t17131)
(.left false 312500000000000000000000000
(.stop 95 t14785 t17132)
(.stop 95 t14786 t17132)))
(.right false 85750000000000000000000000
(.stop 63 t14778 t17131)
(.left false 312500000000000000000000000
(.stop 63 t14779 t17132)
(.stop 95 t14780 t17132)))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t15374 t17152)
(.stop 95 t15375 t17152))
(.left false 312500000000000000000000000
(.stop 95 t15374 t17151)
(.stop 127 t15375 t17151)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15374 t17137)
(.right false 300125000000000000000000000
(.stop 95 t15374 t17141)
(.stop 127 t15374 t17142)))
(.right true 163750000000000000000000000
(.stop 95 t15375 t17137)
(.right false 300125000000000000000000000
(.stop 127 t15375 t17141)
(.stop 127 t15375 t17142)))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t14785 t17133)
(.right true 163750000000000000000000000
(.stop 63 t14786 t17134)
(.stop 95 t14786 t17735)))
(.left false 312500000000000000000000000
(.stop 95 t14779 t17133)
(.stop 159 t14780 t17133)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14785 t17137)
(.right false 300125000000000000000000000
(.stop 95 t14785 t17141)
(.stop 95 t14785 t17142)))
(.right true 163750000000000000000000000
(.stop 95 t14786 t17137)
(.right false 300125000000000000000000000
(.stop 95 t14786 t17141)
(.stop 127 t14786 t17142))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t15383 t17731)
(.stop 95 t15384 t17731))
(.left true 372558593750000000000000000
(.stop 159 t14787 t17731)
(.stop 95 t14788 t17731)))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14781 t17131)
(.right true 163750000000000000000000000
(.stop 63 t14781 t17143)
(.stop 95 t14781 t17144)))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t14782 t17131)
(.stop 95 t15376 t17131))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14782 t17143)
(.left false 437500000000000000000000000
(.stop 95 t14789 t17144)
(.stop 95 t14790 t17144)))
(.left false 437500000000000000000000000
(.stop 95 t14783 t17132)
(.stop 95 t14784 t17132)))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14781 t17147)
(.stop 95 t14781 t17135))
(.right true 163750000000000000000000000
(.stop 95 t14781 t17149)
(.stop 159 t14781 t17136)))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14789 t17152)
(.stop 127 t14790 t17152))
(.left false 437500000000000000000000000
(.stop 159 t14789 t17151)
(.right true 163750000000000000000000000
(.stop 95 t14790 t17149)
(.stop 127 t14790 t17136))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14783 t17134)
(.stop 127 t14783 t17735))
(.right true 163750000000000000000000000
(.stop 95 t14784 t17134)
(.right false 214375000000000000000000000
(.stop 95 t14784 t17135)
(.stop 95 t14784 t17136))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14781 t17137)
(.right false 300125000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t15385 t17141)
(.stop 127 t15386 t17141))
(.left false 437500000000000000000000000
(.stop 159 t15385 t17142)
(.stop 159 t15386 t17142))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14789 t17137)
(.right false 300125000000000000000000000
(.stop 127 t14789 t17141)
(.stop 191 t14789 t17142)))
(.right true 163750000000000000000000000
(.stop 95 t14790 t17137)
(.right false 300125000000000000000000000
(.stop 159 t14790 t17141)
(.right true 193437500000000000000000000
(.stop 95 t14790 t17155)
(.stop 127 t14790 t17156)))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14791 t17137)
(.stop 127 t14791 t17138))
(.right true 163750000000000000000000000
(.stop 95 t14792 t17137)
(.stop 95 t14792 t17138)))
(.right true 163750000000000000000000000
(.stop 95 t14784 t17137)
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.stop 95 t14793 t17141)
(.stop 127 t14793 t17142))
(.stop 127 t14794 t17138)))))))))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15374 t17159)
(.left true 158984375000000000000000000
(.stop 127 t15391 t17160)
(.right true 193437500000000000000000000
(.stop 95 t15392 t17169)
(.stop 127 t15392 t17170))))
(.right true 163750000000000000000000000
(.stop 95 t15375 t17159)
(.right true 193437500000000000000000000
(.stop 95 t15375 t17169)
(.stop 191 t15375 t17170))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15374 t17167)
(.left true 158984375000000000000000000
(.stop 127 t15391 t17168)
(.right true 193437500000000000000000000
(.stop 95 t15392 t17173)
(.stop 159 t15392 t17174))))
(.right true 163750000000000000000000000
(.stop 95 t15375 t17167)
(.left true 158984375000000000000000000
(.stop 159 t15393 t17168)
(.right true 193437500000000000000000000
(.stop 95 t15394 t17173)
(.stop 159 t15394 t17174))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14785 t17159)
(.left true 258652343750000000000000000
(.stop 127 t15379 t17160)
(.stop 159 t15380 t17160)))
(.right true 163750000000000000000000000
(.stop 95 t14786 t17159)
(.left true 258652343750000000000000000
(.stop 255 t15381 t17160)
(.right true 193437500000000000000000000
(.stop 95 t15382 t17169)
(.stop 127 t15382 t17170)))))
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15379 t17167)
(.right true 193437500000000000000000000
(.stop 95 t15379 t17173)
(.stop 127 t15379 t17174)))
(.right true 163750000000000000000000000
(.stop 95 t15380 t17167)
(.right true 193437500000000000000000000
(.stop 95 t15380 t17173)
(.stop 159 t15380 t17174))))
(.right true 163750000000000000000000000
(.stop 95 t14786 t17167)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15381 t17173)
(.stop 159 t15381 t17174))
(.right true 193437500000000000000000000
(.stop 95 t15382 t17173)
(.right false 471625000000000000000000000
(.stop 127 t15382 t17833)
(.stop 159 t15382 t17834)))))))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t15383 t17159)
(.stop 127 t15383 t17160))
(.stop 127 t15384 t17166))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15383 t17167)
(.left false 281250000000000000000000000
(.stop 127 t20989 t17168)
(.right true 193437500000000000000000000
(.stop 95 t20990 t17173)
(.stop 127 t20990 t17174))))
(.right true 163750000000000000000000000
(.stop 63 t15384 t17167)
(.left false 281250000000000000000000000
(.stop 95 t20991 t17168)
(.stop 127 t20992 t17168)))))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14787 t17159)
(.right false 385875000000000000000000000
(.stop 95 t14787 t17750)
(.stop 127 t14787 t17751)))
(.right true 163750000000000000000000000
(.stop 95 t14788 t17159)
(.stop 127 t14788 t17160)))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14787 t17167)
(.right true 193437500000000000000000000
(.stop 95 t14787 t17173)
(.left false 343750000000000000000000000
(.stop 127 t20993 t17174)
(.stop 159 t20994 t17174))))
(.right true 163750000000000000000000000
(.stop 95 t14788 t17167)
(.left false 343750000000000000000000000
(.stop 255 t20995 t17168)
(.right true 193437500000000000000000000
(.stop 95 t20996 t17173)
(.stop 127 t20996 t17174)))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14781 t17159)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15385 t17169)
(.stop 191 t15385 t17170))
(.right true 193437500000000000000000000
(.stop 95 t15386 t17169)
(.stop 255 t15386 t17170))))
(.right true 163750000000000000000000000
(.stop 95 t14781 t17167)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15385 t17173)
(.left true 158984375000000000000000000
(.stop 127 t20997 t17174)
(.stop 159 t20998 t17174)))
(.right true 193437500000000000000000000
(.stop 95 t15386 t17173)
(.left true 158984375000000000000000000
(.stop 127 t20999 t17174)
(.stop 159 t21000 t17174))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14789 t17159)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15389 t17169)
(.stop 127 t15389 t17170))
(.right true 193437500000000000000000000
(.stop 95 t15390 t17169)
(.stop 159 t15390 t17170))))
(.right true 163750000000000000000000000
(.stop 95 t14790 t17159)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15387 t17169)
(.stop 127 t15387 t17170))
(.right true 193437500000000000000000000
(.stop 95 t15388 t17169)
(.stop 159 t15388 t17170)))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14789 t17167)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15389 t17173)
(.stop 159 t15389 t17174))
(.right true 193437500000000000000000000
(.stop 95 t15390 t17173)
(.stop 191 t15390 t17174))))
(.right true 163750000000000000000000000
(.stop 95 t14790 t17167)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15387 t17173)
(.stop 159 t15387 t17174))
(.right true 193437500000000000000000000
(.stop 95 t15388 t17173)
(.stop 159 t15388 t17174))))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14791 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14791 t17169)
(.stop 127 t14791 t17170)))
(.right true 163750000000000000000000000
(.stop 95 t14792 t17159)
(.right false 385875000000000000000000000
(.stop 95 t14792 t17750)
(.stop 127 t14792 t17751))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14793 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14793 t17169)
(.stop 159 t14793 t17170)))
(.right true 163750000000000000000000000
(.stop 95 t14794 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14794 t17169)
(.stop 127 t14794 t17170)))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14791 t17167)
(.right true 193437500000000000000000000
(.stop 95 t14791 t17173)
(.right false 471625000000000000000000000
(.stop 127 t14791 t17833)
(.stop 191 t14791 t17834))))
(.right true 163750000000000000000000000
(.stop 95 t14792 t17167)
(.right true 193437500000000000000000000
(.stop 95 t14792 t17173)
(.left false 406250000000000000000000000
(.stop 127 t21001 t17174)
(.stop 127 t21002 t17174)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14793 t17167)
(.right true 193437500000000000000000000
(.stop 95 t14793 t17173)
(.right false 471625000000000000000000000
(.stop 159 t14793 t17833)
(.stop 159 t14793 t17834))))
(.right true 163750000000000000000000000
(.stop 95 t14794 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14794 t17173)
(.right false 471625000000000000000000000
(.stop 127 t14794 t17833)
(.stop 159 t14794 t17834))))))))))
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t15391 t17179)
(.right true 163750000000000000000000000
(.stop 95 t15392 t17183)
(.right true 193437500000000000000000000
(.stop 95 t15392 t17225)
(.stop 159 t15392 t17226))))
(.left true 158984375000000000000000000
(.stop 159 t15391 t17180)
(.right true 163750000000000000000000000
(.stop 95 t15392 t17190)
(.left true 182714843750000000000000000
(.stop 127 t21003 t17192)
(.stop 159 t21004 t17192)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15375 t17183)
(.left true 158984375000000000000000000
(.stop 159 t15393 t17184)
(.right true 193437500000000000000000000
(.stop 95 t15394 t17225)
(.stop 159 t15394 t17226))))
(.left true 158984375000000000000000000
(.stop 159 t15393 t17180)
(.right true 163750000000000000000000000
(.stop 95 t15394 t17190)
(.stop 255 t15394 t17192)))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15379 t17183)
(.right true 193437500000000000000000000
(.stop 95 t15379 t17225)
(.stop 159 t15379 t17226)))
(.right true 163750000000000000000000000
(.stop 95 t15380 t17183)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t21005 t17225)
(.stop 191 t21005 t17226))
(.right true 193437500000000000000000000
(.stop 95 t21006 t17225)
(.stop 191 t21006 t17226)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15379 t17190)
(.left false 281250000000000000000000000
(.stop 159 t21007 t17192)
(.stop 159 t21008 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t15380 t17190)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t21005 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21005 t17784)
(.stop 159 t21005 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t21006 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21006 t17784)
(.stop 159 t21006 t17785)))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15381 t17183)
(.right true 193437500000000000000000000
(.stop 95 t15381 t17225)
(.stop 159 t15381 t17226)))
(.right true 163750000000000000000000000
(.stop 95 t15382 t17183)
(.right true 193437500000000000000000000
(.stop 95 t15382 t17225)
(.left false 343750000000000000000000000
(.stop 191 t21009 t17226)
(.stop 159 t21010 t17226)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15381 t17190)
(.stop 255 t15381 t17192))
(.right true 163750000000000000000000000
(.stop 95 t15382 t17190)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t21009 t17780)
(.stop 191 t21009 t17781))
(.right true 193437500000000000000000000
(.stop 95 t21010 t17780)
(.stop 159 t21010 t17781)))))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15383 t17183)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20989 t17225)
(.right false 557375000000000000000000000
(.stop 127 t20989 t17782)
(.stop 159 t20989 t17783)))
(.right true 193437500000000000000000000
(.stop 95 t20990 t17225)
(.right false 557375000000000000000000000
(.stop 127 t20990 t17782)
(.stop 191 t20990 t17783)))))
(.right true 163750000000000000000000000
(.stop 95 t15384 t17183)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20991 t17225)
(.left true 406967773437500000000000000
(.stop 127 t21011 t17226)
(.stop 95 t21012 t17226)))
(.right true 193437500000000000000000000
(.stop 95 t20992 t17225)
(.left true 406967773437500000000000000
(.stop 159 t21013 t17226)
(.stop 127 t21014 t17226))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15383 t17190)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20989 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 127 t21015 t17784)
(.stop 255 t21015 t17785))
(.right false 643125000000000000000000000
(.stop 159 t21016 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21016 t17885)
(.left false 265625000000000000000000000
(.stop 191 t21017 t17886)
(.stop 255 t21018 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t20990 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 159 t21019 t17784)
(.stop 191 t21019 t17785))
(.right false 643125000000000000000000000
(.stop 159 t21020 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21020 t17885)
(.left false 296875000000000000000000000
(.stop 255 t21021 t17886)
(.stop 191 t21022 t17886))))))))
(.right true 163750000000000000000000000
(.stop 95 t15384 t17190)
(.left false 281250000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21011 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21011 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21011 t17885)
(.left false 265625000000000000000000000
(.stop 191 t21023 t17886)
(.left true 389466552734375000000000000
(.stop 159 t21024 t17886)
(.stop 159 t21025 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t21012 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21012 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21012 t17885)
(.left false 265625000000000000000000000
(.stop 127 t21026 t17886)
(.left true 425062255859375000000000000
(.stop 127 t21027 t17886)
(.stop 127 t21028 t17886)))))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21013 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21013 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21013 t17885)
(.left false 296875000000000000000000000
(.left true 389466552734375000000000000
(.stop 191 t21029 t17886)
(.stop 191 t21030 t17886))
(.left true 389466552734375000000000000
(.stop 191 t21031 t17886)
(.stop 191 t21032 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t21014 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21014 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21014 t17885)
(.left false 296875000000000000000000000
(.left true 425062255859375000000000000
(.stop 159 t21033 t17886)
(.stop 127 t21034 t17886))
(.left true 425062255859375000000000000
(.stop 191 t21035 t17886)
(.stop 159 t21036 t17886)))))))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14787 t17183)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20993 t17225)
(.right false 557375000000000000000000000
(.stop 127 t20993 t17782)
(.stop 255 t20993 t17783)))
(.right true 193437500000000000000000000
(.stop 95 t20994 t17225)
(.right false 557375000000000000000000000
(.stop 159 t20994 t17782)
(.stop 255 t20994 t17783)))))
(.right true 163750000000000000000000000
(.stop 95 t14788 t17183)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20995 t17225)
(.left true 406967773437500000000000000
(.stop 191 t21037 t17226)
(.stop 159 t21038 t17226)))
(.right true 193437500000000000000000000
(.stop 95 t20996 t17225)
(.left true 406967773437500000000000000
(.stop 255 t21039 t17226)
(.stop 191 t21040 t17226))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14787 t17190)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20993 t17780)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 159 t21041 t17784)
(.stop 159 t21041 t17785))
(.right false 643125000000000000000000000
(.stop 191 t21042 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21042 t17885)
(.left false 328125000000000000000000000
(.stop 191 t21043 t17886)
(.stop 159 t21044 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t20994 t17780)
(.left true 340522460937500000000000000
(.stop 191 t21045 t17781)
(.right false 643125000000000000000000000
(.stop 159 t21046 t17784)
(.stop 319 t21046 t17785))))))
(.right true 163750000000000000000000000
(.stop 95 t14788 t17190)
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21037 t17780)
(.right false 643125000000000000000000000
(.stop 191 t21037 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21037 t17885)
(.left false 328125000000000000000000000
(.left true 389466552734375000000000000
(.stop 191 t21047 t17886)
(.stop 255 t21048 t17886))
(.left true 389466552734375000000000000
(.stop 159 t21049 t17886)
(.stop 255 t21050 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t21038 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21038 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21038 t17885)
(.left false 328125000000000000000000000
(.left true 425062255859375000000000000
(.stop 191 t21051 t17886)
(.stop 159 t21052 t17886))
(.left true 425062255859375000000000000
(.stop 191 t21053 t17886)
(.stop 159 t21054 t17886)))))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21039 t17780)
(.right false 643125000000000000000000000
(.stop 255 t21039 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21039 t17885)
(.left true 389466552734375000000000000
(.stop 191 t21055 t17886)
(.left false 359375000000000000000000000
(.stop 191 t21056 t17886)
(.stop 159 t21057 t17886))))))
(.right true 193437500000000000000000000
(.stop 95 t21040 t17780)
(.right false 643125000000000000000000000
(.stop 191 t21040 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21040 t17885)
(.left true 425062255859375000000000000
(.left false 359375000000000000000000000
(.stop 191 t21058 t17886)
(.stop 191 t21059 t17886))
(.left false 359375000000000000000000000
(.stop 191 t21060 t17886)
(.stop 159 t21061 t17886))))))))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15385 t17183)
(.left true 158984375000000000000000000
(.stop 159 t20997 t17184)
(.right true 193437500000000000000000000
(.stop 95 t20998 t17225)
(.stop 159 t20998 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t15386 t17183)
(.left true 158984375000000000000000000
(.stop 159 t20999 t17184)
(.stop 255 t21000 t17184))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15385 t17190)
(.left true 158984375000000000000000000
(.stop 127 t20997 t17192)
(.stop 191 t20998 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t15386 t17190)
(.left true 158984375000000000000000000
(.stop 127 t20999 t17192)
(.stop 191 t21000 t17192)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15389 t17183)
(.stop 255 t15389 t17184))
(.right true 163750000000000000000000000
(.stop 95 t15390 t17183)
(.right true 193437500000000000000000000
(.stop 95 t15390 t17225)
(.stop 255 t15390 t17226))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15389 t17190)
(.stop 191 t15389 t17192))
(.right true 163750000000000000000000000
(.stop 95 t15390 t17190)
(.right true 193437500000000000000000000
(.stop 95 t15390 t17780)
(.stop 319 t15390 t17781)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14790 t17183)
(.left true 258652343750000000000000000
(.stop 191 t15387 t17184)
(.right true 193437500000000000000000000
(.stop 95 t15388 t17225)
(.stop 191 t15388 t17226))))
(.left true 258652343750000000000000000
(.stop 255 t15387 t17180)
(.right true 163750000000000000000000000
(.stop 95 t15388 t17190)
(.right true 193437500000000000000000000
(.stop 95 t15388 t17780)
(.stop 191 t15388 t17781))))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14791 t17183)
(.right true 193437500000000000000000000
(.stop 95 t14791 t17225)
(.left false 406250000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t21062 t17782)
(.stop 191 t21062 t17783))
(.right false 557375000000000000000000000
(.stop 159 t21063 t17782)
(.stop 191 t21063 t17783)))))
(.right true 163750000000000000000000000
(.stop 95 t14792 t17183)
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t21001 t17225)
(.left true 406967773437500000000000000
(.stop 255 t21064 t17226)
(.stop 191 t21065 t17226)))
(.right true 193437500000000000000000000
(.stop 95 t21002 t17225)
(.left true 406967773437500000000000000
(.stop 255 t21066 t17226)
(.stop 191 t21067 t17226))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14791 t17190)
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t21062 t17780)
(.left true 340522460937500000000000000
(.stop 159 t21068 t17781)
(.right false 643125000000000000000000000
(.stop 159 t21069 t17784)
(.stop 191 t21069 t17785))))
(.right true 193437500000000000000000000
(.stop 95 t21063 t17780)
(.left true 340522460937500000000000000
(.stop 159 t21070 t17781)
(.stop 191 t21071 t17781)))))
(.right true 163750000000000000000000000
(.stop 95 t14792 t17190)
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21064 t17780)
(.right false 643125000000000000000000000
(.stop 191 t21064 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21064 t17885)
(.stop 319 t21064 t17886))))
(.right true 193437500000000000000000000
(.stop 95 t21065 t17780)
(.right false 643125000000000000000000000
(.stop 191 t21065 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21065 t17885)
(.left true 425062255859375000000000000
(.stop 255 t21072 t17886)
(.stop 255 t21073 t17886))))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21066 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21066 t17784)
(.stop 255 t21066 t17785)))
(.right true 193437500000000000000000000
(.stop 95 t21067 t17780)
(.right false 643125000000000000000000000
(.stop 191 t21067 t17784)
(.right true 212734375000000000000000000
(.stop 127 t21067 t17885)
(.stop 255 t21067 t17886)))))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14793 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14793 t17225)
(.left true 340522460937500000000000000
(.stop 159 t21074 t17226)
(.stop 255 t21075 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t14794 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14794 t17225)
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.stop 191 t21076 t17226)
(.stop 159 t21077 t17226))
(.left false 468750000000000000000000000
(.stop 191 t21078 t17226)
(.stop 159 t21079 t17226))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14793 t17190)
(.right true 193437500000000000000000000
(.stop 127 t14793 t17780)
(.left true 340522460937500000000000000
(.stop 159 t21074 t17781)
(.stop 255 t21075 t17781))))
(.right true 163750000000000000000000000
(.stop 127 t14794 t17190)
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t21080 t17780)
(.left false 468750000000000000000000000
(.stop 255 t21076 t17781)
(.stop 191 t21077 t17781)))
(.right true 193437500000000000000000000
(.stop 127 t21081 t17780)
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 159 t21078 t17784)
(.stop 255 t21078 t17785))
(.stop 255 t21079 t17781)))))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 127 t14795 t17727)
(.stop 63 t14798 t17727))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14796 t17133)
(.stop 63 t14796 t17731))
(.right false 257250000000000000000000000
(.stop 63 t14797 t17133)
(.stop 95 t14797 t17731)))
(.left false 312500000000000000000000000
(.stop 63 t14799 t17800)
(.stop 95 t14800 t17800))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14801 t17727)
(.right false 85750000000000000000000000
(.stop 63 t14802 t17131)
(.stop 95 t14802 t17132)))
(.left false 437500000000000000000000000
(.stop 63 t14805 t17727)
(.stop 191 t14806 t17727)))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t14801 t17133)
(.left true 524433593750000000000000000
(.stop 95 t14803 t17133)
(.stop 95 t14804 t17133)))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14823 t17731)
(.stop 63 t14824 t17731))
(.left true 524433593750000000000000000
(.stop 159 t14803 t17731)
(.stop 95 t14804 t17731))))
(.left false 437500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t14805 t17133)
(.stop 95 t14805 t17731))
(.right false 257250000000000000000000000
(.stop 95 t14806 t17133)
(.left true 714277343750000000000000000
(.stop 95 t14809 t17731)
(.stop 63 t14810 t17731)))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t14841 t17727)
(.stop 47 t14841 t17800))
(.stop 47 t14842 t17801))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t14845 t17727)
(.stop 47 t14846 t17727))
(.left false 437500000000000000000000000
(.stop 47 t14845 t17800)
(.stop 63 t14846 t17800)))
(.stop 47 t14847 t17801))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14811 t17166)
(.stop 63 t14812 t17166))
(.left true 524433593750000000000000000
(.stop 127 t14811 t17162)
(.stop 63 t14812 t17162)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14813 t17166)
(.stop 63 t14816 t17166))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14813 t17167)
(.left false 343750000000000000000000000
(.stop 95 t21082 t17168)
(.stop 127 t21083 t17168)))
(.stop 95 t14816 t17162))))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14819 t17802)
(.stop 47 t14820 t17802))
(.left true 714277343750000000000000000
(.stop 95 t14817 t17802)
(.stop 63 t14818 t17802))))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t14811 t17183)
(.left false 281250000000000000000000000
(.stop 95 t21084 t17184)
(.left true 482905273437500000000000000
(.stop 127 t21085 t17184)
(.stop 95 t21086 t17184))))
(.left false 281250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t21084 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21087 t17780)
(.right false 643125000000000000000000000
(.stop 95 t21087 t17784)
(.stop 127 t21087 t17785)))
(.stop 95 t21088 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t21089 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21085 t17780)
(.right false 643125000000000000000000000
(.stop 95 t21085 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21085 t17885)
(.stop 159 t21085 t17886))))
(.right true 193437500000000000000000000
(.stop 95 t21086 t17780)
(.stop 95 t21086 t17781))))))
(.right false 600250000000000000000000000
(.stop 95 t14812 t17179)
(.left false 281250000000000000000000000
(.stop 95 t21090 t17180)
(.stop 95 t21091 t17180))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14813 t17183)
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t21092 t17184)
(.stop 95 t21093 t17184))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21094 t17225)
(.stop 127 t21094 t17226))
(.stop 95 t21095 t17184))))
(.right true 163750000000000000000000000
(.stop 95 t14813 t17190)
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21092 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21092 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21092 t17885)
(.left true 463031005859375000000000000
(.stop 159 t21096 t17886)
(.stop 127 t21097 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t21093 t17780)
(.stop 159 t21093 t17781)))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21094 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21094 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21094 t17885)
(.left true 463031005859375000000000000
(.stop 191 t21098 t17886)
(.stop 127 t21099 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t21095 t17780)
(.right false 643125000000000000000000000
(.stop 95 t21095 t17784)
(.stop 127 t21095 t17785)))))))
(.right false 600250000000000000000000000
(.stop 159 t14816 t17179)
(.left false 343750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t21100 t17190)
(.stop 127 t21100 t17192))
(.right true 163750000000000000000000000
(.stop 95 t21101 t17190)
(.left true 568334960937500000000000000
(.stop 95 t21102 t17192)
(.stop 95 t21103 t17192)))))))
(.left false 312500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14819 t17807)
(.stop 63 t14820 t17807))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t14817 t17179)
(.stop 95 t14817 t17180))
(.stop 95 t14818 t17807)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14823 t17159)
(.stop 127 t14823 t17160))
(.stop 95 t14824 t17166))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14823 t17167)
(.left false 406250000000000000000000000
(.stop 127 t21104 t17168)
(.stop 159 t21105 t17168)))
(.stop 95 t14824 t17162)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14803 t17159)
(.stop 159 t14803 t17160))
(.stop 127 t14804 t17166))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14803 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14803 t17173)
(.left true 482905273437500000000000000
(.stop 127 t21106 t17174)
(.stop 95 t21107 t17174))))
(.right true 163750000000000000000000000
(.stop 127 t14804 t17167)
(.stop 127 t14804 t17168)))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t14807 t17166)
(.stop 95 t14807 t17162))
(.right false 428750000000000000000000000
(.stop 63 t14808 t17166)
(.stop 63 t14808 t17162)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14809 t17166)
(.stop 95 t14810 t17166))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14809 t17167)
(.stop 95 t14809 t17168))
(.stop 95 t14810 t17162)))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14823 t17183)
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21108 t17225)
(.stop 127 t21108 t17226))
(.stop 127 t21109 t17184))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21110 t17225)
(.stop 159 t21110 t17226))
(.stop 127 t21111 t17184))))
(.right true 163750000000000000000000000
(.stop 127 t14823 t17190)
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21108 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21108 t17784)
(.right true 212734375000000000000000000
(.stop 95 t21108 t17885)
(.left true 463031005859375000000000000
(.stop 191 t21112 t17886)
(.stop 159 t21113 t17886)))))
(.right true 193437500000000000000000000
(.stop 95 t21109 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21109 t17784)
(.stop 159 t21109 t17785))))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t21110 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21110 t17784)
(.right true 212734375000000000000000000
(.stop 127 t21110 t17885)
(.stop 191 t21110 t17886))))
(.right true 193437500000000000000000000
(.stop 95 t21111 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21111 t17784)
(.stop 159 t21111 t17785)))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14824 t17183)
(.left false 406250000000000000000000000
(.stop 95 t15395 t17184)
(.stop 127 t15396 t17184)))
(.right true 163750000000000000000000000
(.stop 127 t14824 t17190)
(.left false 406250000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t21114 t17192)
(.stop 95 t21115 t17192))
(.left true 568334960937500000000000000
(.stop 159 t21116 t17192)
(.stop 95 t21117 t17192))))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14803 t17183)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t21106 t17225)
(.left false 468750000000000000000000000
(.stop 159 t21118 t17226)
(.stop 159 t21119 t17226)))
(.left false 468750000000000000000000000
(.stop 159 t21120 t17184)
(.stop 191 t21121 t17184))))
(.right true 163750000000000000000000000
(.stop 159 t14803 t17190)
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t21118 t17780)
(.right false 643125000000000000000000000
(.stop 159 t21118 t17784)
(.stop 191 t21118 t17785)))
(.right true 193437500000000000000000000
(.stop 127 t21119 t17780)
(.stop 319 t21119 t17781)))
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t21120 t17780)
(.right false 643125000000000000000000000
(.stop 127 t21120 t17784)
(.stop 159 t21120 t17785)))
(.right true 193437500000000000000000000
(.stop 127 t21121 t17780)
(.stop 255 t21121 t17781))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t14804 t17183)
(.left true 568334960937500000000000000
(.stop 127 t14827 t17184)
(.stop 95 t14828 t17184)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14827 t17190)
(.stop 159 t14828 t17190))
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 191 t21122 t17192)
(.stop 191 t21123 t17192))
(.stop 159 t14828 t17192))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t14807 t17179)
(.left false 406250000000000000000000000
(.stop 95 t15397 t17180)
(.stop 127 t15398 t17180)))
(.right false 600250000000000000000000000
(.stop 95 t14808 t17179)
(.stop 95 t14808 t17180)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14809 t17183)
(.stop 127 t14809 t17184))
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.stop 159 t14833 t17190)
(.stop 127 t14833 t17192))
(.left false 468750000000000000000000000
(.stop 127 t14837 t17180)
(.stop 255 t14838 t17180))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t14839 t17179)
(.stop 95 t14840 t17179))
(.left true 767670898437500000000000000
(.left false 468750000000000000000000000
(.stop 95 t15399 t17180)
(.stop 127 t15400 t17180))
(.stop 95 t14840 t17180))))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t14843 t17802)
(.stop 47 t14844 t17802))
(.left false 312500000000000000000000000
(.stop 47 t14843 t17807)
(.stop 63 t14844 t17807)))
(.right false 514500000000000000000000000
(.stop 47 t14842 t17802)
(.stop 47 t14842 t17807)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t14845 t17802)
(.left true 942089843750000000000000000
(.stop 63 t14848 t17802)
(.stop 47 t14849 t17802)))
(.left false 437500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t14850 t17807)
(.stop 47 t14851 t17807))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 63 t14848 t17179)
(.stop 63 t14848 t17180))
(.stop 47 t14849 t17807))))
(.right false 514500000000000000000000000
(.stop 47 t14847 t17802)
(.stop 47 t14847 t17807))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t14852 t17801)
(.stop 31 t14853 t17801))
(.left false 125000000000000000000000000
(.stop 31 t14852 t17812)
(.stop 31 t14853 t17812)))
(.stop 47 t14854 t17976))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t14856 t17801)
(.stop 47 t14856 t17812))
(.right false 343000000000000000000000000
(.stop 47 t14857 t17801)
(.left true 1677734375000000000000000000
(.stop 31 t14858 t17812)
(.stop 23 t14859 t17812))))
(.left false 375000000000000000000000000
(.stop 23 t14860 t17976)
(.stop 23 t14861 t17976))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t14862 t17976)
(.stop 23 t14863 t17976))
(.left true 3860937500000000000000000000
(.stop 23 t14864 t17976)
(.stop 23 t14865 t17976)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t14866 t17131)
(.right true 163750000000000000000000000
(.stop 63 t14866 t17143)
(.stop 127 t14866 t17144)))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 127 t14867 t17131)
(.left false 562500000000000000000000000
(.stop 95 t14876 t17131)
(.stop 95 t14878 t17131)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14867 t17143)
(.right false 128625000000000000000000000
(.stop 95 t14867 t17145)
(.stop 127 t14867 t17146)))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14876 t17143)
(.stop 95 t14876 t17144))
(.right true 163750000000000000000000000
(.stop 95 t14878 t17143)
(.stop 127 t14878 t17144))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t14871 t17131)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14872 t17194)
(.stop 95 t14872 t17195))
(.left false 687500000000000000000000000
(.stop 95 t14880 t17131)
(.right true 163750000000000000000000000
(.stop 95 t14881 t17194)
(.stop 95 t14881 t17195)))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t17143)
(.stop 127 t14871 t17144))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14872 t17143)
(.right false 128625000000000000000000000
(.stop 95 t14872 t17145)
(.stop 127 t14872 t17146)))
(.right true 163750000000000000000000000
(.stop 95 t14873 t17143)
(.left false 687500000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t14880 t17145)
(.stop 95 t14880 t17146))
(.right false 128625000000000000000000000
(.stop 95 t14881 t17145)
(.stop 127 t14881 t17146))))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14866 t17147)
(.stop 127 t14866 t17135))
(.right true 163750000000000000000000000
(.stop 95 t14866 t17149)
(.stop 159 t14866 t17136)))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14867 t17147)
(.left false 562500000000000000000000000
(.stop 95 t15406 t17135)
(.stop 127 t15407 t17135)))
(.right true 163750000000000000000000000
(.stop 95 t14867 t17149)
(.left false 562500000000000000000000000
(.stop 127 t15406 t17136)
(.stop 127 t15407 t17136))))
(.right false 214375000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t14876 t17152)
(.right true 163750000000000000000000000
(.stop 95 t14878 t17147)
(.stop 127 t14878 t17135)))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14876 t17149)
(.stop 127 t14876 t17136))
(.right true 163750000000000000000000000
(.stop 95 t14878 t17149)
(.stop 159 t14878 t17136))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14866 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t14866 t17205)
(.stop 127 t14866 t17206))
(.right true 193437500000000000000000000
(.stop 95 t14866 t17155)
(.stop 159 t14866 t17156))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14867 t17137)
(.right false 300125000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t15406 t17141)
(.stop 255 t15407 t17141))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15406 t17155)
(.stop 127 t15406 t17156))
(.right true 193437500000000000000000000
(.stop 95 t15407 t17155)
(.stop 127 t15407 t17156)))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14876 t17137)
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t14890 t17141)
(.stop 127 t14890 t17142))
(.right false 300125000000000000000000000
(.stop 95 t14891 t17141)
(.stop 127 t14891 t17142))))
(.right true 163750000000000000000000000
(.stop 127 t14878 t17137)
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t14892 t17141)
(.stop 159 t14892 t17142))
(.right false 300125000000000000000000000
(.stop 127 t14893 t17141)
(.stop 127 t14893 t17142))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t17147)
(.stop 127 t14871 t17135))
(.right true 163750000000000000000000000
(.stop 95 t14871 t17149)
(.stop 159 t14871 t17136)))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14872 t17147)
(.left false 687500000000000000000000000
(.stop 127 t21124 t17135)
(.stop 127 t21125 t17135)))
(.right true 163750000000000000000000000
(.stop 95 t14872 t17149)
(.right true 193437500000000000000000000
(.stop 95 t14872 t17823)
(.stop 127 t14872 t17824))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14873 t17147)
(.left false 687500000000000000000000000
(.stop 127 t14880 t17135)
(.stop 159 t14881 t17135)))
(.right true 163750000000000000000000000
(.stop 127 t14873 t17149)
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t15416 t17136)
(.stop 95 t14894 t17136))
(.left true 372558593750000000000000000
(.stop 127 t15417 t17136)
(.stop 127 t14895 t17136)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t14871 t17205)
(.stop 127 t14871 t17206))
(.right true 193437500000000000000000000
(.stop 95 t14871 t17155)
(.stop 127 t14871 t17156))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14872 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t14872 t17205)
(.stop 191 t14872 t17206))
(.right true 193437500000000000000000000
(.stop 95 t14872 t17155)
(.left false 687500000000000000000000000
(.stop 127 t21124 t17156)
(.stop 127 t21125 t17156)))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t14880 t17137)
(.stop 127 t14881 t17137))
(.right false 300125000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t15416 t17141)
(.stop 127 t14894 t17141))
(.left true 372558593750000000000000000
(.stop 127 t15417 t17141)
(.stop 127 t14895 t17141)))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t15416 t17142)
(.stop 127 t14894 t17142))
(.left true 372558593750000000000000000
(.stop 159 t15417 t17142)
(.stop 159 t14895 t17142))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14866 t17159)
(.right true 193437500000000000000000000
(.stop 127 t14866 t17169)
(.right false 385875000000000000000000000
(.stop 191 t14866 t17175)
(.stop 255 t14866 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t14866 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14866 t17173)
(.left false 562500000000000000000000000
(.stop 255 t21126 t17174)
(.stop 191 t21127 t17174)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14867 t17159)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15406 t17169)
(.right false 385875000000000000000000000
(.stop 159 t15406 t17175)
(.stop 159 t15406 t17176)))
(.right true 193437500000000000000000000
(.stop 127 t15407 t17169)
(.right false 385875000000000000000000000
(.stop 159 t15407 t17175)
(.stop 159 t15407 t17176)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14890 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14890 t17169)
(.stop 159 t14890 t17170)))
(.right true 163750000000000000000000000
(.stop 95 t14891 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14891 t17169)
(.stop 159 t14891 t17170))))
(.right true 163750000000000000000000000
(.stop 127 t14878 t17159)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t14892 t17169)
(.stop 159 t14892 t17170))
(.right true 193437500000000000000000000
(.stop 127 t14893 t17169)
(.stop 159 t14893 t17170))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14867 t17167)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15412 t17173)
(.stop 159 t15412 t17174))
(.right true 193437500000000000000000000
(.stop 95 t15413 t17173)
(.stop 159 t15413 t17174)))
(.right true 193437500000000000000000000
(.stop 127 t15407 t17173)
(.left true 258652343750000000000000000
(.stop 159 t21128 t17174)
(.stop 159 t21129 t17174)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14890 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14890 t17173)
(.stop 191 t14890 t17174)))
(.right true 163750000000000000000000000
(.stop 95 t14891 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14891 t17173)
(.right false 471625000000000000000000000
(.stop 127 t14891 t17833)
(.stop 159 t14891 t17834)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14892 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14892 t17173)
(.stop 191 t14892 t17174)))
(.right true 163750000000000000000000000
(.stop 127 t14893 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14893 t17173)
(.stop 191 t14893 t17174))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t17159)
(.right true 193437500000000000000000000
(.stop 127 t14871 t17169)
(.right false 385875000000000000000000000
(.stop 159 t14871 t17175)
(.stop 159 t14871 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t14871 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14871 t17173)
(.right false 471625000000000000000000000
(.stop 159 t14871 t17833)
(.stop 159 t14871 t17834)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14872 t17159)
(.right true 193437500000000000000000000
(.stop 127 t14872 t17169)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t21124 t17175)
(.stop 159 t21125 t17175))
(.left false 687500000000000000000000000
(.stop 159 t21124 t17176)
(.stop 159 t21125 t17176)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t14884 t17159)
(.stop 127 t14885 t17159))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15416 t17169)
(.stop 159 t15416 t17170))
(.right true 193437500000000000000000000
(.stop 127 t15417 t17169)
(.stop 159 t15417 t17170)))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t14894 t17169)
(.stop 159 t14894 t17170))
(.right true 193437500000000000000000000
(.stop 127 t14895 t17169)
(.stop 159 t14895 t17170))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14872 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14872 t17173)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t21130 t17174)
(.stop 159 t21131 t17174))
(.stop 255 t21125 t17174))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t14884 t17167)
(.stop 159 t14885 t17167))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15416 t17173)
(.stop 159 t15416 t17174))
(.right true 193437500000000000000000000
(.stop 127 t15417 t17173)
(.stop 159 t15417 t17174)))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t14894 t17173)
(.stop 159 t14894 t17174))
(.right true 193437500000000000000000000
(.stop 127 t14895 t17173)
(.stop 159 t14895 t17174)))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14866 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14866 t17225)
(.left false 562500000000000000000000000
(.stop 191 t21126 t17226)
(.stop 159 t21127 t17226))))
(.right true 163750000000000000000000000
(.stop 95 t14866 t17190)
(.left true 158984375000000000000000000
(.stop 159 t15420 t17192)
(.left false 562500000000000000000000000
(.stop 159 t21132 t17192)
(.stop 159 t21133 t17192)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14867 t17183)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t15412 t17184)
(.stop 255 t15413 t17184))
(.left true 258652343750000000000000000
(.stop 159 t21128 t17184)
(.stop 191 t21129 t17184))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15406 t17190)
(.left true 258652343750000000000000000
(.stop 159 t15412 t17192)
(.stop 191 t15413 t17192)))
(.right true 163750000000000000000000000
(.stop 95 t15407 t17190)
(.left true 258652343750000000000000000
(.stop 159 t21128 t17192)
(.stop 159 t21129 t17192)))))
(.right false 600250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14890 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14890 t17225)
(.stop 255 t14890 t17226)))
(.right true 163750000000000000000000000
(.stop 127 t14891 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14891 t17225)
(.left true 406967773437500000000000000
(.stop 191 t21134 t17226)
(.stop 255 t21135 t17226)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14892 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14892 t17225)
(.stop 159 t14892 t17226)))
(.right true 163750000000000000000000000
(.stop 127 t14893 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14893 t17225)
(.stop 255 t14893 t17226)))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14890 t17190)
(.right true 193437500000000000000000000
(.stop 127 t14890 t17780)
(.stop 255 t14890 t17781)))
(.right true 163750000000000000000000000
(.stop 127 t14891 t17190)
(.right true 193437500000000000000000000
(.stop 159 t14891 t17780)
(.left true 406967773437500000000000000
(.stop 191 t21134 t17781)
(.left false 531250000000000000000000000
(.stop 191 t21136 t17781)
(.stop 159 t21137 t17781))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14892 t17190)
(.stop 255 t14892 t17192))
(.right true 163750000000000000000000000
(.stop 127 t14893 t17190)
(.right true 193437500000000000000000000
(.stop 127 t14893 t17780)
(.stop 319 t14893 t17781))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14871 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14871 t17225)
(.stop 255 t14871 t17226)))
(.right true 163750000000000000000000000
(.stop 95 t14871 t17190)
(.right true 193437500000000000000000000
(.stop 127 t14871 t17780)
(.stop 159 t14871 t17781))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14872 t17183)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15422 t17225)
(.stop 159 t15422 t17226))
(.left false 687500000000000000000000000
(.stop 191 t21131 t17184)
(.stop 159 t21138 t17184))))
(.right true 163750000000000000000000000
(.stop 127 t14872 t17190)
(.left true 258652343750000000000000000
(.stop 191 t15422 t17192)
(.stop 255 t15423 t17192))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14884 t17183)
(.left false 687500000000000000000000000
(.stop 255 t15416 t17184)
(.stop 191 t15417 t17184)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14894 t17183)
(.right true 193437500000000000000000000
(.stop 127 t14894 t17225)
(.stop 159 t14894 t17226)))
(.right true 163750000000000000000000000
(.stop 127 t14895 t17183)
(.stop 191 t14895 t17184))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14884 t17190)
(.left false 687500000000000000000000000
(.stop 191 t15416 t17192)
(.stop 159 t15417 t17192)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14894 t17190)
(.right true 193437500000000000000000000
(.stop 127 t14894 t17780)
(.stop 159 t14894 t17781)))
(.right true 163750000000000000000000000
(.stop 127 t14895 t17190)
(.stop 191 t14895 t17192))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t15424 t17131)
(.left true 524433593750000000000000000
(.stop 95 t14899 t17131)
(.stop 95 t14900 t17131)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14896 t17132)
(.stop 95 t14897 t17132))
(.left true 524433593750000000000000000
(.stop 95 t14899 t17132)
(.stop 95 t14900 t17132))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14901 t17727)
(.stop 63 t14902 t17727))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 63 t14903 t17131)
(.stop 63 t14904 t17131))
(.left true 714277343750000000000000000
(.stop 95 t14903 t17132)
(.stop 95 t14904 t17132)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t14896 t17133)
(.stop 95 t14897 t17133))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14899 t17134)
(.stop 127 t14899 t17735))
(.right true 163750000000000000000000000
(.stop 95 t14900 t17134)
(.stop 95 t14900 t17735))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14896 t17137)
(.stop 127 t14896 t17138))
(.right true 163750000000000000000000000
(.stop 95 t14897 t17137)
(.stop 95 t14897 t17138)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14899 t17137)
(.stop 159 t14899 t17138))
(.right true 163750000000000000000000000
(.stop 127 t14900 t17137)
(.stop 127 t14900 t17138)))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14901 t17133)
(.stop 63 t14902 t17133))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14903 t17134)
(.stop 95 t14903 t17735))
(.stop 255 t14904 t17133)))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t14901 t17731)
(.stop 95 t14902 t17731))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14903 t17137)
(.stop 95 t14903 t17138))
(.right true 163750000000000000000000000
(.stop 95 t14904 t17137)
(.stop 95 t14904 t17138)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t14905 t17131)
(.stop 95 t14906 t17131))
(.left true 524433593750000000000000000
(.stop 95 t14907 t17131)
(.right true 163750000000000000000000000
(.stop 95 t14908 t17194)
(.stop 95 t14908 t17195))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14905 t17132)
(.right true 163750000000000000000000000
(.stop 95 t14906 t17143)
(.stop 95 t14906 t17144)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14907 t17143)
(.stop 95 t14907 t17144))
(.right true 163750000000000000000000000
(.stop 95 t14908 t17143)
(.stop 95 t14908 t17144)))))
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t14911 t17131)
(.stop 95 t14914 t17131))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14915 t17194)
(.stop 95 t14915 t17195))
(.right true 163750000000000000000000000
(.stop 95 t15429 t17194)
(.stop 63 t15429 t17195))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14911 t17143)
(.stop 95 t14911 t17144))
(.right true 163750000000000000000000000
(.stop 95 t14914 t17143)
(.stop 63 t14914 t17144)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t14915 t18036)
(.stop 95 t14915 t18037))
(.stop 95 t14915 t17144))
(.right true 163750000000000000000000000
(.stop 159 t15429 t17143)
(.stop 95 t15429 t17144))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.stop 127 t14905 t17152)
(.stop 127 t14905 t17151))
(.right true 163750000000000000000000000
(.stop 127 t14906 t17134)
(.stop 127 t14906 t17735)))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t14907 t17152)
(.right true 163750000000000000000000000
(.stop 95 t14908 t17147)
(.stop 95 t14908 t17135)))
(.left true 524433593750000000000000000
(.stop 159 t14907 t17151)
(.right true 163750000000000000000000000
(.stop 95 t14908 t17149)
(.stop 95 t14908 t17136)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14905 t17137)
(.right false 300125000000000000000000000
(.stop 127 t14905 t17141)
(.stop 127 t14905 t17142)))
(.right true 163750000000000000000000000
(.stop 159 t14906 t17137)
(.stop 159 t14906 t17138)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14907 t17137)
(.right false 300125000000000000000000000
(.stop 127 t14907 t17141)
(.stop 127 t14907 t17142)))
(.right true 163750000000000000000000000
(.stop 255 t14908 t17137)
(.right false 300125000000000000000000000
(.stop 95 t14908 t17141)
(.stop 127 t14908 t17142))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t14911 t17147)
(.stop 95 t14911 t17149))
(.stop 95 t14911 t17735))
(.right true 163750000000000000000000000
(.stop 127 t14914 t17134)
(.stop 95 t14914 t17735)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t14915 t17147)
(.stop 159 t14915 t17149))
(.stop 127 t14915 t17735))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t15429 t17147)
(.stop 127 t15429 t17149))
(.stop 95 t15429 t17735))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14912 t17137)
(.stop 127 t14913 t17137))
(.stop 127 t14911 t17138))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14933 t17137)
(.stop 95 t14934 t17137))
(.stop 95 t14914 t17138)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 255 t14915 t18038)
(.left true 663256835937500000000000000
(.stop 127 t14916 t18039)
(.stop 127 t14935 t18039)))
(.stop 255 t14915 t17138))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t14919 t17137)
(.stop 159 t14920 t17137))
(.stop 127 t15429 t17138))))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t15070 t17727)
(.left true 942089843750000000000000000
(.stop 63 t15071 t17727)
(.stop 47 t15072 t17727)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t15073 t17800)
(.stop 47 t15074 t17800))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15071 t17133)
(.stop 95 t15071 t17731))
(.stop 63 t15072 t17800))))
(.right false 171500000000000000000000000
(.stop 47 t15434 t17727)
(.stop 63 t15434 t17800)))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t15079 t17131)
(.stop 63 t15079 t17132))
(.stop 63 t15080 t17727))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t15081 t17131)
(.right true 163750000000000000000000000
(.stop 95 t15081 t17143)
(.stop 63 t15081 t17144)))
(.stop 63 t15084 t17727)))
(.left false 687500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t15079 t17133)
(.stop 63 t15080 t17133))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15079 t17137)
(.stop 63 t15079 t17138))
(.stop 63 t15080 t17731)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15081 t17134)
(.stop 63 t15081 t17735))
(.stop 63 t15084 t17133))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t15081 t17137)
(.stop 95 t15081 t17138))
(.stop 63 t15084 t17731)))))
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t15085 t17727)
(.stop 63 t15086 t17727))
(.left false 687500000000000000000000000
(.stop 47 t15085 t17800)
(.stop 63 t15086 t17800))))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14896 t17159)
(.right true 193437500000000000000000000
(.stop 95 t14896 t17169)
(.stop 127 t14896 t17170)))
(.right true 163750000000000000000000000
(.stop 127 t14897 t17159)
(.stop 127 t14897 t17160)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14899 t17159)
(.right true 193437500000000000000000000
(.stop 127 t14899 t17169)
(.stop 127 t14899 t17170)))
(.right true 163750000000000000000000000
(.stop 191 t14900 t17159)
(.stop 191 t14900 t17160))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14896 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14896 t17173)
(.stop 255 t14896 t17174)))
(.right true 163750000000000000000000000
(.stop 191 t14897 t17167)
(.stop 191 t14897 t17168)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14899 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14899 t17173)
(.stop 159 t14899 t17174)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14944 t17167)
(.stop 159 t14945 t17167))
(.left true 568334960937500000000000000
(.stop 127 t14944 t17168)
(.stop 127 t14945 t17168))))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t14901 t17159)
(.stop 95 t14901 t17160))
(.stop 191 t14902 t17166))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14901 t17167)
(.stop 127 t14901 t17168))
(.left true 767670898437500000000000000
(.stop 191 t14952 t17162)
(.stop 95 t14953 t17162))))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t14954 t17159)
(.stop 127 t14955 t17159))
(.stop 127 t14903 t17160))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t14961 t17159)
(.stop 95 t14962 t17159))
(.stop 95 t14904 t17160)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t14954 t17167)
(.stop 191 t14955 t17167))
(.left true 663256835937500000000000000
(.stop 127 t14954 t17168)
(.stop 127 t14955 t17168)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t14961 t17167)
(.stop 127 t14962 t17167))
(.stop 127 t14904 t17168))))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14896 t17183)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t21139 t17225)
(.stop 255 t21139 t17226))
(.right true 193437500000000000000000000
(.stop 127 t21140 t17225)
(.stop 191 t21140 t17226))))
(.right true 163750000000000000000000000
(.stop 191 t14896 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t21139 t17780)
(.left false 531250000000000000000000000
(.stop 191 t21141 t17781)
(.stop 159 t21142 t17781)))
(.left false 531250000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t21143 t17780)
(.stop 159 t21143 t17781))
(.stop 255 t21144 t17192)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14942 t17183)
(.stop 159 t14943 t17183))
(.left true 568334960937500000000000000
(.stop 191 t14942 t17184)
(.stop 159 t14943 t17184)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14942 t17190)
(.left false 531250000000000000000000000
(.stop 127 t14965 t17190)
(.stop 159 t14966 t17190)))
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 191 t21145 t17192)
(.stop 159 t21146 t17192))
(.left false 531250000000000000000000000
(.stop 127 t14965 t17192)
(.stop 159 t14966 t17192))))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14899 t17183)
(.right true 193437500000000000000000000
(.stop 191 t14899 t17225)
(.stop 255 t14899 t17226)))
(.right true 163750000000000000000000000
(.stop 191 t14899 t17190)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t21147 t17780)
(.stop 191 t21147 t17781))
(.right true 193437500000000000000000000
(.stop 159 t21148 t17780)
(.stop 191 t21148 t17781)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14944 t17183)
(.stop 191 t14945 t17183))
(.left true 568334960937500000000000000
(.stop 191 t14944 t17184)
(.stop 191 t14945 t17184)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14944 t17190)
(.left false 593750000000000000000000000
(.stop 159 t14946 t17190)
(.stop 191 t14947 t17190)))
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 159 t14944 t17780)
(.stop 159 t14944 t17781))
(.left false 593750000000000000000000000
(.stop 159 t14946 t17192)
(.stop 191 t14947 t17192)))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t14950 t17183)
(.stop 191 t14951 t17183))
(.left true 663256835937500000000000000
(.stop 127 t14950 t17184)
(.stop 127 t14951 t17184)))
(.left true 663256835937500000000000000
(.right true 163750000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t14971 t17190)
(.stop 191 t14972 t17190))
(.stop 255 t14950 t17192))
(.right true 163750000000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t14973 t17190)
(.stop 159 t14974 t17190))
(.stop 159 t14951 t17192))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t14952 t17183)
(.stop 95 t14952 t17184))
(.stop 127 t14953 t17179))
(.left true 767670898437500000000000000
(.left false 531250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14975 t17190)
(.stop 95 t14975 t17192))
(.right true 163750000000000000000000000
(.stop 127 t14976 t17190)
(.stop 95 t14976 t17192)))
(.left false 531250000000000000000000000
(.stop 95 t15435 t17180)
(.stop 127 t15436 t17180)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t14956 t17183)
(.stop 191 t14957 t17183))
(.left false 593750000000000000000000000
(.stop 159 t14958 t17183)
(.stop 159 t14959 t17183)))
(.left true 663256835937500000000000000
(.stop 191 t14954 t17184)
(.stop 159 t14955 t17184)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 255 t14956 t17190)
(.stop 359 t14957 t17190))
(.left false 593750000000000000000000000
(.stop 255 t14958 t17190)
(.right false 643125000000000000000000000
(.stop 159 t14959 t21149)
(.stop 255 t14959 t21150))))
(.left true 663256835937500000000000000
(.left false 593750000000000000000000000
(.stop 159 t14956 t17192)
(.stop 159 t14957 t17192))
(.left false 593750000000000000000000000
(.stop 127 t14958 t17192)
(.stop 159 t14959 t17192)))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t14963 t17183)
(.stop 159 t14964 t17183))
(.stop 127 t14961 t17184))
(.right true 163750000000000000000000000
(.stop 159 t14962 t17183)
(.stop 95 t14962 t17184)))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t14963 t17190)
(.right false 643125000000000000000000000
(.stop 159 t14964 t21149)
(.stop 191 t14964 t21150)))
(.stop 159 t14961 t17192))
(.left false 593750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14987 t17190)
(.stop 95 t14987 t17192))
(.right true 163750000000000000000000000
(.stop 159 t14988 t17190)
(.stop 95 t14988 t17192)))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14905 t17159)
(.right true 193437500000000000000000000
(.stop 127 t14905 t17169)
(.stop 127 t14905 t17170)))
(.right true 163750000000000000000000000
(.stop 127 t14907 t17159)
(.right true 193437500000000000000000000
(.stop 127 t14907 t17169)
(.stop 127 t14907 t17170))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t17159)
(.stop 127 t14928 t17159))
(.right true 193437500000000000000000000
(.stop 127 t14906 t17169)
(.stop 127 t14906 t17170)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t17159)
(.stop 159 t14994 t17159))
(.right true 193437500000000000000000000
(.stop 159 t14908 t17169)
(.stop 127 t14908 t17170)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t14905 t17167)
(.right true 193437500000000000000000000
(.stop 127 t14905 t17173)
(.stop 159 t14905 t17174)))
(.right true 163750000000000000000000000
(.stop 127 t14907 t17167)
(.stop 255 t14907 t17168)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14927 t17167)
(.stop 191 t14928 t17167))
(.right true 193437500000000000000000000
(.stop 191 t14906 t17173)
(.stop 127 t14906 t17174)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t14993 t17167)
(.stop 191 t14994 t17167))
(.right true 193437500000000000000000000
(.stop 191 t14908 t17173)
(.stop 127 t14908 t17174))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t14912 t17159)
(.stop 255 t14913 t17159))
(.stop 159 t14911 t17160))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t14933 t17159)
(.stop 127 t14934 t17159))
(.stop 127 t14914 t17160)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t14916 t17159)
(.left false 718750000000000000000000000
(.stop 159 t14917 t17159)
(.stop 159 t14918 t17159)))
(.right true 193437500000000000000000000
(.stop 127 t14915 t17169)
(.stop 95 t14915 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 159 t14921 t17159)
(.stop 159 t14922 t17159))
(.left false 718750000000000000000000000
(.stop 127 t14923 t17159)
(.stop 127 t14924 t17159)))
(.stop 159 t15429 t17160))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 159 t14936 t17167)
(.stop 159 t14937 t17167))
(.left false 656250000000000000000000000
(.stop 159 t14938 t17167)
(.stop 191 t14939 t17167)))
(.left true 663256835937500000000000000
(.stop 159 t14912 t17168)
(.stop 127 t14913 t17168)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 159 t14940 t17167)
(.stop 159 t14941 t17167))
(.stop 255 t14934 t17167))
(.stop 191 t14914 t17168)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 191 t15003 t17167)
(.stop 191 t15004 t17167))
(.left false 718750000000000000000000000
(.stop 191 t14917 t17167)
(.stop 255 t14918 t17167)))
(.left true 663256835937500000000000000
(.stop 255 t14916 t17168)
(.stop 191 t14935 t17168)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 191 t14921 t17167)
(.stop 191 t14922 t17167))
(.left false 718750000000000000000000000
(.stop 159 t14923 t17167)
(.stop 159 t14924 t17167)))
(.left true 767670898437500000000000000
(.stop 127 t14919 t17168)
(.stop 95 t14920 t17168)))))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14905 t17183)
(.right true 193437500000000000000000000
(.stop 159 t14905 t17225)
(.stop 159 t14905 t17226)))
(.right true 163750000000000000000000000
(.stop 127 t14907 t17183)
(.stop 255 t14907 t17184)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t14905 t17190)
(.right true 193437500000000000000000000
(.stop 191 t14905 t17780)
(.stop 255 t14905 t17781)))
(.right true 163750000000000000000000000
(.stop 159 t14907 t17190)
(.stop 255 t14907 t17192))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14927 t17183)
(.stop 255 t14928 t17183))
(.left true 568334960937500000000000000
(.stop 191 t14927 t17184)
(.right true 193437500000000000000000000
(.stop 159 t14928 t17225)
(.stop 127 t14928 t17226))))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14927 t17190)
(.left false 656250000000000000000000000
(.stop 191 t15008 t17190)
(.stop 191 t15009 t17190)))
(.left true 568334960937500000000000000
(.stop 191 t14927 t17192)
(.right true 193437500000000000000000000
(.stop 191 t14928 t17780)
(.stop 159 t14928 t17781)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14993 t17183)
(.stop 255 t14994 t17183))
(.right true 193437500000000000000000000
(.stop 255 t14908 t17225)
(.stop 159 t14908 t17226)))
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 159 t14993 t17190)
(.stop 255 t14994 t17190))
(.left true 568334960937500000000000000
(.stop 159 t14993 t17192)
(.stop 255 t14994 t17192))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 191 t14936 t17183)
(.stop 255 t14937 t17183))
(.left false 656250000000000000000000000
(.stop 255 t14938 t17183)
(.stop 319 t14939 t17183)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 159 t14912 t17225)
(.stop 127 t14912 t17226))
(.stop 191 t14913 t17184)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t14936 t21149)
(.stop 255 t14936 t21150))
(.stop 359 t14937 t17190))
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t14938 t21149)
(.stop 319 t14938 t21150))
(.right false 643125000000000000000000000
(.stop 255 t14939 t21149)
(.left true 688470458984375000000000000
(.stop 255 t15012 t21150)
(.stop 255 t15013 t21150)))))
(.left true 663256835937500000000000000
(.left false 656250000000000000000000000
(.stop 191 t14936 t17192)
(.stop 191 t14937 t17192))
(.left false 656250000000000000000000000
(.stop 159 t14938 t17192)
(.stop 159 t14939 t17192)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 656250000000000000000000000
(.stop 191 t14940 t17183)
(.stop 255 t14941 t17183))
(.left false 656250000000000000000000000
(.stop 127 t15001 t17183)
(.stop 159 t15002 t17183)))
(.left true 767670898437500000000000000
(.stop 159 t14933 t17184)
(.stop 95 t14934 t17184)))
(.left true 767670898437500000000000000
(.right true 163750000000000000000000000
(.left false 656250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t14940 t21149)
(.stop 255 t14940 t21150))
(.right false 643125000000000000000000000
(.stop 191 t14941 t21149)
(.stop 319 t14941 t21150)))
(.stop 191 t14933 t17192))
(.right true 163750000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t15001 t17190)
(.stop 255 t15002 t17190))
(.stop 127 t14934 t17192)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 255 t15003 t17183)
(.stop 191 t15004 t17183))
(.left false 718750000000000000000000000
(.stop 359 t14917 t17183)
(.stop 319 t14918 t17183)))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 159 t14916 t17225)
(.stop 127 t14916 t17226))
(.stop 255 t14935 t17184)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 718750000000000000000000000
(.stop 319 t15003 t17190)
(.stop 255 t15004 t17190))
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t14917 t21149)
(.stop 359 t14917 t21150))
(.right false 643125000000000000000000000
(.stop 255 t14918 t21149)
(.stop 319 t14918 t21150))))
(.left true 663256835937500000000000000
(.right true 193437500000000000000000000
(.stop 191 t14916 t17780)
(.stop 127 t14916 t17781))
(.left false 718750000000000000000000000
(.stop 159 t14917 t17192)
(.stop 159 t14918 t17192)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.stop 319 t14921 t17183)
(.stop 255 t14922 t17183))
(.left false 718750000000000000000000000
(.stop 191 t14923 t17183)
(.stop 191 t14924 t17183)))
(.left true 767670898437500000000000000
(.stop 191 t14919 t17184)
(.stop 127 t14920 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 718750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t14921 t21149)
(.stop 319 t14921 t21150))
(.right false 643125000000000000000000000
(.stop 255 t14922 t21149)
(.stop 255 t14922 t21150)))
(.left false 718750000000000000000000000
(.stop 359 t14923 t17190)
(.right false 643125000000000000000000000
(.stop 191 t14924 t21149)
(.stop 255 t14924 t21150))))
(.left true 767670898437500000000000000
(.stop 255 t14919 t17192)
(.stop 159 t14920 t17192)))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t15073 t17166)
(.stop 95 t15073 t17162))
(.stop 47 t15074 t17802))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15071 t17166)
(.stop 127 t15071 t17162))
(.stop 63 t15072 t17802)))
(.left false 562500000000000000000000000
(.stop 47 t15075 t17802)
(.stop 47 t15076 t17802)))
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t15073 t17179)
(.stop 127 t15073 t17180))
(.stop 63 t15074 t17807))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15077 t17179)
(.stop 95 t15078 t17179))
(.left true 881577148437500000000000000
(.left false 593750000000000000000000000
(.stop 95 t15445 t17180)
(.stop 127 t15446 t17180))
(.stop 95 t15078 t17180)))
(.stop 95 t15072 t17807)))
(.left false 562500000000000000000000000
(.stop 47 t15075 t17807)
(.stop 47 t15076 t17807))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15079 t17159)
(.stop 63 t15079 t17160))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t15087 t17167)
(.stop 63 t15087 t17168))
(.stop 95 t15088 t17162)))
(.right false 428750000000000000000000000
(.stop 63 t15080 t17166)
(.stop 63 t15080 t17162)))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15082 t17159)
(.stop 95 t15083 t17159))
(.stop 95 t15081 t17160))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15082 t17167)
(.stop 95 t15083 t17167))
(.stop 95 t15081 t17168)))
(.right false 428750000000000000000000000
(.stop 95 t15084 t17166)
(.stop 95 t15084 t17162))))
(.left false 687500000000000000000000000
(.stop 63 t15085 t17802)
(.stop 95 t15086 t17802)))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t15087 t17183)
(.stop 95 t15087 t17184))
(.stop 95 t15088 t17179))
(.left true 881577148437500000000000000
(.left false 656250000000000000000000000
(.stop 159 t15091 t17180)
(.right true 163750000000000000000000000
(.stop 127 t15092 t17190)
(.stop 95 t15092 t17192)))
(.stop 127 t15088 t17180)))
(.right false 600250000000000000000000000
(.stop 95 t15080 t17179)
(.stop 95 t15080 t17180)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 255 t15082 t17183)
(.stop 95 t15082 t17184))
(.stop 159 t15083 t17179))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t15089 t17190)
(.stop 159 t15090 t17190))
(.stop 95 t15082 t17192))
(.stop 191 t15083 t17180)))
(.right false 600250000000000000000000000
(.stop 95 t15084 t17179)
(.stop 127 t15084 t17180))))
(.left false 687500000000000000000000000
(.stop 63 t15085 t17807)
(.stop 95 t15086 t17807))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15095 t17131)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t17194)
(.stop 95 t15096 t17195))
(.right true 163750000000000000000000000
(.stop 95 t15097 t17194)
(.left false 812500000000000000000000000
(.stop 95 t15449 t17195)
(.stop 95 t15450 t17195)))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t15095 t17202)
(.stop 127 t15095 t17203))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t17143)
(.right false 128625000000000000000000000
(.stop 95 t15096 t17145)
(.stop 127 t15096 t17146)))
(.right true 163750000000000000000000000
(.stop 127 t15097 t17143)
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t15449 t17145)
(.stop 95 t15450 t17145))
(.left false 812500000000000000000000000
(.stop 127 t15449 t17146)
(.stop 127 t15450 t17146)))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t15098 t17131)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17194)
(.stop 95 t15100 t17195))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15453 t17194)
(.stop 95 t15453 t17195))
(.right true 163750000000000000000000000
(.stop 95 t15454 t17194)
(.stop 95 t15454 t17195)))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t15098 t17202)
(.stop 127 t15098 t17203))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17143)
(.right false 128625000000000000000000000
(.stop 95 t15100 t17145)
(.stop 127 t15100 t17146)))
(.right true 163750000000000000000000000
(.stop 95 t15101 t17143)
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t15453 t17145)
(.stop 95 t15454 t17145))
(.left false 937500000000000000000000000
(.stop 127 t15453 t17146)
(.stop 127 t15454 t17146))))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t17147)
(.stop 127 t15095 t17135))
(.right true 163750000000000000000000000
(.stop 95 t15095 t17149)
(.stop 127 t15095 t17136)))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t17147)
(.right true 193437500000000000000000000
(.stop 95 t15096 t17825)
(.stop 127 t15096 t17826)))
(.right true 163750000000000000000000000
(.stop 95 t15096 t17149)
(.right true 193437500000000000000000000
(.stop 95 t15096 t17823)
(.stop 127 t15096 t17824))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15097 t17147)
(.left false 812500000000000000000000000
(.stop 191 t15449 t17135)
(.left true 372558593750000000000000000
(.stop 127 t21151 t17135)
(.stop 127 t15456 t17135))))
(.right true 163750000000000000000000000
(.stop 127 t15097 t17149)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t21152 t17136)
(.stop 127 t15455 t17136))
(.left true 372558593750000000000000000
(.stop 127 t21151 t17136)
(.stop 127 t15456 t17136)))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15098 t17147)
(.stop 127 t15098 t17135))
(.right true 163750000000000000000000000
(.stop 95 t15098 t17149)
(.stop 127 t15098 t17136)))
(.right false 214375000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17147)
(.stop 255 t15100 t17135))
(.right true 163750000000000000000000000
(.stop 95 t15101 t17147)
(.left false 937500000000000000000000000
(.stop 191 t15453 t17135)
(.stop 159 t15454 t17135))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17149)
(.right true 193437500000000000000000000
(.stop 95 t15100 t17823)
(.stop 127 t15100 t17824)))
(.right true 163750000000000000000000000
(.stop 127 t15101 t17149)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15453 t17823)
(.stop 127 t15453 t17824))
(.right true 193437500000000000000000000
(.stop 95 t15454 t17823)
(.stop 127 t15454 t17824))))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t17137)
(.right false 300125000000000000000000000
(.stop 159 t15095 t17141)
(.right true 193437500000000000000000000
(.stop 95 t15095 t17155)
(.stop 127 t15095 t17156))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15096 t17205)
(.stop 159 t15096 t17206))
(.right true 193437500000000000000000000
(.stop 95 t15096 t17155)
(.stop 191 t15096 t17156))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t15449 t17137)
(.stop 127 t15450 t17137))
(.right false 300125000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t21152 t17141)
(.stop 127 t15455 t17141))
(.right true 193437500000000000000000000
(.stop 127 t15450 t17205)
(.stop 127 t15450 t17206)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t21152 t17142)
(.stop 159 t15455 t17142))
(.left true 372558593750000000000000000
(.stop 159 t21151 t17142)
(.stop 159 t15456 t17142)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15098 t17137)
(.right false 300125000000000000000000000
(.stop 159 t15098 t17141)
(.stop 191 t15098 t17142)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17137)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15100 t17205)
(.stop 127 t15100 t17206))
(.right true 193437500000000000000000000
(.stop 95 t15100 t17155)
(.stop 159 t15100 t17156))))
(.right true 163750000000000000000000000
(.stop 159 t15101 t17137)
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t15453 t17205)
(.stop 127 t15453 t17206))
(.right true 193437500000000000000000000
(.stop 95 t15454 t17205)
(.stop 127 t15454 t17206)))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15453 t17155)
(.stop 127 t15453 t17156))
(.right true 193437500000000000000000000
(.stop 95 t15454 t17155)
(.stop 127 t15454 t17156))))))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t17159)
(.right true 193437500000000000000000000
(.stop 95 t15095 t17169)
(.right false 385875000000000000000000000
(.stop 159 t15095 t17175)
(.stop 159 t15095 t17176))))
(.right true 163750000000000000000000000
(.stop 95 t15098 t17159)
(.right true 193437500000000000000000000
(.stop 95 t15098 t17169)
(.right false 385875000000000000000000000
(.stop 127 t15098 t17175)
(.stop 159 t15098 t17176)))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t17167)
(.right true 193437500000000000000000000
(.stop 127 t15095 t17173)
(.stop 255 t15095 t17174)))
(.right true 163750000000000000000000000
(.stop 95 t15098 t17167)
(.right true 193437500000000000000000000
(.stop 95 t15098 t17173)
(.stop 191 t15098 t17174)))))
(.left false 875000000000000000000000000
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15096 t17159)
(.right true 193437500000000000000000000
(.stop 127 t15096 t17169)
(.right false 385875000000000000000000000
(.stop 191 t15096 t17175)
(.stop 191 t15096 t17176))))
(.right true 163750000000000000000000000
(.stop 191 t15097 t17159)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15103 t17169)
(.left false 812500000000000000000000000
(.stop 159 t21152 t17170)
(.stop 159 t21151 t17170)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15455 t17169)
(.stop 159 t15455 t17170))
(.right true 193437500000000000000000000
(.stop 127 t15456 t17169)
(.stop 159 t15456 t17170))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15096 t17167)
(.right true 193437500000000000000000000
(.stop 127 t15096 t17173)
(.left false 812500000000000000000000000
(.stop 191 t21153 t17174)
(.stop 159 t21154 t17174))))
(.right true 163750000000000000000000000
(.stop 191 t15097 t17167)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15103 t17173)
(.stop 255 t15103 t17174))
(.left false 812500000000000000000000000
(.stop 255 t15455 t17168)
(.stop 191 t15456 t17168))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17159)
(.right true 193437500000000000000000000
(.stop 127 t15100 t17169)
(.right false 385875000000000000000000000
(.stop 159 t15100 t17175)
(.stop 159 t15100 t17176))))
(.right true 163750000000000000000000000
(.stop 159 t15101 t17159)
(.right true 193437500000000000000000000
(.stop 191 t15101 t17169)
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t21155 t17170)
(.stop 127 t21156 t17170))
(.right false 385875000000000000000000000
(.stop 127 t15454 t17175)
(.stop 127 t15454 t17176))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17167)
(.right true 193437500000000000000000000
(.stop 127 t15100 t17173)
(.stop 255 t15100 t17174)))
(.right true 163750000000000000000000000
(.stop 127 t15101 t17167)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15105 t17173)
(.stop 159 t15105 t17174))
(.left false 937500000000000000000000000
(.stop 159 t21156 t17168)
(.stop 159 t21157 t17168))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t17183)
(.right true 193437500000000000000000000
(.stop 127 t15095 t17225)
(.stop 191 t15095 t17226)))
(.right true 163750000000000000000000000
(.stop 95 t15098 t17183)
(.right true 193437500000000000000000000
(.stop 95 t15098 t17225)
(.stop 159 t15098 t17226))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15095 t17190)
(.stop 191 t15095 t17192))
(.right true 163750000000000000000000000
(.stop 95 t15098 t17190)
(.stop 191 t15098 t17192))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15096 t17183)
(.right true 193437500000000000000000000
(.stop 127 t15096 t17225)
(.stop 191 t15096 t17226)))
(.right true 163750000000000000000000000
(.stop 127 t15096 t17190)
(.stop 255 t15096 t17192)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t15097 t17183)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15103 t17225)
(.stop 159 t15103 t17226))
(.left false 812500000000000000000000000
(.stop 159 t15455 t17184)
(.stop 159 t15456 t17184))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15103 t17190)
(.stop 191 t15103 t17192))
(.right true 163750000000000000000000000
(.stop 127 t15104 t17190)
(.left false 812500000000000000000000000
(.stop 159 t15455 t17192)
(.stop 127 t15456 t17192))))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15100 t17183)
(.right true 193437500000000000000000000
(.stop 127 t15100 t17225)
(.stop 159 t15100 t17226)))
(.right true 163750000000000000000000000
(.stop 95 t15100 t17190)
(.stop 191 t15100 t17192)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15101 t17183)
(.left true 372558593750000000000000000
(.stop 191 t15105 t17184)
(.stop 255 t15106 t17184)))
(.right true 163750000000000000000000000
(.stop 127 t15101 t17190)
(.left true 372558593750000000000000000
(.stop 159 t15105 t17192)
(.stop 159 t15106 t17192)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17131)
(.right true 163750000000000000000000000
(.stop 95 t15108 t17194)
(.stop 95 t15108 t17195)))
(.left true 524433593750000000000000000
(.stop 95 t15109 t17131)
(.right true 163750000000000000000000000
(.stop 95 t15110 t17194)
(.stop 95 t15110 t17195))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15107 t17143)
(.stop 95 t15108 t17143))
(.left true 524433593750000000000000000
(.stop 95 t15107 t17144)
(.stop 95 t15108 t17144)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15109 t17143)
(.stop 127 t15110 t17143))
(.left true 524433593750000000000000000
(.stop 127 t15109 t17144)
(.stop 127 t15110 t17144)))))
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15457 t17194)
(.stop 95 t15457 t17195))
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15116 t17194)
(.stop 95 t21158 t17194))
(.stop 95 t15458 t17195)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t15125 t17194)
(.stop 127 t15127 t17194))
(.stop 95 t15459 t17195))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t20906 t17194)
(.stop 95 t20907 t17194))
(.stop 95 t15462 t17195))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t15457 t18036)
(.stop 127 t15457 t18037))
(.stop 95 t15457 t17144))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t15463 t17143)
(.stop 127 t15485 t17143))
(.stop 95 t15458 t17144)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t15459 t18036)
(.stop 159 t15459 t18037))
(.stop 159 t15459 t17144))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 159 t15462 t18036)
(.stop 159 t15462 t18037))
(.stop 127 t15462 t17144))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t15107 t17152)
(.right true 163750000000000000000000000
(.stop 95 t15108 t17147)
(.stop 95 t15108 t17135)))
(.left true 524433593750000000000000000
(.stop 255 t15109 t17152)
(.right true 163750000000000000000000000
(.stop 95 t15110 t17147)
(.stop 95 t15110 t17135))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15107 t17149)
(.stop 127 t15107 t17136))
(.right true 163750000000000000000000000
(.stop 127 t15108 t17149)
(.stop 95 t15108 t17136)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15109 t17149)
(.stop 127 t15110 t17149))
(.left true 524433593750000000000000000
(.stop 127 t15109 t17136)
(.stop 95 t15110 t17136)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15457 t17147)
(.stop 95 t15457 t17135))
(.right true 163750000000000000000000000
(.stop 191 t15457 t17149)
(.stop 95 t15457 t17136)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t15458 t17147)
(.stop 255 t15458 t17149))
(.stop 127 t15458 t17735)))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15459 t17147)
(.stop 95 t15459 t17135))
(.right true 163750000000000000000000000
(.stop 255 t15459 t17149)
(.stop 95 t15459 t17136)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t20906 t17147)
(.stop 127 t20907 t17147))
(.left true 767670898437500000000000000
(.stop 127 t15486 t17149)
(.stop 127 t15487 t17149)))
(.right false 214375000000000000000000000
(.stop 95 t15462 t17135)
(.stop 95 t15462 t17136))))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15107 t17137)
(.stop 191 t15108 t17137))
(.left true 524433593750000000000000000
(.stop 127 t15109 t17137)
(.stop 159 t15110 t17137)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15107 t17141)
(.stop 127 t15107 t17142))
(.right false 300125000000000000000000000
(.stop 127 t15108 t17141)
(.stop 127 t15108 t17142)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15109 t17141)
(.stop 127 t15109 t17142))
(.right false 300125000000000000000000000
(.stop 127 t15110 t17141)
(.stop 127 t15110 t17142)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15113 t18038)
(.stop 127 t15139 t18038))
(.left true 663256835937500000000000000
(.stop 127 t15113 t18039)
(.stop 159 t15139 t18039)))
(.right false 300125000000000000000000000
(.stop 95 t15457 t17141)
(.stop 127 t15457 t17142)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t15463 t18038)
(.stop 159 t15463 t18039))
(.left false 781250000000000000000000000
(.stop 127 t15120 t17137)
(.stop 127 t15118 t17137)))
(.right false 300125000000000000000000000
(.stop 95 t15458 t17141)
(.stop 95 t15458 t17142))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15140 t18038)
(.stop 127 t15141 t18038))
(.left true 663256835937500000000000000
(.stop 127 t15140 t18039)
(.stop 159 t15141 t18039)))
(.right false 300125000000000000000000000
(.stop 127 t15459 t17141)
(.stop 127 t15459 t17142)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t15486 t18038)
(.stop 191 t15486 t18039))
(.left false 843750000000000000000000000
(.stop 159 t15132 t17137)
(.stop 159 t15136 t17137)))
(.right false 300125000000000000000000000
(.stop 95 t15462 t17141)
(.stop 127 t15462 t17142))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17131)
(.right true 163750000000000000000000000
(.stop 95 t15147 t17194)
(.stop 95 t15147 t17195)))
(.left true 524433593750000000000000000
(.stop 127 t15148 t17131)
(.right true 163750000000000000000000000
(.stop 95 t15149 t17194)
(.stop 95 t15149 t17195))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15146 t17143)
(.stop 127 t15147 t17143))
(.left true 524433593750000000000000000
(.stop 127 t15146 t17144)
(.stop 191 t15147 t17144)))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15148 t17143)
(.stop 127 t15149 t17143))
(.right false 128625000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t15148 t17145)
(.stop 95 t15149 t17145))
(.left true 524433593750000000000000000
(.stop 95 t15148 t17146)
(.stop 95 t15149 t17146))))))
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t15154 t17194)
(.stop 127 t15155 t17194))
(.stop 95 t15464 t17195))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20908 t17194)
(.stop 127 t20909 t17194))
(.stop 95 t15465 t17195)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15182 t17194)
(.stop 127 t15183 t17194))
(.stop 127 t15466 t17195))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t15170 t17194)
(.stop 95 t15184 t17194))
(.left true 767670898437500000000000000
(.stop 95 t15175 t17194)
(.stop 95 t15185 t17194)))
(.stop 95 t15471 t17195))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 159 t15464 t18036)
(.stop 191 t15464 t18037))
(.right false 128625000000000000000000000
(.stop 95 t15464 t17145)
(.stop 95 t15464 t17146)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t20908 t18036)
(.stop 95 t20909 t18036))
(.left false 906250000000000000000000000
(.stop 127 t20908 t18037)
(.stop 127 t20909 t18037)))
(.right false 128625000000000000000000000
(.stop 95 t15465 t17145)
(.stop 95 t15465 t17146))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 159 t15466 t18036)
(.stop 159 t15466 t18037))
(.right false 128625000000000000000000000
(.stop 95 t15466 t17145)
(.stop 95 t15466 t17146)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15469 t18036)
(.stop 127 t15470 t18036))
(.left false 968750000000000000000000000
(.stop 127 t15469 t18037)
(.stop 127 t15470 t18037)))
(.right false 128625000000000000000000000
(.stop 95 t15471 t17145)
(.stop 95 t15471 t17146)))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t21159 t17147)
(.left true 524433593750000000000000000
(.stop 95 t15146 t17135)
(.stop 95 t15147 t17135)))
(.right true 163750000000000000000000000
(.stop 127 t15472 t17147)
(.left true 524433593750000000000000000
(.stop 95 t15148 t17135)
(.stop 95 t15149 t17135))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t21159 t17149)
(.left true 524433593750000000000000000
(.stop 127 t15146 t17136)
(.stop 95 t15147 t17136)))
(.right true 163750000000000000000000000
(.stop 127 t15472 t17149)
(.left true 524433593750000000000000000
(.stop 127 t15148 t17136)
(.stop 95 t15149 t17136)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t15464 t17147)
(.stop 95 t15464 t17135))
(.right true 163750000000000000000000000
(.stop 191 t15464 t17149)
(.stop 127 t15464 t17136)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20908 t17147)
(.stop 127 t20909 t17147))
(.stop 95 t15465 t17135))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20908 t17149)
(.stop 127 t20909 t17149))
(.stop 95 t15465 t17136))))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15466 t17147)
(.stop 127 t15466 t17135))
(.right true 163750000000000000000000000
(.stop 159 t15466 t17149)
(.stop 127 t15466 t17136)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15469 t17147)
(.stop 127 t15470 t17147))
(.stop 95 t15471 t17135))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15469 t17149)
(.stop 127 t15470 t17149))
(.stop 95 t15471 t17136))))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t17137)
(.stop 159 t15147 t17137))
(.left true 524433593750000000000000000
(.stop 127 t15148 t17137)
(.stop 127 t15149 t17137)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15146 t17141)
(.stop 127 t15146 t17142))
(.right false 300125000000000000000000000
(.stop 127 t15147 t17141)
(.stop 127 t15147 t17142)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t15148 t17141)
(.stop 127 t15148 t17142))
(.right false 300125000000000000000000000
(.stop 127 t15149 t17141)
(.stop 127 t15149 t17142)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 255 t15464 t18038)
(.stop 255 t15464 t18039))
(.right false 300125000000000000000000000
(.stop 127 t15464 t17141)
(.stop 127 t15464 t17142)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20908 t18038)
(.stop 159 t20909 t18038))
(.left true 767670898437500000000000000
(.stop 159 t20910 t18039)
(.stop 159 t20911 t18039)))
(.right false 300125000000000000000000000
(.stop 127 t15465 t17141)
(.stop 127 t15465 t17142))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 159 t15466 t18038)
(.stop 159 t15466 t18039))
(.right false 300125000000000000000000000
(.stop 127 t15466 t17141)
(.stop 127 t15466 t17142)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15469 t18038)
(.stop 127 t15470 t18038))
(.left false 968750000000000000000000000
(.stop 159 t15469 t18039)
(.stop 127 t15470 t18039)))
(.right false 300125000000000000000000000
(.stop 127 t15471 t17141)
(.stop 127 t15471 t17142)))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15473 t17194)
(.stop 63 t15473 t17195))
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 95 t15244 t17143)
(.stop 95 t15245 t17143))
(.stop 63 t15473 t17144)))
(.right false 85750000000000000000000000
(.stop 63 t15248 t17131)
(.stop 95 t15248 t17132)))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t20912 t17194)
(.stop 95 t20913 t17194))
(.stop 63 t15474 t17195))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t20912 t17143)
(.stop 127 t20913 t17143))
(.stop 95 t15474 t17144)))
(.right false 85750000000000000000000000
(.stop 95 t15253 t17131)
(.stop 127 t15253 t17132))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15263 t17134)
(.stop 95 t15255 t17134))
(.stop 95 t15473 t17735))
(.stop 95 t15248 t17133))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t20912 t17134)
(.right false 214375000000000000000000000
(.stop 95 t20913 t17147)
(.stop 127 t20913 t17149)))
(.stop 95 t15474 t17735))
(.right true 163750000000000000000000000
(.stop 95 t15253 t17134)
(.stop 63 t15253 t17735))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t15263 t17137)
(.stop 95 t15255 t17137))
(.stop 95 t15473 t17138))
(.stop 95 t15248 t17731))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t15492 t17137)
(.stop 127 t15491 t17137))
(.stop 95 t15474 t17138))
(.right true 163750000000000000000000000
(.stop 95 t15253 t17137)
(.stop 63 t15253 t17138))))))
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t15258 t17727)
(.left true 1207871093750000000000000000
(.stop 63 t15261 t17727)
(.stop 47 t15262 t17727)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t17800)
(.stop 47 t15260 t17800))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t17800)
(.stop 47 t15262 t17800)))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t20915 t17194)
(.stop 127 t20916 t17194))
(.stop 95 t15477 t17195))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15267 t17143)
(.stop 95 t15268 t17143))
(.left true 881577148437500000000000000
(.stop 95 t15269 t17143)
(.stop 95 t15272 t17143)))
(.stop 95 t15477 t17144)))
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t15273 t17131)
(.stop 95 t15274 t17131))
(.left false 906250000000000000000000000
(.stop 95 t15273 t17132)
(.stop 127 t15274 t17132))))
(.right false 85750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t15281 t17194)
(.stop 95 t15277 t17194))
(.left true 881577148437500000000000000
(.stop 95 t15282 t17194)
(.stop 95 t15280 t17194)))
(.stop 95 t15482 t17195))
(.left false 968750000000000000000000000
(.stop 95 t15285 t17131)
(.left true 1004975585937500000000000000
(.stop 95 t15286 t17131)
(.stop 63 t15287 t17131))))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15281 t17143)
(.stop 95 t15277 t17143))
(.right false 128625000000000000000000000
(.stop 127 t15311 t18036)
(.stop 127 t15311 t18037)))
(.stop 95 t15482 t17144))
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t15285 t17143)
(.stop 63 t15285 t17144))
(.right true 163750000000000000000000000
(.stop 95 t15302 t17143)
(.stop 63 t15302 t17144))))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t20915 t17147)
(.stop 127 t20916 t17147))
(.left false 906250000000000000000000000
(.stop 127 t20915 t17149)
(.stop 127 t20916 t17149)))
(.stop 95 t15477 t17735))
(.right true 163750000000000000000000000
(.stop 127 t15481 t17134)
(.stop 63 t15481 t17735)))
(.left true 942089843750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15480 t17147)
(.stop 127 t15311 t17147))
(.stop 95 t15482 t17135))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t15480 t17149)
(.stop 127 t15311 t17149))
(.stop 95 t15482 t17136)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t15285 t17134)
(.stop 95 t15302 t17134))
(.stop 63 t15483 t17735))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15267 t17137)
(.stop 95 t15268 t17137))
(.left true 881577148437500000000000000
(.stop 127 t15269 t17137)
(.stop 95 t15272 t17137)))
(.stop 127 t15477 t17138))
(.right true 163750000000000000000000000
(.stop 127 t15481 t17137)
(.stop 63 t15481 t17138)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t15281 t17137)
(.stop 127 t15277 t17137))
(.left true 881577148437500000000000000
(.stop 127 t15282 t17137)
(.stop 127 t15280 t17137)))
(.stop 127 t15482 t17138))
(.right true 163750000000000000000000000
(.stop 159 t15483 t17137)
(.stop 95 t15483 t17138))))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15303 t17727)
(.stop 47 t15304 t17727))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t15305 t17131)
(.stop 63 t15305 t17132))
(.stop 47 t15306 t17727)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t15303 t17133)
(.stop 63 t15303 t17731))
(.stop 47 t15304 t17800))
(.right false 257250000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15305 t17133)
(.stop 47 t15306 t17133))
(.left true 1207871093750000000000000000
(.stop 95 t15305 t17731)
(.stop 47 t15306 t17731))))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t15107 t17159)
(.stop 127 t15109 t17159))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15107 t17169)
(.stop 127 t15107 t17170))
(.right true 193437500000000000000000000
(.stop 127 t15109 t17169)
(.stop 127 t15109 t17170))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t15108 t17159)
(.right true 193437500000000000000000000
(.stop 127 t15108 t17169)
(.stop 127 t15108 t17170)))
(.right true 163750000000000000000000000
(.stop 159 t15110 t17159)
(.right true 193437500000000000000000000
(.stop 127 t15110 t17169)
(.stop 127 t15110 t17170)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t15484 t17167)
(.left false 812500000000000000000000000
(.stop 191 t15107 t17168)
(.stop 159 t15109 t17168)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t15108 t17167)
(.right true 193437500000000000000000000
(.stop 159 t15108 t17173)
(.stop 127 t15108 t17174)))
(.right true 163750000000000000000000000
(.stop 191 t15110 t17167)
(.stop 255 t15110 t17168)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15113 t17159)
(.left false 781250000000000000000000000
(.stop 191 t15114 t17159)
(.stop 191 t15115 t17159)))
(.right true 193437500000000000000000000
(.stop 159 t15457 t17169)
(.stop 95 t15457 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15119 t17159)
(.stop 191 t15117 t17159))
(.left false 781250000000000000000000000
(.stop 159 t15120 t17159)
(.stop 159 t15118 t17159)))
(.left true 767670898437500000000000000
(.stop 127 t15463 t17160)
(.stop 95 t15485 t17160))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15140 t17159)
(.left false 843750000000000000000000000
(.stop 191 t15122 t17159)
(.stop 159 t15124 t17159)))
(.right true 193437500000000000000000000
(.stop 159 t15459 t17169)
(.stop 95 t15459 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t15131 t17159)
(.stop 191 t15133 t17159))
(.left false 843750000000000000000000000
(.stop 159 t15132 t17159)
(.stop 159 t15136 t17159)))
(.right true 193437500000000000000000000
(.stop 127 t15462 t17169)
(.stop 95 t15462 t17170)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 319 t15113 t17167)
(.left false 781250000000000000000000000
(.stop 255 t15114 t17167)
(.stop 191 t15115 t17167)))
(.right true 193437500000000000000000000
(.stop 191 t15457 t17173)
(.stop 127 t15457 t17174)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15119 t17167)
(.stop 191 t15117 t17167))
(.left false 781250000000000000000000000
(.stop 191 t15120 t17167)
(.stop 191 t15118 t17167)))
(.left true 767670898437500000000000000
(.stop 159 t15463 t17168)
(.stop 127 t15485 t17168))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15140 t17167)
(.left false 843750000000000000000000000
(.stop 191 t15122 t17167)
(.stop 191 t15124 t17167)))
(.right true 193437500000000000000000000
(.stop 191 t15459 t17173)
(.stop 95 t15459 t17174)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 191 t15131 t17167)
(.stop 191 t15133 t17167))
(.left false 843750000000000000000000000
(.stop 191 t15132 t17167)
(.stop 191 t15136 t17167)))
(.left true 767670898437500000000000000
(.stop 159 t15486 t17168)
(.stop 127 t15487 t17168)))))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t15146 t17159)
(.stop 159 t15147 t17159))
(.left true 524433593750000000000000000
(.stop 127 t15148 t17159)
(.stop 127 t15149 t17159)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t15146 t17169)
(.stop 127 t15146 t17170))
(.stop 159 t15147 t17160))
(.left true 524433593750000000000000000
(.stop 191 t15148 t17160)
(.stop 159 t15149 t17160))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15239 t17167)
(.left false 937500000000000000000000000
(.stop 159 t15146 t17168)
(.stop 159 t15148 t17168)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15147 t17167)
(.stop 159 t15147 t17168))
(.right true 163750000000000000000000000
(.stop 127 t15149 t17167)
(.stop 127 t15149 t17168)))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t17159)
(.stop 255 t15240 t17159))
(.right true 193437500000000000000000000
(.stop 159 t15464 t17169)
(.stop 95 t15464 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t15156 t17159)
(.stop 159 t15158 t17159))
(.left false 906250000000000000000000000
(.stop 159 t15157 t17159)
(.stop 159 t15161 t17159)))
(.right true 193437500000000000000000000
(.stop 127 t15465 t17169)
(.stop 95 t15465 t17170))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 127 t15201 t17159)
(.stop 159 t15232 t17159))
(.right true 193437500000000000000000000
(.stop 127 t15466 t17169)
(.stop 95 t15466 t17170)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15241 t17159)
(.stop 319 t15488 t17159))
(.stop 159 t15471 t17160))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t17167)
(.stop 255 t15240 t17167))
(.right true 193437500000000000000000000
(.stop 159 t15464 t17173)
(.stop 95 t15464 t17174)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t15156 t17167)
(.stop 159 t15158 t17167))
(.left false 906250000000000000000000000
(.stop 159 t15157 t17167)
(.stop 159 t15161 t17167)))
(.stop 255 t15465 t17168)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 319 t15466 t17167)
(.stop 191 t15466 t17168))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15241 t17167)
(.stop 255 t15488 t17167))
(.stop 159 t15471 t17168)))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15107 t17183)
(.stop 159 t15107 t17184))
(.right true 163750000000000000000000000
(.stop 127 t15109 t17183)
(.stop 159 t15109 t17184)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 319 t15108 t17183)
(.right true 193437500000000000000000000
(.stop 191 t15108 t17225)
(.stop 127 t15108 t17226)))
(.right true 163750000000000000000000000
(.stop 191 t15110 t17183)
(.stop 255 t15110 t17184))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t15107 t17190)
(.stop 159 t15107 t17192))
(.stop 191 t15109 t17180))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 568334960937500000000000000
(.stop 127 t15202 t17190)
(.stop 191 t15203 t17190))
(.right true 193437500000000000000000000
(.stop 191 t15108 t17780)
(.stop 159 t15108 t17781)))
(.right true 163750000000000000000000000
(.stop 255 t15110 t17190)
(.stop 255 t15110 t17192)))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 359 t15113 t17183)
(.left false 781250000000000000000000000
(.stop 255 t15114 t17183)
(.stop 255 t15115 t17183)))
(.left true 663256835937500000000000000
(.stop 255 t15113 t17184)
(.stop 255 t15139 t17184)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.left false 781250000000000000000000000
(.stop 191 t15204 t17190)
(.stop 191 t15205 t17190))
(.left false 781250000000000000000000000
(.stop 319 t15114 t17190)
(.stop 255 t15115 t17190)))
(.left true 663256835937500000000000000
(.stop 255 t15113 t17192)
(.stop 255 t15139 t17192))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t17183)
(.left false 843750000000000000000000000
(.stop 191 t15122 t17183)
(.stop 191 t15124 t17183)))
(.right true 193437500000000000000000000
(.stop 191 t15459 t17225)
(.stop 127 t15459 t17226)))
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 255 t15140 t17190)
(.left false 843750000000000000000000000
(.stop 255 t15122 t17190)
(.stop 191 t15124 t17190)))
(.left true 663256835937500000000000000
(.stop 191 t15140 t17192)
(.stop 191 t15141 t17192)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.stop 255 t15119 t17183)
(.stop 255 t15117 t17183))
(.left false 781250000000000000000000000
(.stop 255 t15120 t17183)
(.stop 191 t15118 t17183)))
(.left true 767670898437500000000000000
(.stop 191 t15463 t17184)
(.stop 127 t15485 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 781250000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t15119 t21149)
(.stop 255 t15119 t21150))
(.stop 319 t15117 t17190))
(.left false 781250000000000000000000000
(.stop 319 t15120 t17190)
(.stop 255 t15118 t17190)))
(.left true 767670898437500000000000000
(.stop 191 t15463 t17192)
(.stop 159 t15485 t17192))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t15131 t17183)
(.stop 191 t15133 t17183))
(.left false 843750000000000000000000000
(.stop 191 t15132 t17183)
(.stop 191 t15136 t17183)))
(.left true 767670898437500000000000000
(.stop 159 t15486 t17184)
(.stop 159 t15487 t17184)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.left false 843750000000000000000000000
(.stop 255 t15131 t17190)
(.stop 191 t15133 t17190))
(.left false 843750000000000000000000000
(.stop 191 t15132 t17190)
(.stop 191 t15136 t17190)))
(.left true 767670898437500000000000000
(.stop 191 t15486 t17192)
(.stop 159 t15487 t17192)))))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15239 t17183)
(.left false 937500000000000000000000000
(.stop 127 t15146 t17184)
(.stop 127 t15148 t17184)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15147 t17183)
(.stop 159 t15147 t17184))
(.right true 163750000000000000000000000
(.stop 127 t15149 t17183)
(.stop 127 t15149 t17184))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15239 t17190)
(.stop 191 t15239 t17192))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15147 t17190)
(.stop 159 t15147 t17192))
(.stop 191 t15149 t17180))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 159 t15188 t17183)
(.stop 255 t15240 t17183))
(.right true 193437500000000000000000000
(.stop 159 t15464 t17225)
(.stop 127 t15464 t17226)))
(.right true 163750000000000000000000000
(.stop 255 t15466 t17183)
(.stop 191 t15466 t17184)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 663256835937500000000000000
(.stop 191 t15188 t17190)
(.stop 255 t15240 t17190))
(.stop 255 t15464 t17192))
(.right true 163750000000000000000000000
(.stop 255 t15466 t17190)
(.stop 191 t15466 t17192))))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 359 t20910 t17183)
(.stop 319 t20911 t17183))
(.stop 191 t15465 t17184))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 319 t20910 t17190)
(.stop 319 t20911 t17190))
(.stop 191 t15465 t17192)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15241 t17183)
(.stop 255 t15488 t17183))
(.stop 159 t15471 t17184))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t15241 t17190)
(.stop 255 t15488 t17190))
(.stop 159 t15471 t17192))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t15263 t17159)
(.stop 95 t15255 t17159))
(.stop 95 t15473 t17160))
(.stop 127 t15248 t17166))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t15263 t17167)
(.stop 127 t15255 t17167))
(.stop 95 t15473 t17168))
(.stop 127 t15248 t17162)))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t15492 t17159)
(.stop 127 t15491 t17159))
(.stop 95 t15474 t17160))
(.right true 163750000000000000000000000
(.stop 95 t15253 t17159)
(.stop 63 t15253 t17160)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15249 t17167)
(.stop 159 t15251 t17167))
(.stop 159 t15491 t17167))
(.stop 127 t15474 t17168))
(.left true 1004975585937500000000000000
(.stop 127 t15264 t17162)
(.stop 95 t15265 t17162)))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t17802)
(.stop 47 t15260 t17802))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t17802)
(.stop 47 t15262 t17802))))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t15254 t17183)
(.stop 159 t15246 t17183))
(.stop 127 t15255 t17183))
(.stop 127 t15473 t17184))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t15254 t17190)
(.stop 159 t15246 t17190))
(.stop 127 t15263 t17192))
(.left false 781250000000000000000000000
(.stop 159 t15266 t17180)
(.stop 159 t15247 t17180))))
(.right false 600250000000000000000000000
(.stop 127 t15248 t17179)
(.stop 159 t15248 t17180)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t15249 t17183)
(.stop 159 t15251 t17183))
(.stop 159 t15491 t17183))
(.stop 127 t15474 t17184))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t15249 t17190)
(.stop 159 t15251 t17190))
(.stop 127 t15492 t17192))
(.right true 163750000000000000000000000
(.stop 159 t15491 t17190)
(.stop 95 t15491 t17192))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t15264 t17179)
(.stop 95 t15265 t17179))
(.left true 1004975585937500000000000000
(.stop 127 t15264 t17180)
(.stop 95 t15265 t17180)))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t15259 t17807)
(.stop 47 t15260 t17807))
(.left true 1207871093750000000000000000
(.stop 95 t15261 t17807)
(.stop 47 t15262 t17807)))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t15267 t17159)
(.stop 159 t15269 t17159))
(.stop 159 t15493 t17159))
(.stop 127 t15477 t17160))
(.right true 163750000000000000000000000
(.stop 127 t15481 t17159)
(.stop 95 t15481 t17160)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 319 t20917 t17167)
(.stop 159 t15493 t17167))
(.stop 127 t15477 t17168))
(.right true 163750000000000000000000000
(.stop 159 t15481 t17167)
(.stop 95 t15481 t17168))))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 255 t15480 t17159)
(.stop 191 t15311 t17159))
(.stop 127 t15482 t17160))
(.right true 163750000000000000000000000
(.stop 159 t15483 t17159)
(.stop 95 t15483 t17160)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t15310 t17167)
(.stop 191 t15309 t17167))
(.stop 127 t15482 t17168))
(.right true 163750000000000000000000000
(.stop 159 t15483 t17167)
(.stop 95 t15483 t17168)))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t15303 t17166)
(.stop 63 t15303 t17162))
(.stop 47 t15304 t17802))
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t15305 t17166)
(.stop 95 t15305 t17162))
(.stop 63 t15306 t17802))))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 319 t20917 t17183)
(.stop 159 t15493 t17183))
(.stop 159 t15477 t17184))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t20917 t17190)
(.stop 191 t15493 t17190))
(.stop 159 t15477 t17192)))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t15307 t17179)
(.stop 95 t15308 t17179))
(.left true 1004975585937500000000000000
(.stop 159 t15307 t17180)
(.stop 95 t15308 t17180))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 255 t15310 t17183)
(.stop 191 t15309 t17183))
(.stop 127 t15482 t17184))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t15310 t17190)
(.stop 159 t15309 t17190))
(.stop 159 t15482 t17192)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t15483 t17183)
(.stop 95 t15483 t17184))
(.left true 1004975585937500000000000000
(.stop 159 t15494 t17180)
(.stop 127 t15312 t17180)))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 95 t15303 t17807)
(.stop 47 t15304 t17807))
(.left true 1207871093750000000000000000
(.stop 127 t15305 t17807)
(.stop 63 t15306 t17807))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t15315 t17801)
(.stop 23 t15316 t17801))
(.left true 1677734375000000000000000000
(.stop 47 t15315 t17812)
(.stop 23 t15316 t17812)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t15317 t17801)
(.stop 31 t15318 t17801))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15317 t17802)
(.stop 47 t15317 t17807))
(.stop 31 t15318 t17812))))
(.left false 625000000000000000000000000
(.stop 31 t15319 t17976)
(.left true 2437109375000000000000000000
(.stop 23 t15495 t17976)
(.stop 23 t15496 t17976))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t15321 t17976)
(.stop 23 t15322 t17976))
(.left false 625000000000000000000000000
(.stop 15 t15323 t17976)
(.stop 15 t15324 t17976))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t15327 t17801)
(.stop 47 t15328 t17801))
(.stop 31 t15326 t17801))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t15325 t17802)
(.stop 47 t15325 t17807))
(.stop 31 t15326 t17812)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t15329 t17801)
(.right false 171500000000000000000000000
(.stop 47 t15330 t17727)
(.stop 47 t15330 t17800)))
(.stop 47 t15331 t17801))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t15329 t17802)
(.stop 47 t15330 t17802))
(.left false 937500000000000000000000000
(.stop 47 t15329 t17807)
(.stop 47 t15330 t17807)))
(.stop 47 t15331 t17812))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 31 t15332 t17976)
(.stop 23 t15333 t17976))
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t15334 t17801)
(.stop 23 t15334 t17812))
(.stop 23 t15335 t17976))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t15336 t17976)
(.stop 23 t15337 t17976))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t15338 t17976)
(.stop 15 t15339 t17976))
(.left true 4411484375000000000000000000
(.stop 15 t15340 t17976)
(.stop 15 t15341 t17976))))))))

theorem tree00_ok : Route.test 92 359 61361412722342 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R041
