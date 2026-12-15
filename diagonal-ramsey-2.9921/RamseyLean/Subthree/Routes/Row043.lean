import Subthree.CheckedTree
import Subthree.Sides.Part283
import Subthree.Sides.Part284
import Subthree.Sides.Part285
import Subthree.Sides.Part286

/-! All 1930 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R043
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,9,4,-9,81749960,57526424057378⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨180,92,0,90⟩
def gy : Grid := ⟨80,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,235000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,235000000000000000000000000,0,285000000000000000000000000,0,755000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨235000000000000000000000000,0,0,235000000000000000000000000,0,755000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t21778 : Card gx false := ⟨Group283.side21778,Group283.side21778_sound⟩
def t21779 : Card gy true := ⟨Group283.side21779,Group283.side21779_sound⟩
def t21780 : Card gx false := ⟨Group283.side21780,Group283.side21780_sound⟩
def t21781 : Card gy true := ⟨Group283.side21781,Group283.side21781_sound⟩
def t21782 : Card gy true := ⟨Group283.side21782,Group283.side21782_sound⟩
def t21783 : Card gy true := ⟨Group283.side21783,Group283.side21783_sound⟩
def t21784 : Card gy true := ⟨Group283.side21784,Group283.side21784_sound⟩
def t21785 : Card gx false := ⟨Group283.side21785,Group283.side21785_sound⟩
def t21786 : Card gx false := ⟨Group283.side21786,Group283.side21786_sound⟩
def t21787 : Card gx false := ⟨Group283.side21787,Group283.side21787_sound⟩
def t21788 : Card gx false := ⟨Group283.side21788,Group283.side21788_sound⟩
def t21789 : Card gx false := ⟨Group283.side21789,Group283.side21789_sound⟩
def t21790 : Card gy true := ⟨Group283.side21790,Group283.side21790_sound⟩
def t21791 : Card gx false := ⟨Group283.side21791,Group283.side21791_sound⟩
def t21792 : Card gy true := ⟨Group283.side21792,Group283.side21792_sound⟩
def t21793 : Card gy true := ⟨Group283.side21793,Group283.side21793_sound⟩
def t21794 : Card gy true := ⟨Group283.side21794,Group283.side21794_sound⟩
def t21795 : Card gx false := ⟨Group283.side21795,Group283.side21795_sound⟩
def t21796 : Card gx false := ⟨Group283.side21796,Group283.side21796_sound⟩
def t21797 : Card gy true := ⟨Group283.side21797,Group283.side21797_sound⟩
def t21798 : Card gy true := ⟨Group283.side21798,Group283.side21798_sound⟩
def t21799 : Card gy true := ⟨Group283.side21799,Group283.side21799_sound⟩
def t21800 : Card gy true := ⟨Group283.side21800,Group283.side21800_sound⟩
def t21801 : Card gy true := ⟨Group283.side21801,Group283.side21801_sound⟩
def t21802 : Card gy true := ⟨Group283.side21802,Group283.side21802_sound⟩
def t21803 : Card gy true := ⟨Group283.side21803,Group283.side21803_sound⟩
def t21804 : Card gx false := ⟨Group283.side21804,Group283.side21804_sound⟩
def t21805 : Card gx false := ⟨Group283.side21805,Group283.side21805_sound⟩
def t21806 : Card gx false := ⟨Group283.side21806,Group283.side21806_sound⟩
def t21807 : Card gx false := ⟨Group283.side21807,Group283.side21807_sound⟩
def t21808 : Card gx false := ⟨Group283.side21808,Group283.side21808_sound⟩
def t21809 : Card gx false := ⟨Group283.side21809,Group283.side21809_sound⟩
def t21810 : Card gx false := ⟨Group283.side21810,Group283.side21810_sound⟩
def t21811 : Card gx false := ⟨Group283.side21811,Group283.side21811_sound⟩
def t21812 : Card gx false := ⟨Group283.side21812,Group283.side21812_sound⟩
def t21813 : Card gx false := ⟨Group283.side21813,Group283.side21813_sound⟩
def t21814 : Card gx false := ⟨Group283.side21814,Group283.side21814_sound⟩
def t21815 : Card gx false := ⟨Group283.side21815,Group283.side21815_sound⟩
def t21816 : Card gx false := ⟨Group283.side21816,Group283.side21816_sound⟩
def t21817 : Card gx false := ⟨Group283.side21817,Group283.side21817_sound⟩
def t21818 : Card gx false := ⟨Group283.side21818,Group283.side21818_sound⟩
def t21819 : Card gx false := ⟨Group283.side21819,Group283.side21819_sound⟩
def t21820 : Card gx false := ⟨Group283.side21820,Group283.side21820_sound⟩
def t21821 : Card gx false := ⟨Group283.side21821,Group283.side21821_sound⟩
def t21822 : Card gx false := ⟨Group283.side21822,Group283.side21822_sound⟩
def t21823 : Card gy true := ⟨Group283.side21823,Group283.side21823_sound⟩
def t21824 : Card gy true := ⟨Group283.side21824,Group283.side21824_sound⟩
def t21825 : Card gx false := ⟨Group283.side21825,Group283.side21825_sound⟩
def t21826 : Card gx false := ⟨Group283.side21826,Group283.side21826_sound⟩
def t21827 : Card gx false := ⟨Group283.side21827,Group283.side21827_sound⟩
def t21828 : Card gx false := ⟨Group283.side21828,Group283.side21828_sound⟩
def t21829 : Card gx false := ⟨Group283.side21829,Group283.side21829_sound⟩
def t21830 : Card gx false := ⟨Group283.side21830,Group283.side21830_sound⟩
def t21831 : Card gx false := ⟨Group283.side21831,Group283.side21831_sound⟩
def t21832 : Card gx false := ⟨Group283.side21832,Group283.side21832_sound⟩
def t21833 : Card gx false := ⟨Group283.side21833,Group283.side21833_sound⟩
def t21834 : Card gx false := ⟨Group283.side21834,Group283.side21834_sound⟩
def t21835 : Card gx false := ⟨Group283.side21835,Group283.side21835_sound⟩
def t21836 : Card gx false := ⟨Group283.side21836,Group283.side21836_sound⟩
def t21837 : Card gx false := ⟨Group283.side21837,Group283.side21837_sound⟩
def t21838 : Card gx false := ⟨Group283.side21838,Group283.side21838_sound⟩
def t21839 : Card gx false := ⟨Group283.side21839,Group283.side21839_sound⟩
def t21840 : Card gx false := ⟨Group283.side21840,Group283.side21840_sound⟩
def t21841 : Card gx false := ⟨Group283.side21841,Group283.side21841_sound⟩
def t21842 : Card gx false := ⟨Group283.side21842,Group283.side21842_sound⟩
def t21843 : Card gx false := ⟨Group283.side21843,Group283.side21843_sound⟩
def t21844 : Card gy true := ⟨Group283.side21844,Group283.side21844_sound⟩
def t21845 : Card gx false := ⟨Group283.side21845,Group283.side21845_sound⟩
def t21846 : Card gx false := ⟨Group283.side21846,Group283.side21846_sound⟩
def t21847 : Card gx false := ⟨Group283.side21847,Group283.side21847_sound⟩
def t21848 : Card gx false := ⟨Group283.side21848,Group283.side21848_sound⟩
def t21849 : Card gx false := ⟨Group283.side21849,Group283.side21849_sound⟩
def t21850 : Card gx false := ⟨Group283.side21850,Group283.side21850_sound⟩
def t21851 : Card gx false := ⟨Group283.side21851,Group283.side21851_sound⟩
def t21852 : Card gx false := ⟨Group283.side21852,Group283.side21852_sound⟩
def t21853 : Card gx false := ⟨Group283.side21853,Group283.side21853_sound⟩
def t21854 : Card gx false := ⟨Group283.side21854,Group283.side21854_sound⟩
def t21855 : Card gx false := ⟨Group283.side21855,Group283.side21855_sound⟩
def t21856 : Card gx false := ⟨Group283.side21856,Group283.side21856_sound⟩
def t21857 : Card gx false := ⟨Group283.side21857,Group283.side21857_sound⟩
def t21858 : Card gx false := ⟨Group283.side21858,Group283.side21858_sound⟩
def t21859 : Card gy true := ⟨Group283.side21859,Group283.side21859_sound⟩
def t21860 : Card gx false := ⟨Group283.side21860,Group283.side21860_sound⟩
def t21861 : Card gx false := ⟨Group283.side21861,Group283.side21861_sound⟩
def t21862 : Card gx false := ⟨Group283.side21862,Group283.side21862_sound⟩
def t21863 : Card gx false := ⟨Group284.side21863,Group284.side21863_sound⟩
def t21864 : Card gx false := ⟨Group284.side21864,Group284.side21864_sound⟩
def t21865 : Card gx false := ⟨Group284.side21865,Group284.side21865_sound⟩
def t21866 : Card gx false := ⟨Group284.side21866,Group284.side21866_sound⟩
def t21867 : Card gx false := ⟨Group284.side21867,Group284.side21867_sound⟩
def t21868 : Card gx false := ⟨Group284.side21868,Group284.side21868_sound⟩
def t21869 : Card gx false := ⟨Group284.side21869,Group284.side21869_sound⟩
def t21870 : Card gx false := ⟨Group284.side21870,Group284.side21870_sound⟩
def t21871 : Card gx false := ⟨Group284.side21871,Group284.side21871_sound⟩
def t21872 : Card gx false := ⟨Group284.side21872,Group284.side21872_sound⟩
def t21873 : Card gx false := ⟨Group284.side21873,Group284.side21873_sound⟩
def t21874 : Card gx false := ⟨Group284.side21874,Group284.side21874_sound⟩
def t21875 : Card gx false := ⟨Group284.side21875,Group284.side21875_sound⟩
def t21876 : Card gx false := ⟨Group284.side21876,Group284.side21876_sound⟩
def t21877 : Card gx false := ⟨Group284.side21877,Group284.side21877_sound⟩
def t21878 : Card gx false := ⟨Group284.side21878,Group284.side21878_sound⟩
def t21879 : Card gx false := ⟨Group284.side21879,Group284.side21879_sound⟩
def t21880 : Card gx false := ⟨Group284.side21880,Group284.side21880_sound⟩
def t21881 : Card gx false := ⟨Group284.side21881,Group284.side21881_sound⟩
def t21882 : Card gx false := ⟨Group284.side21882,Group284.side21882_sound⟩
def t21883 : Card gx false := ⟨Group284.side21883,Group284.side21883_sound⟩
def t21884 : Card gx false := ⟨Group284.side21884,Group284.side21884_sound⟩
def t21885 : Card gx false := ⟨Group284.side21885,Group284.side21885_sound⟩
def t21886 : Card gx false := ⟨Group284.side21886,Group284.side21886_sound⟩
def t21887 : Card gx false := ⟨Group284.side21887,Group284.side21887_sound⟩
def t21888 : Card gx false := ⟨Group284.side21888,Group284.side21888_sound⟩
def t21889 : Card gy true := ⟨Group284.side21889,Group284.side21889_sound⟩
def t21890 : Card gy true := ⟨Group284.side21890,Group284.side21890_sound⟩
def t21891 : Card gx false := ⟨Group284.side21891,Group284.side21891_sound⟩
def t21892 : Card gx false := ⟨Group284.side21892,Group284.side21892_sound⟩
def t21893 : Card gx false := ⟨Group284.side21893,Group284.side21893_sound⟩
def t21894 : Card gx false := ⟨Group284.side21894,Group284.side21894_sound⟩
def t21895 : Card gx false := ⟨Group284.side21895,Group284.side21895_sound⟩
def t21896 : Card gx false := ⟨Group284.side21896,Group284.side21896_sound⟩
def t21897 : Card gx false := ⟨Group284.side21897,Group284.side21897_sound⟩
def t21898 : Card gx false := ⟨Group284.side21898,Group284.side21898_sound⟩
def t21899 : Card gx false := ⟨Group284.side21899,Group284.side21899_sound⟩
def t21900 : Card gx false := ⟨Group284.side21900,Group284.side21900_sound⟩
def t21901 : Card gx false := ⟨Group284.side21901,Group284.side21901_sound⟩
def t21902 : Card gx false := ⟨Group284.side21902,Group284.side21902_sound⟩
def t21903 : Card gx false := ⟨Group284.side21903,Group284.side21903_sound⟩
def t21904 : Card gx false := ⟨Group284.side21904,Group284.side21904_sound⟩
def t21905 : Card gx false := ⟨Group284.side21905,Group284.side21905_sound⟩
def t21906 : Card gx false := ⟨Group284.side21906,Group284.side21906_sound⟩
def t21907 : Card gx false := ⟨Group284.side21907,Group284.side21907_sound⟩
def t21908 : Card gx false := ⟨Group284.side21908,Group284.side21908_sound⟩
def t21909 : Card gx false := ⟨Group284.side21909,Group284.side21909_sound⟩
def t21910 : Card gx false := ⟨Group284.side21910,Group284.side21910_sound⟩
def t21911 : Card gx false := ⟨Group284.side21911,Group284.side21911_sound⟩
def t21912 : Card gx false := ⟨Group284.side21912,Group284.side21912_sound⟩
def t21913 : Card gy true := ⟨Group284.side21913,Group284.side21913_sound⟩
def t21914 : Card gy true := ⟨Group284.side21914,Group284.side21914_sound⟩
def t21915 : Card gx false := ⟨Group284.side21915,Group284.side21915_sound⟩
def t21916 : Card gx false := ⟨Group284.side21916,Group284.side21916_sound⟩
def t21917 : Card gx false := ⟨Group284.side21917,Group284.side21917_sound⟩
def t21918 : Card gx false := ⟨Group284.side21918,Group284.side21918_sound⟩
def t21919 : Card gx false := ⟨Group284.side21919,Group284.side21919_sound⟩
def t21920 : Card gx false := ⟨Group284.side21920,Group284.side21920_sound⟩
def t21921 : Card gx false := ⟨Group284.side21921,Group284.side21921_sound⟩
def t21922 : Card gx false := ⟨Group284.side21922,Group284.side21922_sound⟩
def t21923 : Card gx false := ⟨Group284.side21923,Group284.side21923_sound⟩
def t21924 : Card gx false := ⟨Group284.side21924,Group284.side21924_sound⟩
def t21925 : Card gx false := ⟨Group284.side21925,Group284.side21925_sound⟩
def t21926 : Card gx false := ⟨Group284.side21926,Group284.side21926_sound⟩
def t21927 : Card gx false := ⟨Group284.side21927,Group284.side21927_sound⟩
def t21928 : Card gx false := ⟨Group284.side21928,Group284.side21928_sound⟩
def t21929 : Card gx false := ⟨Group284.side21929,Group284.side21929_sound⟩
def t21930 : Card gx false := ⟨Group284.side21930,Group284.side21930_sound⟩
def t21931 : Card gx false := ⟨Group284.side21931,Group284.side21931_sound⟩
def t21932 : Card gx false := ⟨Group284.side21932,Group284.side21932_sound⟩
def t21933 : Card gy true := ⟨Group284.side21933,Group284.side21933_sound⟩
def t21934 : Card gy true := ⟨Group284.side21934,Group284.side21934_sound⟩
def t21935 : Card gx false := ⟨Group284.side21935,Group284.side21935_sound⟩
def t21936 : Card gx false := ⟨Group284.side21936,Group284.side21936_sound⟩
def t21937 : Card gx false := ⟨Group284.side21937,Group284.side21937_sound⟩
def t21938 : Card gx false := ⟨Group284.side21938,Group284.side21938_sound⟩
def t21939 : Card gx false := ⟨Group284.side21939,Group284.side21939_sound⟩
def t21940 : Card gx false := ⟨Group284.side21940,Group284.side21940_sound⟩
def t21941 : Card gx false := ⟨Group284.side21941,Group284.side21941_sound⟩
def t21942 : Card gx false := ⟨Group284.side21942,Group284.side21942_sound⟩
def t21943 : Card gx false := ⟨Group284.side21943,Group284.side21943_sound⟩
def t21944 : Card gy true := ⟨Group284.side21944,Group284.side21944_sound⟩
def t21945 : Card gy true := ⟨Group284.side21945,Group284.side21945_sound⟩
def t21946 : Card gx false := ⟨Group284.side21946,Group284.side21946_sound⟩
def t21947 : Card gx false := ⟨Group284.side21947,Group284.side21947_sound⟩
def t21948 : Card gx false := ⟨Group284.side21948,Group284.side21948_sound⟩
def t21949 : Card gy true := ⟨Group284.side21949,Group284.side21949_sound⟩
def t21950 : Card gx false := ⟨Group284.side21950,Group284.side21950_sound⟩
def t21951 : Card gy true := ⟨Group284.side21951,Group284.side21951_sound⟩
def t21952 : Card gx false := ⟨Group284.side21952,Group284.side21952_sound⟩
def t21953 : Card gx false := ⟨Group284.side21953,Group284.side21953_sound⟩
def t21954 : Card gx false := ⟨Group284.side21954,Group284.side21954_sound⟩
def t21955 : Card gx false := ⟨Group284.side21955,Group284.side21955_sound⟩
def t21956 : Card gx false := ⟨Group284.side21956,Group284.side21956_sound⟩
def t21957 : Card gx false := ⟨Group284.side21957,Group284.side21957_sound⟩
def t21958 : Card gy true := ⟨Group284.side21958,Group284.side21958_sound⟩
def t21959 : Card gy true := ⟨Group284.side21959,Group284.side21959_sound⟩
def t21960 : Card gy true := ⟨Group284.side21960,Group284.side21960_sound⟩
def t21961 : Card gy true := ⟨Group284.side21961,Group284.side21961_sound⟩
def t21962 : Card gy true := ⟨Group284.side21962,Group284.side21962_sound⟩
def t21963 : Card gy true := ⟨Group284.side21963,Group284.side21963_sound⟩
def t21964 : Card gy true := ⟨Group284.side21964,Group284.side21964_sound⟩
def t21965 : Card gy true := ⟨Group284.side21965,Group284.side21965_sound⟩
def t21966 : Card gx false := ⟨Group284.side21966,Group284.side21966_sound⟩
def t21967 : Card gx false := ⟨Group284.side21967,Group284.side21967_sound⟩
def t21968 : Card gy true := ⟨Group284.side21968,Group284.side21968_sound⟩
def t21969 : Card gy true := ⟨Group284.side21969,Group284.side21969_sound⟩
def t21970 : Card gy true := ⟨Group284.side21970,Group284.side21970_sound⟩
def t21971 : Card gy true := ⟨Group284.side21971,Group284.side21971_sound⟩
def t21972 : Card gy true := ⟨Group284.side21972,Group284.side21972_sound⟩
def t21973 : Card gy true := ⟨Group284.side21973,Group284.side21973_sound⟩
def t21974 : Card gy true := ⟨Group284.side21974,Group284.side21974_sound⟩
def t21975 : Card gy true := ⟨Group284.side21975,Group284.side21975_sound⟩
def t21976 : Card gy true := ⟨Group284.side21976,Group284.side21976_sound⟩
def t21977 : Card gy true := ⟨Group284.side21977,Group284.side21977_sound⟩
def t21978 : Card gy true := ⟨Group284.side21978,Group284.side21978_sound⟩
def t21979 : Card gy true := ⟨Group284.side21979,Group284.side21979_sound⟩
def t21980 : Card gy true := ⟨Group284.side21980,Group284.side21980_sound⟩
def t21981 : Card gy true := ⟨Group284.side21981,Group284.side21981_sound⟩
def t21982 : Card gx false := ⟨Group284.side21982,Group284.side21982_sound⟩
def t21983 : Card gx false := ⟨Group285.side21983,Group285.side21983_sound⟩
def t21984 : Card gx false := ⟨Group285.side21984,Group285.side21984_sound⟩
def t21985 : Card gx false := ⟨Group285.side21985,Group285.side21985_sound⟩
def t21986 : Card gx false := ⟨Group285.side21986,Group285.side21986_sound⟩
def t21987 : Card gy true := ⟨Group285.side21987,Group285.side21987_sound⟩
def t21988 : Card gy true := ⟨Group285.side21988,Group285.side21988_sound⟩
def t21989 : Card gx false := ⟨Group285.side21989,Group285.side21989_sound⟩
def t21990 : Card gx false := ⟨Group285.side21990,Group285.side21990_sound⟩
def t21991 : Card gy true := ⟨Group285.side21991,Group285.side21991_sound⟩
def t21992 : Card gy true := ⟨Group285.side21992,Group285.side21992_sound⟩
def t21993 : Card gx false := ⟨Group285.side21993,Group285.side21993_sound⟩
def t21994 : Card gx false := ⟨Group285.side21994,Group285.side21994_sound⟩
def t21995 : Card gx false := ⟨Group285.side21995,Group285.side21995_sound⟩
def t21996 : Card gx false := ⟨Group285.side21996,Group285.side21996_sound⟩
def t21997 : Card gy true := ⟨Group285.side21997,Group285.side21997_sound⟩
def t21998 : Card gy true := ⟨Group285.side21998,Group285.side21998_sound⟩
def t21999 : Card gx false := ⟨Group285.side21999,Group285.side21999_sound⟩
def t22000 : Card gx false := ⟨Group285.side22000,Group285.side22000_sound⟩
def t22001 : Card gx false := ⟨Group285.side22001,Group285.side22001_sound⟩
def t22002 : Card gx false := ⟨Group285.side22002,Group285.side22002_sound⟩
def t22003 : Card gy true := ⟨Group285.side22003,Group285.side22003_sound⟩
def t22004 : Card gy true := ⟨Group285.side22004,Group285.side22004_sound⟩
def t22005 : Card gy true := ⟨Group285.side22005,Group285.side22005_sound⟩
def t22006 : Card gy true := ⟨Group285.side22006,Group285.side22006_sound⟩
def t22007 : Card gy true := ⟨Group285.side22007,Group285.side22007_sound⟩
def t22008 : Card gy true := ⟨Group285.side22008,Group285.side22008_sound⟩
def t22009 : Card gx false := ⟨Group285.side22009,Group285.side22009_sound⟩
def t22010 : Card gx false := ⟨Group285.side22010,Group285.side22010_sound⟩
def t22011 : Card gx false := ⟨Group285.side22011,Group285.side22011_sound⟩
def t22012 : Card gx false := ⟨Group285.side22012,Group285.side22012_sound⟩
def t22013 : Card gy true := ⟨Group285.side22013,Group285.side22013_sound⟩
def t22014 : Card gy true := ⟨Group285.side22014,Group285.side22014_sound⟩
def t22015 : Card gx false := ⟨Group285.side22015,Group285.side22015_sound⟩
def t22016 : Card gx false := ⟨Group285.side22016,Group285.side22016_sound⟩
def t22017 : Card gy true := ⟨Group285.side22017,Group285.side22017_sound⟩
def t22018 : Card gy true := ⟨Group285.side22018,Group285.side22018_sound⟩
def t22019 : Card gy true := ⟨Group285.side22019,Group285.side22019_sound⟩
def t22020 : Card gy true := ⟨Group285.side22020,Group285.side22020_sound⟩
def t22021 : Card gx false := ⟨Group285.side22021,Group285.side22021_sound⟩
def t22022 : Card gx false := ⟨Group285.side22022,Group285.side22022_sound⟩
def t22023 : Card gy true := ⟨Group285.side22023,Group285.side22023_sound⟩
def t22024 : Card gy true := ⟨Group285.side22024,Group285.side22024_sound⟩
def t22025 : Card gy true := ⟨Group285.side22025,Group285.side22025_sound⟩
def t22026 : Card gy true := ⟨Group285.side22026,Group285.side22026_sound⟩
def t22027 : Card gy true := ⟨Group285.side22027,Group285.side22027_sound⟩
def t22028 : Card gy true := ⟨Group285.side22028,Group285.side22028_sound⟩
def t22029 : Card gy true := ⟨Group285.side22029,Group285.side22029_sound⟩
def t22030 : Card gy true := ⟨Group285.side22030,Group285.side22030_sound⟩
def t22031 : Card gx false := ⟨Group285.side22031,Group285.side22031_sound⟩
def t22032 : Card gy true := ⟨Group285.side22032,Group285.side22032_sound⟩
def t22033 : Card gy true := ⟨Group285.side22033,Group285.side22033_sound⟩
def t22034 : Card gy true := ⟨Group285.side22034,Group285.side22034_sound⟩
def t22035 : Card gy true := ⟨Group285.side22035,Group285.side22035_sound⟩
def t22036 : Card gx false := ⟨Group285.side22036,Group285.side22036_sound⟩
def t22037 : Card gx false := ⟨Group285.side22037,Group285.side22037_sound⟩
def t22038 : Card gy true := ⟨Group285.side22038,Group285.side22038_sound⟩
def t22039 : Card gy true := ⟨Group285.side22039,Group285.side22039_sound⟩
def t22040 : Card gy true := ⟨Group285.side22040,Group285.side22040_sound⟩
def t22041 : Card gy true := ⟨Group285.side22041,Group285.side22041_sound⟩
def t22042 : Card gy true := ⟨Group285.side22042,Group285.side22042_sound⟩
def t22043 : Card gy true := ⟨Group285.side22043,Group285.side22043_sound⟩
def t22044 : Card gy true := ⟨Group285.side22044,Group285.side22044_sound⟩
def t22045 : Card gy true := ⟨Group285.side22045,Group285.side22045_sound⟩
def t22046 : Card gy true := ⟨Group285.side22046,Group285.side22046_sound⟩
def t22047 : Card gy true := ⟨Group285.side22047,Group285.side22047_sound⟩
def t22048 : Card gy true := ⟨Group285.side22048,Group285.side22048_sound⟩
def t22049 : Card gy true := ⟨Group285.side22049,Group285.side22049_sound⟩
def t22050 : Card gx false := ⟨Group285.side22050,Group285.side22050_sound⟩
def t22051 : Card gx false := ⟨Group285.side22051,Group285.side22051_sound⟩
def t22052 : Card gx false := ⟨Group285.side22052,Group285.side22052_sound⟩
def t22053 : Card gx false := ⟨Group285.side22053,Group285.side22053_sound⟩
def t22054 : Card gx false := ⟨Group285.side22054,Group285.side22054_sound⟩
def t22055 : Card gx false := ⟨Group285.side22055,Group285.side22055_sound⟩
def t22056 : Card gy true := ⟨Group285.side22056,Group285.side22056_sound⟩
def t22057 : Card gy true := ⟨Group285.side22057,Group285.side22057_sound⟩
def t22058 : Card gy true := ⟨Group285.side22058,Group285.side22058_sound⟩
def t22059 : Card gy true := ⟨Group285.side22059,Group285.side22059_sound⟩
def t22060 : Card gy true := ⟨Group285.side22060,Group285.side22060_sound⟩
def t22061 : Card gy true := ⟨Group285.side22061,Group285.side22061_sound⟩
def t22062 : Card gy true := ⟨Group285.side22062,Group285.side22062_sound⟩
def t22063 : Card gy true := ⟨Group285.side22063,Group285.side22063_sound⟩
def t22064 : Card gy true := ⟨Group285.side22064,Group285.side22064_sound⟩
def t22065 : Card gy true := ⟨Group285.side22065,Group285.side22065_sound⟩
def t22066 : Card gy true := ⟨Group285.side22066,Group285.side22066_sound⟩
def t22067 : Card gy true := ⟨Group285.side22067,Group285.side22067_sound⟩
def t22068 : Card gy true := ⟨Group285.side22068,Group285.side22068_sound⟩
def t22069 : Card gy true := ⟨Group285.side22069,Group285.side22069_sound⟩
def t22070 : Card gy true := ⟨Group285.side22070,Group285.side22070_sound⟩
def t22071 : Card gy true := ⟨Group285.side22071,Group285.side22071_sound⟩
def t22072 : Card gy true := ⟨Group285.side22072,Group285.side22072_sound⟩
def t22073 : Card gy true := ⟨Group285.side22073,Group285.side22073_sound⟩
def t22074 : Card gx false := ⟨Group285.side22074,Group285.side22074_sound⟩
def t22075 : Card gx false := ⟨Group285.side22075,Group285.side22075_sound⟩
def t22076 : Card gx false := ⟨Group285.side22076,Group285.side22076_sound⟩
def t22077 : Card gx false := ⟨Group285.side22077,Group285.side22077_sound⟩
def t22078 : Card gx false := ⟨Group285.side22078,Group285.side22078_sound⟩
def t22079 : Card gx false := ⟨Group285.side22079,Group285.side22079_sound⟩
def t22080 : Card gx false := ⟨Group285.side22080,Group285.side22080_sound⟩
def t22081 : Card gx false := ⟨Group285.side22081,Group285.side22081_sound⟩
def t22082 : Card gx false := ⟨Group285.side22082,Group285.side22082_sound⟩
def t22083 : Card gx false := ⟨Group285.side22083,Group285.side22083_sound⟩
def t22084 : Card gx false := ⟨Group285.side22084,Group285.side22084_sound⟩
def t22085 : Card gx false := ⟨Group285.side22085,Group285.side22085_sound⟩
def t22086 : Card gx false := ⟨Group285.side22086,Group285.side22086_sound⟩
def t22087 : Card gx false := ⟨Group285.side22087,Group285.side22087_sound⟩
def t22088 : Card gx false := ⟨Group285.side22088,Group285.side22088_sound⟩
def t22089 : Card gx false := ⟨Group285.side22089,Group285.side22089_sound⟩
def t22090 : Card gx false := ⟨Group285.side22090,Group285.side22090_sound⟩
def t22091 : Card gx false := ⟨Group285.side22091,Group285.side22091_sound⟩
def t22092 : Card gx false := ⟨Group285.side22092,Group285.side22092_sound⟩
def t22093 : Card gx false := ⟨Group285.side22093,Group285.side22093_sound⟩
def t22094 : Card gx false := ⟨Group285.side22094,Group285.side22094_sound⟩
def t22095 : Card gx false := ⟨Group285.side22095,Group285.side22095_sound⟩
def t22096 : Card gx false := ⟨Group285.side22096,Group285.side22096_sound⟩
def t22097 : Card gx false := ⟨Group285.side22097,Group285.side22097_sound⟩
def t22098 : Card gx false := ⟨Group285.side22098,Group285.side22098_sound⟩
def t22099 : Card gx false := ⟨Group286.side22099,Group286.side22099_sound⟩
def t22100 : Card gx false := ⟨Group286.side22100,Group286.side22100_sound⟩
def t22101 : Card gx false := ⟨Group286.side22101,Group286.side22101_sound⟩
def t22102 : Card gx false := ⟨Group286.side22102,Group286.side22102_sound⟩
def t22103 : Card gx false := ⟨Group286.side22103,Group286.side22103_sound⟩
def t22104 : Card gx false := ⟨Group286.side22104,Group286.side22104_sound⟩
def t22105 : Card gx false := ⟨Group286.side22105,Group286.side22105_sound⟩
def t22106 : Card gx false := ⟨Group286.side22106,Group286.side22106_sound⟩
def t22107 : Card gx false := ⟨Group286.side22107,Group286.side22107_sound⟩
def t22108 : Card gx false := ⟨Group286.side22108,Group286.side22108_sound⟩
def t22109 : Card gx false := ⟨Group286.side22109,Group286.side22109_sound⟩
def t22110 : Card gx false := ⟨Group286.side22110,Group286.side22110_sound⟩
def t22111 : Card gx false := ⟨Group286.side22111,Group286.side22111_sound⟩
def t22112 : Card gx false := ⟨Group286.side22112,Group286.side22112_sound⟩
def t22113 : Card gx false := ⟨Group286.side22113,Group286.side22113_sound⟩
def t22114 : Card gx false := ⟨Group286.side22114,Group286.side22114_sound⟩
def t22115 : Card gx false := ⟨Group286.side22115,Group286.side22115_sound⟩
def t22116 : Card gx false := ⟨Group286.side22116,Group286.side22116_sound⟩
def t22117 : Card gx false := ⟨Group286.side22117,Group286.side22117_sound⟩
def t22118 : Card gx false := ⟨Group286.side22118,Group286.side22118_sound⟩
def t22119 : Card gx false := ⟨Group286.side22119,Group286.side22119_sound⟩
def t22120 : Card gx false := ⟨Group286.side22120,Group286.side22120_sound⟩
def t22121 : Card gx false := ⟨Group286.side22121,Group286.side22121_sound⟩
def t22122 : Card gx false := ⟨Group286.side22122,Group286.side22122_sound⟩
def t22123 : Card gx false := ⟨Group286.side22123,Group286.side22123_sound⟩
def t22124 : Card gx false := ⟨Group286.side22124,Group286.side22124_sound⟩
def t22125 : Card gx false := ⟨Group286.side22125,Group286.side22125_sound⟩
def t22126 : Card gx false := ⟨Group286.side22126,Group286.side22126_sound⟩
def t22127 : Card gx false := ⟨Group286.side22127,Group286.side22127_sound⟩
def t22128 : Card gx false := ⟨Group286.side22128,Group286.side22128_sound⟩
def t22129 : Card gx false := ⟨Group286.side22129,Group286.side22129_sound⟩
def t22130 : Card gx false := ⟨Group286.side22130,Group286.side22130_sound⟩
def t22131 : Card gx false := ⟨Group286.side22131,Group286.side22131_sound⟩
def t22132 : Card gx false := ⟨Group286.side22132,Group286.side22132_sound⟩
def t22133 : Card gx false := ⟨Group286.side22133,Group286.side22133_sound⟩
def t22134 : Card gx false := ⟨Group286.side22134,Group286.side22134_sound⟩
def t22135 : Card gx false := ⟨Group286.side22135,Group286.side22135_sound⟩
def t22136 : Card gx false := ⟨Group286.side22136,Group286.side22136_sound⟩
def t22137 : Card gx false := ⟨Group286.side22137,Group286.side22137_sound⟩
def t22138 : Card gx false := ⟨Group286.side22138,Group286.side22138_sound⟩
def t22139 : Card gy true := ⟨Group286.side22139,Group286.side22139_sound⟩
def t22140 : Card gy true := ⟨Group286.side22140,Group286.side22140_sound⟩
def t22141 : Card gx false := ⟨Group286.side22141,Group286.side22141_sound⟩
def t22142 : Card gx false := ⟨Group286.side22142,Group286.side22142_sound⟩
def t22143 : Card gx false := ⟨Group286.side22143,Group286.side22143_sound⟩
def t22144 : Card gx false := ⟨Group286.side22144,Group286.side22144_sound⟩
def t22145 : Card gy true := ⟨Group286.side22145,Group286.side22145_sound⟩
def t22146 : Card gy true := ⟨Group286.side22146,Group286.side22146_sound⟩
def t22147 : Card gx false := ⟨Group286.side22147,Group286.side22147_sound⟩
def t22148 : Card gy true := ⟨Group286.side22148,Group286.side22148_sound⟩
def t22149 : Card gy true := ⟨Group286.side22149,Group286.side22149_sound⟩
def t22150 : Card gx false := ⟨Group286.side22150,Group286.side22150_sound⟩
def t22151 : Card gx false := ⟨Group286.side22151,Group286.side22151_sound⟩
def t22152 : Card gx false := ⟨Group286.side22152,Group286.side22152_sound⟩
def t22153 : Card gx false := ⟨Group286.side22153,Group286.side22153_sound⟩
def t22154 : Card gx false := ⟨Group286.side22154,Group286.side22154_sound⟩
def t22155 : Card gx false := ⟨Group286.side22155,Group286.side22155_sound⟩
def t22156 : Card gx false := ⟨Group286.side22156,Group286.side22156_sound⟩
def t22157 : Card gx false := ⟨Group286.side22157,Group286.side22157_sound⟩
def t22158 : Card gx false := ⟨Group286.side22158,Group286.side22158_sound⟩
def t22159 : Card gx false := ⟨Group286.side22159,Group286.side22159_sound⟩
def t22160 : Card gx false := ⟨Group286.side22160,Group286.side22160_sound⟩
def t22161 : Card gx false := ⟨Group286.side22161,Group286.side22161_sound⟩
def t22162 : Card gx false := ⟨Group286.side22162,Group286.side22162_sound⟩
def t22163 : Card gx false := ⟨Group286.side22163,Group286.side22163_sound⟩
def t22164 : Card gx false := ⟨Group286.side22164,Group286.side22164_sound⟩
def t22165 : Card gx false := ⟨Group286.side22165,Group286.side22165_sound⟩
def t22166 : Card gx false := ⟨Group286.side22166,Group286.side22166_sound⟩
def t22167 : Card gx false := ⟨Group286.side22167,Group286.side22167_sound⟩
def t22168 : Card gx false := ⟨Group286.side22168,Group286.side22168_sound⟩
def t22169 : Card gx false := ⟨Group286.side22169,Group286.side22169_sound⟩
def t22170 : Card gy true := ⟨Group286.side22170,Group286.side22170_sound⟩
def t22171 : Card gy true := ⟨Group286.side22171,Group286.side22171_sound⟩
def t22172 : Card gx false := ⟨Group286.side22172,Group286.side22172_sound⟩
def t22173 : Card gx false := ⟨Group286.side22173,Group286.side22173_sound⟩
def t22174 : Card gx false := ⟨Group286.side22174,Group286.side22174_sound⟩
def t22175 : Card gx false := ⟨Group286.side22175,Group286.side22175_sound⟩
def t22176 : Card gy true := ⟨Group286.side22176,Group286.side22176_sound⟩
def t22177 : Card gy true := ⟨Group286.side22177,Group286.side22177_sound⟩
def t22178 : Card gy true := ⟨Group286.side22178,Group286.side22178_sound⟩
def t22179 : Card gy true := ⟨Group286.side22179,Group286.side22179_sound⟩
def t22180 : Card gx false := ⟨Group286.side22180,Group286.side22180_sound⟩
def t22181 : Card gx false := ⟨Group286.side22181,Group286.side22181_sound⟩
def t22182 : Card gy true := ⟨Group286.side22182,Group286.side22182_sound⟩
def t22183 : Card gy true := ⟨Group286.side22183,Group286.side22183_sound⟩
def t22184 : Card gy true := ⟨Group286.side22184,Group286.side22184_sound⟩
def t22185 : Card gy true := ⟨Group286.side22185,Group286.side22185_sound⟩
def t22186 : Card gy true := ⟨Group286.side22186,Group286.side22186_sound⟩
def t22187 : Card gy true := ⟨Group286.side22187,Group286.side22187_sound⟩
def t22188 : Card gy true := ⟨Group286.side22188,Group286.side22188_sound⟩
def t22189 : Card gy true := ⟨Group286.side22189,Group286.side22189_sound⟩
def t22190 : Card gy true := ⟨Group286.side22190,Group286.side22190_sound⟩
def t22191 : Card gy true := ⟨Group286.side22191,Group286.side22191_sound⟩
def t22192 : Card gy true := ⟨Group286.side22192,Group286.side22192_sound⟩
def t22193 : Card gy true := ⟨Group286.side22193,Group286.side22193_sound⟩
def t22194 : Card gy true := ⟨Group286.side22194,Group286.side22194_sound⟩
def t22195 : Card gy true := ⟨Group286.side22195,Group286.side22195_sound⟩
def t22196 : Card gy true := ⟨Group286.side22196,Group286.side22196_sound⟩
def t22197 : Card gy true := ⟨Group286.side22197,Group286.side22197_sound⟩
def t22198 : Card gy true := ⟨Group286.side22198,Group286.side22198_sound⟩
def t22199 : Card gy true := ⟨Group286.side22199,Group286.side22199_sound⟩
def t22200 : Card gy true := ⟨Group286.side22200,Group286.side22200_sound⟩
def t22201 : Card gy true := ⟨Group286.side22201,Group286.side22201_sound⟩
def t22202 : Card gy true := ⟨Group286.side22202,Group286.side22202_sound⟩
def t22203 : Card gy true := ⟨Group286.side22203,Group286.side22203_sound⟩
def t22204 : Card gx false := ⟨Group286.side22204,Group286.side22204_sound⟩
def t22205 : Card gx false := ⟨Group286.side22205,Group286.side22205_sound⟩
def t22206 : Card gy true := ⟨Group286.side22206,Group286.side22206_sound⟩
def t22207 : Card gy true := ⟨Group286.side22207,Group286.side22207_sound⟩
def t22208 : Card gy true := ⟨Group286.side22208,Group286.side22208_sound⟩
def t22209 : Card gy true := ⟨Group286.side22209,Group286.side22209_sound⟩
def t22210 : Card gx false := ⟨Group286.side22210,Group286.side22210_sound⟩
def t22211 : Card gx false := ⟨Group286.side22211,Group286.side22211_sound⟩
def t22212 : Card gx false := ⟨Group286.side22212,Group286.side22212_sound⟩
def t22213 : Card gx false := ⟨Group286.side22213,Group286.side22213_sound⟩
def t22214 : Card gx false := ⟨Group286.side22214,Group286.side22214_sound⟩
def t22215 : Card gx false := ⟨Group286.side22215,Group286.side22215_sound⟩
def t22216 : Card gx false := ⟨Group286.side22216,Group286.side22216_sound⟩
def t22217 : Card gx false := ⟨Group286.side22217,Group286.side22217_sound⟩
def t22218 : Card gx false := ⟨Group286.side22218,Group286.side22218_sound⟩
def t22219 : Card gx false := ⟨Group286.side22219,Group286.side22219_sound⟩
def t22220 : Card gx false := ⟨Group286.side22220,Group286.side22220_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t21778 t21779)
(.right false 188750000000000000000000000
(.stop 47 t21780 t21781)
(.stop 47 t21780 t21782)))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t21778 t21783)
(.stop 47 t21778 t21784))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t21785 t21783)
(.stop 47 t21786 t21783))
(.left false 375000000000000000000000000
(.stop 47 t21785 t21784)
(.stop 47 t21786 t21784)))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21787 t21781)
(.stop 47 t21787 t21782))
(.right false 188750000000000000000000000
(.stop 47 t21788 t21781)
(.stop 47 t21788 t21782)))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t21787 t21792)
(.left true 176250000000000000000000000
(.stop 47 t21791 t21790)
(.stop 47 t21789 t21790)))
(.right true 176250000000000000000000000
(.stop 47 t21787 t21794)
(.left true 176250000000000000000000000
(.stop 47 t21791 t21793)
(.stop 63 t21789 t21793))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t21788 t21792)
(.left true 176250000000000000000000000
(.stop 47 t21796 t21790)
(.stop 47 t21795 t21790)))
(.right true 176250000000000000000000000
(.stop 47 t21788 t21794)
(.left true 176250000000000000000000000
(.stop 63 t21796 t21793)
(.stop 63 t21795 t21793)))))))

theorem tree11_ok : Route.test 92 359 57526424057378 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t21778 t21797)
(.right false 188750000000000000000000000
(.stop 47 t21780 t21798)
(.stop 47 t21780 t21799)))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t21778 t21800)
(.left false 375000000000000000000000000
(.stop 47 t21785 t21800)
(.stop 47 t21786 t21800)))
(.left false 250000000000000000000000000
(.stop 47 t21778 t21801)
(.left false 375000000000000000000000000
(.stop 47 t21785 t21801)
(.stop 63 t21786 t21801)))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21787 t21798)
(.right false 283125000000000000000000000
(.stop 47 t21787 t21802)
(.stop 47 t21787 t21803)))
(.right false 188750000000000000000000000
(.stop 47 t21788 t21798)
(.right false 283125000000000000000000000
(.stop 47 t21788 t21802)
(.stop 47 t21788 t21803))))
(.right false 566250000000000000000000000
(.left false 750000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t21791 t21800)
(.stop 63 t21789 t21800))
(.left true 176250000000000000000000000
(.stop 63 t21796 t21800)
(.stop 63 t21795 t21800)))
(.left false 750000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t21791 t21801)
(.stop 63 t21789 t21801))
(.left true 176250000000000000000000000
(.stop 63 t21796 t21801)
(.stop 95 t21795 t21801))))))

theorem tree10_ok : Route.test 92 359 57526424057378 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21804 t21781)
(.left false 125000000000000000000000000
(.stop 47 t21805 t21782)
(.stop 47 t21806 t21782)))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t21807 t21779)
(.stop 47 t21808 t21779))
(.left false 125000000000000000000000000
(.stop 31 t21809 t21779)
(.stop 31 t21810 t21779))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t21805 t21783)
(.left true 309453125000000000000000000
(.stop 47 t21811 t21783)
(.stop 47 t21812 t21783)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t21813 t21784)
(.stop 47 t21814 t21784))
(.left true 309453125000000000000000000
(.stop 47 t21811 t21784)
(.stop 63 t21812 t21784))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t21807 t21783)
(.stop 47 t21808 t21783))
(.left false 125000000000000000000000000
(.stop 47 t21807 t21784)
(.left true 700332031250000000000000000
(.stop 47 t21815 t21784)
(.stop 47 t21816 t21784))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 31 t21809 t21783)
(.stop 47 t21809 t21784))
(.right false 566250000000000000000000000
(.stop 47 t21810 t21783)
(.left true 1147050781250000000000000000
(.stop 47 t21817 t21784)
(.stop 31 t21818 t21784)))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21819 t21781)
(.left true 309453125000000000000000000
(.stop 47 t21820 t21782)
(.stop 47 t21821 t21782)))
(.right false 188750000000000000000000000
(.stop 47 t21822 t21781)
(.right false 283125000000000000000000000
(.stop 47 t21822 t21823)
(.stop 63 t21822 t21824))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t21820 t21783)
(.right true 176250000000000000000000000
(.stop 47 t21821 t21792)
(.stop 63 t21821 t21790)))
(.left true 309453125000000000000000000
(.stop 47 t21825 t21783)
(.right true 176250000000000000000000000
(.stop 47 t21826 t21792)
(.stop 63 t21826 t21790))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t21820 t21784)
(.right true 176250000000000000000000000
(.stop 47 t21821 t21794)
(.stop 63 t21821 t21793)))
(.right true 176250000000000000000000000
(.stop 95 t21822 t21794)
(.left true 309453125000000000000000000
(.stop 47 t21825 t21793)
(.stop 95 t21826 t21793))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21827 t21781)
(.stop 47 t21827 t21782))
(.right false 188750000000000000000000000
(.stop 47 t21828 t21781)
(.left true 700332031250000000000000000
(.stop 47 t21829 t21782)
(.stop 47 t21830 t21782))))
(.left false 375000000000000000000000000
(.stop 47 t21831 t21779)
(.left true 1147050781250000000000000000
(.stop 47 t21832 t21779)
(.stop 47 t21833 t21779))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21834 t21783)
(.stop 47 t21835 t21783))
(.left true 700332031250000000000000000
(.stop 63 t21834 t21784)
(.stop 47 t21835 t21784)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21829 t21783)
(.stop 63 t21830 t21783))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.stop 47 t21829 t21794)
(.stop 63 t21829 t21793))
(.left false 437500000000000000000000000
(.stop 47 t21836 t21784)
(.stop 63 t21837 t21784)))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21838 t21783)
(.stop 31 t21839 t21783))
(.left true 1147050781250000000000000000
(.stop 47 t21838 t21784)
(.stop 47 t21839 t21784)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21832 t21783)
(.stop 47 t21833 t21783))
(.left true 1147050781250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t21840 t21784)
(.stop 47 t21841 t21784))
(.stop 63 t21833 t21784))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t21842 t21779)
(.stop 31 t21843 t21779))
(.left false 125000000000000000000000000
(.stop 47 t21842 t21844)
(.left true 1742675781250000000000000000
(.stop 31 t21845 t21844)
(.stop 23 t21846 t21844))))
(.right false 377500000000000000000000000
(.stop 31 t21847 t21779)
(.left false 125000000000000000000000000
(.stop 23 t21848 t21844)
(.stop 23 t21849 t21844))))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t21850 t21779)
(.left true 1742675781250000000000000000
(.stop 31 t21851 t21779)
(.stop 23 t21852 t21779)))
(.left false 375000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t21853 t21844)
(.stop 23 t21854 t21844))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t21851 t21783)
(.stop 31 t21851 t21784))
(.stop 31 t21852 t21844))))
(.left false 375000000000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t21855 t21779)
(.stop 23 t21855 t21844))
(.right false 377500000000000000000000000
(.stop 23 t21856 t21779)
(.stop 31 t21856 t21844)))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t21857 t21779)
(.stop 23 t21857 t21844))
(.stop 23 t21858 t21859))
(.left true 3883203125000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t21860 t21859)
(.stop 23 t21861 t21859))
(.left false 375000000000000000000000000
(.stop 15 t21862 t21859)
(.stop 15 t21863 t21859))))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t21864 t21781)
(.stop 47 t21865 t21781))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.stop 47 t21864 t21823)
(.stop 63 t21864 t21824))
(.right false 283125000000000000000000000
(.stop 63 t21865 t21823)
(.stop 63 t21865 t21824))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21864 t21792)
(.left true 309453125000000000000000000
(.stop 47 t21866 t21790)
(.stop 63 t21867 t21790)))
(.right true 176250000000000000000000000
(.stop 95 t21865 t21792)
(.left true 309453125000000000000000000
(.stop 47 t21868 t21790)
(.stop 95 t21869 t21790))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21864 t21794)
(.left true 309453125000000000000000000
(.stop 63 t21866 t21793)
(.left true 402519531250000000000000000
(.stop 63 t21870 t21793)
(.stop 63 t21871 t21793))))
(.right true 176250000000000000000000000
(.stop 95 t21865 t21794)
(.left true 309453125000000000000000000
(.stop 63 t21868 t21793)
(.left true 402519531250000000000000000
(.stop 63 t21872 t21793)
(.stop 63 t21873 t21793)))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21874 t21781)
(.left true 700332031250000000000000000
(.stop 47 t21875 t21782)
(.stop 63 t21876 t21782)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21877 t21781)
(.stop 47 t21878 t21781))
(.left true 700332031250000000000000000
(.stop 63 t21877 t21782)
(.right false 283125000000000000000000000
(.stop 47 t21878 t21823)
(.stop 63 t21878 t21824)))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21879 t21781)
(.stop 47 t21879 t21782))
(.right false 188750000000000000000000000
(.stop 47 t21880 t21781)
(.stop 47 t21880 t21782)))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21881 t21781)
(.left false 687500000000000000000000000
(.stop 47 t21882 t21782)
(.right false 283125000000000000000000000
(.stop 47 t21883 t21823)
(.stop 63 t21883 t21824))))
(.right false 188750000000000000000000000
(.stop 63 t21884 t21781)
(.left false 687500000000000000000000000
(.stop 47 t21885 t21782)
(.stop 63 t21886 t21782))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.stop 47 t21875 t21792)
(.stop 63 t21875 t21790))
(.right true 176250000000000000000000000
(.stop 63 t21876 t21792)
(.stop 95 t21876 t21790)))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21875 t21794)
(.stop 63 t21875 t21793))
(.right true 176250000000000000000000000
(.stop 63 t21876 t21794)
(.left false 562500000000000000000000000
(.stop 63 t21887 t21793)
(.stop 95 t21888 t21793)))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21877 t21792)
(.stop 63 t21877 t21790))
(.right true 176250000000000000000000000
(.stop 95 t21878 t21792)
(.right false 471875000000000000000000000
(.stop 63 t21878 t21889)
(.stop 95 t21878 t21890))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21877 t21794)
(.stop 95 t21877 t21793))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t21891 t21794)
(.stop 63 t21894 t21794))
(.left false 687500000000000000000000000
(.stop 95 t21891 t21793)
(.left true 798051757812500000000000000
(.stop 63 t21892 t21793)
(.stop 63 t21893 t21793)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t21895 t21783)
(.stop 63 t21896 t21783))
(.left false 562500000000000000000000000
(.stop 47 t21897 t21783)
(.stop 47 t21898 t21783)))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21895 t21784)
(.right true 176250000000000000000000000
(.stop 47 t21896 t21794)
(.stop 95 t21896 t21793)))
(.left false 562500000000000000000000000
(.stop 47 t21897 t21784)
(.left true 1281997070312500000000000000
(.stop 47 t21899 t21784)
(.stop 47 t21900 t21784)))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t21882 t21792)
(.stop 95 t21882 t21790))
(.right true 176250000000000000000000000
(.stop 95 t21883 t21792)
(.right false 471875000000000000000000000
(.stop 63 t21883 t21889)
(.stop 95 t21883 t21890))))
(.left false 687500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 47 t21901 t21783)
(.stop 47 t21902 t21783))
(.left true 1281997070312500000000000000
(.stop 95 t21903 t21783)
(.stop 63 t21904 t21783))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t21882 t21794)
(.left true 1021411132812500000000000000
(.stop 63 t21907 t21794)
(.stop 63 t21908 t21794)))
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21905 t21793)
(.stop 63 t21906 t21793))
(.left true 1021411132812500000000000000
(.stop 95 t21907 t21793)
(.stop 95 t21908 t21793))))
(.left false 687500000000000000000000000
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.stop 47 t21901 t21794)
(.stop 63 t21901 t21793))
(.stop 63 t21902 t21784))
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21903 t21794)
(.stop 95 t21903 t21793))
(.right true 176250000000000000000000000
(.stop 47 t21904 t21794)
(.stop 63 t21904 t21793))))))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t21909 t21781)
(.stop 47 t21910 t21781))
(.right false 283125000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t21909 t21823)
(.stop 63 t21910 t21823))
(.left false 875000000000000000000000000
(.stop 63 t21909 t21824)
(.stop 63 t21910 t21824))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21911 t21781)
(.stop 63 t21912 t21781))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21911 t21823)
(.stop 63 t21912 t21823))
(.left true 700332031250000000000000000
(.stop 63 t21911 t21824)
(.right true 176250000000000000000000000
(.stop 63 t21912 t21914)
(.stop 63 t21912 t21913)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21915 t21781)
(.left false 937500000000000000000000000
(.stop 63 t21916 t21781)
(.stop 63 t21917 t21781)))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21915 t21823)
(.left false 937500000000000000000000000
(.stop 63 t21916 t21823)
(.stop 63 t21917 t21823)))
(.left true 700332031250000000000000000
(.stop 63 t21915 t21824)
(.right true 176250000000000000000000000
(.stop 95 t21918 t21914)
(.stop 95 t21918 t21913))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t21919 t21781)
(.left true 1021411132812500000000000000
(.stop 47 t21920 t21781)
(.stop 63 t21921 t21781)))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t21919 t21823)
(.left true 1021411132812500000000000000
(.stop 47 t21920 t21823)
(.stop 63 t21921 t21823)))
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 47 t21922 t21824)
(.stop 63 t21923 t21824))
(.left true 1021411132812500000000000000
(.stop 63 t21920 t21824)
(.stop 63 t21921 t21824)))))
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t21924 t21781)
(.left true 1281997070312500000000000000
(.stop 63 t21925 t21781)
(.stop 47 t21926 t21781)))
(.left false 812500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 95 t21927 t21782)
(.stop 63 t21928 t21782))
(.left true 1281997070312500000000000000
(.right false 283125000000000000000000000
(.stop 63 t21925 t21823)
(.stop 95 t21925 t21824))
(.right false 283125000000000000000000000
(.stop 63 t21926 t21823)
(.stop 63 t21926 t21824))))))
(.right false 188750000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t21781)
(.stop 95 t21930 t21781))
(.left true 1021411132812500000000000000
(.stop 63 t21931 t21781)
(.right false 94375000000000000000000000
(.stop 63 t21932 t21933)
(.stop 95 t21932 t21934))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.right false 94375000000000000000000000
(.stop 63 t21935 t21933)
(.stop 95 t21935 t21934))
(.right false 94375000000000000000000000
(.stop 63 t21936 t21933)
(.left false 906250000000000000000000000
(.stop 47 t21937 t21934)
(.stop 63 t21938 t21934))))
(.left true 1281997070312500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t21939 t21933)
(.left true 1213360595703125000000000000
(.stop 63 t21940 t21933)
(.stop 95 t21941 t21933)))
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 63 t21942 t21934)
(.stop 63 t21943 t21934))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t21934)
(.right false 141562500000000000000000000
(.stop 95 t21941 t21944)
(.stop 95 t21941 t21945)))))
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 63 t21946 t21933)
(.stop 63 t21947 t21933))
(.left true 1352960205078125000000000000
(.right false 47187500000000000000000000
(.stop 95 t21948 t21949)
(.left false 984375000000000000000000000
(.stop 63 t21950 t21951)
(.stop 95 t21952 t21951)))
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t21949)
(.left true 1389314270019531250000000000
(.stop 63 t21954 t21949)
(.stop 95 t21955 t21949)))
(.left false 984375000000000000000000000
(.stop 63 t21953 t21951)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21951)
(.stop 95 t21955 t21951))))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t21946 t21934)
(.stop 63 t21947 t21934))
(.left true 1352960205078125000000000000
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21950 t21944)
(.left true 1317187805175781250000000000
(.stop 63 t21956 t21944)
(.stop 95 t21957 t21944)))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21950 t21959)
(.stop 95 t21952 t21959))
(.left false 984375000000000000000000000
(.stop 63 t21950 t21958)
(.stop 95 t21952 t21958))))
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t21944)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21944)
(.right true 176250000000000000000000000
(.stop 95 t21955 t21961)
(.stop 95 t21955 t21960))))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t21959)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21959)
(.stop 95 t21955 t21959)))
(.left false 984375000000000000000000000
(.stop 63 t21953 t21958)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21958)
(.stop 95 t21955 t21958)))))))))))
(.left true 1147050781250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t21823)
(.stop 95 t21930 t21823))
(.left true 1021411132812500000000000000
(.stop 63 t21931 t21823)
(.right true 176250000000000000000000000
(.stop 95 t21932 t21963)
(.stop 95 t21932 t21962))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t21824)
(.right true 176250000000000000000000000
(.stop 63 t21930 t21914)
(.stop 95 t21930 t21913)))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21931 t21914)
(.right true 102812500000000000000000000
(.stop 63 t21932 t21965)
(.stop 95 t21932 t21964)))
(.left true 1021411132812500000000000000
(.stop 63 t21931 t21913)
(.stop 159 t21932 t21913)))))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21935 t21963)
(.stop 127 t21935 t21962))
(.left false 906250000000000000000000000
(.stop 63 t21937 t21823)
(.stop 95 t21938 t21823)))
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21966 t21914)
(.stop 95 t21967 t21914))
(.left false 906250000000000000000000000
(.stop 63 t21966 t21913)
(.stop 95 t21967 t21913)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21937 t21914)
(.stop 95 t21938 t21914))
(.left false 906250000000000000000000000
(.stop 63 t21937 t21913)
(.stop 95 t21938 t21913)))))
(.right false 283125000000000000000000000
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 63 t21942 t21963)
(.stop 63 t21943 t21963))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t21963)
(.right true 102812500000000000000000000
(.stop 95 t21941 t21971)
(.stop 95 t21941 t21970))))
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 63 t21942 t21962)
(.stop 95 t21943 t21962))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t21962)
(.right false 235937500000000000000000000
(.stop 95 t21941 t21968)
(.stop 95 t21941 t21969)))))
(.left false 968750000000000000000000000
(.right true 176250000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t21946 t21963)
(.stop 95 t21947 t21963))
(.left true 1352960205078125000000000000
(.stop 95 t21946 t21962)
(.stop 95 t21947 t21962)))
(.right true 176250000000000000000000000
(.left true 1352960205078125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21950 t21971)
(.stop 95 t21952 t21971))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21950 t21972)
(.stop 95 t21952 t21972))
(.left false 984375000000000000000000000
(.stop 63 t21950 t21973)
(.stop 95 t21952 t21973))))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t21971)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21971)
(.right false 235937500000000000000000000
(.stop 95 t21955 t21974)
(.stop 95 t21955 t21975))))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t21972)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21972)
(.stop 95 t21955 t21972)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t21973)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21973)
(.stop 95 t21955 t21973))))))
(.left true 1352960205078125000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t21968)
(.stop 95 t21952 t21968))
(.left false 984375000000000000000000000
(.stop 95 t21950 t21969)
(.stop 127 t21952 t21969)))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t21968)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21968)
(.stop 95 t21955 t21968)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t21969)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21969)
(.stop 95 t21955 t21969))))))))
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21939 t21965)
(.stop 95 t21939 t21964))
(.right true 102812500000000000000000000
(.left true 1213360595703125000000000000
(.stop 63 t21940 t21965)
(.stop 95 t21941 t21965))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t21964)
(.stop 95 t21941 t21964))))
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t21913)
(.stop 95 t21943 t21913))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t21913)
(.right false 330312500000000000000000000
(.stop 95 t21941 t21976)
(.stop 127 t21941 t21977)))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 127 t21946 t21914)
(.stop 95 t21947 t21914))
(.left true 1352960205078125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21950 t21965)
(.stop 127 t21952 t21965))
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t21978)
(.stop 95 t21952 t21978))
(.left false 984375000000000000000000000
(.stop 95 t21950 t21979)
(.stop 95 t21952 t21979))))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t21965)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21965)
(.right true 55078125000000000000000000
(.stop 95 t21955 t21981)
(.stop 95 t21955 t21980))))
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t21978)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21978)
(.stop 95 t21955 t21978)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t21979)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t21979)
(.stop 95 t21955 t21979)))))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t21946 t21913)
(.stop 95 t21947 t21913))
(.left true 1352960205078125000000000000
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t21976)
(.stop 159 t21952 t21976))
(.left false 984375000000000000000000000
(.stop 95 t21950 t21977)
(.left true 1317187805175781250000000000
(.stop 95 t21956 t21977)
(.stop 127 t21957 t21977))))
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t21976)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t21976)
(.stop 127 t21955 t21976)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t21977)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t21977)
(.stop 127 t21955 t21977)))))))))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21909 t21792)
(.stop 95 t21910 t21792))
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21909 t21889)
(.stop 95 t21909 t21890))
(.right false 471875000000000000000000000
(.stop 63 t21910 t21889)
(.stop 95 t21910 t21890))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21909 t21794)
(.stop 95 t21910 t21794))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21982 t21793)
(.left true 402519531250000000000000000
(.stop 63 t21983 t21793)
(.stop 63 t21984 t21793)))
(.left true 309453125000000000000000000
(.stop 63 t21985 t21793)
(.right true 220312500000000000000000000
(.stop 95 t21986 t21988)
(.stop 95 t21986 t21987))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21911 t21792)
(.left false 812500000000000000000000000
(.stop 63 t21989 t21792)
(.stop 95 t21990 t21792)))
(.left true 700332031250000000000000000
(.stop 95 t21911 t21790)
(.right false 471875000000000000000000000
(.stop 95 t21912 t21889)
(.stop 95 t21912 t21890))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21915 t21792)
(.right true 102812500000000000000000000
(.stop 63 t21918 t21992)
(.left false 937500000000000000000000000
(.stop 63 t21916 t21991)
(.stop 95 t21917 t21991))))
(.left true 700332031250000000000000000
(.stop 95 t21915 t21790)
(.right false 471875000000000000000000000
(.stop 95 t21918 t21889)
(.left false 937500000000000000000000000
(.stop 95 t21916 t21890)
(.stop 95 t21917 t21890))))))
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21911 t21794)
(.right true 102812500000000000000000000
(.stop 63 t21912 t21998)
(.stop 95 t21912 t21997)))
(.left true 700332031250000000000000000
(.stop 95 t21911 t21793)
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21993 t21793)
(.stop 95 t21994 t21793))
(.left true 798051757812500000000000000
(.stop 63 t21995 t21793)
(.stop 95 t21996 t21793)))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21915 t21794)
(.right true 102812500000000000000000000
(.stop 63 t21918 t21998)
(.stop 127 t21918 t21997)))
(.left true 700332031250000000000000000
(.stop 95 t21915 t21793)
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21999 t21793)
(.stop 95 t22000 t21793))
(.left true 798051757812500000000000000
(.stop 63 t22001 t21793)
(.stop 95 t22002 t21793)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21922 t21792)
(.stop 63 t21923 t21792))
(.left true 1021411132812500000000000000
(.stop 95 t21920 t21792)
(.right false 471875000000000000000000000
(.stop 63 t21921 t22003)
(.stop 63 t21921 t22004))))
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21919 t21889)
(.left true 1021411132812500000000000000
(.stop 63 t21922 t21890)
(.stop 63 t21923 t21890)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21920 t21889)
(.stop 63 t21921 t21889))
(.left true 1021411132812500000000000000
(.stop 63 t21920 t21890)
(.stop 95 t21921 t21890)))))
(.left false 812500000000000000000000000
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21927 t21792)
(.stop 127 t21927 t21790))
(.right true 176250000000000000000000000
(.stop 63 t21928 t21792)
(.stop 95 t21928 t21790)))
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21925 t22003)
(.stop 95 t21925 t22004))
(.right false 471875000000000000000000000
(.stop 95 t21925 t21889)
(.stop 95 t21925 t21890)))
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21926 t22003)
(.stop 63 t21926 t22004))
(.right false 471875000000000000000000000
(.stop 63 t21926 t21889)
(.stop 95 t21926 t21890))))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21922 t21794)
(.stop 95 t21923 t21794))
(.left true 1021411132812500000000000000
(.stop 95 t21920 t21794)
(.right true 102812500000000000000000000
(.stop 63 t21921 t21998)
(.stop 95 t21921 t21997))))
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t21922 t21793)
(.right false 660625000000000000000000000
(.stop 95 t21923 t22005)
(.stop 95 t21923 t22006)))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21920 t22005)
(.stop 95 t21920 t22006))
(.right false 660625000000000000000000000
(.stop 127 t21921 t22005)
(.right true 220312500000000000000000000
(.stop 95 t21921 t22008)
(.stop 127 t21921 t22007))))))
(.left false 812500000000000000000000000
(.left true 1281997070312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21927 t21794)
(.right false 660625000000000000000000000
(.stop 63 t21927 t22005)
(.stop 95 t21927 t22006)))
(.right true 176250000000000000000000000
(.stop 63 t21928 t21794)
(.right false 660625000000000000000000000
(.stop 63 t21928 t22005)
(.stop 95 t21928 t22006))))
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.right true 102812500000000000000000000
(.stop 63 t21925 t21998)
(.right false 660625000000000000000000000
(.stop 63 t21925 t22013)
(.stop 95 t21925 t22014)))
(.right true 102812500000000000000000000
(.stop 63 t21926 t21998)
(.right false 660625000000000000000000000
(.stop 63 t21926 t22013)
(.stop 95 t21926 t22014))))
(.left true 1281997070312500000000000000
(.right false 660625000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t22009 t22005)
(.stop 95 t22010 t22005))
(.left false 843750000000000000000000000
(.stop 95 t22009 t22006)
(.stop 127 t22010 t22006)))
(.right false 660625000000000000000000000
(.stop 127 t21926 t22005)
(.left false 843750000000000000000000000
(.stop 95 t22011 t22006)
(.stop 95 t22012 t22006))))))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t21929 t21792)
(.right true 102812500000000000000000000
(.stop 63 t21930 t21992)
(.right false 471875000000000000000000000
(.stop 63 t21930 t22017)
(.stop 95 t21930 t22018))))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t21931 t21992)
(.stop 95 t21931 t21991))
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21932 t22019)
(.stop 95 t21932 t22020))
(.right false 471875000000000000000000000
(.stop 95 t21932 t22017)
(.stop 95 t21932 t22018)))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t21889)
(.stop 95 t21930 t21889))
(.left true 1021411132812500000000000000
(.stop 95 t21929 t21890)
(.stop 127 t21930 t21890)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21931 t21889)
(.left false 968750000000000000000000000
(.stop 95 t22015 t21889)
(.stop 95 t22016 t21889)))
(.left true 1021411132812500000000000000
(.stop 95 t21931 t21890)
(.left false 968750000000000000000000000
(.stop 95 t22015 t21890)
(.stop 127 t22016 t21890))))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21935 t22019)
(.stop 95 t21935 t22017))
(.right true 102812500000000000000000000
(.stop 95 t21935 t22020)
(.left false 906250000000000000000000000
(.stop 63 t21966 t22018)
(.stop 95 t21967 t22018))))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21937 t22003)
(.stop 95 t21938 t22003))
(.left false 906250000000000000000000000
(.stop 63 t21937 t22004)
(.right true 102812500000000000000000000
(.stop 63 t21938 t22020)
(.stop 95 t21938 t22018)))))
(.left true 1281997070312500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21966 t21889)
(.stop 127 t21967 t21889))
(.left false 906250000000000000000000000
(.stop 95 t21966 t21890)
(.left true 1213360595703125000000000000
(.stop 95 t22021 t21890)
(.stop 95 t22022 t21890))))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21937 t21889)
(.stop 95 t21938 t21889))
(.left false 906250000000000000000000000
(.stop 95 t21937 t21890)
(.stop 159 t21938 t21890)))))
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21939 t22019)
(.stop 95 t21939 t22020))
(.right false 471875000000000000000000000
(.left true 1213360595703125000000000000
(.stop 63 t21940 t22019)
(.stop 95 t21941 t22019))
(.left true 1213360595703125000000000000
(.stop 63 t21940 t22020)
(.stop 95 t21941 t22020))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21939 t22017)
(.left true 1213360595703125000000000000
(.stop 95 t21940 t22017)
(.stop 127 t21941 t22017)))
(.left false 968750000000000000000000000
(.stop 127 t21939 t22018)
(.left true 1213360595703125000000000000
(.stop 95 t21940 t22018)
(.stop 127 t21941 t22018)))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t22037 t22019)
(.left true 1352960205078125000000000000
(.stop 95 t21946 t22017)
(.stop 95 t21947 t22017)))
(.right true 102812500000000000000000000
(.left true 1352960205078125000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22019)
(.right true 55078125000000000000000000
(.stop 95 t21952 t22041)
(.stop 95 t21952 t22040)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22019)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22019)
(.right true 55078125000000000000000000
(.stop 95 t21955 t22041)
(.stop 95 t21955 t22040)))))
(.left true 1352960205078125000000000000
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22038)
(.stop 95 t21952 t22038))
(.left false 984375000000000000000000000
(.stop 95 t21950 t22039)
(.stop 127 t21952 t22039)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22017)
(.right false 424687500000000000000000000
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22038)
(.stop 95 t21955 t22038))
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22039)
(.stop 95 t21955 t22039)))))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 63 t21946 t22020)
(.stop 63 t21947 t22020))
(.left true 1352960205078125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21948 t22047)
(.left false 984375000000000000000000000
(.stop 95 t21950 t22046)
(.stop 95 t21952 t22046)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22020)
(.right true 55078125000000000000000000
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22047)
(.stop 95 t21955 t22047))
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22046)
(.stop 95 t21955 t22046))))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t21946 t22018)
(.stop 95 t21947 t22018))
(.left true 1352960205078125000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22018)
(.right true 143203125000000000000000000
(.stop 95 t21952 t22043)
(.stop 127 t21952 t22042)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22018)
(.left true 1389314270019531250000000000
(.right false 519062500000000000000000000
(.stop 95 t21954 t22044)
(.stop 95 t21954 t22045))
(.right false 519062500000000000000000000
(.stop 95 t21955 t22044)
(.stop 95 t21955 t22045)))))))))
(.left true 1281997070312500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t21889)
(.stop 127 t21943 t21889))
(.left true 1213360595703125000000000000
(.stop 127 t21940 t21889)
(.right false 424687500000000000000000000
(.stop 127 t21941 t22023)
(.stop 159 t21941 t22024))))
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t21890)
(.stop 159 t21943 t21890))
(.left true 1213360595703125000000000000
(.stop 159 t21940 t21890)
(.right true 220312500000000000000000000
(.stop 191 t21941 t22026)
(.stop 191 t21941 t22025)))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 127 t21946 t21889)
(.stop 127 t21947 t21889))
(.left true 1352960205078125000000000000
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22023)
(.right true 220312500000000000000000000
(.stop 127 t21952 t22028)
(.stop 127 t21952 t22027)))
(.right true 220312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22030)
(.stop 127 t21952 t22030))
(.left false 984375000000000000000000000
(.stop 95 t21950 t22029)
(.stop 127 t21952 t22029))))
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22023)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t22023)
(.stop 127 t21955 t22023)))
(.right true 220312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22030)
(.stop 127 t22031 t22030))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22029)
(.stop 127 t22031 t22029))))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.right true 220312500000000000000000000
(.stop 127 t21946 t22026)
(.stop 127 t21946 t22025))
(.stop 159 t21947 t21890))
(.left true 1352960205078125000000000000
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22034)
(.stop 127 t21952 t22034))
(.left false 984375000000000000000000000
(.stop 95 t21950 t22035)
(.stop 127 t21952 t22035)))
(.right false 519062500000000000000000000
(.stop 255 t21948 t22032)
(.stop 191 t21948 t22033)))
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22034)
(.stop 127 t22031 t22034))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22035)
(.stop 127 t22031 t22035)))
(.right false 519062500000000000000000000
(.stop 255 t22036 t22032)
(.stop 191 t22036 t22033))))))))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t21998)
(.stop 63 t21930 t21998))
(.left true 1021411132812500000000000000
(.stop 95 t21929 t21997)
(.right false 660625000000000000000000000
(.stop 95 t21930 t22013)
(.stop 95 t21930 t22014))))
(.right true 102812500000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21931 t21998)
(.stop 127 t21932 t21998))
(.left true 1021411132812500000000000000
(.stop 95 t21931 t21997)
(.right false 660625000000000000000000000
(.stop 95 t21932 t22013)
(.stop 95 t21932 t22014)))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21929 t22005)
(.stop 95 t21929 t22006))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21930 t22049)
(.stop 127 t21930 t22048))
(.right true 220312500000000000000000000
(.stop 127 t21930 t22008)
(.stop 159 t21930 t22007))))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21931 t22005)
(.stop 95 t21931 t22006))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21932 t22049)
(.stop 159 t21932 t22048))
(.right true 220312500000000000000000000
(.stop 159 t21932 t22008)
(.stop 191 t21932 t22007))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21966 t21998)
(.stop 95 t21967 t21998))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21966 t22013)
(.stop 95 t21967 t22013))
(.left false 906250000000000000000000000
(.stop 95 t21966 t22014)
(.stop 95 t21967 t22014))))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21937 t21998)
(.stop 95 t21938 t21998))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t21937 t22013)
(.stop 95 t21938 t22013))
(.left false 906250000000000000000000000
(.stop 63 t21937 t22014)
(.stop 95 t21938 t22014)))))
(.left true 1281997070312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 63 t21942 t21998)
(.stop 95 t21943 t21998))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t21998)
(.right false 660625000000000000000000000
(.stop 95 t21941 t22064)
(.stop 95 t21941 t22065))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21939 t22013)
(.left true 1213360595703125000000000000
(.stop 95 t21940 t22013)
(.stop 127 t21941 t22013)))
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t22014)
(.stop 95 t21943 t22014))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t22014)
(.stop 127 t21941 t22014)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t21946 t21998)
(.stop 95 t21947 t21998))
(.left true 1352960205078125000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21948 t22071)
(.stop 95 t21948 t22070))
(.right true 55078125000000000000000000
(.stop 95 t21948 t22073)
(.stop 95 t21948 t22072)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t22071)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22071)
(.stop 95 t21955 t22071)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22070)
(.stop 127 t22031 t22070)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t22073)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22073)
(.stop 95 t21955 t22073)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22072)
(.stop 95 t22031 t22072))))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t21946 t22013)
(.stop 95 t21947 t22013))
(.left true 1352960205078125000000000000
(.right true 143203125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22067)
(.stop 95 t21952 t22067))
(.left false 984375000000000000000000000
(.stop 95 t21950 t22066)
(.stop 127 t21952 t22066)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22013)
(.right true 143203125000000000000000000
(.stop 127 t22031 t22067)
(.stop 127 t22031 t22066)))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t21946 t22014)
(.stop 95 t21947 t22014))
(.left true 1352960205078125000000000000
(.right true 143203125000000000000000000
(.stop 127 t21948 t22069)
(.stop 127 t21948 t22068))
(.right true 143203125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22069)
(.stop 95 t22031 t22069))
(.stop 191 t22036 t22068))))))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21966 t22005)
(.left true 1213360595703125000000000000
(.stop 95 t22021 t22005)
(.stop 127 t22022 t22005)))
(.left false 906250000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t22050 t22006)
(.stop 95 t22051 t22006))
(.left true 1213360595703125000000000000
(.stop 127 t22021 t22006)
(.stop 127 t22022 t22006))))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21937 t22005)
(.left true 1352960205078125000000000000
(.stop 95 t22052 t22005)
(.stop 95 t22053 t22005)))
(.left false 906250000000000000000000000
(.left true 1352960205078125000000000000
(.stop 95 t22054 t22006)
(.stop 95 t22055 t22006))
(.left true 1352960205078125000000000000
(.stop 127 t22052 t22006)
(.stop 127 t22053 t22006)))))
(.left true 1281997070312500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 127 t21942 t22005)
(.right true 220312500000000000000000000
(.stop 127 t21943 t22049)
(.stop 127 t21943 t22048)))
(.left true 1213360595703125000000000000
(.right true 220312500000000000000000000
(.stop 95 t21940 t22049)
(.stop 127 t21940 t22048))
(.right true 220312500000000000000000000
(.stop 159 t21941 t22049)
(.stop 191 t21941 t22048))))
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t22008)
(.stop 127 t21943 t22008))
(.left true 1213360595703125000000000000
(.stop 127 t21940 t22008)
(.stop 159 t21941 t22008)))
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 127 t21942 t22007)
(.stop 127 t21943 t22007))
(.left true 1213360595703125000000000000
(.stop 127 t21940 t22007)
(.stop 191 t21941 t22007)))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.right true 220312500000000000000000000
(.stop 127 t21946 t22049)
(.stop 127 t21946 t22048))
(.right true 220312500000000000000000000
(.stop 127 t21947 t22049)
(.stop 127 t21947 t22048)))
(.left true 1352960205078125000000000000
(.right true 220312500000000000000000000
(.right false 613437500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21950 t22058)
(.stop 127 t21952 t22058))
(.stop 319 t21948 t22059))
(.right false 613437500000000000000000000
(.stop 191 t21948 t22056)
(.stop 159 t21948 t22057)))
(.right true 220312500000000000000000000
(.right false 613437500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22058)
(.stop 127 t22031 t22058))
(.stop 191 t22036 t22059))
(.right false 613437500000000000000000000
(.stop 159 t22036 t22056)
(.stop 159 t22036 t22057)))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.right true 220312500000000000000000000
(.stop 127 t21946 t22008)
(.stop 127 t21946 t22007))
(.right true 220312500000000000000000000
(.stop 127 t21947 t22008)
(.stop 127 t21947 t22007)))
(.left true 1352960205078125000000000000
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t21948 t22063)
(.stop 191 t21948 t22062))
(.right false 707812500000000000000000000
(.stop 159 t21948 t22060)
(.stop 159 t21948 t22061)))
(.right true 220312500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21953 t22008)
(.stop 191 t22031 t22008))
(.right false 707812500000000000000000000
(.stop 159 t22036 t22060)
(.stop 159 t22036 t22061))))))))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t22074 t21779)
(.stop 31 t22075 t21779))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t22074 t21783)
(.left false 562500000000000000000000000
(.stop 31 t22076 t21784)
(.stop 47 t22077 t21784)))
(.right false 566250000000000000000000000
(.stop 31 t22075 t21783)
(.stop 31 t22075 t21784))))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t22078 t21781)
(.left false 687500000000000000000000000
(.stop 47 t22079 t21782)
(.stop 47 t22080 t21782)))
(.stop 47 t22081 t21779))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t22079 t21783)
(.stop 95 t22080 t21783))
(.left false 687500000000000000000000000
(.stop 63 t22079 t21784)
(.left true 1579809570312500000000000000
(.stop 47 t22082 t21784)
(.stop 47 t22083 t21784))))
(.right false 566250000000000000000000000
(.stop 47 t22081 t21783)
(.stop 47 t22081 t21784)))))
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t22084 t21779)
(.stop 23 t22085 t21779))
(.left true 2487207031250000000000000000
(.stop 23 t22084 t21844)
(.stop 23 t22085 t21844)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 31 t22086 t21779)
(.stop 23 t22087 t21779))
(.left true 2487207031250000000000000000
(.stop 31 t22086 t21844)
(.stop 23 t22087 t21844)))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t22088 t21859)
(.stop 15 t22089 t21859))
(.left true 3380644531250000000000000000
(.stop 23 t22090 t21859)
(.stop 23 t22091 t21859)))
(.left false 625000000000000000000000000
(.stop 23 t22092 t21859)
(.left true 4422988281250000000000000000
(.stop 15 t22093 t21859)
(.stop 15 t22094 t21859)))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t22095 t21781)
(.left true 1579809570312500000000000000
(.stop 47 t22096 t21781)
(.stop 47 t22097 t21781)))
(.left false 812500000000000000000000000
(.left true 1579809570312500000000000000
(.stop 47 t22098 t21782)
(.stop 47 t22099 t21782))
(.left true 1579809570312500000000000000
(.right false 283125000000000000000000000
(.stop 47 t22096 t21823)
(.stop 63 t22096 t21824))
(.stop 47 t22097 t21782))))
(.left false 812500000000000000000000000
(.stop 47 t22100 t21779)
(.right false 188750000000000000000000000
(.stop 47 t22101 t21781)
(.stop 63 t22101 t21782))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1579809570312500000000000000
(.stop 63 t22098 t21783)
(.stop 47 t22099 t21783))
(.left true 1579809570312500000000000000
(.right true 176250000000000000000000000
(.stop 95 t22096 t21792)
(.right false 471875000000000000000000000
(.stop 63 t22096 t21889)
(.stop 63 t22096 t21890)))
(.stop 63 t22097 t21783)))
(.left false 812500000000000000000000000
(.left true 1579809570312500000000000000
(.right true 176250000000000000000000000
(.stop 47 t22098 t21794)
(.stop 63 t22098 t21793))
(.stop 47 t22099 t21784))
(.left true 1579809570312500000000000000
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.stop 63 t22102 t21794)
(.stop 63 t22103 t21794))
(.right false 660625000000000000000000000
(.stop 95 t22096 t22005)
(.stop 95 t22096 t22006)))
(.stop 127 t22097 t21784))))
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t22100 t21783)
(.left true 1914848632812500000000000000
(.stop 47 t22104 t21783)
(.stop 31 t22105 t21783)))
(.left false 812500000000000000000000000
(.stop 47 t22100 t21784)
(.left true 1914848632812500000000000000
(.stop 47 t22104 t21784)
(.stop 31 t22105 t21784))))))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right false 94375000000000000000000000
(.stop 63 t22106 t21933)
(.left false 906250000000000000000000000
(.stop 47 t22107 t21934)
(.stop 63 t22108 t21934)))
(.left false 906250000000000000000000000
(.stop 47 t22109 t21781)
(.stop 47 t22110 t21781)))
(.left true 1579809570312500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 63 t22111 t21933)
(.stop 63 t22112 t21933))
(.left true 1501866455078125000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t21933)
(.right false 47187500000000000000000000
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21949)
(.stop 95 t22115 t21949))
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21951)
(.stop 95 t22115 t21951))))
(.left false 984375000000000000000000000
(.stop 63 t22116 t21933)
(.right false 47187500000000000000000000
(.left true 1540547180175781250000000000
(.stop 95 t22117 t21949)
(.stop 63 t22118 t21949))
(.left true 1540547180175781250000000000
(.stop 95 t22117 t21951)
(.stop 63 t22118 t21951))))))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 63 t22111 t21934)
(.stop 63 t22112 t21934))
(.left true 1501866455078125000000000000
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t21944)
(.left true 1463767395019531250000000000
(.right true 176250000000000000000000000
(.stop 95 t22114 t21961)
(.stop 95 t22114 t21960))
(.right true 176250000000000000000000000
(.stop 95 t22115 t21961)
(.stop 95 t22115 t21960))))
(.left false 984375000000000000000000000
(.stop 95 t22113 t21945)
(.right true 176250000000000000000000000
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21959)
(.stop 95 t22115 t21959))
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21958)
(.stop 95 t22115 t21958)))))
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t21944)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t21944)
(.stop 95 t22118 t21944)))
(.left false 984375000000000000000000000
(.stop 63 t22116 t21945)
(.left true 1540547180175781250000000000
(.right true 176250000000000000000000000
(.stop 95 t22117 t21959)
(.stop 95 t22117 t21958))
(.stop 95 t22118 t21945)))))))
(.left false 968750000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t22119 t21933)
(.stop 63 t22119 t21934))
(.right false 94375000000000000000000000
(.left true 1660079345703125000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t21933)
(.stop 95 t22121 t21933))
(.stop 63 t22122 t21933))
(.left true 1660079345703125000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t21934)
(.right false 141562500000000000000000000
(.stop 95 t22121 t21944)
(.stop 95 t22121 t21945)))
(.stop 63 t22122 t21934))))))
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right false 283125000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t22107 t21823)
(.stop 95 t22108 t21823))
(.left false 906250000000000000000000000
(.stop 63 t22107 t21824)
(.right true 176250000000000000000000000
(.stop 63 t22108 t21914)
(.stop 63 t22108 t21913))))
(.right false 283125000000000000000000000
(.stop 63 t22123 t21823)
(.stop 127 t22123 t21824)))
(.left true 1579809570312500000000000000
(.right false 283125000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.right true 176250000000000000000000000
(.stop 63 t22111 t21963)
(.stop 95 t22111 t21962))
(.stop 95 t22112 t21823))
(.left true 1501866455078125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t21971)
(.left true 1463767395019531250000000000
(.right false 235937500000000000000000000
(.stop 95 t22114 t21974)
(.stop 95 t22114 t21975))
(.right false 235937500000000000000000000
(.stop 95 t22115 t21974)
(.stop 95 t22115 t21975))))
(.left false 984375000000000000000000000
(.stop 95 t22113 t21970)
(.right false 235937500000000000000000000
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21972)
(.stop 95 t22115 t21972))
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21973)
(.stop 95 t22115 t21973)))))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t21968)
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21968)
(.stop 95 t22115 t21968)))
(.left false 984375000000000000000000000
(.stop 95 t22113 t21969)
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21969)
(.stop 95 t22115 t21969)))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t21971)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t21971)
(.stop 95 t22118 t21971)))
(.left false 984375000000000000000000000
(.stop 63 t22116 t21970)
(.right false 235937500000000000000000000
(.stop 95 t22124 t21972)
(.stop 95 t22124 t21973))))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t21968)
(.stop 95 t22124 t21968))
(.left false 984375000000000000000000000
(.stop 63 t22116 t21969)
(.stop 95 t22124 t21969))))))
(.left false 968750000000000000000000000
(.right true 176250000000000000000000000
(.left true 1501866455078125000000000000
(.stop 95 t22111 t21914)
(.stop 63 t22112 t21914))
(.left true 1501866455078125000000000000
(.stop 95 t22111 t21913)
(.stop 63 t22112 t21913)))
(.right true 176250000000000000000000000
(.left true 1501866455078125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t21965)
(.left true 1463767395019531250000000000
(.right true 55078125000000000000000000
(.stop 95 t22114 t21981)
(.stop 95 t22114 t21980))
(.right true 55078125000000000000000000
(.stop 95 t22115 t21981)
(.stop 95 t22115 t21980))))
(.left false 984375000000000000000000000
(.stop 95 t22113 t21964)
(.right false 330312500000000000000000000
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21978)
(.stop 95 t22115 t21978))
(.left true 1463767395019531250000000000
(.stop 95 t22114 t21979)
(.stop 95 t22115 t21979)))))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t21965)
(.left true 1540547180175781250000000000
(.right true 55078125000000000000000000
(.stop 95 t22117 t21981)
(.stop 95 t22117 t21980))
(.stop 95 t22118 t21965)))
(.left false 984375000000000000000000000
(.stop 95 t22116 t21964)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t21964)
(.stop 95 t22118 t21964)))))
(.left true 1501866455078125000000000000
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t21976)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t21976)
(.stop 95 t22115 t21976)))
(.left false 984375000000000000000000000
(.stop 95 t22113 t21977)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t21977)
(.stop 95 t22115 t21977))))
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t21976)
(.stop 95 t22124 t21976))
(.left false 984375000000000000000000000
(.stop 95 t22116 t21977)
(.stop 95 t22124 t21977)))))))
(.right false 283125000000000000000000000
(.left false 968750000000000000000000000
(.left true 1660079345703125000000000000
(.stop 63 t22125 t21823)
(.stop 47 t22126 t21823))
(.left true 1660079345703125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t21963)
(.right true 102812500000000000000000000
(.stop 95 t22121 t21971)
(.stop 95 t22121 t21970)))
(.right false 235937500000000000000000000
(.stop 95 t22127 t21968)
(.stop 95 t22127 t21969)))
(.right true 176250000000000000000000000
(.stop 95 t22122 t21963)
(.stop 63 t22122 t21962))))
(.left false 968750000000000000000000000
(.left true 1660079345703125000000000000
(.stop 95 t22125 t21824)
(.stop 63 t22126 t21824))
(.left true 1660079345703125000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t21965)
(.stop 95 t22121 t21965))
(.stop 95 t22127 t21964))
(.stop 95 t22127 t21913))
(.right true 176250000000000000000000000
(.stop 95 t22122 t21914)
(.stop 63 t22122 t21913))))))))
(.left false 937500000000000000000000000
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t22128 t21781)
(.stop 47 t22129 t21781))
(.left true 1914848632812500000000000000
(.stop 63 t22128 t21782)
(.stop 47 t22129 t21782)))
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.left false 968750000000000000000000000
(.stop 47 t22130 t21781)
(.left true 1827598876953125000000000000
(.stop 63 t22131 t21781)
(.stop 47 t22132 t21781)))
(.stop 47 t22133 t21781))
(.left true 1914848632812500000000000000
(.right false 283125000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t22130 t21823)
(.left true 1827598876953125000000000000
(.stop 63 t22131 t21823)
(.stop 47 t22132 t21823)))
(.left false 968750000000000000000000000
(.stop 47 t22130 t21824)
(.left true 1827598876953125000000000000
(.stop 63 t22131 t21824)
(.stop 47 t22132 t21824))))
(.left false 968750000000000000000000000
(.stop 47 t22134 t21782)
(.stop 47 t22135 t21782))))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t22107 t22003)
(.stop 95 t22108 t22003))
(.left false 906250000000000000000000000
(.stop 63 t22107 t22004)
(.stop 95 t22108 t22004)))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t22107 t21889)
(.stop 95 t22108 t21889))
(.left false 906250000000000000000000000
(.stop 63 t22107 t21890)
(.stop 95 t22108 t21890))))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t22109 t21792)
(.stop 95 t22110 t21792))
(.right false 471875000000000000000000000
(.stop 63 t22123 t21889)
(.stop 63 t22123 t21890))))
(.left true 1579809570312500000000000000
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 127 t22111 t22003)
(.stop 95 t22112 t22003))
(.left true 1501866455078125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22019)
(.left true 1463767395019531250000000000
(.right true 55078125000000000000000000
(.stop 95 t22114 t22041)
(.stop 95 t22114 t22040))
(.right true 55078125000000000000000000
(.stop 95 t22115 t22041)
(.stop 95 t22115 t22040))))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22017)
(.left true 1463767395019531250000000000
(.right false 424687500000000000000000000
(.stop 95 t22114 t22038)
(.stop 95 t22114 t22039))
(.right false 424687500000000000000000000
(.stop 95 t22115 t22038)
(.stop 95 t22115 t22039)))))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t22019)
(.left true 1540547180175781250000000000
(.right true 55078125000000000000000000
(.stop 95 t22117 t22041)
(.stop 95 t22117 t22040))
(.stop 95 t22118 t22019)))
(.left false 984375000000000000000000000
(.stop 95 t22116 t22017)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t22017)
(.stop 95 t22118 t22017))))))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.right true 102812500000000000000000000
(.stop 63 t22111 t22020)
(.stop 95 t22111 t22018))
(.stop 95 t22112 t22004))
(.left true 1501866455078125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22020)
(.left true 1463767395019531250000000000
(.right true 55078125000000000000000000
(.stop 95 t22114 t22047)
(.stop 95 t22114 t22046))
(.right true 55078125000000000000000000
(.stop 95 t22115 t22047)
(.stop 95 t22115 t22046))))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22018)
(.left true 1463767395019531250000000000
(.right false 519062500000000000000000000
(.stop 95 t22114 t22044)
(.stop 95 t22114 t22045))
(.stop 127 t22115 t22018))))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22116 t22020)
(.left true 1540547180175781250000000000
(.right true 55078125000000000000000000
(.stop 95 t22117 t22047)
(.stop 95 t22117 t22046))
(.stop 95 t22118 t22020)))
(.left false 984375000000000000000000000
(.stop 95 t22116 t22018)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t22018)
(.stop 95 t22118 t22018)))))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 95 t22111 t21889)
(.stop 95 t22112 t21889))
(.left true 1501866455078125000000000000
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22023)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t22023)
(.stop 95 t22115 t22023)))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22024)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t22024)
(.stop 127 t22115 t22024))))
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22116 t22023)
(.stop 95 t22124 t22023))
(.stop 359 t22136 t22024))))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 127 t22111 t21890)
(.stop 95 t22112 t21890))
(.left true 1501866455078125000000000000
(.right true 220312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22026)
(.right false 519062500000000000000000000
(.stop 127 t22138 t22034)
(.stop 127 t22138 t22035)))
(.right false 519062500000000000000000000
(.stop 255 t22137 t22032)
(.stop 159 t22137 t22033)))
(.left false 984375000000000000000000000
(.stop 95 t22116 t21890)
(.right false 519062500000000000000000000
(.stop 95 t22124 t22139)
(.stop 95 t22124 t22140)))))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 471875000000000000000000000
(.left true 1660079345703125000000000000
(.stop 63 t22125 t22003)
(.stop 63 t22126 t22003))
(.left true 1660079345703125000000000000
(.stop 63 t22125 t22004)
(.stop 63 t22126 t22004)))
(.right false 471875000000000000000000000
(.left true 1660079345703125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t22019)
(.stop 95 t22121 t22019))
(.stop 95 t22127 t22017))
(.right true 102812500000000000000000000
(.stop 63 t22122 t22019)
(.stop 63 t22122 t22017)))
(.left true 1660079345703125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t22020)
(.stop 95 t22121 t22020))
(.stop 95 t22127 t22018))
(.right true 102812500000000000000000000
(.stop 63 t22122 t22020)
(.stop 63 t22122 t22018)))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t22119 t21889)
(.left true 1660079345703125000000000000
(.stop 95 t22127 t21889)
(.stop 63 t22122 t21889)))
(.left false 968750000000000000000000000
(.stop 95 t22119 t21890)
(.left true 1660079345703125000000000000
(.stop 95 t22127 t21890)
(.stop 63 t22122 t21890)))))))
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t22107 t21998)
(.stop 95 t22108 t21998))
(.left false 906250000000000000000000000
(.stop 95 t22107 t21997)
(.right false 660625000000000000000000000
(.stop 95 t22108 t22013)
(.stop 95 t22108 t22014))))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t22107 t22005)
(.stop 127 t22108 t22005))
(.left false 906250000000000000000000000
(.stop 95 t22107 t22006)
(.stop 127 t22108 t22006))))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t22109 t21794)
(.stop 95 t22110 t21794))
(.right false 660625000000000000000000000
(.stop 95 t22123 t22005)
(.stop 95 t22123 t22006))))
(.left true 1579809570312500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 95 t22111 t21998)
(.stop 95 t22112 t21998))
(.left true 1501866455078125000000000000
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22064)
(.right true 55078125000000000000000000
(.left true 1463767395019531250000000000
(.stop 95 t22114 t22071)
(.stop 95 t22115 t22071))
(.stop 127 t22138 t22070)))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t22073)
(.left true 1463767395019531250000000000
(.stop 95 t22114 t22073)
(.stop 95 t22115 t22073)))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22072)
(.stop 95 t22138 t22072))))
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22116 t22064)
(.left true 1540547180175781250000000000
(.right true 55078125000000000000000000
(.stop 95 t22117 t22071)
(.stop 95 t22117 t22070))
(.stop 127 t22118 t22064)))
(.left false 984375000000000000000000000
(.stop 95 t22116 t22065)
(.right true 55078125000000000000000000
(.left true 1540547180175781250000000000
(.stop 95 t22117 t22073)
(.stop 95 t22118 t22073))
(.stop 95 t22124 t22072))))))
(.left false 968750000000000000000000000
(.right false 660625000000000000000000000
(.left true 1501866455078125000000000000
(.stop 95 t22111 t22013)
(.stop 63 t22112 t22013))
(.left true 1501866455078125000000000000
(.stop 95 t22111 t22014)
(.stop 63 t22112 t22014)))
(.right false 660625000000000000000000000
(.left true 1501866455078125000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22013)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t22013)
(.stop 127 t22115 t22013)))
(.left false 984375000000000000000000000
(.stop 95 t22116 t22013)
(.stop 127 t22124 t22013)))
(.left true 1501866455078125000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22014)
(.right true 143203125000000000000000000
(.stop 95 t22138 t22069)
(.stop 95 t22138 t22068)))
(.left false 984375000000000000000000000
(.stop 95 t22116 t22014)
(.stop 95 t22124 t22014))))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 127 t22111 t22005)
(.stop 95 t22112 t22005))
(.left true 1501866455078125000000000000
(.right true 220312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22049)
(.right false 613437500000000000000000000
(.stop 127 t22138 t22058)
(.stop 127 t22138 t22059)))
(.right false 613437500000000000000000000
(.stop 159 t22137 t22056)
(.stop 127 t22137 t22057)))
(.right true 220312500000000000000000000
(.stop 127 t22136 t22049)
(.stop 127 t22136 t22048))))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 127 t22111 t22006)
(.stop 95 t22112 t22006))
(.left true 1501866455078125000000000000
(.right true 220312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22008)
(.stop 159 t22138 t22008))
(.stop 191 t22137 t22007))
(.right true 220312500000000000000000000
(.stop 127 t22136 t22008)
(.stop 127 t22136 t22007))))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1660079345703125000000000000
(.right true 102812500000000000000000000
(.stop 63 t22125 t21998)
(.stop 95 t22125 t21997))
(.stop 95 t22126 t21794))
(.right true 102812500000000000000000000
(.left true 1660079345703125000000000000
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t22064)
(.stop 95 t22121 t22064))
(.left false 984375000000000000000000000
(.stop 63 t22120 t22065)
(.left true 1619653625488281250000000000
(.stop 95 t22141 t22065)
(.stop 63 t22142 t22065))))
(.right false 660625000000000000000000000
(.stop 63 t22122 t22064)
(.stop 95 t22122 t22065)))
(.left true 1660079345703125000000000000
(.right false 660625000000000000000000000
(.stop 95 t22127 t22013)
(.stop 95 t22127 t22014))
(.stop 95 t22122 t21997))))
(.left false 968750000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t22119 t22005)
(.stop 95 t22119 t22006))
(.right false 660625000000000000000000000
(.left true 1660079345703125000000000000
(.stop 95 t22127 t22005)
(.stop 63 t22122 t22005))
(.left true 1660079345703125000000000000
(.stop 95 t22127 t22006)
(.stop 63 t22122 t22006))))))))
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1914848632812500000000000000
(.left false 906250000000000000000000000
(.stop 47 t22143 t21783)
(.stop 63 t22144 t21783))
(.stop 47 t22129 t21783))
(.left true 1914848632812500000000000000
(.left false 968750000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t22130 t22145)
(.stop 63 t22130 t22146))
(.right true 176250000000000000000000000
(.left true 1827598876953125000000000000
(.right false 471875000000000000000000000
(.stop 63 t22131 t22003)
(.stop 63 t22131 t22004))
(.stop 63 t22132 t21792))
(.stop 95 t22147 t21790)))
(.left false 968750000000000000000000000
(.stop 47 t22134 t21783)
(.stop 63 t22135 t21783))))
(.left false 937500000000000000000000000
(.left true 1914848632812500000000000000
(.right true 176250000000000000000000000
(.stop 63 t22128 t21794)
(.stop 47 t22128 t21793))
(.stop 47 t22129 t21784))
(.left true 1914848632812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t22130 t21794)
(.left true 1827598876953125000000000000
(.right false 660625000000000000000000000
(.stop 63 t22131 t22148)
(.stop 63 t22131 t22149))
(.stop 63 t22132 t21794)))
(.left false 968750000000000000000000000
(.stop 63 t22130 t21793)
(.stop 63 t22147 t21793)))
(.left false 968750000000000000000000000
(.stop 47 t22134 t21784)
(.stop 95 t22135 t21784))))))))
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 812500000000000000000000000
(.stop 31 t22150 t21779)
(.stop 31 t22151 t21779))
(.stop 31 t22152 t21779))
(.left true 2487207031250000000000000000
(.left false 812500000000000000000000000
(.stop 31 t22150 t21844)
(.right false 566250000000000000000000000
(.stop 31 t22151 t21783)
(.stop 31 t22151 t21784)))
(.stop 47 t22152 t21844)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t22153 t21779)
(.left true 2287114257812500000000000000
(.stop 47 t22154 t21779)
(.stop 31 t22155 t21779)))
(.left false 937500000000000000000000000
(.stop 23 t22156 t21779)
(.stop 31 t22157 t21779)))
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t22153 t21783)
(.stop 47 t22153 t21784))
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.stop 47 t22154 t21783)
(.stop 31 t22155 t21783))
(.left true 2287114257812500000000000000
(.stop 47 t22154 t21784)
(.stop 31 t22155 t21784))))
(.left false 937500000000000000000000000
(.stop 31 t22156 t21844)
(.stop 63 t22157 t21844))))))
(.left true 3883203125000000000000000000
(.left false 875000000000000000000000000
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.stop 23 t22158 t21779)
(.stop 23 t22158 t21844))
(.stop 23 t22159 t21859))
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.stop 31 t22160 t21779)
(.left false 937500000000000000000000000
(.stop 23 t22161 t21844)
(.stop 23 t22162 t21844)))
(.left false 937500000000000000000000000
(.stop 23 t22163 t21859)
(.stop 23 t22164 t21859))))
(.left false 875000000000000000000000000
(.left true 4422988281250000000000000000
(.stop 15 t22165 t21859)
(.stop 15 t22166 t21859))
(.left true 4422988281250000000000000000
(.left false 937500000000000000000000000
(.stop 15 t22167 t21859)
(.stop 15 t22168 t21859))
(.stop 23 t22169 t21859))))))))

theorem tree01_ok : Route.test 92 359 57526424057378 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21804 t21798)
(.left false 125000000000000000000000000
(.stop 47 t21805 t21799)
(.stop 47 t21806 t21799)))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t21807 t21797)
(.stop 47 t21808 t21797))
(.left false 125000000000000000000000000
(.stop 31 t21809 t21797)
(.stop 47 t21810 t21797))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t21805 t21800)
(.left true 309453125000000000000000000
(.stop 47 t21811 t21800)
(.stop 47 t21812 t21800)))
(.left false 125000000000000000000000000
(.stop 95 t21805 t21801)
(.left true 309453125000000000000000000
(.stop 47 t21811 t21801)
(.stop 63 t21812 t21801))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t21807 t21800)
(.stop 47 t21808 t21800))
(.left false 125000000000000000000000000
(.stop 47 t21807 t21801)
(.stop 95 t21808 t21801)))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t21809 t21800)
(.stop 47 t21810 t21800))
(.left false 125000000000000000000000000
(.stop 47 t21809 t21801)
(.left true 1147050781250000000000000000
(.stop 47 t21817 t21801)
(.stop 31 t21818 t21801)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t21819 t21798)
(.stop 47 t21822 t21798))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t21820 t21799)
(.stop 47 t21821 t21799))
(.right false 283125000000000000000000000
(.stop 47 t21822 t21802)
(.stop 63 t21822 t21803))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21827 t21798)
(.stop 47 t21827 t21799))
(.right false 188750000000000000000000000
(.stop 47 t21828 t21798)
(.left true 700332031250000000000000000
(.stop 47 t21829 t21799)
(.stop 47 t21830 t21799))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 31 t21838 t21797)
(.stop 31 t21839 t21797))
(.left true 1147050781250000000000000000
(.stop 47 t21832 t21797)
(.stop 47 t21833 t21797)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t21820 t21800)
(.stop 63 t21821 t21800))
(.left true 309453125000000000000000000
(.stop 63 t21825 t21800)
(.right false 471875000000000000000000000
(.stop 63 t21826 t22170)
(.stop 63 t21826 t22171))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21820 t21801)
(.left false 312500000000000000000000000
(.stop 63 t22172 t21801)
(.stop 63 t22173 t21801)))
(.left true 309453125000000000000000000
(.stop 63 t21825 t21801)
(.left true 402519531250000000000000000
(.stop 63 t22174 t21801)
(.stop 63 t22175 t21801)))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21834 t21800)
(.stop 47 t21835 t21800))
(.left true 700332031250000000000000000
(.stop 47 t21834 t21801)
(.stop 47 t21835 t21801)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21829 t21800)
(.stop 47 t21830 t21800))
(.left true 700332031250000000000000000
(.stop 63 t21829 t21801)
(.stop 95 t21830 t21801))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21838 t21800)
(.stop 31 t21839 t21800))
(.left true 1147050781250000000000000000
(.stop 47 t21838 t21801)
(.stop 47 t21839 t21801)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21832 t21800)
(.stop 47 t21833 t21800))
(.left true 1147050781250000000000000000
(.stop 63 t21832 t21801)
(.stop 47 t21833 t21801))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t21842 t21797)
(.stop 31 t21843 t21797))
(.left false 125000000000000000000000000
(.stop 47 t21842 t22176)
(.left true 1742675781250000000000000000
(.stop 31 t21845 t22176)
(.stop 23 t21846 t22176))))
(.right false 377500000000000000000000000
(.stop 31 t21847 t21797)
(.left false 125000000000000000000000000
(.stop 23 t21848 t22176)
(.stop 23 t21849 t22176))))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t21850 t21797)
(.left true 1742675781250000000000000000
(.stop 31 t21851 t21797)
(.stop 23 t21852 t21797)))
(.left false 375000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t21853 t22176)
(.stop 23 t21854 t22176))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t21851 t21800)
(.stop 31 t21851 t21801))
(.stop 31 t21852 t22176))))
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t21855 t21797)
(.stop 23 t21856 t21797))
(.left false 375000000000000000000000000
(.stop 23 t21855 t22176)
(.stop 31 t21856 t22176)))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t21857 t21797)
(.stop 23 t21857 t22176))
(.stop 23 t21858 t22177))
(.left true 3883203125000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t21860 t22177)
(.right false 377500000000000000000000000
(.stop 23 t21861 t21797)
(.stop 23 t21861 t22176)))
(.left false 375000000000000000000000000
(.stop 15 t21862 t22177)
(.stop 23 t21863 t22177))))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t21864 t21798)
(.stop 63 t21865 t21798))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21864 t21802)
(.stop 63 t21864 t21803))
(.right false 283125000000000000000000000
(.stop 63 t21865 t21802)
(.stop 63 t21865 t21803))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21874 t21798)
(.left true 700332031250000000000000000
(.stop 47 t21875 t21799)
(.stop 47 t21876 t21799)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21877 t21798)
(.stop 47 t21878 t21798))
(.left true 700332031250000000000000000
(.stop 63 t21877 t21799)
(.right false 283125000000000000000000000
(.stop 47 t21878 t21802)
(.stop 63 t21878 t21803)))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21879 t21798)
(.stop 47 t21879 t21799))
(.right false 188750000000000000000000000
(.stop 47 t21880 t21798)
(.stop 47 t21880 t21799)))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21881 t21798)
(.right false 283125000000000000000000000
(.stop 63 t21881 t21802)
(.stop 127 t21881 t21803)))
(.right false 188750000000000000000000000
(.stop 63 t21884 t21798)
(.left false 687500000000000000000000000
(.stop 47 t21885 t21799)
(.stop 63 t21886 t21799)))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21866 t21800)
(.right false 471875000000000000000000000
(.stop 63 t21867 t22170)
(.stop 63 t21867 t22171)))
(.right false 471875000000000000000000000
(.stop 95 t21865 t22170)
(.left true 309453125000000000000000000
(.stop 63 t21868 t22171)
(.stop 63 t21869 t22171))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21866 t21801)
(.left true 402519531250000000000000000
(.stop 63 t21870 t21801)
(.stop 63 t21871 t21801)))
(.left true 309453125000000000000000000
(.stop 63 t21868 t21801)
(.left true 402519531250000000000000000
(.stop 63 t21872 t21801)
(.stop 63 t21873 t21801)))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21875 t21800)
(.right false 471875000000000000000000000
(.stop 47 t21876 t22170)
(.stop 63 t21876 t22171)))
(.left true 700332031250000000000000000
(.stop 95 t21877 t21800)
(.right false 471875000000000000000000000
(.stop 63 t21878 t22170)
(.stop 95 t21878 t22171))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t21875 t21801)
(.left false 562500000000000000000000000
(.stop 63 t21887 t21801)
(.stop 95 t21888 t21801)))
(.left true 700332031250000000000000000
(.stop 95 t21877 t21801)
(.left false 687500000000000000000000000
(.stop 95 t21891 t21801)
(.stop 127 t21894 t21801)))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t21895 t21800)
(.stop 63 t21896 t21800))
(.left false 562500000000000000000000000
(.stop 47 t21897 t21800)
(.stop 47 t21898 t21800)))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21895 t21801)
(.stop 95 t21896 t21801))
(.left false 562500000000000000000000000
(.stop 47 t21897 t21801)
(.stop 63 t21898 t21801))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t21882 t21800)
(.right false 471875000000000000000000000
(.stop 63 t21883 t22170)
(.stop 95 t21883 t22171)))
(.left false 687500000000000000000000000
(.stop 63 t21885 t21800)
(.left true 1281997070312500000000000000
(.stop 63 t21903 t21800)
(.stop 47 t21904 t21800))))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21905 t21801)
(.stop 63 t21906 t21801))
(.left true 1021411132812500000000000000
(.stop 95 t21907 t21801)
(.stop 127 t21908 t21801)))
(.left false 687500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t21901 t21801)
(.stop 47 t21902 t21801))
(.left true 1281997070312500000000000000
(.stop 95 t21903 t21801)
(.stop 95 t21904 t21801)))))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t21909 t21798)
(.stop 63 t21910 t21798))
(.right false 283125000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t21909 t21802)
(.stop 63 t21910 t21802))
(.left false 875000000000000000000000000
(.stop 63 t21909 t21803)
(.stop 63 t21910 t21803))))
(.left true 905078125000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21911 t21798)
(.stop 63 t21912 t21798))
(.left true 700332031250000000000000000
(.stop 47 t21915 t21798)
(.right false 94375000000000000000000000
(.stop 63 t21918 t22178)
(.stop 63 t21918 t22179))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21911 t21802)
(.stop 63 t21912 t21802))
(.left true 700332031250000000000000000
(.stop 63 t21911 t21803)
(.stop 63 t21912 t21803)))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21915 t21802)
(.stop 95 t21918 t21802))
(.left true 700332031250000000000000000
(.stop 63 t21915 t21803)
(.stop 95 t21918 t21803)))))
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 63 t21919 t21798)
(.right false 94375000000000000000000000
(.stop 63 t22180 t22178)
(.stop 63 t22180 t22179)))
(.left false 812500000000000000000000000
(.stop 47 t21924 t21798)
(.left true 1281997070312500000000000000
(.stop 63 t21925 t21798)
(.stop 47 t21926 t21798))))
(.left true 1147050781250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t21919 t21802)
(.stop 95 t22180 t21802))
(.left false 812500000000000000000000000
(.stop 63 t21919 t21803)
(.left true 1021411132812500000000000000
(.stop 63 t21920 t21803)
(.stop 63 t21921 t21803))))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 47 t21924 t21802)
(.stop 63 t21924 t21803))
(.right false 283125000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t21925 t21802)
(.stop 47 t21926 t21802))
(.left true 1281997070312500000000000000
(.stop 63 t21925 t21803)
(.stop 63 t21926 t21803))))))
(.right false 188750000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t22181 t22178)
(.left true 1021411132812500000000000000
(.stop 47 t21929 t22179)
(.stop 63 t21930 t22179)))
(.right false 94375000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21931 t22178)
(.stop 63 t21932 t22178))
(.left true 1021411132812500000000000000
(.stop 63 t21931 t22179)
(.stop 95 t21932 t22179))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.right false 94375000000000000000000000
(.stop 63 t21935 t22178)
(.stop 95 t21935 t22179))
(.right false 94375000000000000000000000
(.stop 63 t21936 t22178)
(.left false 906250000000000000000000000
(.stop 47 t21937 t22179)
(.stop 63 t21938 t22179))))
(.left true 1281997070312500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t21939 t22178)
(.left true 1213360595703125000000000000
(.stop 63 t21940 t22178)
(.stop 95 t21941 t22178)))
(.left false 968750000000000000000000000
(.stop 127 t21939 t22179)
(.left true 1213360595703125000000000000
(.stop 63 t21940 t22179)
(.right false 141562500000000000000000000
(.stop 95 t21941 t22182)
(.stop 95 t21941 t22183)))))
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 63 t21946 t22178)
(.stop 63 t21947 t22178))
(.left true 1352960205078125000000000000
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21950 t22184)
(.stop 95 t21952 t22184))
(.left false 984375000000000000000000000
(.stop 63 t21950 t22185)
(.stop 95 t21952 t22185)))
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t22184)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22184)
(.stop 95 t21955 t22184)))
(.left false 984375000000000000000000000
(.stop 63 t21953 t22185)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22185)
(.right true 247500000000000000000000000
(.stop 95 t21955 t22186)
(.stop 47 t21955 t22187)))))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 63 t21946 t22179)
(.stop 63 t21947 t22179))
(.left true 1352960205078125000000000000
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21950 t22182)
(.left true 1317187805175781250000000000
(.stop 63 t21956 t22182)
(.stop 95 t21957 t22182)))
(.left false 984375000000000000000000000
(.stop 63 t21950 t22183)
(.left true 1317187805175781250000000000
(.stop 95 t21956 t22183)
(.stop 95 t21957 t22183))))
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t21953 t22182)
(.left true 1389314270019531250000000000
(.stop 95 t21954 t22182)
(.right true 247500000000000000000000000
(.stop 95 t21955 t22188)
(.stop 47 t21955 t22189))))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22183)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t22183)
(.right true 247500000000000000000000000
(.stop 95 t21955 t22190)
(.stop 47 t21955 t22191)))))))))))
(.left true 1147050781250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t21802)
(.stop 63 t21930 t21802))
(.left true 1021411132812500000000000000
(.stop 63 t21931 t21802)
(.right false 235937500000000000000000000
(.stop 95 t21932 t22192)
(.stop 95 t21932 t22193))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t21803)
(.stop 95 t21930 t21803))
(.left true 1021411132812500000000000000
(.stop 63 t21931 t21803)
(.right false 330312500000000000000000000
(.stop 95 t21932 t22194)
(.stop 95 t21932 t22195)))))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1281997070312500000000000000
(.left false 906250000000000000000000000
(.stop 63 t21966 t21802)
(.stop 95 t21967 t21802))
(.left false 906250000000000000000000000
(.stop 63 t21937 t21802)
(.stop 63 t21938 t21802)))
(.left true 1281997070312500000000000000
(.left false 906250000000000000000000000
(.stop 63 t21966 t21803)
(.stop 95 t21967 t21803))
(.left false 906250000000000000000000000
(.stop 63 t21937 t21803)
(.stop 95 t21938 t21803))))
(.right false 283125000000000000000000000
(.left true 1281997070312500000000000000
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21939 t22192)
(.stop 95 t21939 t22193))
(.right false 235937500000000000000000000
(.left true 1213360595703125000000000000
(.stop 63 t21940 t22192)
(.stop 95 t21941 t22192))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t22193)
(.stop 95 t21941 t22193))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 127 t21946 t21802)
(.stop 95 t21947 t21802))
(.left true 1352960205078125000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22192)
(.left true 1317187805175781250000000000
(.stop 95 t21956 t22192)
(.stop 95 t21957 t22192)))
(.left false 984375000000000000000000000
(.stop 95 t21950 t22193)
(.left true 1317187805175781250000000000
(.stop 95 t21956 t22193)
(.stop 95 t21957 t22193))))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22192)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t22192)
(.right true 247500000000000000000000000
(.stop 95 t21955 t22196)
(.stop 47 t21955 t22197))))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22193)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t22193)
(.stop 127 t21955 t22193)))))))
(.left true 1281997070312500000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t21803)
(.stop 95 t21943 t21803))
(.left true 1213360595703125000000000000
(.stop 95 t21940 t21803)
(.right false 330312500000000000000000000
(.stop 127 t21941 t22194)
(.stop 127 t21941 t22195))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 127 t21946 t21803)
(.stop 127 t21947 t21803))
(.left true 1352960205078125000000000000
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22194)
(.left true 1317187805175781250000000000
(.stop 95 t21956 t22194)
(.stop 127 t21957 t22194)))
(.left false 984375000000000000000000000
(.stop 95 t21950 t22195)
(.left true 1317187805175781250000000000
(.stop 95 t21956 t22195)
(.stop 127 t21957 t22195))))
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22194)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t22194)
(.stop 127 t21955 t22194)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22195)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t22195)
(.stop 127 t21955 t22195))))))))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21909 t22170)
(.stop 95 t21910 t22170))
(.left false 875000000000000000000000000
(.stop 95 t21909 t22171)
(.stop 95 t21910 t22171)))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21982 t21801)
(.left true 402519531250000000000000000
(.stop 63 t21983 t21801)
(.stop 95 t21984 t21801)))
(.left true 309453125000000000000000000
(.stop 63 t21985 t21801)
(.stop 95 t21986 t21801))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t21911 t21800)
(.right false 471875000000000000000000000
(.stop 95 t21912 t22170)
(.stop 95 t21912 t22171)))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21915 t22170)
(.stop 63 t21915 t22171))
(.right false 471875000000000000000000000
(.stop 95 t21918 t22170)
(.stop 159 t21918 t22171))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.stop 95 t21911 t21801)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21989 t22198)
(.stop 95 t21989 t22199))
(.right false 660625000000000000000000000
(.stop 95 t21990 t22198)
(.stop 95 t21990 t22199))))
(.left true 700332031250000000000000000
(.stop 95 t21915 t21801)
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t21916 t22198)
(.stop 95 t21917 t22198))
(.left false 937500000000000000000000000
(.stop 95 t21916 t22199)
(.stop 95 t21917 t22199))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t21919 t22170)
(.left true 1021411132812500000000000000
(.stop 63 t21920 t22170)
(.stop 63 t21921 t22170)))
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21922 t22171)
(.stop 63 t21923 t22171))
(.left true 1021411132812500000000000000
(.stop 63 t21920 t22171)
(.stop 95 t21921 t22171))))
(.left false 812500000000000000000000000
(.left true 1281997070312500000000000000
(.right false 471875000000000000000000000
(.stop 63 t21927 t22170)
(.stop 63 t21927 t22171))
(.right false 471875000000000000000000000
(.stop 47 t21928 t22170)
(.stop 63 t21928 t22171)))
(.left true 1281997070312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21925 t22170)
(.stop 95 t21925 t22171))
(.right false 471875000000000000000000000
(.stop 63 t21926 t22170)
(.stop 95 t21926 t22171)))))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t21922 t21801)
(.right false 660625000000000000000000000
(.stop 95 t21923 t22198)
(.stop 95 t21923 t22199)))
(.left true 1021411132812500000000000000
(.stop 191 t21920 t21801)
(.right false 660625000000000000000000000
(.stop 95 t21921 t22198)
(.stop 127 t21921 t22199))))
(.left false 812500000000000000000000000
(.left true 1281997070312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21927 t22198)
(.stop 95 t21927 t22199))
(.right false 660625000000000000000000000
(.stop 63 t21928 t22198)
(.stop 95 t21928 t22199)))
(.left true 1281997070312500000000000000
(.right false 660625000000000000000000000
(.stop 127 t21925 t22198)
(.left false 843750000000000000000000000
(.stop 95 t22009 t22199)
(.stop 127 t22010 t22199)))
(.right false 660625000000000000000000000
(.stop 127 t21926 t22198)
(.left false 843750000000000000000000000
(.stop 95 t22011 t22199)
(.stop 95 t22012 t22199)))))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21929 t22170)
(.stop 95 t21930 t22170))
(.left true 1021411132812500000000000000
(.stop 95 t21931 t22170)
(.left false 968750000000000000000000000
(.stop 95 t22015 t22170)
(.stop 95 t22016 t22170))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21929 t22171)
(.stop 127 t21930 t22171))
(.left true 1021411132812500000000000000
(.stop 95 t21931 t22171)
(.left false 968750000000000000000000000
(.stop 95 t22015 t22171)
(.stop 127 t22016 t22171)))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1281997070312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t21966 t22170)
(.stop 127 t21967 t22170))
(.left false 906250000000000000000000000
(.stop 95 t21937 t22170)
(.stop 127 t21938 t22170)))
(.left true 1281997070312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t21966 t22171)
(.stop 159 t21967 t22171))
(.left false 906250000000000000000000000
(.stop 95 t21937 t22171)
(.stop 159 t21938 t22171))))
(.right false 471875000000000000000000000
(.left true 1281997070312500000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t22170)
(.stop 127 t21943 t22170))
(.left true 1213360595703125000000000000
(.stop 127 t21940 t22170)
(.right false 424687500000000000000000000
(.stop 127 t21941 t22200)
(.stop 127 t21941 t22201))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 159 t21946 t22170)
(.stop 127 t21947 t22170))
(.left true 1352960205078125000000000000
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21950 t22200)
(.stop 255 t21952 t22200))
(.left false 984375000000000000000000000
(.stop 127 t21950 t22201)
(.stop 191 t21952 t22201)))
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t21953 t22200)
(.left true 1389314270019531250000000000
(.stop 127 t21954 t22200)
(.stop 127 t21955 t22200)))
(.left false 984375000000000000000000000
(.stop 95 t21953 t22201)
(.stop 159 t22031 t22201))))))
(.left true 1281997070312500000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 95 t21942 t22171)
(.stop 127 t21943 t22171))
(.left true 1213360595703125000000000000
(.stop 127 t21940 t22171)
(.right false 519062500000000000000000000
(.stop 159 t21941 t22202)
(.stop 159 t21941 t22203))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 159 t21946 t22171)
(.stop 127 t21947 t22171))
(.left true 1352960205078125000000000000
(.right false 519062500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21950 t22202)
(.stop 159 t21952 t22202))
(.left false 984375000000000000000000000
(.stop 127 t21950 t22203)
(.stop 159 t21952 t22203)))
(.right false 519062500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21953 t22202)
(.stop 159 t22031 t22202))
(.left false 984375000000000000000000000
(.stop 127 t21953 t22203)
(.stop 159 t22031 t22203)))))))))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21929 t22198)
(.stop 95 t21929 t22199))
(.right false 660625000000000000000000000
(.stop 159 t21930 t22198)
(.stop 159 t21930 t22199)))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21931 t22198)
(.stop 95 t21931 t22199))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t22015 t22198)
(.stop 127 t22016 t22198))
(.left true 1083067626953125000000000000
(.stop 95 t22204 t22199)
(.stop 127 t22205 t22199)))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21966 t22198)
(.left true 1213360595703125000000000000
(.stop 95 t22021 t22198)
(.stop 127 t22022 t22198)))
(.left false 906250000000000000000000000
(.stop 159 t21966 t22199)
(.left true 1213360595703125000000000000
(.stop 127 t22021 t22199)
(.stop 127 t22022 t22199))))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21937 t22198)
(.left true 1352960205078125000000000000
(.stop 95 t22052 t22198)
(.stop 95 t22053 t22198)))
(.left false 906250000000000000000000000
(.stop 127 t21937 t22199)
(.left true 1352960205078125000000000000
(.stop 127 t22052 t22199)
(.stop 127 t22053 t22199)))))
(.left true 1281997070312500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 127 t21942 t22198)
(.stop 159 t21943 t22198))
(.left true 1213360595703125000000000000
(.stop 127 t21940 t22198)
(.right false 613437500000000000000000000
(.stop 159 t21941 t22206)
(.stop 159 t21941 t22207))))
(.left false 968750000000000000000000000
(.left true 1213360595703125000000000000
(.stop 127 t21942 t22199)
(.stop 159 t21943 t22199))
(.left true 1213360595703125000000000000
(.stop 127 t21940 t22199)
(.stop 255 t21941 t22199))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 159 t21946 t22198)
(.stop 159 t21947 t22198))
(.left true 1352960205078125000000000000
(.right false 613437500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21950 t22206)
(.stop 159 t21952 t22206))
(.stop 255 t21948 t22207))
(.right false 613437500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t21953 t22206)
(.stop 159 t22031 t22206))
(.stop 255 t22036 t22207))))
(.left false 968750000000000000000000000
(.left true 1352960205078125000000000000
(.stop 159 t21946 t22199)
(.stop 159 t21947 t22199))
(.left true 1352960205078125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21948 t22208)
(.stop 191 t21948 t22209))
(.right false 707812500000000000000000000
(.stop 191 t22036 t22208)
(.stop 159 t22036 t22209))))))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t22074 t21797)
(.stop 31 t22075 t21797))
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 63 t22078 t21798)
(.left false 687500000000000000000000000
(.stop 47 t22079 t21799)
(.stop 47 t22080 t21799)))
(.left false 687500000000000000000000000
(.stop 31 t22210 t21797)
(.stop 31 t22211 t21797))))
(.left false 625000000000000000000000000
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t22074 t21800)
(.left false 562500000000000000000000000
(.stop 31 t22076 t21801)
(.stop 47 t22077 t21801)))
(.right false 566250000000000000000000000
(.stop 31 t22075 t21800)
(.stop 31 t22075 t21801)))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t22079 t21800)
(.stop 63 t22080 t21800))
(.left false 687500000000000000000000000
(.stop 47 t22079 t21801)
(.left true 1579809570312500000000000000
(.stop 47 t22082 t21801)
(.stop 47 t22083 t21801))))
(.right false 566250000000000000000000000
(.stop 47 t22081 t21800)
(.stop 47 t22081 t21801)))))
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t22084 t21797)
(.stop 23 t22085 t21797))
(.left true 2487207031250000000000000000
(.stop 23 t22084 t22176)
(.stop 23 t22085 t22176)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 31 t22086 t21797)
(.stop 23 t22087 t21797))
(.left true 2487207031250000000000000000
(.stop 31 t22086 t22176)
(.stop 23 t22087 t22176)))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t22088 t22177)
(.stop 15 t22089 t22177))
(.left true 3380644531250000000000000000
(.stop 23 t22090 t22177)
(.stop 23 t22091 t22177)))
(.left false 625000000000000000000000000
(.stop 23 t22092 t22177)
(.left true 4422988281250000000000000000
(.stop 15 t22093 t22177)
(.stop 15 t22094 t22177)))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t22095 t21798)
(.left true 1579809570312500000000000000
(.stop 47 t22096 t21798)
(.stop 47 t22097 t21798)))
(.left false 812500000000000000000000000
(.left true 1579809570312500000000000000
(.stop 47 t22098 t21799)
(.stop 47 t22099 t21799))
(.left true 1579809570312500000000000000
(.right false 283125000000000000000000000
(.stop 47 t22096 t21802)
(.stop 47 t22096 t21803))
(.stop 47 t22097 t21799))))
(.left false 812500000000000000000000000
(.stop 47 t22100 t21797)
(.right false 188750000000000000000000000
(.stop 47 t22101 t21798)
(.stop 47 t22101 t21799))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1579809570312500000000000000
(.stop 63 t22098 t21800)
(.stop 47 t22099 t21800))
(.left true 1579809570312500000000000000
(.right false 471875000000000000000000000
(.stop 63 t22096 t22170)
(.stop 63 t22096 t22171))
(.stop 47 t22097 t21800)))
(.left false 812500000000000000000000000
(.left true 1579809570312500000000000000
(.stop 95 t22098 t21801)
(.stop 47 t22099 t21801))
(.left true 1579809570312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t22096 t22198)
(.stop 95 t22096 t22199))
(.stop 63 t22097 t21801))))
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t22100 t21800)
(.stop 47 t22101 t21800))
(.left false 812500000000000000000000000
(.stop 47 t22100 t21801)
(.stop 63 t22101 t21801)))))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right false 94375000000000000000000000
(.stop 95 t22106 t22178)
(.left false 906250000000000000000000000
(.stop 47 t22107 t22179)
(.stop 63 t22108 t22179)))
(.left false 906250000000000000000000000
(.stop 47 t22109 t21798)
(.stop 63 t22110 t21798)))
(.left true 1579809570312500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 63 t22111 t22178)
(.stop 63 t22112 t22178))
(.left true 1501866455078125000000000000
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t22184)
(.left true 1463767395019531250000000000
(.stop 95 t22114 t22184)
(.stop 95 t22115 t22184)))
(.left false 984375000000000000000000000
(.stop 63 t22113 t22185)
(.left true 1463767395019531250000000000
(.right true 247500000000000000000000000
(.stop 95 t22114 t22186)
(.stop 47 t22114 t22187))
(.stop 95 t22115 t22185))))
(.right false 47187500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t22184)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t22184)
(.stop 63 t22118 t22184)))
(.left false 984375000000000000000000000
(.stop 63 t22116 t22185)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t22185)
(.stop 63 t22118 t22185))))))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 63 t22111 t22179)
(.stop 63 t22112 t22179))
(.left true 1501866455078125000000000000
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22113 t22182)
(.left true 1463767395019531250000000000
(.right true 247500000000000000000000000
(.stop 95 t22114 t22188)
(.stop 47 t22114 t22189))
(.right true 247500000000000000000000000
(.stop 95 t22115 t22188)
(.stop 47 t22115 t22189))))
(.left false 984375000000000000000000000
(.stop 63 t22113 t22183)
(.left true 1463767395019531250000000000
(.right true 247500000000000000000000000
(.stop 95 t22114 t22190)
(.stop 47 t22114 t22191))
(.stop 127 t22115 t22183))))
(.right false 141562500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t22182)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t22182)
(.stop 63 t22118 t22182)))
(.left false 984375000000000000000000000
(.stop 63 t22116 t22183)
(.left true 1540547180175781250000000000
(.stop 95 t22117 t22183)
(.stop 63 t22118 t22183)))))))
(.left false 968750000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t22119 t22178)
(.stop 63 t22119 t22179))
(.right false 94375000000000000000000000
(.left true 1660079345703125000000000000
(.left false 984375000000000000000000000
(.stop 63 t22120 t22178)
(.right false 47187500000000000000000000
(.stop 63 t22121 t22184)
(.stop 63 t22121 t22185)))
(.stop 63 t22122 t22178))
(.left true 1660079345703125000000000000
(.right false 141562500000000000000000000
(.stop 95 t22127 t22182)
(.stop 95 t22127 t22183))
(.stop 63 t22122 t22179))))))
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right false 283125000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t22107 t21802)
(.stop 63 t22108 t21802))
(.left false 906250000000000000000000000
(.stop 63 t22107 t21803)
(.stop 95 t22108 t21803)))
(.right false 283125000000000000000000000
(.stop 63 t22123 t21802)
(.stop 63 t22123 t21803)))
(.left true 1579809570312500000000000000
(.right false 283125000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 95 t22111 t21802)
(.stop 63 t22112 t21802))
(.left true 1501866455078125000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22192)
(.left true 1463767395019531250000000000
(.right true 247500000000000000000000000
(.stop 95 t22114 t22196)
(.stop 47 t22114 t22197))
(.stop 95 t22115 t22192)))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22193)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t22193)
(.stop 95 t22115 t22193))))
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t22192)
(.stop 127 t22124 t22192))
(.left false 984375000000000000000000000
(.stop 63 t22116 t22193)
(.stop 95 t22124 t22193)))))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 95 t22111 t21803)
(.stop 95 t22112 t21803))
(.left true 1501866455078125000000000000
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22194)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t22194)
(.stop 95 t22115 t22194)))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22195)
(.left true 1463767395019531250000000000
(.stop 127 t22114 t22195)
(.stop 95 t22115 t22195))))
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t22116 t22194)
(.stop 95 t22124 t22194))
(.stop 159 t22136 t22195)))))
(.right false 283125000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t22119 t21802)
(.left true 1660079345703125000000000000
(.right false 235937500000000000000000000
(.stop 95 t22127 t22192)
(.stop 95 t22127 t22193))
(.stop 63 t22122 t21802)))
(.left false 968750000000000000000000000
(.stop 95 t22119 t21803)
(.left true 1660079345703125000000000000
(.stop 95 t22127 t21803)
(.stop 63 t22122 t21803)))))))
(.left false 937500000000000000000000000
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t22128 t21798)
(.stop 47 t22129 t21798))
(.left true 1914848632812500000000000000
(.stop 47 t22128 t21799)
(.stop 31 t22129 t21799)))
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.left false 968750000000000000000000000
(.stop 47 t22130 t21798)
(.right false 94375000000000000000000000
(.stop 63 t22147 t22178)
(.stop 63 t22147 t22179)))
(.stop 63 t22133 t21798))
(.left true 1914848632812500000000000000
(.right false 283125000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t22130 t21802)
(.stop 63 t22147 t21802))
(.stop 95 t22212 t21803))
(.stop 47 t22133 t21799)))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t22107 t22170)
(.stop 95 t22108 t22170))
(.left false 906250000000000000000000000
(.stop 63 t22107 t22171)
(.stop 95 t22108 t22171)))
(.right false 471875000000000000000000000
(.stop 63 t22123 t22170)
(.stop 63 t22123 t22171)))
(.left true 1579809570312500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 95 t22111 t22170)
(.stop 95 t22112 t22170))
(.left true 1501866455078125000000000000
(.right false 424687500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22200)
(.stop 319 t22138 t22200))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22201)
(.stop 159 t22138 t22201)))
(.right false 424687500000000000000000000
(.stop 127 t22136 t22200)
(.stop 127 t22136 t22201))))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 127 t22111 t22171)
(.stop 95 t22112 t22171))
(.left true 1501866455078125000000000000
(.right false 519062500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t22113 t22202)
(.stop 159 t22138 t22202))
(.left false 984375000000000000000000000
(.stop 95 t22113 t22203)
(.stop 127 t22138 t22203)))
(.stop 255 t22136 t22171))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t22119 t22170)
(.left true 1660079345703125000000000000
(.stop 95 t22127 t22170)
(.stop 63 t22122 t22170)))
(.left false 968750000000000000000000000
(.stop 95 t22119 t22171)
(.left true 1660079345703125000000000000
(.stop 95 t22127 t22171)
(.stop 63 t22122 t22171))))))
(.left false 937500000000000000000000000
(.left true 1579809570312500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t22107 t22198)
(.stop 127 t22108 t22198))
(.left false 906250000000000000000000000
(.stop 95 t22107 t22199)
(.stop 127 t22108 t22199)))
(.right false 660625000000000000000000000
(.stop 95 t22123 t22198)
(.stop 95 t22123 t22199)))
(.left true 1579809570312500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 127 t22111 t22198)
(.stop 95 t22112 t22198))
(.left true 1501866455078125000000000000
(.right false 613437500000000000000000000
(.stop 191 t22137 t22206)
(.stop 159 t22137 t22207))
(.stop 127 t22136 t22198)))
(.left false 968750000000000000000000000
(.left true 1501866455078125000000000000
(.stop 127 t22111 t22199)
(.stop 95 t22112 t22199))
(.left true 1501866455078125000000000000
(.right false 707812500000000000000000000
(.stop 127 t22137 t22208)
(.stop 127 t22137 t22209))
(.stop 127 t22136 t22199))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t22119 t22198)
(.stop 127 t22213 t22198))
(.left false 968750000000000000000000000
(.stop 95 t22119 t22199)
(.stop 95 t22213 t22199))))))
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t22128 t21800)
(.stop 31 t22129 t21800))
(.left true 1914848632812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t22212 t22170)
(.stop 63 t22212 t22171))
(.stop 47 t22133 t21800)))
(.left false 937500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t22128 t21801)
(.stop 31 t22129 t21801))
(.left true 1914848632812500000000000000
(.stop 127 t22212 t21801)
(.stop 47 t22133 t21801)))))))
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 812500000000000000000000000
(.stop 31 t22150 t21797)
(.stop 31 t22151 t21797))
(.stop 31 t22152 t21797))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t22214 t21800)
(.stop 47 t22214 t21801))
(.stop 31 t22152 t22176)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.left true 2287114257812500000000000000
(.stop 31 t22215 t21797)
(.stop 31 t22216 t21797))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 47 t22154 t21798)
(.stop 31 t22154 t21799))
(.stop 31 t22155 t21797)))
(.left false 937500000000000000000000000
(.stop 23 t22156 t21797)
(.stop 31 t22157 t21797)))
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.right false 566250000000000000000000000
(.stop 31 t22153 t21800)
(.stop 31 t22153 t21801))
(.right false 566250000000000000000000000
(.stop 47 t22217 t21800)
(.stop 47 t22217 t21801)))
(.left false 937500000000000000000000000
(.stop 23 t22156 t22176)
(.stop 31 t22157 t22176))))))
(.left true 3883203125000000000000000000
(.left false 875000000000000000000000000
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.stop 23 t22158 t21797)
(.stop 23 t22158 t22176))
(.stop 23 t22159 t22177))
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.stop 47 t22160 t21797)
(.stop 31 t22160 t22176))
(.right false 377500000000000000000000000
(.stop 23 t22218 t21797)
(.stop 23 t22218 t22176))))
(.left false 875000000000000000000000000
(.left true 4422988281250000000000000000
(.stop 23 t22165 t22177)
(.stop 15 t22166 t22177))
(.left true 4422988281250000000000000000
(.left false 937500000000000000000000000
(.stop 15 t22167 t22177)
(.stop 15 t22168 t22177))
(.left false 937500000000000000000000000
(.stop 15 t22219 t22177)
(.stop 15 t22220 t22177)))))))))

theorem tree00_ok : Route.test 92 359 57526424057378 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R043
