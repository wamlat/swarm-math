import Subthree.CheckedTree
import Subthree.Sides.Part002
import Subthree.Sides.Part030
import Subthree.Sides.Part031
import Subthree.Sides.Part032
import Subthree.Sides.Part033
import Subthree.Sides.Part034
import Subthree.Sides.Part035
import Subthree.Sides.Part036

/-! All 173 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R003
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : SoloRow := ⟨565,60,99480082,67934008460063⟩
theorem member : row ∈ solo := by decide +kernel
def gx : Grid := ⟨565,145,60,0⟩
def gy : Grid := ⟨0,145,0,0⟩

lemma gx_ok (h : row ∈ solo) : gx.Matches (soloForm row h) 145 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,soloForm,row,SoloRow.s,SoloRow.z]

def x0 : Box := ⟨0,0,0,1000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches (valid_unit.initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,unitRange,val,D]

lemma gy_ok (h : row ∈ solo) : gy.Matches (soloForm row h) 145 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,soloForm,row,SoloRow.s,SoloRow.z]

def y0 : Box := ⟨0,0,0,0,0,0,false⟩
lemma y0_ok : y0.Matches (valid_null.initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,nullRange,val,D]

def t00841 : Card gx false := ⟨Group030.side00841,Group030.side00841_sound⟩
def t00197 : Card gy true := ⟨Group002.side00197,Group002.side00197_sound⟩
def t00842 : Card gx false := ⟨Group030.side00842,Group030.side00842_sound⟩
def t00843 : Card gx false := ⟨Group030.side00843,Group030.side00843_sound⟩
def t00844 : Card gx false := ⟨Group030.side00844,Group030.side00844_sound⟩
def t00845 : Card gx false := ⟨Group030.side00845,Group030.side00845_sound⟩
def t00846 : Card gx false := ⟨Group030.side00846,Group030.side00846_sound⟩
def t00847 : Card gx false := ⟨Group030.side00847,Group030.side00847_sound⟩
def t00848 : Card gx false := ⟨Group030.side00848,Group030.side00848_sound⟩
def t00849 : Card gx false := ⟨Group030.side00849,Group030.side00849_sound⟩
def t00850 : Card gx false := ⟨Group030.side00850,Group030.side00850_sound⟩
def t00851 : Card gx false := ⟨Group030.side00851,Group030.side00851_sound⟩
def t00852 : Card gx false := ⟨Group030.side00852,Group030.side00852_sound⟩
def t00853 : Card gx false := ⟨Group030.side00853,Group030.side00853_sound⟩
def t00854 : Card gx false := ⟨Group030.side00854,Group030.side00854_sound⟩
def t00855 : Card gx false := ⟨Group030.side00855,Group030.side00855_sound⟩
def t00856 : Card gx false := ⟨Group030.side00856,Group030.side00856_sound⟩
def t00857 : Card gx false := ⟨Group030.side00857,Group030.side00857_sound⟩
def t00858 : Card gx false := ⟨Group030.side00858,Group030.side00858_sound⟩
def t00859 : Card gx false := ⟨Group030.side00859,Group030.side00859_sound⟩
def t00860 : Card gx false := ⟨Group030.side00860,Group030.side00860_sound⟩
def t00861 : Card gx false := ⟨Group030.side00861,Group030.side00861_sound⟩
def t00862 : Card gx false := ⟨Group030.side00862,Group030.side00862_sound⟩
def t00863 : Card gx false := ⟨Group030.side00863,Group030.side00863_sound⟩
def t00864 : Card gx false := ⟨Group030.side00864,Group030.side00864_sound⟩
def t00865 : Card gx false := ⟨Group030.side00865,Group030.side00865_sound⟩
def t00866 : Card gx false := ⟨Group030.side00866,Group030.side00866_sound⟩
def t00867 : Card gx false := ⟨Group030.side00867,Group030.side00867_sound⟩
def t00868 : Card gx false := ⟨Group030.side00868,Group030.side00868_sound⟩
def t00869 : Card gx false := ⟨Group030.side00869,Group030.side00869_sound⟩
def t00870 : Card gx false := ⟨Group030.side00870,Group030.side00870_sound⟩
def t00871 : Card gx false := ⟨Group030.side00871,Group030.side00871_sound⟩
def t00872 : Card gx false := ⟨Group031.side00872,Group031.side00872_sound⟩
def t00873 : Card gx false := ⟨Group031.side00873,Group031.side00873_sound⟩
def t00874 : Card gx false := ⟨Group031.side00874,Group031.side00874_sound⟩
def t00875 : Card gx false := ⟨Group031.side00875,Group031.side00875_sound⟩
def t00876 : Card gx false := ⟨Group031.side00876,Group031.side00876_sound⟩
def t00877 : Card gx false := ⟨Group031.side00877,Group031.side00877_sound⟩
def t00878 : Card gx false := ⟨Group031.side00878,Group031.side00878_sound⟩
def t00879 : Card gx false := ⟨Group031.side00879,Group031.side00879_sound⟩
def t00880 : Card gx false := ⟨Group031.side00880,Group031.side00880_sound⟩
def t00881 : Card gx false := ⟨Group031.side00881,Group031.side00881_sound⟩
def t00882 : Card gx false := ⟨Group031.side00882,Group031.side00882_sound⟩
def t00883 : Card gx false := ⟨Group031.side00883,Group031.side00883_sound⟩
def t00884 : Card gx false := ⟨Group031.side00884,Group031.side00884_sound⟩
def t00885 : Card gx false := ⟨Group031.side00885,Group031.side00885_sound⟩
def t00886 : Card gx false := ⟨Group031.side00886,Group031.side00886_sound⟩
def t00887 : Card gx false := ⟨Group031.side00887,Group031.side00887_sound⟩
def t00888 : Card gx false := ⟨Group031.side00888,Group031.side00888_sound⟩
def t00889 : Card gx false := ⟨Group031.side00889,Group031.side00889_sound⟩
def t00890 : Card gx false := ⟨Group031.side00890,Group031.side00890_sound⟩
def t00891 : Card gx false := ⟨Group031.side00891,Group031.side00891_sound⟩
def t00892 : Card gx false := ⟨Group031.side00892,Group031.side00892_sound⟩
def t00893 : Card gx false := ⟨Group031.side00893,Group031.side00893_sound⟩
def t00894 : Card gx false := ⟨Group031.side00894,Group031.side00894_sound⟩
def t00895 : Card gx false := ⟨Group031.side00895,Group031.side00895_sound⟩
def t00896 : Card gx false := ⟨Group031.side00896,Group031.side00896_sound⟩
def t00897 : Card gx false := ⟨Group031.side00897,Group031.side00897_sound⟩
def t00898 : Card gx false := ⟨Group031.side00898,Group031.side00898_sound⟩
def t00899 : Card gx false := ⟨Group031.side00899,Group031.side00899_sound⟩
def t00900 : Card gx false := ⟨Group031.side00900,Group031.side00900_sound⟩
def t00901 : Card gx false := ⟨Group031.side00901,Group031.side00901_sound⟩
def t00902 : Card gx false := ⟨Group031.side00902,Group031.side00902_sound⟩
def t00903 : Card gx false := ⟨Group031.side00903,Group031.side00903_sound⟩
def t00904 : Card gx false := ⟨Group031.side00904,Group031.side00904_sound⟩
def t00905 : Card gx false := ⟨Group032.side00905,Group032.side00905_sound⟩
def t00906 : Card gx false := ⟨Group032.side00906,Group032.side00906_sound⟩
def t00907 : Card gx false := ⟨Group032.side00907,Group032.side00907_sound⟩
def t00908 : Card gx false := ⟨Group032.side00908,Group032.side00908_sound⟩
def t00909 : Card gx false := ⟨Group032.side00909,Group032.side00909_sound⟩
def t00910 : Card gx false := ⟨Group032.side00910,Group032.side00910_sound⟩
def t00911 : Card gx false := ⟨Group032.side00911,Group032.side00911_sound⟩
def t00912 : Card gx false := ⟨Group032.side00912,Group032.side00912_sound⟩
def t00913 : Card gx false := ⟨Group032.side00913,Group032.side00913_sound⟩
def t00914 : Card gx false := ⟨Group032.side00914,Group032.side00914_sound⟩
def t00915 : Card gx false := ⟨Group032.side00915,Group032.side00915_sound⟩
def t00916 : Card gx false := ⟨Group032.side00916,Group032.side00916_sound⟩
def t00917 : Card gx false := ⟨Group032.side00917,Group032.side00917_sound⟩
def t00918 : Card gx false := ⟨Group032.side00918,Group032.side00918_sound⟩
def t00919 : Card gx false := ⟨Group032.side00919,Group032.side00919_sound⟩
def t00920 : Card gx false := ⟨Group033.side00920,Group033.side00920_sound⟩
def t00921 : Card gx false := ⟨Group033.side00921,Group033.side00921_sound⟩
def t00922 : Card gx false := ⟨Group033.side00922,Group033.side00922_sound⟩
def t00923 : Card gx false := ⟨Group033.side00923,Group033.side00923_sound⟩
def t00924 : Card gx false := ⟨Group033.side00924,Group033.side00924_sound⟩
def t00925 : Card gx false := ⟨Group033.side00925,Group033.side00925_sound⟩
def t00926 : Card gx false := ⟨Group033.side00926,Group033.side00926_sound⟩
def t00927 : Card gx false := ⟨Group033.side00927,Group033.side00927_sound⟩
def t00928 : Card gx false := ⟨Group033.side00928,Group033.side00928_sound⟩
def t00929 : Card gx false := ⟨Group033.side00929,Group033.side00929_sound⟩
def t00930 : Card gx false := ⟨Group033.side00930,Group033.side00930_sound⟩
def t00931 : Card gx false := ⟨Group033.side00931,Group033.side00931_sound⟩
def t00932 : Card gx false := ⟨Group033.side00932,Group033.side00932_sound⟩
def t00933 : Card gx false := ⟨Group033.side00933,Group033.side00933_sound⟩
def t00934 : Card gx false := ⟨Group033.side00934,Group033.side00934_sound⟩
def t00935 : Card gx false := ⟨Group033.side00935,Group033.side00935_sound⟩
def t00936 : Card gx false := ⟨Group033.side00936,Group033.side00936_sound⟩
def t00937 : Card gx false := ⟨Group033.side00937,Group033.side00937_sound⟩
def t00938 : Card gx false := ⟨Group033.side00938,Group033.side00938_sound⟩
def t00939 : Card gx false := ⟨Group034.side00939,Group034.side00939_sound⟩
def t00940 : Card gx false := ⟨Group034.side00940,Group034.side00940_sound⟩
def t00941 : Card gx false := ⟨Group034.side00941,Group034.side00941_sound⟩
def t00942 : Card gx false := ⟨Group034.side00942,Group034.side00942_sound⟩
def t00943 : Card gx false := ⟨Group034.side00943,Group034.side00943_sound⟩
def t00944 : Card gx false := ⟨Group034.side00944,Group034.side00944_sound⟩
def t00945 : Card gx false := ⟨Group034.side00945,Group034.side00945_sound⟩
def t00946 : Card gx false := ⟨Group034.side00946,Group034.side00946_sound⟩
def t00947 : Card gx false := ⟨Group034.side00947,Group034.side00947_sound⟩
def t00948 : Card gx false := ⟨Group034.side00948,Group034.side00948_sound⟩
def t00949 : Card gx false := ⟨Group034.side00949,Group034.side00949_sound⟩
def t00950 : Card gx false := ⟨Group034.side00950,Group034.side00950_sound⟩
def t00951 : Card gx false := ⟨Group034.side00951,Group034.side00951_sound⟩
def t00952 : Card gx false := ⟨Group034.side00952,Group034.side00952_sound⟩
def t00953 : Card gx false := ⟨Group034.side00953,Group034.side00953_sound⟩
def t00954 : Card gx false := ⟨Group034.side00954,Group034.side00954_sound⟩
def t00955 : Card gx false := ⟨Group034.side00955,Group034.side00955_sound⟩
def t00956 : Card gx false := ⟨Group034.side00956,Group034.side00956_sound⟩
def t00957 : Card gx false := ⟨Group034.side00957,Group034.side00957_sound⟩
def t00958 : Card gx false := ⟨Group034.side00958,Group034.side00958_sound⟩
def t00959 : Card gx false := ⟨Group034.side00959,Group034.side00959_sound⟩
def t00960 : Card gx false := ⟨Group034.side00960,Group034.side00960_sound⟩
def t00961 : Card gx false := ⟨Group034.side00961,Group034.side00961_sound⟩
def t00962 : Card gx false := ⟨Group034.side00962,Group034.side00962_sound⟩
def t00963 : Card gx false := ⟨Group034.side00963,Group034.side00963_sound⟩
def t00964 : Card gx false := ⟨Group034.side00964,Group034.side00964_sound⟩
def t00965 : Card gx false := ⟨Group034.side00965,Group034.side00965_sound⟩
def t00966 : Card gx false := ⟨Group035.side00966,Group035.side00966_sound⟩
def t00967 : Card gx false := ⟨Group035.side00967,Group035.side00967_sound⟩
def t00968 : Card gx false := ⟨Group035.side00968,Group035.side00968_sound⟩
def t00969 : Card gx false := ⟨Group035.side00969,Group035.side00969_sound⟩
def t00970 : Card gx false := ⟨Group035.side00970,Group035.side00970_sound⟩
def t00971 : Card gx false := ⟨Group035.side00971,Group035.side00971_sound⟩
def t00972 : Card gx false := ⟨Group035.side00972,Group035.side00972_sound⟩
def t00973 : Card gx false := ⟨Group035.side00973,Group035.side00973_sound⟩
def t00974 : Card gx false := ⟨Group035.side00974,Group035.side00974_sound⟩
def t00975 : Card gx false := ⟨Group035.side00975,Group035.side00975_sound⟩
def t00976 : Card gx false := ⟨Group035.side00976,Group035.side00976_sound⟩
def t00977 : Card gx false := ⟨Group035.side00977,Group035.side00977_sound⟩
def t00978 : Card gx false := ⟨Group035.side00978,Group035.side00978_sound⟩
def t00979 : Card gx false := ⟨Group035.side00979,Group035.side00979_sound⟩
def t00980 : Card gx false := ⟨Group035.side00980,Group035.side00980_sound⟩
def t00981 : Card gx false := ⟨Group035.side00981,Group035.side00981_sound⟩
def t00982 : Card gx false := ⟨Group035.side00982,Group035.side00982_sound⟩
def t00983 : Card gx false := ⟨Group035.side00983,Group035.side00983_sound⟩
def t00984 : Card gx false := ⟨Group035.side00984,Group035.side00984_sound⟩
def t00985 : Card gx false := ⟨Group035.side00985,Group035.side00985_sound⟩
def t00986 : Card gx false := ⟨Group036.side00986,Group036.side00986_sound⟩
def t00987 : Card gx false := ⟨Group036.side00987,Group036.side00987_sound⟩
def t00988 : Card gx false := ⟨Group036.side00988,Group036.side00988_sound⟩
def t00989 : Card gx false := ⟨Group036.side00989,Group036.side00989_sound⟩
def t00990 : Card gx false := ⟨Group036.side00990,Group036.side00990_sound⟩
def t00991 : Card gx false := ⟨Group036.side00991,Group036.side00991_sound⟩
def t00992 : Card gx false := ⟨Group036.side00992,Group036.side00992_sound⟩
def t00993 : Card gx false := ⟨Group036.side00993,Group036.side00993_sound⟩
def t00994 : Card gx false := ⟨Group036.side00994,Group036.side00994_sound⟩
def t00995 : Card gx false := ⟨Group036.side00995,Group036.side00995_sound⟩
def t00996 : Card gx false := ⟨Group036.side00996,Group036.side00996_sound⟩
def t00997 : Card gx false := ⟨Group036.side00997,Group036.side00997_sound⟩
def t00998 : Card gx false := ⟨Group036.side00998,Group036.side00998_sound⟩
def t00999 : Card gx false := ⟨Group036.side00999,Group036.side00999_sound⟩
def t01000 : Card gx false := ⟨Group036.side01000,Group036.side01000_sound⟩
def t01001 : Card gx false := ⟨Group036.side01001,Group036.side01001_sound⟩
def t01002 : Card gx false := ⟨Group036.side01002,Group036.side01002_sound⟩
def t01003 : Card gx false := ⟨Group036.side01003,Group036.side01003_sound⟩
def t01004 : Card gx false := ⟨Group036.side01004,Group036.side01004_sound⟩
def t01005 : Card gx false := ⟨Group036.side01005,Group036.side01005_sound⟩
def t01006 : Card gx false := ⟨Group036.side01006,Group036.side01006_sound⟩
def t01007 : Card gx false := ⟨Group036.side01007,Group036.side01007_sound⟩
def t01008 : Card gx false := ⟨Group036.side01008,Group036.side01008_sound⟩
def t01009 : Card gx false := ⟨Group036.side01009,Group036.side01009_sound⟩
def t01010 : Card gx false := ⟨Group036.side01010,Group036.side01010_sound⟩
def t01011 : Card gx false := ⟨Group036.side01011,Group036.side01011_sound⟩
def t01012 : Card gx false := ⟨Group036.side01012,Group036.side01012_sound⟩
def t01013 : Card gx false := ⟨Group036.side01013,Group036.side01013_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 125000000000000000000000000
(.left false 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 62500000000000000000000000
(.left false 31250000000000000000000000
(.left true 1953125000000000000000000
(.left false 15625000000000000000000000
(.stop 639 t00841 t00197)
(.stop 639 t00842 t00197))
(.left true 6591796875000000000000000
(.stop 255 t00843 t00197)
(.stop 191 t00844 t00197)))
(.left true 1953125000000000000000000
(.left false 46875000000000000000000000
(.stop 639 t00845 t00197)
(.stop 639 t00846 t00197))
(.left true 6591796875000000000000000
(.left false 46875000000000000000000000
(.stop 255 t00847 t00197)
(.stop 319 t00848 t00197))
(.stop 255 t00849 t00197))))
(.left false 93750000000000000000000000
(.left true 1953125000000000000000000
(.stop 639 t00850 t00197)
(.left true 6591796875000000000000000
(.stop 479 t00851 t00197)
(.stop 319 t00852 t00197)))
(.left true 1953125000000000000000000
(.stop 639 t00853 t00197)
(.left true 6591796875000000000000000
(.stop 639 t00854 t00197)
(.stop 479 t00855 t00197)))))
(.left true 52734375000000000000000000
(.left false 62500000000000000000000000
(.left true 30517578125000000000000000
(.stop 191 t00856 t00197)
(.stop 159 t00857 t00197))
(.left true 30517578125000000000000000
(.left false 93750000000000000000000000
(.stop 255 t00858 t00197)
(.stop 319 t00859 t00197))
(.left false 93750000000000000000000000
(.stop 159 t00860 t00197)
(.stop 191 t00861 t00197))))
(.left false 62500000000000000000000000
(.stop 127 t00862 t00197)
(.left true 83740234375000000000000000
(.stop 159 t00863 t00197)
(.stop 127 t00864 t00197)))))
(.left true 15625000000000000000000000
(.left false 187500000000000000000000000
(.left true 1953125000000000000000000
(.stop 639 t00865 t00197)
(.left true 6591796875000000000000000
(.left false 156250000000000000000000000
(.stop 639 t00866 t00197)
(.stop 639 t00867 t00197))
(.left false 156250000000000000000000000
(.left true 10467529296875000000000000
(.stop 479 t00868 t00197)
(.stop 479 t00869 t00197))
(.left true 10467529296875000000000000
(.stop 639 t00870 t00197)
(.stop 479 t00871 t00197)))))
(.left true 1953125000000000000000000
(.stop 639 t00872 t00197)
(.left true 6591796875000000000000000
(.stop 639 t00873 t00197)
(.left true 10467529296875000000000000
(.stop 639 t00874 t00197)
(.stop 639 t00875 t00197)))))
(.left true 52734375000000000000000000
(.left false 187500000000000000000000000
(.left true 30517578125000000000000000
(.left false 156250000000000000000000000
(.left true 22247314453125000000000000
(.stop 359 t00876 t00197)
(.stop 319 t00877 t00197))
(.left true 22247314453125000000000000
(.stop 479 t00878 t00197)
(.stop 359 t00879 t00197)))
(.left false 156250000000000000000000000
(.stop 255 t00880 t00197)
(.stop 479 t00881 t00197)))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 218750000000000000000000000
(.stop 479 t00882 t00197)
(.stop 639 t00883 t00197))
(.left false 218750000000000000000000000
(.stop 479 t00884 t00197)
(.stop 639 t00885 t00197)))
(.left true 40618896484375000000000000
(.left false 218750000000000000000000000
(.stop 479 t00886 t00197)
(.stop 479 t00887 t00197))
(.left false 218750000000000000000000000
(.stop 319 t00888 t00197)
(.stop 479 t00889 t00197)))))
(.left false 187500000000000000000000000
(.left true 83740234375000000000000000
(.left false 156250000000000000000000000
(.stop 159 t00890 t00197)
(.stop 255 t00891 t00197))
(.stop 127 t00892 t00197))
(.left true 83740234375000000000000000
(.left false 218750000000000000000000000
(.stop 319 t00893 t00197)
(.left true 67047119140625000000000000
(.stop 319 t00894 t00197)
(.stop 255 t00895 t00197)))
(.stop 255 t00896 t00197))))))
(.left true 421875000000000000000000000
(.left false 125000000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t00897 t00197)
(.stop 63 t00898 t00197))
(.left true 244140625000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t00899 t00197)
(.stop 127 t00900 t00197))
(.stop 47 t00901 t00197)))
(.stop 47 t00902 t00197)))
(.left true 125000000000000000000000000
(.left false 375000000000000000000000000
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 639 t00903 t00197)
(.left true 6591796875000000000000000
(.stop 799 t00904 t00197)
(.left false 312500000000000000000000000
(.left true 10467529296875000000000000
(.stop 639 t00905 t00197)
(.stop 639 t00906 t00197))
(.stop 999 t00907 t00197))))
(.left true 52734375000000000000000000
(.left false 312500000000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 999 t00908 t00197)
(.left false 281250000000000000000000000
(.stop 639 t00909 t00197)
(.stop 799 t00910 t00197)))
(.left true 40618896484375000000000000
(.left false 281250000000000000000000000
(.stop 639 t00911 t00197)
(.stop 799 t00912 t00197))
(.left false 281250000000000000000000000
(.stop 479 t00913 t00197)
(.stop 639 t00914 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 999 t00915 t00197)
(.stop 1399 t00916 t00197))
(.left true 40618896484375000000000000
(.left true 35327911376953125000000000
(.stop 999 t00917 t00197)
(.stop 999 t00918 t00197))
(.left false 343750000000000000000000000
(.stop 799 t00919 t00197)
(.stop 799 t00920 t00197)))))
(.left false 312500000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 281250000000000000000000000
(.stop 359 t00921 t00197)
(.stop 479 t00922 t00197))
(.stop 479 t00923 t00197))
(.left true 102996826171875000000000000
(.stop 255 t00924 t00197)
(.stop 127 t00925 t00197)))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 343750000000000000000000000
(.stop 479 t00926 t00197)
(.stop 639 t00927 t00197))
(.stop 479 t00928 t00197))
(.left true 102996826171875000000000000
(.stop 319 t00929 t00197)
(.stop 159 t00930 t00197))))))
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 639 t00931 t00197)
(.left true 6591796875000000000000000
(.stop 639 t00932 t00197)
(.stop 1199 t00933 t00197)))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 437500000000000000000000000
(.stop 999 t00934 t00197)
(.stop 799 t00935 t00197))
(.left false 437500000000000000000000000
(.stop 999 t00936 t00197)
(.stop 999 t00937 t00197)))
(.left false 437500000000000000000000000
(.left true 40618896484375000000000000
(.left true 35327911376953125000000000
(.stop 999 t00938 t00197)
(.stop 999 t00939 t00197))
(.left true 46413421630859375000000000
(.stop 999 t00940 t00197)
(.stop 799 t00941 t00197)))
(.left true 40618896484375000000000000
(.stop 999 t00942 t00197)
(.stop 999 t00943 t00197))))
(.left true 83740234375000000000000000
(.left false 437500000000000000000000000
(.left true 67047119140625000000000000
(.left true 59604644775390625000000000
(.stop 799 t00944 t00197)
(.stop 639 t00945 t00197))
(.stop 639 t00946 t00197))
(.left true 67047119140625000000000000
(.stop 999 t00947 t00197)
(.stop 639 t00948 t00197)))
(.left false 437500000000000000000000000
(.left true 102996826171875000000000000
(.stop 359 t00949 t00197)
(.stop 255 t00950 t00197))
(.left true 102996826171875000000000000
(.stop 359 t00951 t00197)
(.stop 255 t00952 t00197)))))))
(.left true 421875000000000000000000000
(.left false 375000000000000000000000000
(.left true 244140625000000000000000000
(.left false 312500000000000000000000000
(.left true 177978515625000000000000000
(.stop 95 t00953 t00197)
(.stop 63 t00954 t00197))
(.left true 177978515625000000000000000
(.stop 127 t00955 t00197)
(.stop 95 t00956 t00197)))
(.stop 63 t00957 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left false 437500000000000000000000000
(.stop 127 t00958 t00197)
(.stop 159 t00959 t00197))
(.stop 95 t00960 t00197))
(.stop 63 t00961 t00197)))
(.left false 375000000000000000000000000
(.stop 47 t00962 t00197)
(.stop 47 t00963 t00197)))))
(.left false 750000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 625000000000000000000000000
(.stop 1199 t00964 t00197)
(.stop 799 t00965 t00197))
(.left false 625000000000000000000000000
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 799 t00966 t00197)
(.stop 1199 t00967 t00197))
(.left true 40618896484375000000000000
(.left false 562500000000000000000000000
(.stop 999 t00968 t00197)
(.stop 639 t00969 t00197))
(.left false 562500000000000000000000000
(.stop 999 t00970 t00197)
(.stop 639 t00971 t00197))))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 562500000000000000000000000
(.stop 799 t00972 t00197)
(.stop 639 t00973 t00197))
(.left false 562500000000000000000000000
(.stop 479 t00974 t00197)
(.stop 479 t00975 t00197)))
(.left false 562500000000000000000000000
(.left true 102996826171875000000000000
(.stop 359 t00976 t00197)
(.stop 255 t00977 t00197))
(.stop 479 t00978 t00197))))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 799 t00979 t00197)
(.left true 40618896484375000000000000
(.stop 639 t00980 t00197)
(.stop 639 t00981 t00197)))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 639 t00982 t00197)
(.stop 479 t00983 t00197))
(.left true 102996826171875000000000000
(.stop 479 t00984 t00197)
(.stop 319 t00985 t00197))))))
(.left true 421875000000000000000000000
(.left false 625000000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 319 t00986 t00197)
(.stop 95 t00987 t00197))
(.stop 63 t00988 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 255 t00989 t00197)
(.stop 95 t00990 t00197))
(.stop 63 t00991 t00197)))
(.left false 625000000000000000000000000
(.stop 47 t00992 t00197)
(.stop 47 t00993 t00197))))
(.left false 875000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 639 t00994 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 639 t00995 t00197)
(.stop 639 t00996 t00197))
(.left true 83740234375000000000000000
(.stop 639 t00997 t00197)
(.stop 479 t00998 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t00999 t00197)
(.stop 95 t01000 t00197))
(.stop 63 t01001 t00197))
(.left true 669921875000000000000000000
(.stop 31 t01002 t00197)
(.stop 23 t01003 t00197))))
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 639 t01004 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 639 t01005 t00197)
(.stop 639 t01006 t00197))
(.left true 83740234375000000000000000
(.stop 479 t01007 t00197)
(.stop 359 t01008 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t01009 t00197)
(.stop 95 t01010 t00197))
(.stop 95 t01011 t00197))
(.left true 669921875000000000000000000
(.stop 47 t01012 t00197)
(.stop 23 t01013 t00197)))))))

theorem tree00_ok : Route.test 145 1599 67934008460063 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ solo) : Packed.Proved valid_unit valid_null
    (soloForm row h) 145 1599 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [unitRange])
  have hb : j = false := hj.resolve_right (by norm_num [nullRange])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R003
