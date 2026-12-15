import Subthree.CheckedTree
import Subthree.Sides.Part177
import Subthree.Sides.Part178
import Subthree.Sides.Part179
import Subthree.Sides.Part180
import Subthree.Sides.Part181
import Subthree.Sides.Part182
import Subthree.Sides.Part183
import Subthree.Sides.Part184
import Subthree.Sides.Part185
import Subthree.Sides.Part186
import Subthree.Sides.Part187
import Subthree.Sides.Part188

/-! All 3525 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R030
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,14,5,0,87747872,61747081101758⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨280,92,0,0⟩
def gy : Grid := ⟨100,92,0,0⟩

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

def t13832 : Card gx false := ⟨Group177.side13832,Group177.side13832_sound⟩
def t13833 : Card gy true := ⟨Group177.side13833,Group177.side13833_sound⟩
def t13834 : Card gx false := ⟨Group177.side13834,Group177.side13834_sound⟩
def t13835 : Card gy true := ⟨Group178.side13835,Group178.side13835_sound⟩
def t13836 : Card gy true := ⟨Group178.side13836,Group178.side13836_sound⟩
def t13837 : Card gy true := ⟨Group178.side13837,Group178.side13837_sound⟩
def t13838 : Card gy true := ⟨Group178.side13838,Group178.side13838_sound⟩
def t13839 : Card gx false := ⟨Group178.side13839,Group178.side13839_sound⟩
def t13840 : Card gx false := ⟨Group178.side13840,Group178.side13840_sound⟩
def t13841 : Card gx false := ⟨Group178.side13841,Group178.side13841_sound⟩
def t13842 : Card gx false := ⟨Group178.side13842,Group178.side13842_sound⟩
def t13843 : Card gx false := ⟨Group178.side13843,Group178.side13843_sound⟩
def t13844 : Card gy true := ⟨Group178.side13844,Group178.side13844_sound⟩
def t13845 : Card gy true := ⟨Group178.side13845,Group178.side13845_sound⟩
def t13846 : Card gy true := ⟨Group178.side13846,Group178.side13846_sound⟩
def t13847 : Card gy true := ⟨Group178.side13847,Group178.side13847_sound⟩
def t13848 : Card gy true := ⟨Group178.side13848,Group178.side13848_sound⟩
def t13849 : Card gy true := ⟨Group178.side13849,Group178.side13849_sound⟩
def t13850 : Card gy true := ⟨Group178.side13850,Group178.side13850_sound⟩
def t13851 : Card gy true := ⟨Group178.side13851,Group178.side13851_sound⟩
def t13852 : Card gy true := ⟨Group178.side13852,Group178.side13852_sound⟩
def t13853 : Card gx false := ⟨Group178.side13853,Group178.side13853_sound⟩
def t13854 : Card gy true := ⟨Group178.side13854,Group178.side13854_sound⟩
def t13855 : Card gx false := ⟨Group178.side13855,Group178.side13855_sound⟩
def t13856 : Card gy true := ⟨Group178.side13856,Group178.side13856_sound⟩
def t13857 : Card gy true := ⟨Group178.side13857,Group178.side13857_sound⟩
def t13858 : Card gy true := ⟨Group178.side13858,Group178.side13858_sound⟩
def t13859 : Card gy true := ⟨Group178.side13859,Group178.side13859_sound⟩
def t13860 : Card gy true := ⟨Group178.side13860,Group178.side13860_sound⟩
def t13861 : Card gy true := ⟨Group178.side13861,Group178.side13861_sound⟩
def t13862 : Card gy true := ⟨Group178.side13862,Group178.side13862_sound⟩
def t13863 : Card gy true := ⟨Group178.side13863,Group178.side13863_sound⟩
def t13864 : Card gy true := ⟨Group178.side13864,Group178.side13864_sound⟩
def t13865 : Card gy true := ⟨Group178.side13865,Group178.side13865_sound⟩
def t13866 : Card gy true := ⟨Group178.side13866,Group178.side13866_sound⟩
def t13867 : Card gx false := ⟨Group178.side13867,Group178.side13867_sound⟩
def t13868 : Card gx false := ⟨Group178.side13868,Group178.side13868_sound⟩
def t13869 : Card gy true := ⟨Group178.side13869,Group178.side13869_sound⟩
def t13870 : Card gy true := ⟨Group178.side13870,Group178.side13870_sound⟩
def t13871 : Card gy true := ⟨Group178.side13871,Group178.side13871_sound⟩
def t13872 : Card gy true := ⟨Group178.side13872,Group178.side13872_sound⟩
def t13873 : Card gx false := ⟨Group178.side13873,Group178.side13873_sound⟩
def t13874 : Card gx false := ⟨Group178.side13874,Group178.side13874_sound⟩
def t13875 : Card gx false := ⟨Group178.side13875,Group178.side13875_sound⟩
def t13876 : Card gx false := ⟨Group178.side13876,Group178.side13876_sound⟩
def t13877 : Card gy true := ⟨Group178.side13877,Group178.side13877_sound⟩
def t13878 : Card gy true := ⟨Group178.side13878,Group178.side13878_sound⟩
def t13879 : Card gy true := ⟨Group178.side13879,Group178.side13879_sound⟩
def t13880 : Card gy true := ⟨Group178.side13880,Group178.side13880_sound⟩
def t13881 : Card gy true := ⟨Group178.side13881,Group178.side13881_sound⟩
def t13882 : Card gy true := ⟨Group178.side13882,Group178.side13882_sound⟩
def t13883 : Card gy true := ⟨Group178.side13883,Group178.side13883_sound⟩
def t13884 : Card gx false := ⟨Group178.side13884,Group178.side13884_sound⟩
def t13885 : Card gx false := ⟨Group178.side13885,Group178.side13885_sound⟩
def t13886 : Card gx false := ⟨Group178.side13886,Group178.side13886_sound⟩
def t13887 : Card gx false := ⟨Group178.side13887,Group178.side13887_sound⟩
def t13888 : Card gy true := ⟨Group178.side13888,Group178.side13888_sound⟩
def t13889 : Card gy true := ⟨Group178.side13889,Group178.side13889_sound⟩
def t13890 : Card gy true := ⟨Group178.side13890,Group178.side13890_sound⟩
def t13891 : Card gy true := ⟨Group179.side13891,Group179.side13891_sound⟩
def t13892 : Card gx false := ⟨Group179.side13892,Group179.side13892_sound⟩
def t13893 : Card gx false := ⟨Group179.side13893,Group179.side13893_sound⟩
def t13894 : Card gx false := ⟨Group179.side13894,Group179.side13894_sound⟩
def t13895 : Card gx false := ⟨Group179.side13895,Group179.side13895_sound⟩
def t13896 : Card gx false := ⟨Group179.side13896,Group179.side13896_sound⟩
def t13897 : Card gx false := ⟨Group179.side13897,Group179.side13897_sound⟩
def t13898 : Card gy true := ⟨Group179.side13898,Group179.side13898_sound⟩
def t13899 : Card gx false := ⟨Group179.side13899,Group179.side13899_sound⟩
def t13900 : Card gx false := ⟨Group179.side13900,Group179.side13900_sound⟩
def t13901 : Card gx false := ⟨Group179.side13901,Group179.side13901_sound⟩
def t13902 : Card gx false := ⟨Group179.side13902,Group179.side13902_sound⟩
def t13903 : Card gx false := ⟨Group179.side13903,Group179.side13903_sound⟩
def t13904 : Card gx false := ⟨Group179.side13904,Group179.side13904_sound⟩
def t13905 : Card gx false := ⟨Group179.side13905,Group179.side13905_sound⟩
def t13906 : Card gx false := ⟨Group179.side13906,Group179.side13906_sound⟩
def t13907 : Card gx false := ⟨Group179.side13907,Group179.side13907_sound⟩
def t13908 : Card gx false := ⟨Group179.side13908,Group179.side13908_sound⟩
def t13909 : Card gx false := ⟨Group179.side13909,Group179.side13909_sound⟩
def t13910 : Card gx false := ⟨Group179.side13910,Group179.side13910_sound⟩
def t13911 : Card gx false := ⟨Group179.side13911,Group179.side13911_sound⟩
def t13912 : Card gx false := ⟨Group179.side13912,Group179.side13912_sound⟩
def t13913 : Card gy true := ⟨Group179.side13913,Group179.side13913_sound⟩
def t13914 : Card gx false := ⟨Group179.side13914,Group179.side13914_sound⟩
def t13915 : Card gx false := ⟨Group179.side13915,Group179.side13915_sound⟩
def t13916 : Card gx false := ⟨Group179.side13916,Group179.side13916_sound⟩
def t13917 : Card gx false := ⟨Group179.side13917,Group179.side13917_sound⟩
def t13918 : Card gx false := ⟨Group179.side13918,Group179.side13918_sound⟩
def t13919 : Card gx false := ⟨Group179.side13919,Group179.side13919_sound⟩
def t13920 : Card gx false := ⟨Group179.side13920,Group179.side13920_sound⟩
def t13921 : Card gx false := ⟨Group179.side13921,Group179.side13921_sound⟩
def t13922 : Card gx false := ⟨Group179.side13922,Group179.side13922_sound⟩
def t13923 : Card gx false := ⟨Group179.side13923,Group179.side13923_sound⟩
def t13924 : Card gx false := ⟨Group179.side13924,Group179.side13924_sound⟩
def t13925 : Card gx false := ⟨Group179.side13925,Group179.side13925_sound⟩
def t13926 : Card gx false := ⟨Group179.side13926,Group179.side13926_sound⟩
def t13927 : Card gy true := ⟨Group179.side13927,Group179.side13927_sound⟩
def t13928 : Card gy true := ⟨Group179.side13928,Group179.side13928_sound⟩
def t13929 : Card gx false := ⟨Group179.side13929,Group179.side13929_sound⟩
def t13930 : Card gx false := ⟨Group179.side13930,Group179.side13930_sound⟩
def t13931 : Card gx false := ⟨Group179.side13931,Group179.side13931_sound⟩
def t13932 : Card gx false := ⟨Group179.side13932,Group179.side13932_sound⟩
def t13933 : Card gx false := ⟨Group179.side13933,Group179.side13933_sound⟩
def t13934 : Card gx false := ⟨Group179.side13934,Group179.side13934_sound⟩
def t13935 : Card gx false := ⟨Group179.side13935,Group179.side13935_sound⟩
def t13936 : Card gx false := ⟨Group179.side13936,Group179.side13936_sound⟩
def t13937 : Card gx false := ⟨Group179.side13937,Group179.side13937_sound⟩
def t13938 : Card gx false := ⟨Group179.side13938,Group179.side13938_sound⟩
def t13939 : Card gx false := ⟨Group179.side13939,Group179.side13939_sound⟩
def t13940 : Card gx false := ⟨Group179.side13940,Group179.side13940_sound⟩
def t13941 : Card gx false := ⟨Group179.side13941,Group179.side13941_sound⟩
def t13942 : Card gx false := ⟨Group179.side13942,Group179.side13942_sound⟩
def t13943 : Card gx false := ⟨Group179.side13943,Group179.side13943_sound⟩
def t13944 : Card gx false := ⟨Group179.side13944,Group179.side13944_sound⟩
def t13945 : Card gx false := ⟨Group179.side13945,Group179.side13945_sound⟩
def t13946 : Card gx false := ⟨Group179.side13946,Group179.side13946_sound⟩
def t13947 : Card gx false := ⟨Group179.side13947,Group179.side13947_sound⟩
def t13948 : Card gx false := ⟨Group179.side13948,Group179.side13948_sound⟩
def t13949 : Card gx false := ⟨Group179.side13949,Group179.side13949_sound⟩
def t13950 : Card gx false := ⟨Group179.side13950,Group179.side13950_sound⟩
def t13951 : Card gx false := ⟨Group179.side13951,Group179.side13951_sound⟩
def t13952 : Card gx false := ⟨Group179.side13952,Group179.side13952_sound⟩
def t13953 : Card gx false := ⟨Group179.side13953,Group179.side13953_sound⟩
def t13954 : Card gx false := ⟨Group179.side13954,Group179.side13954_sound⟩
def t13955 : Card gx false := ⟨Group179.side13955,Group179.side13955_sound⟩
def t13956 : Card gx false := ⟨Group179.side13956,Group179.side13956_sound⟩
def t13957 : Card gx false := ⟨Group179.side13957,Group179.side13957_sound⟩
def t13958 : Card gx false := ⟨Group179.side13958,Group179.side13958_sound⟩
def t13959 : Card gx false := ⟨Group179.side13959,Group179.side13959_sound⟩
def t13960 : Card gx false := ⟨Group179.side13960,Group179.side13960_sound⟩
def t13961 : Card gx false := ⟨Group179.side13961,Group179.side13961_sound⟩
def t13962 : Card gx false := ⟨Group179.side13962,Group179.side13962_sound⟩
def t13963 : Card gx false := ⟨Group179.side13963,Group179.side13963_sound⟩
def t13964 : Card gx false := ⟨Group179.side13964,Group179.side13964_sound⟩
def t13965 : Card gx false := ⟨Group179.side13965,Group179.side13965_sound⟩
def t13966 : Card gx false := ⟨Group179.side13966,Group179.side13966_sound⟩
def t13967 : Card gx false := ⟨Group179.side13967,Group179.side13967_sound⟩
def t13968 : Card gx false := ⟨Group179.side13968,Group179.side13968_sound⟩
def t13969 : Card gx false := ⟨Group179.side13969,Group179.side13969_sound⟩
def t13970 : Card gy true := ⟨Group179.side13970,Group179.side13970_sound⟩
def t13971 : Card gy true := ⟨Group179.side13971,Group179.side13971_sound⟩
def t13972 : Card gx false := ⟨Group179.side13972,Group179.side13972_sound⟩
def t13973 : Card gx false := ⟨Group179.side13973,Group179.side13973_sound⟩
def t13974 : Card gx false := ⟨Group179.side13974,Group179.side13974_sound⟩
def t13975 : Card gx false := ⟨Group179.side13975,Group179.side13975_sound⟩
def t13976 : Card gx false := ⟨Group179.side13976,Group179.side13976_sound⟩
def t13977 : Card gx false := ⟨Group179.side13977,Group179.side13977_sound⟩
def t13978 : Card gx false := ⟨Group179.side13978,Group179.side13978_sound⟩
def t13979 : Card gx false := ⟨Group179.side13979,Group179.side13979_sound⟩
def t13980 : Card gx false := ⟨Group179.side13980,Group179.side13980_sound⟩
def t13981 : Card gx false := ⟨Group179.side13981,Group179.side13981_sound⟩
def t13982 : Card gx false := ⟨Group179.side13982,Group179.side13982_sound⟩
def t13983 : Card gx false := ⟨Group179.side13983,Group179.side13983_sound⟩
def t13984 : Card gx false := ⟨Group179.side13984,Group179.side13984_sound⟩
def t13985 : Card gx false := ⟨Group179.side13985,Group179.side13985_sound⟩
def t13986 : Card gx false := ⟨Group179.side13986,Group179.side13986_sound⟩
def t13987 : Card gx false := ⟨Group179.side13987,Group179.side13987_sound⟩
def t13988 : Card gx false := ⟨Group179.side13988,Group179.side13988_sound⟩
def t13989 : Card gx false := ⟨Group179.side13989,Group179.side13989_sound⟩
def t13990 : Card gx false := ⟨Group179.side13990,Group179.side13990_sound⟩
def t13991 : Card gx false := ⟨Group179.side13991,Group179.side13991_sound⟩
def t13992 : Card gx false := ⟨Group179.side13992,Group179.side13992_sound⟩
def t13993 : Card gx false := ⟨Group180.side13993,Group180.side13993_sound⟩
def t13994 : Card gx false := ⟨Group180.side13994,Group180.side13994_sound⟩
def t13995 : Card gx false := ⟨Group180.side13995,Group180.side13995_sound⟩
def t13996 : Card gx false := ⟨Group180.side13996,Group180.side13996_sound⟩
def t13997 : Card gx false := ⟨Group180.side13997,Group180.side13997_sound⟩
def t13998 : Card gx false := ⟨Group180.side13998,Group180.side13998_sound⟩
def t13999 : Card gx false := ⟨Group180.side13999,Group180.side13999_sound⟩
def t14000 : Card gx false := ⟨Group180.side14000,Group180.side14000_sound⟩
def t14001 : Card gx false := ⟨Group180.side14001,Group180.side14001_sound⟩
def t14002 : Card gx false := ⟨Group180.side14002,Group180.side14002_sound⟩
def t14003 : Card gx false := ⟨Group180.side14003,Group180.side14003_sound⟩
def t14004 : Card gx false := ⟨Group180.side14004,Group180.side14004_sound⟩
def t14005 : Card gx false := ⟨Group180.side14005,Group180.side14005_sound⟩
def t14006 : Card gx false := ⟨Group180.side14006,Group180.side14006_sound⟩
def t14007 : Card gx false := ⟨Group180.side14007,Group180.side14007_sound⟩
def t14008 : Card gx false := ⟨Group180.side14008,Group180.side14008_sound⟩
def t14009 : Card gx false := ⟨Group180.side14009,Group180.side14009_sound⟩
def t14010 : Card gx false := ⟨Group180.side14010,Group180.side14010_sound⟩
def t14011 : Card gx false := ⟨Group180.side14011,Group180.side14011_sound⟩
def t14012 : Card gx false := ⟨Group180.side14012,Group180.side14012_sound⟩
def t14013 : Card gx false := ⟨Group180.side14013,Group180.side14013_sound⟩
def t14014 : Card gx false := ⟨Group180.side14014,Group180.side14014_sound⟩
def t14015 : Card gx false := ⟨Group180.side14015,Group180.side14015_sound⟩
def t14016 : Card gx false := ⟨Group180.side14016,Group180.side14016_sound⟩
def t14017 : Card gx false := ⟨Group180.side14017,Group180.side14017_sound⟩
def t14018 : Card gx false := ⟨Group180.side14018,Group180.side14018_sound⟩
def t14019 : Card gx false := ⟨Group180.side14019,Group180.side14019_sound⟩
def t14020 : Card gx false := ⟨Group180.side14020,Group180.side14020_sound⟩
def t14021 : Card gy true := ⟨Group180.side14021,Group180.side14021_sound⟩
def t14022 : Card gx false := ⟨Group180.side14022,Group180.side14022_sound⟩
def t14023 : Card gy true := ⟨Group180.side14023,Group180.side14023_sound⟩
def t14024 : Card gx false := ⟨Group180.side14024,Group180.side14024_sound⟩
def t14025 : Card gx false := ⟨Group180.side14025,Group180.side14025_sound⟩
def t14026 : Card gx false := ⟨Group180.side14026,Group180.side14026_sound⟩
def t14027 : Card gx false := ⟨Group180.side14027,Group180.side14027_sound⟩
def t14028 : Card gx false := ⟨Group180.side14028,Group180.side14028_sound⟩
def t14029 : Card gx false := ⟨Group180.side14029,Group180.side14029_sound⟩
def t14030 : Card gx false := ⟨Group180.side14030,Group180.side14030_sound⟩
def t14031 : Card gy true := ⟨Group180.side14031,Group180.side14031_sound⟩
def t14032 : Card gy true := ⟨Group180.side14032,Group180.side14032_sound⟩
def t14033 : Card gx false := ⟨Group180.side14033,Group180.side14033_sound⟩
def t14034 : Card gx false := ⟨Group180.side14034,Group180.side14034_sound⟩
def t14035 : Card gx false := ⟨Group180.side14035,Group180.side14035_sound⟩
def t14036 : Card gx false := ⟨Group180.side14036,Group180.side14036_sound⟩
def t14037 : Card gx false := ⟨Group180.side14037,Group180.side14037_sound⟩
def t14038 : Card gx false := ⟨Group180.side14038,Group180.side14038_sound⟩
def t14039 : Card gx false := ⟨Group180.side14039,Group180.side14039_sound⟩
def t14040 : Card gy true := ⟨Group180.side14040,Group180.side14040_sound⟩
def t14041 : Card gy true := ⟨Group180.side14041,Group180.side14041_sound⟩
def t14042 : Card gy true := ⟨Group180.side14042,Group180.side14042_sound⟩
def t14043 : Card gy true := ⟨Group180.side14043,Group180.side14043_sound⟩
def t14044 : Card gx false := ⟨Group180.side14044,Group180.side14044_sound⟩
def t14045 : Card gx false := ⟨Group180.side14045,Group180.side14045_sound⟩
def t14046 : Card gx false := ⟨Group180.side14046,Group180.side14046_sound⟩
def t14047 : Card gx false := ⟨Group180.side14047,Group180.side14047_sound⟩
def t14048 : Card gx false := ⟨Group180.side14048,Group180.side14048_sound⟩
def t14049 : Card gx false := ⟨Group180.side14049,Group180.side14049_sound⟩
def t14050 : Card gx false := ⟨Group180.side14050,Group180.side14050_sound⟩
def t14051 : Card gx false := ⟨Group181.side14051,Group181.side14051_sound⟩
def t14052 : Card gy true := ⟨Group181.side14052,Group181.side14052_sound⟩
def t14053 : Card gy true := ⟨Group181.side14053,Group181.side14053_sound⟩
def t14054 : Card gx false := ⟨Group181.side14054,Group181.side14054_sound⟩
def t14055 : Card gx false := ⟨Group181.side14055,Group181.side14055_sound⟩
def t14056 : Card gx false := ⟨Group181.side14056,Group181.side14056_sound⟩
def t14057 : Card gx false := ⟨Group181.side14057,Group181.side14057_sound⟩
def t14058 : Card gx false := ⟨Group181.side14058,Group181.side14058_sound⟩
def t14059 : Card gx false := ⟨Group181.side14059,Group181.side14059_sound⟩
def t14060 : Card gx false := ⟨Group181.side14060,Group181.side14060_sound⟩
def t14061 : Card gx false := ⟨Group181.side14061,Group181.side14061_sound⟩
def t14062 : Card gy true := ⟨Group181.side14062,Group181.side14062_sound⟩
def t14063 : Card gy true := ⟨Group181.side14063,Group181.side14063_sound⟩
def t14064 : Card gx false := ⟨Group181.side14064,Group181.side14064_sound⟩
def t14065 : Card gx false := ⟨Group181.side14065,Group181.side14065_sound⟩
def t14066 : Card gx false := ⟨Group181.side14066,Group181.side14066_sound⟩
def t14067 : Card gx false := ⟨Group181.side14067,Group181.side14067_sound⟩
def t14068 : Card gx false := ⟨Group181.side14068,Group181.side14068_sound⟩
def t14069 : Card gx false := ⟨Group181.side14069,Group181.side14069_sound⟩
def t14070 : Card gx false := ⟨Group181.side14070,Group181.side14070_sound⟩
def t14071 : Card gx false := ⟨Group181.side14071,Group181.side14071_sound⟩
def t14072 : Card gx false := ⟨Group181.side14072,Group181.side14072_sound⟩
def t14073 : Card gx false := ⟨Group181.side14073,Group181.side14073_sound⟩
def t14074 : Card gx false := ⟨Group181.side14074,Group181.side14074_sound⟩
def t14075 : Card gx false := ⟨Group181.side14075,Group181.side14075_sound⟩
def t14076 : Card gx false := ⟨Group181.side14076,Group181.side14076_sound⟩
def t14077 : Card gx false := ⟨Group181.side14077,Group181.side14077_sound⟩
def t14078 : Card gx false := ⟨Group181.side14078,Group181.side14078_sound⟩
def t14079 : Card gx false := ⟨Group181.side14079,Group181.side14079_sound⟩
def t14080 : Card gx false := ⟨Group181.side14080,Group181.side14080_sound⟩
def t14081 : Card gx false := ⟨Group181.side14081,Group181.side14081_sound⟩
def t14082 : Card gx false := ⟨Group181.side14082,Group181.side14082_sound⟩
def t14083 : Card gx false := ⟨Group181.side14083,Group181.side14083_sound⟩
def t14084 : Card gx false := ⟨Group181.side14084,Group181.side14084_sound⟩
def t14085 : Card gx false := ⟨Group181.side14085,Group181.side14085_sound⟩
def t14086 : Card gx false := ⟨Group181.side14086,Group181.side14086_sound⟩
def t14087 : Card gx false := ⟨Group181.side14087,Group181.side14087_sound⟩
def t14088 : Card gx false := ⟨Group181.side14088,Group181.side14088_sound⟩
def t14089 : Card gx false := ⟨Group181.side14089,Group181.side14089_sound⟩
def t14090 : Card gx false := ⟨Group181.side14090,Group181.side14090_sound⟩
def t14091 : Card gx false := ⟨Group181.side14091,Group181.side14091_sound⟩
def t14092 : Card gx false := ⟨Group181.side14092,Group181.side14092_sound⟩
def t14093 : Card gx false := ⟨Group181.side14093,Group181.side14093_sound⟩
def t14094 : Card gx false := ⟨Group181.side14094,Group181.side14094_sound⟩
def t14095 : Card gx false := ⟨Group181.side14095,Group181.side14095_sound⟩
def t14096 : Card gx false := ⟨Group181.side14096,Group181.side14096_sound⟩
def t14097 : Card gx false := ⟨Group181.side14097,Group181.side14097_sound⟩
def t14098 : Card gx false := ⟨Group181.side14098,Group181.side14098_sound⟩
def t14099 : Card gx false := ⟨Group181.side14099,Group181.side14099_sound⟩
def t14100 : Card gx false := ⟨Group181.side14100,Group181.side14100_sound⟩
def t14101 : Card gx false := ⟨Group181.side14101,Group181.side14101_sound⟩
def t14102 : Card gx false := ⟨Group181.side14102,Group181.side14102_sound⟩
def t14103 : Card gx false := ⟨Group181.side14103,Group181.side14103_sound⟩
def t14104 : Card gx false := ⟨Group181.side14104,Group181.side14104_sound⟩
def t14105 : Card gx false := ⟨Group181.side14105,Group181.side14105_sound⟩
def t14106 : Card gx false := ⟨Group181.side14106,Group181.side14106_sound⟩
def t14107 : Card gx false := ⟨Group181.side14107,Group181.side14107_sound⟩
def t14108 : Card gx false := ⟨Group181.side14108,Group181.side14108_sound⟩
def t14109 : Card gx false := ⟨Group181.side14109,Group181.side14109_sound⟩
def t14110 : Card gx false := ⟨Group181.side14110,Group181.side14110_sound⟩
def t14111 : Card gx false := ⟨Group181.side14111,Group181.side14111_sound⟩
def t14112 : Card gx false := ⟨Group181.side14112,Group181.side14112_sound⟩
def t14113 : Card gx false := ⟨Group181.side14113,Group181.side14113_sound⟩
def t14114 : Card gy true := ⟨Group181.side14114,Group181.side14114_sound⟩
def t14115 : Card gy true := ⟨Group181.side14115,Group181.side14115_sound⟩
def t14116 : Card gx false := ⟨Group181.side14116,Group181.side14116_sound⟩
def t14117 : Card gx false := ⟨Group181.side14117,Group181.side14117_sound⟩
def t14118 : Card gx false := ⟨Group181.side14118,Group181.side14118_sound⟩
def t14119 : Card gx false := ⟨Group181.side14119,Group181.side14119_sound⟩
def t14120 : Card gx false := ⟨Group181.side14120,Group181.side14120_sound⟩
def t14121 : Card gy true := ⟨Group181.side14121,Group181.side14121_sound⟩
def t14122 : Card gx false := ⟨Group181.side14122,Group181.side14122_sound⟩
def t14123 : Card gx false := ⟨Group181.side14123,Group181.side14123_sound⟩
def t14124 : Card gx false := ⟨Group181.side14124,Group181.side14124_sound⟩
def t14125 : Card gx false := ⟨Group181.side14125,Group181.side14125_sound⟩
def t14126 : Card gx false := ⟨Group181.side14126,Group181.side14126_sound⟩
def t14127 : Card gx false := ⟨Group181.side14127,Group181.side14127_sound⟩
def t14128 : Card gx false := ⟨Group181.side14128,Group181.side14128_sound⟩
def t14129 : Card gx false := ⟨Group181.side14129,Group181.side14129_sound⟩
def t14130 : Card gx false := ⟨Group181.side14130,Group181.side14130_sound⟩
def t14131 : Card gx false := ⟨Group181.side14131,Group181.side14131_sound⟩
def t14132 : Card gy true := ⟨Group181.side14132,Group181.side14132_sound⟩
def t14133 : Card gx false := ⟨Group181.side14133,Group181.side14133_sound⟩
def t14134 : Card gx false := ⟨Group181.side14134,Group181.side14134_sound⟩
def t14135 : Card gx false := ⟨Group181.side14135,Group181.side14135_sound⟩
def t14136 : Card gx false := ⟨Group181.side14136,Group181.side14136_sound⟩
def t14137 : Card gx false := ⟨Group181.side14137,Group181.side14137_sound⟩
def t14138 : Card gx false := ⟨Group181.side14138,Group181.side14138_sound⟩
def t14139 : Card gx false := ⟨Group181.side14139,Group181.side14139_sound⟩
def t14140 : Card gx false := ⟨Group181.side14140,Group181.side14140_sound⟩
def t14141 : Card gx false := ⟨Group181.side14141,Group181.side14141_sound⟩
def t14142 : Card gx false := ⟨Group181.side14142,Group181.side14142_sound⟩
def t14143 : Card gx false := ⟨Group181.side14143,Group181.side14143_sound⟩
def t14144 : Card gy true := ⟨Group181.side14144,Group181.side14144_sound⟩
def t14145 : Card gy true := ⟨Group182.side14145,Group182.side14145_sound⟩
def t14146 : Card gx false := ⟨Group182.side14146,Group182.side14146_sound⟩
def t14147 : Card gx false := ⟨Group182.side14147,Group182.side14147_sound⟩
def t14148 : Card gx false := ⟨Group182.side14148,Group182.side14148_sound⟩
def t14149 : Card gx false := ⟨Group182.side14149,Group182.side14149_sound⟩
def t14150 : Card gy true := ⟨Group182.side14150,Group182.side14150_sound⟩
def t14151 : Card gy true := ⟨Group182.side14151,Group182.side14151_sound⟩
def t14152 : Card gx false := ⟨Group182.side14152,Group182.side14152_sound⟩
def t14153 : Card gx false := ⟨Group182.side14153,Group182.side14153_sound⟩
def t14154 : Card gy true := ⟨Group182.side14154,Group182.side14154_sound⟩
def t14155 : Card gx false := ⟨Group182.side14155,Group182.side14155_sound⟩
def t14156 : Card gx false := ⟨Group182.side14156,Group182.side14156_sound⟩
def t14157 : Card gx false := ⟨Group182.side14157,Group182.side14157_sound⟩
def t14158 : Card gx false := ⟨Group182.side14158,Group182.side14158_sound⟩
def t14159 : Card gx false := ⟨Group182.side14159,Group182.side14159_sound⟩
def t14160 : Card gx false := ⟨Group182.side14160,Group182.side14160_sound⟩
def t14161 : Card gx false := ⟨Group182.side14161,Group182.side14161_sound⟩
def t14162 : Card gx false := ⟨Group182.side14162,Group182.side14162_sound⟩
def t14163 : Card gx false := ⟨Group182.side14163,Group182.side14163_sound⟩
def t14164 : Card gx false := ⟨Group182.side14164,Group182.side14164_sound⟩
def t14165 : Card gy true := ⟨Group182.side14165,Group182.side14165_sound⟩
def t14166 : Card gx false := ⟨Group182.side14166,Group182.side14166_sound⟩
def t14167 : Card gx false := ⟨Group182.side14167,Group182.side14167_sound⟩
def t14168 : Card gx false := ⟨Group182.side14168,Group182.side14168_sound⟩
def t14169 : Card gy true := ⟨Group182.side14169,Group182.side14169_sound⟩
def t14170 : Card gy true := ⟨Group182.side14170,Group182.side14170_sound⟩
def t14171 : Card gy true := ⟨Group182.side14171,Group182.side14171_sound⟩
def t14172 : Card gx false := ⟨Group182.side14172,Group182.side14172_sound⟩
def t14173 : Card gx false := ⟨Group182.side14173,Group182.side14173_sound⟩
def t14174 : Card gx false := ⟨Group182.side14174,Group182.side14174_sound⟩
def t14175 : Card gx false := ⟨Group182.side14175,Group182.side14175_sound⟩
def t14176 : Card gx false := ⟨Group182.side14176,Group182.side14176_sound⟩
def t14177 : Card gx false := ⟨Group182.side14177,Group182.side14177_sound⟩
def t14178 : Card gx false := ⟨Group182.side14178,Group182.side14178_sound⟩
def t14179 : Card gx false := ⟨Group182.side14179,Group182.side14179_sound⟩
def t14180 : Card gy true := ⟨Group182.side14180,Group182.side14180_sound⟩
def t14181 : Card gy true := ⟨Group182.side14181,Group182.side14181_sound⟩
def t14182 : Card gx false := ⟨Group182.side14182,Group182.side14182_sound⟩
def t14183 : Card gx false := ⟨Group182.side14183,Group182.side14183_sound⟩
def t14184 : Card gx false := ⟨Group182.side14184,Group182.side14184_sound⟩
def t14185 : Card gx false := ⟨Group182.side14185,Group182.side14185_sound⟩
def t14186 : Card gy true := ⟨Group182.side14186,Group182.side14186_sound⟩
def t14187 : Card gy true := ⟨Group182.side14187,Group182.side14187_sound⟩
def t14188 : Card gx false := ⟨Group182.side14188,Group182.side14188_sound⟩
def t14189 : Card gx false := ⟨Group182.side14189,Group182.side14189_sound⟩
def t14190 : Card gy true := ⟨Group182.side14190,Group182.side14190_sound⟩
def t14191 : Card gy true := ⟨Group182.side14191,Group182.side14191_sound⟩
def t14192 : Card gx false := ⟨Group182.side14192,Group182.side14192_sound⟩
def t14193 : Card gx false := ⟨Group182.side14193,Group182.side14193_sound⟩
def t14194 : Card gx false := ⟨Group182.side14194,Group182.side14194_sound⟩
def t14195 : Card gx false := ⟨Group182.side14195,Group182.side14195_sound⟩
def t14196 : Card gx false := ⟨Group182.side14196,Group182.side14196_sound⟩
def t14197 : Card gx false := ⟨Group182.side14197,Group182.side14197_sound⟩
def t14198 : Card gx false := ⟨Group182.side14198,Group182.side14198_sound⟩
def t14199 : Card gx false := ⟨Group182.side14199,Group182.side14199_sound⟩
def t14200 : Card gy true := ⟨Group182.side14200,Group182.side14200_sound⟩
def t14201 : Card gx false := ⟨Group182.side14201,Group182.side14201_sound⟩
def t14202 : Card gx false := ⟨Group182.side14202,Group182.side14202_sound⟩
def t14203 : Card gx false := ⟨Group182.side14203,Group182.side14203_sound⟩
def t14204 : Card gx false := ⟨Group182.side14204,Group182.side14204_sound⟩
def t14205 : Card gx false := ⟨Group182.side14205,Group182.side14205_sound⟩
def t14206 : Card gx false := ⟨Group182.side14206,Group182.side14206_sound⟩
def t14207 : Card gx false := ⟨Group182.side14207,Group182.side14207_sound⟩
def t14208 : Card gx false := ⟨Group182.side14208,Group182.side14208_sound⟩
def t14209 : Card gx false := ⟨Group182.side14209,Group182.side14209_sound⟩
def t14210 : Card gx false := ⟨Group182.side14210,Group182.side14210_sound⟩
def t14211 : Card gx false := ⟨Group182.side14211,Group182.side14211_sound⟩
def t14212 : Card gx false := ⟨Group182.side14212,Group182.side14212_sound⟩
def t14213 : Card gy true := ⟨Group182.side14213,Group182.side14213_sound⟩
def t14214 : Card gx false := ⟨Group182.side14214,Group182.side14214_sound⟩
def t14215 : Card gx false := ⟨Group182.side14215,Group182.side14215_sound⟩
def t14216 : Card gx false := ⟨Group182.side14216,Group182.side14216_sound⟩
def t14217 : Card gx false := ⟨Group182.side14217,Group182.side14217_sound⟩
def t14218 : Card gx false := ⟨Group182.side14218,Group182.side14218_sound⟩
def t14219 : Card gx false := ⟨Group182.side14219,Group182.side14219_sound⟩
def t14220 : Card gx false := ⟨Group182.side14220,Group182.side14220_sound⟩
def t14221 : Card gx false := ⟨Group182.side14221,Group182.side14221_sound⟩
def t14222 : Card gx false := ⟨Group182.side14222,Group182.side14222_sound⟩
def t14223 : Card gx false := ⟨Group182.side14223,Group182.side14223_sound⟩
def t14224 : Card gx false := ⟨Group182.side14224,Group182.side14224_sound⟩
def t14225 : Card gx false := ⟨Group182.side14225,Group182.side14225_sound⟩
def t14226 : Card gy true := ⟨Group182.side14226,Group182.side14226_sound⟩
def t14227 : Card gx false := ⟨Group182.side14227,Group182.side14227_sound⟩
def t14228 : Card gx false := ⟨Group183.side14228,Group183.side14228_sound⟩
def t14229 : Card gx false := ⟨Group183.side14229,Group183.side14229_sound⟩
def t14230 : Card gx false := ⟨Group183.side14230,Group183.side14230_sound⟩
def t14231 : Card gx false := ⟨Group183.side14231,Group183.side14231_sound⟩
def t14232 : Card gx false := ⟨Group183.side14232,Group183.side14232_sound⟩
def t14233 : Card gx false := ⟨Group183.side14233,Group183.side14233_sound⟩
def t14234 : Card gx false := ⟨Group183.side14234,Group183.side14234_sound⟩
def t14235 : Card gx false := ⟨Group183.side14235,Group183.side14235_sound⟩
def t14236 : Card gx false := ⟨Group183.side14236,Group183.side14236_sound⟩
def t14237 : Card gx false := ⟨Group183.side14237,Group183.side14237_sound⟩
def t14238 : Card gx false := ⟨Group183.side14238,Group183.side14238_sound⟩
def t14239 : Card gx false := ⟨Group183.side14239,Group183.side14239_sound⟩
def t14240 : Card gx false := ⟨Group183.side14240,Group183.side14240_sound⟩
def t14241 : Card gx false := ⟨Group183.side14241,Group183.side14241_sound⟩
def t14242 : Card gx false := ⟨Group183.side14242,Group183.side14242_sound⟩
def t14243 : Card gx false := ⟨Group183.side14243,Group183.side14243_sound⟩
def t14244 : Card gx false := ⟨Group183.side14244,Group183.side14244_sound⟩
def t14245 : Card gx false := ⟨Group183.side14245,Group183.side14245_sound⟩
def t14246 : Card gx false := ⟨Group183.side14246,Group183.side14246_sound⟩
def t14247 : Card gx false := ⟨Group183.side14247,Group183.side14247_sound⟩
def t14248 : Card gx false := ⟨Group183.side14248,Group183.side14248_sound⟩
def t14249 : Card gx false := ⟨Group183.side14249,Group183.side14249_sound⟩
def t14250 : Card gx false := ⟨Group183.side14250,Group183.side14250_sound⟩
def t14251 : Card gx false := ⟨Group183.side14251,Group183.side14251_sound⟩
def t14252 : Card gx false := ⟨Group183.side14252,Group183.side14252_sound⟩
def t14253 : Card gx false := ⟨Group183.side14253,Group183.side14253_sound⟩
def t14254 : Card gx false := ⟨Group183.side14254,Group183.side14254_sound⟩
def t14255 : Card gx false := ⟨Group183.side14255,Group183.side14255_sound⟩
def t14256 : Card gx false := ⟨Group183.side14256,Group183.side14256_sound⟩
def t14257 : Card gx false := ⟨Group183.side14257,Group183.side14257_sound⟩
def t14258 : Card gx false := ⟨Group183.side14258,Group183.side14258_sound⟩
def t14259 : Card gx false := ⟨Group183.side14259,Group183.side14259_sound⟩
def t14260 : Card gx false := ⟨Group183.side14260,Group183.side14260_sound⟩
def t14261 : Card gx false := ⟨Group183.side14261,Group183.side14261_sound⟩
def t14262 : Card gx false := ⟨Group183.side14262,Group183.side14262_sound⟩
def t14263 : Card gx false := ⟨Group183.side14263,Group183.side14263_sound⟩
def t14264 : Card gx false := ⟨Group183.side14264,Group183.side14264_sound⟩
def t14265 : Card gy true := ⟨Group183.side14265,Group183.side14265_sound⟩
def t14266 : Card gy true := ⟨Group183.side14266,Group183.side14266_sound⟩
def t14267 : Card gx false := ⟨Group183.side14267,Group183.side14267_sound⟩
def t14268 : Card gx false := ⟨Group183.side14268,Group183.side14268_sound⟩
def t14269 : Card gy true := ⟨Group183.side14269,Group183.side14269_sound⟩
def t14270 : Card gy true := ⟨Group183.side14270,Group183.side14270_sound⟩
def t14271 : Card gy true := ⟨Group183.side14271,Group183.side14271_sound⟩
def t14272 : Card gy true := ⟨Group183.side14272,Group183.side14272_sound⟩
def t14273 : Card gx false := ⟨Group183.side14273,Group183.side14273_sound⟩
def t14274 : Card gx false := ⟨Group183.side14274,Group183.side14274_sound⟩
def t14275 : Card gx false := ⟨Group183.side14275,Group183.side14275_sound⟩
def t14276 : Card gx false := ⟨Group183.side14276,Group183.side14276_sound⟩
def t14277 : Card gy true := ⟨Group183.side14277,Group183.side14277_sound⟩
def t14278 : Card gy true := ⟨Group183.side14278,Group183.side14278_sound⟩
def t14279 : Card gy true := ⟨Group183.side14279,Group183.side14279_sound⟩
def t14280 : Card gy true := ⟨Group183.side14280,Group183.side14280_sound⟩
def t14281 : Card gx false := ⟨Group183.side14281,Group183.side14281_sound⟩
def t14282 : Card gx false := ⟨Group183.side14282,Group183.side14282_sound⟩
def t14283 : Card gy true := ⟨Group183.side14283,Group183.side14283_sound⟩
def t14284 : Card gy true := ⟨Group183.side14284,Group183.side14284_sound⟩
def t14285 : Card gx false := ⟨Group183.side14285,Group183.side14285_sound⟩
def t14286 : Card gx false := ⟨Group184.side14286,Group184.side14286_sound⟩
def t14287 : Card gx false := ⟨Group184.side14287,Group184.side14287_sound⟩
def t14288 : Card gx false := ⟨Group184.side14288,Group184.side14288_sound⟩
def t14289 : Card gx false := ⟨Group184.side14289,Group184.side14289_sound⟩
def t14290 : Card gx false := ⟨Group184.side14290,Group184.side14290_sound⟩
def t14291 : Card gx false := ⟨Group184.side14291,Group184.side14291_sound⟩
def t14292 : Card gx false := ⟨Group184.side14292,Group184.side14292_sound⟩
def t14293 : Card gx false := ⟨Group184.side14293,Group184.side14293_sound⟩
def t14294 : Card gx false := ⟨Group184.side14294,Group184.side14294_sound⟩
def t14295 : Card gx false := ⟨Group184.side14295,Group184.side14295_sound⟩
def t14296 : Card gx false := ⟨Group184.side14296,Group184.side14296_sound⟩
def t14297 : Card gx false := ⟨Group184.side14297,Group184.side14297_sound⟩
def t14298 : Card gx false := ⟨Group184.side14298,Group184.side14298_sound⟩
def t14299 : Card gx false := ⟨Group184.side14299,Group184.side14299_sound⟩
def t14300 : Card gx false := ⟨Group184.side14300,Group184.side14300_sound⟩
def t14301 : Card gx false := ⟨Group184.side14301,Group184.side14301_sound⟩
def t14302 : Card gx false := ⟨Group184.side14302,Group184.side14302_sound⟩
def t14303 : Card gx false := ⟨Group184.side14303,Group184.side14303_sound⟩
def t14304 : Card gx false := ⟨Group184.side14304,Group184.side14304_sound⟩
def t14305 : Card gx false := ⟨Group184.side14305,Group184.side14305_sound⟩
def t14306 : Card gx false := ⟨Group184.side14306,Group184.side14306_sound⟩
def t14307 : Card gy true := ⟨Group184.side14307,Group184.side14307_sound⟩
def t14308 : Card gx false := ⟨Group184.side14308,Group184.side14308_sound⟩
def t14309 : Card gx false := ⟨Group184.side14309,Group184.side14309_sound⟩
def t14310 : Card gx false := ⟨Group184.side14310,Group184.side14310_sound⟩
def t14311 : Card gx false := ⟨Group184.side14311,Group184.side14311_sound⟩
def t14312 : Card gx false := ⟨Group184.side14312,Group184.side14312_sound⟩
def t14313 : Card gx false := ⟨Group184.side14313,Group184.side14313_sound⟩
def t14314 : Card gx false := ⟨Group184.side14314,Group184.side14314_sound⟩
def t14315 : Card gx false := ⟨Group184.side14315,Group184.side14315_sound⟩
def t14316 : Card gx false := ⟨Group184.side14316,Group184.side14316_sound⟩
def t14317 : Card gx false := ⟨Group184.side14317,Group184.side14317_sound⟩
def t14318 : Card gy true := ⟨Group184.side14318,Group184.side14318_sound⟩
def t14319 : Card gy true := ⟨Group184.side14319,Group184.side14319_sound⟩
def t14320 : Card gx false := ⟨Group184.side14320,Group184.side14320_sound⟩
def t14321 : Card gx false := ⟨Group184.side14321,Group184.side14321_sound⟩
def t14322 : Card gx false := ⟨Group184.side14322,Group184.side14322_sound⟩
def t14323 : Card gx false := ⟨Group184.side14323,Group184.side14323_sound⟩
def t14324 : Card gx false := ⟨Group184.side14324,Group184.side14324_sound⟩
def t14325 : Card gx false := ⟨Group184.side14325,Group184.side14325_sound⟩
def t14326 : Card gx false := ⟨Group184.side14326,Group184.side14326_sound⟩
def t14327 : Card gx false := ⟨Group184.side14327,Group184.side14327_sound⟩
def t14328 : Card gy true := ⟨Group184.side14328,Group184.side14328_sound⟩
def t14329 : Card gy true := ⟨Group184.side14329,Group184.side14329_sound⟩
def t14330 : Card gx false := ⟨Group184.side14330,Group184.side14330_sound⟩
def t14331 : Card gx false := ⟨Group184.side14331,Group184.side14331_sound⟩
def t14332 : Card gx false := ⟨Group184.side14332,Group184.side14332_sound⟩
def t14333 : Card gx false := ⟨Group184.side14333,Group184.side14333_sound⟩
def t14334 : Card gx false := ⟨Group184.side14334,Group184.side14334_sound⟩
def t14335 : Card gx false := ⟨Group184.side14335,Group184.side14335_sound⟩
def t14336 : Card gx false := ⟨Group184.side14336,Group184.side14336_sound⟩
def t14337 : Card gx false := ⟨Group184.side14337,Group184.side14337_sound⟩
def t14338 : Card gx false := ⟨Group184.side14338,Group184.side14338_sound⟩
def t14339 : Card gx false := ⟨Group184.side14339,Group184.side14339_sound⟩
def t14340 : Card gx false := ⟨Group184.side14340,Group184.side14340_sound⟩
def t14341 : Card gx false := ⟨Group184.side14341,Group184.side14341_sound⟩
def t14342 : Card gx false := ⟨Group184.side14342,Group184.side14342_sound⟩
def t14343 : Card gx false := ⟨Group184.side14343,Group184.side14343_sound⟩
def t14344 : Card gx false := ⟨Group184.side14344,Group184.side14344_sound⟩
def t14345 : Card gx false := ⟨Group184.side14345,Group184.side14345_sound⟩
def t14346 : Card gx false := ⟨Group184.side14346,Group184.side14346_sound⟩
def t14347 : Card gx false := ⟨Group184.side14347,Group184.side14347_sound⟩
def t14348 : Card gx false := ⟨Group184.side14348,Group184.side14348_sound⟩
def t14349 : Card gx false := ⟨Group184.side14349,Group184.side14349_sound⟩
def t14350 : Card gx false := ⟨Group184.side14350,Group184.side14350_sound⟩
def t14351 : Card gx false := ⟨Group184.side14351,Group184.side14351_sound⟩
def t14352 : Card gx false := ⟨Group184.side14352,Group184.side14352_sound⟩
def t14353 : Card gx false := ⟨Group185.side14353,Group185.side14353_sound⟩
def t14354 : Card gx false := ⟨Group185.side14354,Group185.side14354_sound⟩
def t14355 : Card gx false := ⟨Group185.side14355,Group185.side14355_sound⟩
def t14356 : Card gx false := ⟨Group185.side14356,Group185.side14356_sound⟩
def t14357 : Card gx false := ⟨Group185.side14357,Group185.side14357_sound⟩
def t14358 : Card gx false := ⟨Group185.side14358,Group185.side14358_sound⟩
def t14359 : Card gx false := ⟨Group185.side14359,Group185.side14359_sound⟩
def t14360 : Card gx false := ⟨Group185.side14360,Group185.side14360_sound⟩
def t14361 : Card gx false := ⟨Group185.side14361,Group185.side14361_sound⟩
def t14362 : Card gx false := ⟨Group185.side14362,Group185.side14362_sound⟩
def t14363 : Card gx false := ⟨Group185.side14363,Group185.side14363_sound⟩
def t14364 : Card gy true := ⟨Group185.side14364,Group185.side14364_sound⟩
def t14365 : Card gx false := ⟨Group185.side14365,Group185.side14365_sound⟩
def t14366 : Card gy true := ⟨Group185.side14366,Group185.side14366_sound⟩
def t14367 : Card gx false := ⟨Group185.side14367,Group185.side14367_sound⟩
def t14368 : Card gx false := ⟨Group185.side14368,Group185.side14368_sound⟩
def t14369 : Card gx false := ⟨Group185.side14369,Group185.side14369_sound⟩
def t14370 : Card gx false := ⟨Group185.side14370,Group185.side14370_sound⟩
def t14371 : Card gx false := ⟨Group185.side14371,Group185.side14371_sound⟩
def t14372 : Card gx false := ⟨Group185.side14372,Group185.side14372_sound⟩
def t14373 : Card gx false := ⟨Group185.side14373,Group185.side14373_sound⟩
def t14374 : Card gx false := ⟨Group185.side14374,Group185.side14374_sound⟩
def t14375 : Card gx false := ⟨Group185.side14375,Group185.side14375_sound⟩
def t14376 : Card gx false := ⟨Group185.side14376,Group185.side14376_sound⟩
def t14377 : Card gx false := ⟨Group185.side14377,Group185.side14377_sound⟩
def t14378 : Card gx false := ⟨Group185.side14378,Group185.side14378_sound⟩
def t14379 : Card gy true := ⟨Group185.side14379,Group185.side14379_sound⟩
def t14380 : Card gy true := ⟨Group185.side14380,Group185.side14380_sound⟩
def t14381 : Card gx false := ⟨Group185.side14381,Group185.side14381_sound⟩
def t14382 : Card gx false := ⟨Group185.side14382,Group185.side14382_sound⟩
def t14383 : Card gx false := ⟨Group185.side14383,Group185.side14383_sound⟩
def t14384 : Card gx false := ⟨Group185.side14384,Group185.side14384_sound⟩
def t14385 : Card gx false := ⟨Group185.side14385,Group185.side14385_sound⟩
def t14386 : Card gx false := ⟨Group185.side14386,Group185.side14386_sound⟩
def t14387 : Card gx false := ⟨Group185.side14387,Group185.side14387_sound⟩
def t14388 : Card gx false := ⟨Group185.side14388,Group185.side14388_sound⟩
def t14389 : Card gx false := ⟨Group185.side14389,Group185.side14389_sound⟩
def t14390 : Card gy true := ⟨Group185.side14390,Group185.side14390_sound⟩
def t14391 : Card gy true := ⟨Group185.side14391,Group185.side14391_sound⟩
def t14392 : Card gy true := ⟨Group185.side14392,Group185.side14392_sound⟩
def t14393 : Card gy true := ⟨Group185.side14393,Group185.side14393_sound⟩
def t14394 : Card gy true := ⟨Group185.side14394,Group185.side14394_sound⟩
def t14395 : Card gy true := ⟨Group185.side14395,Group185.side14395_sound⟩
def t14396 : Card gy true := ⟨Group185.side14396,Group185.side14396_sound⟩
def t14397 : Card gy true := ⟨Group185.side14397,Group185.side14397_sound⟩
def t14398 : Card gx false := ⟨Group185.side14398,Group185.side14398_sound⟩
def t14399 : Card gx false := ⟨Group185.side14399,Group185.side14399_sound⟩
def t14400 : Card gx false := ⟨Group185.side14400,Group185.side14400_sound⟩
def t14401 : Card gx false := ⟨Group185.side14401,Group185.side14401_sound⟩
def t14402 : Card gx false := ⟨Group185.side14402,Group185.side14402_sound⟩
def t14403 : Card gx false := ⟨Group185.side14403,Group185.side14403_sound⟩
def t14404 : Card gx false := ⟨Group185.side14404,Group185.side14404_sound⟩
def t14405 : Card gx false := ⟨Group185.side14405,Group185.side14405_sound⟩
def t14406 : Card gy true := ⟨Group185.side14406,Group185.side14406_sound⟩
def t14407 : Card gy true := ⟨Group185.side14407,Group185.side14407_sound⟩
def t14408 : Card gx false := ⟨Group185.side14408,Group185.side14408_sound⟩
def t14409 : Card gx false := ⟨Group185.side14409,Group185.side14409_sound⟩
def t14410 : Card gy true := ⟨Group185.side14410,Group185.side14410_sound⟩
def t14411 : Card gy true := ⟨Group185.side14411,Group185.side14411_sound⟩
def t14412 : Card gx false := ⟨Group186.side14412,Group186.side14412_sound⟩
def t14413 : Card gx false := ⟨Group186.side14413,Group186.side14413_sound⟩
def t14414 : Card gx false := ⟨Group186.side14414,Group186.side14414_sound⟩
def t14415 : Card gx false := ⟨Group186.side14415,Group186.side14415_sound⟩
def t14416 : Card gx false := ⟨Group186.side14416,Group186.side14416_sound⟩
def t14417 : Card gx false := ⟨Group186.side14417,Group186.side14417_sound⟩
def t14418 : Card gx false := ⟨Group186.side14418,Group186.side14418_sound⟩
def t14419 : Card gx false := ⟨Group186.side14419,Group186.side14419_sound⟩
def t14420 : Card gx false := ⟨Group186.side14420,Group186.side14420_sound⟩
def t14421 : Card gx false := ⟨Group186.side14421,Group186.side14421_sound⟩
def t14422 : Card gx false := ⟨Group186.side14422,Group186.side14422_sound⟩
def t14423 : Card gx false := ⟨Group186.side14423,Group186.side14423_sound⟩
def t14424 : Card gx false := ⟨Group186.side14424,Group186.side14424_sound⟩
def t14425 : Card gx false := ⟨Group186.side14425,Group186.side14425_sound⟩
def t14426 : Card gx false := ⟨Group186.side14426,Group186.side14426_sound⟩
def t14427 : Card gx false := ⟨Group186.side14427,Group186.side14427_sound⟩
def t14428 : Card gx false := ⟨Group186.side14428,Group186.side14428_sound⟩
def t14429 : Card gx false := ⟨Group186.side14429,Group186.side14429_sound⟩
def t14430 : Card gx false := ⟨Group186.side14430,Group186.side14430_sound⟩
def t14431 : Card gx false := ⟨Group186.side14431,Group186.side14431_sound⟩
def t14432 : Card gx false := ⟨Group186.side14432,Group186.side14432_sound⟩
def t14433 : Card gx false := ⟨Group186.side14433,Group186.side14433_sound⟩
def t14434 : Card gx false := ⟨Group186.side14434,Group186.side14434_sound⟩
def t14435 : Card gx false := ⟨Group186.side14435,Group186.side14435_sound⟩
def t14436 : Card gx false := ⟨Group186.side14436,Group186.side14436_sound⟩
def t14437 : Card gx false := ⟨Group186.side14437,Group186.side14437_sound⟩
def t14438 : Card gx false := ⟨Group186.side14438,Group186.side14438_sound⟩
def t14439 : Card gx false := ⟨Group186.side14439,Group186.side14439_sound⟩
def t14440 : Card gx false := ⟨Group186.side14440,Group186.side14440_sound⟩
def t14441 : Card gx false := ⟨Group186.side14441,Group186.side14441_sound⟩
def t14442 : Card gx false := ⟨Group186.side14442,Group186.side14442_sound⟩
def t14443 : Card gx false := ⟨Group186.side14443,Group186.side14443_sound⟩
def t14444 : Card gx false := ⟨Group186.side14444,Group186.side14444_sound⟩
def t14445 : Card gx false := ⟨Group186.side14445,Group186.side14445_sound⟩
def t14446 : Card gx false := ⟨Group186.side14446,Group186.side14446_sound⟩
def t14447 : Card gx false := ⟨Group186.side14447,Group186.side14447_sound⟩
def t14448 : Card gx false := ⟨Group186.side14448,Group186.side14448_sound⟩
def t14449 : Card gx false := ⟨Group186.side14449,Group186.side14449_sound⟩
def t14450 : Card gx false := ⟨Group186.side14450,Group186.side14450_sound⟩
def t14451 : Card gx false := ⟨Group186.side14451,Group186.side14451_sound⟩
def t14452 : Card gx false := ⟨Group186.side14452,Group186.side14452_sound⟩
def t14453 : Card gx false := ⟨Group186.side14453,Group186.side14453_sound⟩
def t14454 : Card gx false := ⟨Group186.side14454,Group186.side14454_sound⟩
def t14455 : Card gx false := ⟨Group186.side14455,Group186.side14455_sound⟩
def t14456 : Card gx false := ⟨Group186.side14456,Group186.side14456_sound⟩
def t14457 : Card gx false := ⟨Group186.side14457,Group186.side14457_sound⟩
def t14458 : Card gx false := ⟨Group186.side14458,Group186.side14458_sound⟩
def t14459 : Card gx false := ⟨Group187.side14459,Group187.side14459_sound⟩
def t14460 : Card gx false := ⟨Group187.side14460,Group187.side14460_sound⟩
def t14461 : Card gx false := ⟨Group187.side14461,Group187.side14461_sound⟩
def t14462 : Card gx false := ⟨Group187.side14462,Group187.side14462_sound⟩
def t14463 : Card gx false := ⟨Group187.side14463,Group187.side14463_sound⟩
def t14464 : Card gx false := ⟨Group187.side14464,Group187.side14464_sound⟩
def t14465 : Card gx false := ⟨Group187.side14465,Group187.side14465_sound⟩
def t14466 : Card gx false := ⟨Group187.side14466,Group187.side14466_sound⟩
def t14467 : Card gx false := ⟨Group187.side14467,Group187.side14467_sound⟩
def t14468 : Card gx false := ⟨Group187.side14468,Group187.side14468_sound⟩
def t14469 : Card gx false := ⟨Group187.side14469,Group187.side14469_sound⟩
def t14470 : Card gy true := ⟨Group187.side14470,Group187.side14470_sound⟩
def t14471 : Card gy true := ⟨Group187.side14471,Group187.side14471_sound⟩
def t14472 : Card gx false := ⟨Group187.side14472,Group187.side14472_sound⟩
def t14473 : Card gx false := ⟨Group187.side14473,Group187.side14473_sound⟩
def t14474 : Card gx false := ⟨Group187.side14474,Group187.side14474_sound⟩
def t14475 : Card gx false := ⟨Group187.side14475,Group187.side14475_sound⟩
def t14476 : Card gx false := ⟨Group187.side14476,Group187.side14476_sound⟩
def t14477 : Card gx false := ⟨Group187.side14477,Group187.side14477_sound⟩
def t14478 : Card gx false := ⟨Group187.side14478,Group187.side14478_sound⟩
def t14479 : Card gx false := ⟨Group187.side14479,Group187.side14479_sound⟩
def t14480 : Card gx false := ⟨Group187.side14480,Group187.side14480_sound⟩
def t14481 : Card gx false := ⟨Group187.side14481,Group187.side14481_sound⟩
def t14482 : Card gx false := ⟨Group187.side14482,Group187.side14482_sound⟩
def t14483 : Card gx false := ⟨Group187.side14483,Group187.side14483_sound⟩
def t14484 : Card gx false := ⟨Group187.side14484,Group187.side14484_sound⟩
def t14485 : Card gx false := ⟨Group187.side14485,Group187.side14485_sound⟩
def t14486 : Card gx false := ⟨Group187.side14486,Group187.side14486_sound⟩
def t14487 : Card gx false := ⟨Group187.side14487,Group187.side14487_sound⟩
def t14488 : Card gx false := ⟨Group187.side14488,Group187.side14488_sound⟩
def t14489 : Card gx false := ⟨Group187.side14489,Group187.side14489_sound⟩
def t14490 : Card gx false := ⟨Group187.side14490,Group187.side14490_sound⟩
def t14491 : Card gx false := ⟨Group187.side14491,Group187.side14491_sound⟩
def t14492 : Card gx false := ⟨Group187.side14492,Group187.side14492_sound⟩
def t14493 : Card gx false := ⟨Group187.side14493,Group187.side14493_sound⟩
def t14494 : Card gx false := ⟨Group187.side14494,Group187.side14494_sound⟩
def t14495 : Card gx false := ⟨Group187.side14495,Group187.side14495_sound⟩
def t14496 : Card gx false := ⟨Group187.side14496,Group187.side14496_sound⟩
def t14497 : Card gx false := ⟨Group187.side14497,Group187.side14497_sound⟩
def t14498 : Card gx false := ⟨Group187.side14498,Group187.side14498_sound⟩
def t14499 : Card gx false := ⟨Group187.side14499,Group187.side14499_sound⟩
def t14500 : Card gx false := ⟨Group187.side14500,Group187.side14500_sound⟩
def t14501 : Card gx false := ⟨Group187.side14501,Group187.side14501_sound⟩
def t14502 : Card gx false := ⟨Group187.side14502,Group187.side14502_sound⟩
def t14503 : Card gx false := ⟨Group187.side14503,Group187.side14503_sound⟩
def t14504 : Card gx false := ⟨Group187.side14504,Group187.side14504_sound⟩
def t14505 : Card gx false := ⟨Group187.side14505,Group187.side14505_sound⟩
def t14506 : Card gx false := ⟨Group187.side14506,Group187.side14506_sound⟩
def t14507 : Card gx false := ⟨Group187.side14507,Group187.side14507_sound⟩
def t14508 : Card gx false := ⟨Group187.side14508,Group187.side14508_sound⟩
def t14509 : Card gx false := ⟨Group187.side14509,Group187.side14509_sound⟩
def t14510 : Card gx false := ⟨Group187.side14510,Group187.side14510_sound⟩
def t14511 : Card gx false := ⟨Group187.side14511,Group187.side14511_sound⟩
def t14512 : Card gx false := ⟨Group187.side14512,Group187.side14512_sound⟩
def t14513 : Card gx false := ⟨Group187.side14513,Group187.side14513_sound⟩
def t14514 : Card gx false := ⟨Group187.side14514,Group187.side14514_sound⟩
def t14515 : Card gx false := ⟨Group187.side14515,Group187.side14515_sound⟩
def t14516 : Card gx false := ⟨Group187.side14516,Group187.side14516_sound⟩
def t14517 : Card gx false := ⟨Group187.side14517,Group187.side14517_sound⟩
def t14518 : Card gx false := ⟨Group187.side14518,Group187.side14518_sound⟩
def t14519 : Card gx false := ⟨Group187.side14519,Group187.side14519_sound⟩
def t14520 : Card gx false := ⟨Group187.side14520,Group187.side14520_sound⟩
def t14521 : Card gx false := ⟨Group187.side14521,Group187.side14521_sound⟩
def t14522 : Card gx false := ⟨Group188.side14522,Group188.side14522_sound⟩
def t14523 : Card gx false := ⟨Group188.side14523,Group188.side14523_sound⟩
def t14524 : Card gy true := ⟨Group188.side14524,Group188.side14524_sound⟩
def t14525 : Card gy true := ⟨Group188.side14525,Group188.side14525_sound⟩
def t14526 : Card gx false := ⟨Group188.side14526,Group188.side14526_sound⟩
def t14527 : Card gx false := ⟨Group188.side14527,Group188.side14527_sound⟩
def t14528 : Card gx false := ⟨Group188.side14528,Group188.side14528_sound⟩
def t14529 : Card gx false := ⟨Group188.side14529,Group188.side14529_sound⟩
def t14530 : Card gx false := ⟨Group188.side14530,Group188.side14530_sound⟩
def t14531 : Card gx false := ⟨Group188.side14531,Group188.side14531_sound⟩
def t14532 : Card gx false := ⟨Group188.side14532,Group188.side14532_sound⟩
def t14533 : Card gx false := ⟨Group188.side14533,Group188.side14533_sound⟩
def t14534 : Card gx false := ⟨Group188.side14534,Group188.side14534_sound⟩
def t14535 : Card gx false := ⟨Group188.side14535,Group188.side14535_sound⟩
def t14536 : Card gy true := ⟨Group188.side14536,Group188.side14536_sound⟩
def t14537 : Card gy true := ⟨Group188.side14537,Group188.side14537_sound⟩
def t14538 : Card gx false := ⟨Group188.side14538,Group188.side14538_sound⟩
def t14539 : Card gx false := ⟨Group188.side14539,Group188.side14539_sound⟩
def t14540 : Card gx false := ⟨Group188.side14540,Group188.side14540_sound⟩
def t14541 : Card gx false := ⟨Group188.side14541,Group188.side14541_sound⟩
def t14542 : Card gx false := ⟨Group188.side14542,Group188.side14542_sound⟩
def t14543 : Card gx false := ⟨Group188.side14543,Group188.side14543_sound⟩
def t14544 : Card gx false := ⟨Group188.side14544,Group188.side14544_sound⟩
def t14545 : Card gx false := ⟨Group188.side14545,Group188.side14545_sound⟩
def t14546 : Card gx false := ⟨Group188.side14546,Group188.side14546_sound⟩
def t14547 : Card gx false := ⟨Group188.side14547,Group188.side14547_sound⟩
def t14548 : Card gx false := ⟨Group188.side14548,Group188.side14548_sound⟩
def t14549 : Card gx false := ⟨Group188.side14549,Group188.side14549_sound⟩
def t14550 : Card gx false := ⟨Group188.side14550,Group188.side14550_sound⟩
def t14551 : Card gx false := ⟨Group188.side14551,Group188.side14551_sound⟩
def t14552 : Card gx false := ⟨Group188.side14552,Group188.side14552_sound⟩
def t14553 : Card gx false := ⟨Group188.side14553,Group188.side14553_sound⟩
def t14554 : Card gx false := ⟨Group188.side14554,Group188.side14554_sound⟩
def t14555 : Card gx false := ⟨Group188.side14555,Group188.side14555_sound⟩
def t14556 : Card gx false := ⟨Group188.side14556,Group188.side14556_sound⟩
def t14557 : Card gx false := ⟨Group188.side14557,Group188.side14557_sound⟩
def t14558 : Card gx false := ⟨Group188.side14558,Group188.side14558_sound⟩
def t14559 : Card gx false := ⟨Group188.side14559,Group188.side14559_sound⟩
def t14560 : Card gx false := ⟨Group188.side14560,Group188.side14560_sound⟩
def t14561 : Card gx false := ⟨Group188.side14561,Group188.side14561_sound⟩
def t14562 : Card gx false := ⟨Group188.side14562,Group188.side14562_sound⟩
def t14563 : Card gx false := ⟨Group188.side14563,Group188.side14563_sound⟩
def t14564 : Card gx false := ⟨Group188.side14564,Group188.side14564_sound⟩
def t14565 : Card gx false := ⟨Group188.side14565,Group188.side14565_sound⟩
def t14566 : Card gx false := ⟨Group188.side14566,Group188.side14566_sound⟩
def t14567 : Card gx false := ⟨Group188.side14567,Group188.side14567_sound⟩
def t14568 : Card gx false := ⟨Group188.side14568,Group188.side14568_sound⟩
def t14569 : Card gx false := ⟨Group188.side14569,Group188.side14569_sound⟩
def t14570 : Card gx false := ⟨Group188.side14570,Group188.side14570_sound⟩
def t14571 : Card gx false := ⟨Group188.side14571,Group188.side14571_sound⟩
def t14572 : Card gx false := ⟨Group188.side14572,Group188.side14572_sound⟩
def t14573 : Card gx false := ⟨Group188.side14573,Group188.side14573_sound⟩
def t14574 : Card gx false := ⟨Group188.side14574,Group188.side14574_sound⟩
def t14575 : Card gx false := ⟨Group188.side14575,Group188.side14575_sound⟩
def t14576 : Card gx false := ⟨Group188.side14576,Group188.side14576_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t13832 t13833)
(.right false 132500000000000000000000000
(.stop 63 t13834 t13835)
(.stop 63 t13834 t13836)))
(.left false 250000000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t13832 t13837)
(.stop 63 t13832 t13838))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t13839 t13837)
(.stop 63 t13840 t13837))
(.left false 375000000000000000000000000
(.stop 63 t13839 t13838)
(.stop 63 t13840 t13838)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13841 t13835)
(.left false 750000000000000000000000000
(.stop 63 t13842 t13836)
(.stop 63 t13843 t13836)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.stop 95 t13842 t13837)
(.right true 41250000000000000000000000
(.stop 63 t13843 t13845)
(.stop 95 t13843 t13844)))
(.right true 41250000000000000000000000
(.stop 95 t13841 t13847)
(.left false 750000000000000000000000000
(.stop 95 t13842 t13846)
(.stop 95 t13843 t13846))))))

theorem tree11_ok : Route.test 92 359 61747081101758 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 250000000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t13832 t13848)
(.right true 76250000000000000000000000
(.stop 63 t13832 t13849)
(.stop 95 t13832 t13850)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13834 t13851)
(.stop 95 t13834 t13852))
(.right true 76250000000000000000000000
(.stop 63 t13834 t13849)
(.stop 127 t13834 t13850))))
(.left false 250000000000000000000000000
(.right false 198750000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t13853 t13854)
(.right true 76250000000000000000000000
(.stop 63 t13855 t13856)
(.stop 95 t13855 t13857)))
(.left false 125000000000000000000000000
(.stop 127 t13853 t13858)
(.right true 76250000000000000000000000
(.stop 63 t13855 t13859)
(.stop 95 t13855 t13860))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13834 t13856)
(.left false 375000000000000000000000000
(.stop 95 t13839 t13857)
(.stop 127 t13840 t13857)))
(.right true 76250000000000000000000000
(.stop 95 t13834 t13859)
(.left false 375000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13839 t13861)
(.stop 95 t13839 t13862))
(.right true 102812500000000000000000000
(.stop 95 t13840 t13861)
(.stop 95 t13840 t13862)))))))
(.right false 397500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t13853 t13863)
(.stop 127 t13853 t13864))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13855 t13865)
(.stop 127 t13855 t13866))
(.left false 187500000000000000000000000
(.stop 127 t13867 t13864)
(.right true 76250000000000000000000000
(.stop 63 t13868 t13869)
(.stop 95 t13868 t13870)))))
(.right false 331250000000000000000000000
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13839 t13865)
(.right true 102812500000000000000000000
(.stop 95 t13839 t13871)
(.stop 95 t13839 t13872)))
(.right true 76250000000000000000000000
(.stop 95 t13840 t13865)
(.right true 102812500000000000000000000
(.stop 95 t13840 t13871)
(.stop 95 t13840 t13872))))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13839 t13869)
(.left true 41250000000000000000000000
(.stop 127 t13874 t13870)
(.stop 127 t13873 t13870)))
(.right true 76250000000000000000000000
(.stop 95 t13840 t13869)
(.left true 41250000000000000000000000
(.stop 127 t13876 t13870)
(.stop 127 t13875 t13870))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 127 t13853 t13877)
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13867 t13878)
(.stop 127 t13867 t13879))
(.right true 76250000000000000000000000
(.stop 95 t13868 t13878)
(.stop 127 t13868 t13879))))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13874 t13878)
(.stop 127 t13874 t13879))
(.right true 76250000000000000000000000
(.stop 95 t13873 t13878)
(.right true 102812500000000000000000000
(.stop 95 t13873 t13880)
(.stop 127 t13873 t13881))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13876 t13878)
(.stop 159 t13876 t13879))
(.right true 76250000000000000000000000
(.stop 95 t13875 t13878)
(.right true 102812500000000000000000000
(.stop 95 t13875 t13880)
(.stop 127 t13875 t13881))))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t13842 t13848)
(.right true 76250000000000000000000000
(.stop 63 t13842 t13849)
(.stop 95 t13842 t13850)))
(.right false 66250000000000000000000000
(.stop 127 t13843 t13848)
(.right true 76250000000000000000000000
(.stop 63 t13843 t13849)
(.stop 95 t13843 t13850))))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13842 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13842 t13882)
(.stop 95 t13842 t13883)))
(.right true 76250000000000000000000000
(.stop 95 t13843 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13843 t13882)
(.stop 95 t13843 t13883))))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13842 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13842 t13861)
(.stop 95 t13842 t13862)))
(.right true 76250000000000000000000000
(.stop 95 t13843 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13843 t13861)
(.stop 95 t13843 t13862))))))
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13842 t13865)
(.left true 41250000000000000000000000
(.stop 127 t13885 t13866)
(.right true 102812500000000000000000000
(.stop 95 t13884 t13871)
(.stop 127 t13884 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t13843 t13865)
(.left true 41250000000000000000000000
(.stop 127 t13887 t13866)
(.right true 102812500000000000000000000
(.stop 95 t13886 t13871)
(.stop 127 t13886 t13872)))))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13842 t13869)
(.left true 41250000000000000000000000
(.stop 127 t13885 t13870)
(.right true 102812500000000000000000000
(.stop 95 t13884 t13888)
(.stop 127 t13884 t13889))))
(.right true 76250000000000000000000000
(.stop 95 t13843 t13869)
(.left true 41250000000000000000000000
(.stop 127 t13887 t13870)
(.right true 102812500000000000000000000
(.stop 95 t13886 t13888)
(.stop 127 t13886 t13889))))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13885 t13878)
(.stop 255 t13885 t13879))
(.right true 76250000000000000000000000
(.stop 95 t13884 t13878)
(.right true 102812500000000000000000000
(.stop 95 t13884 t13880)
(.right false 463750000000000000000000000
(.stop 127 t13884 t13890)
(.stop 127 t13884 t13891)))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13887 t13878)
(.stop 255 t13887 t13879))
(.right true 76250000000000000000000000
(.stop 95 t13886 t13878)
(.right true 102812500000000000000000000
(.stop 95 t13886 t13880)
(.stop 159 t13886 t13881))))))))

theorem tree10_ok : Route.test 92 359 61747081101758 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t13892 t13833)
(.left true 228847656250000000000000000
(.stop 63 t13893 t13833)
(.stop 63 t13894 t13833)))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13895 t13835)
(.stop 95 t13895 t13836))
(.left true 228847656250000000000000000
(.stop 95 t13896 t13833)
(.stop 95 t13897 t13833))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t13892 t13898)
(.left true 228847656250000000000000000
(.stop 95 t13893 t13898)
(.stop 63 t13894 t13898)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t13895 t13837)
(.left false 187500000000000000000000000
(.stop 95 t13899 t13838)
(.stop 95 t13900 t13838)))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t13901 t13898)
(.stop 95 t13902 t13898))
(.left false 187500000000000000000000000
(.stop 63 t13903 t13898)
(.stop 95 t13904 t13898))))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 95 t13905 t13833)
(.left true 537910156250000000000000000
(.stop 63 t13906 t13898)
(.stop 47 t13907 t13898)))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t13908 t13833)
(.left false 187500000000000000000000000
(.stop 63 t13909 t13898)
(.stop 63 t13910 t13898)))
(.right false 265000000000000000000000000
(.stop 47 t13911 t13833)
(.stop 63 t13911 t13898))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t13912 t13913)
(.stop 47 t13914 t13913))
(.left true 1001503906250000000000000000
(.stop 63 t13915 t13913)
(.stop 47 t13916 t13913)))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13917 t13835)
(.stop 95 t13917 t13836))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13918 t13835)
(.stop 95 t13918 t13836))
(.right false 132500000000000000000000000
(.stop 95 t13919 t13835)
(.left false 312500000000000000000000000
(.stop 63 t13920 t13836)
(.stop 95 t13921 t13836)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13917 t13845)
(.stop 95 t13917 t13844))
(.right true 41250000000000000000000000
(.stop 95 t13917 t13847)
(.stop 95 t13917 t13846)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t13918 t13837)
(.left false 312500000000000000000000000
(.stop 95 t13922 t13838)
(.stop 95 t13923 t13838)))
(.left false 312500000000000000000000000
(.stop 95 t13920 t13898)
(.right false 397500000000000000000000000
(.stop 95 t13921 t13837)
(.stop 95 t13921 t13838))))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13924 t13835)
(.stop 95 t13924 t13836))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13925 t13835)
(.stop 95 t13926 t13835))
(.left true 228847656250000000000000000
(.stop 95 t13925 t13836)
(.right false 198750000000000000000000000
(.stop 95 t13926 t13927)
(.stop 95 t13926 t13928)))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13924 t13845)
(.stop 95 t13924 t13844))
(.right true 41250000000000000000000000
(.stop 95 t13924 t13847)
(.stop 95 t13924 t13846)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13925 t13845)
(.stop 95 t13925 t13844))
(.right true 41250000000000000000000000
(.stop 95 t13925 t13847)
(.stop 95 t13925 t13846)))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t13929 t13837)
(.stop 95 t13930 t13837))
(.left false 437500000000000000000000000
(.stop 95 t13929 t13838)
(.right true 41250000000000000000000000
(.stop 95 t13930 t13847)
(.stop 95 t13930 t13846))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t13931 t13833)
(.stop 95 t13932 t13833))
(.stop 127 t13933 t13833))
(.left true 537910156250000000000000000
(.left false 312500000000000000000000000
(.stop 95 t13931 t13898)
(.right false 397500000000000000000000000
(.stop 95 t13932 t13837)
(.stop 95 t13932 t13838)))
(.left false 312500000000000000000000000
(.stop 63 t13934 t13898)
(.stop 63 t13935 t13898))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t13936 t13835)
(.stop 95 t13937 t13835))
(.left false 437500000000000000000000000
(.stop 95 t13936 t13836)
(.left true 446157226562500000000000000
(.stop 95 t13938 t13836)
(.stop 95 t13939 t13836))))
(.left false 437500000000000000000000000
(.stop 63 t13940 t13833)
(.left true 639321289062500000000000000
(.stop 95 t13941 t13833)
(.stop 63 t13942 t13833))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t13936 t13837)
(.left true 446157226562500000000000000
(.stop 95 t13938 t13837)
(.stop 95 t13939 t13837)))
(.left false 437500000000000000000000000
(.stop 127 t13936 t13838)
(.left true 446157226562500000000000000
(.stop 95 t13938 t13838)
(.stop 95 t13939 t13838))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13943 t13898)
(.stop 63 t13944 t13898))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t13941 t13837)
(.stop 95 t13941 t13838))
(.stop 95 t13942 t13898))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t13945 t13833)
(.left false 312500000000000000000000000
(.stop 47 t13946 t13898)
(.stop 47 t13947 t13898)))
(.stop 47 t13948 t13913))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t13949 t13833)
(.stop 63 t13950 t13833))
(.left false 437500000000000000000000000
(.stop 63 t13949 t13898)
(.left true 871118164062500000000000000
(.stop 63 t13951 t13898)
(.stop 47 t13952 t13898))))
(.right false 265000000000000000000000000
(.stop 47 t13953 t13833)
(.stop 47 t13953 t13898)))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t13954 t13913)
(.stop 31 t13955 t13913))
(.stop 31 t13956 t13913))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t13957 t13913)
(.left true 1619628906250000000000000000
(.stop 31 t13958 t13913)
(.stop 23 t13959 t13913)))
(.stop 47 t13960 t13913)))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t13961 t13913)
(.stop 15 t13962 t13913))
(.left true 3841015625000000000000000000
(.stop 23 t13963 t13913)
(.stop 15 t13964 t13913)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13965 t13835)
(.right false 198750000000000000000000000
(.stop 95 t13965 t13927)
(.stop 95 t13965 t13928)))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13966 t13835)
(.stop 95 t13967 t13835))
(.left true 228847656250000000000000000
(.stop 95 t13966 t13836)
(.right false 198750000000000000000000000
(.stop 95 t13967 t13927)
(.stop 95 t13967 t13928))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13968 t13835)
(.stop 95 t13969 t13835))
(.left true 228847656250000000000000000
(.stop 95 t13968 t13836)
(.right false 198750000000000000000000000
(.stop 95 t13969 t13927)
(.right true 41250000000000000000000000
(.stop 95 t13969 t13971)
(.stop 95 t13969 t13970)))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13965 t13845)
(.stop 95 t13965 t13844))
(.right true 41250000000000000000000000
(.stop 95 t13965 t13847)
(.stop 95 t13965 t13846)))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13966 t13845)
(.stop 95 t13966 t13844))
(.right true 41250000000000000000000000
(.stop 95 t13966 t13847)
(.stop 95 t13966 t13846)))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13967 t13845)
(.left true 291625976562500000000000000
(.stop 95 t13972 t13844)
(.stop 95 t13973 t13844)))
(.right true 41250000000000000000000000
(.stop 127 t13967 t13847)
(.left true 291625976562500000000000000
(.stop 95 t13972 t13846)
(.stop 95 t13973 t13846)))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13968 t13845)
(.stop 95 t13968 t13844))
(.right true 41250000000000000000000000
(.stop 127 t13969 t13845)
(.left true 291625976562500000000000000
(.stop 95 t13974 t13844)
(.stop 95 t13975 t13844))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13968 t13847)
(.stop 95 t13968 t13846))
(.right true 41250000000000000000000000
(.stop 127 t13969 t13847)
(.left true 291625976562500000000000000
(.stop 95 t13974 t13846)
(.stop 95 t13975 t13846))))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13976 t13835)
(.stop 95 t13977 t13835))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t13976 t13927)
(.stop 95 t13976 t13928))
(.left false 562500000000000000000000000
(.stop 95 t13978 t13836)
(.stop 95 t13979 t13836))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t13980 t13835)
(.stop 255 t13981 t13835))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13982 t13836)
(.stop 63 t13983 t13836))
(.left true 639321289062500000000000000
(.stop 127 t13984 t13836)
(.stop 95 t13985 t13836)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 95 t13976 t13845)
(.stop 127 t13976 t13844))
(.left false 562500000000000000000000000
(.stop 95 t13978 t13837)
(.stop 127 t13979 t13837)))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 95 t13976 t13847)
(.stop 127 t13976 t13846))
(.left false 562500000000000000000000000
(.stop 95 t13978 t13838)
(.stop 127 t13979 t13838))))
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13982 t13837)
(.stop 95 t13983 t13837))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.stop 95 t13984 t13845)
(.stop 127 t13984 t13844))
(.stop 95 t13985 t13837)))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13982 t13838)
(.stop 95 t13983 t13838))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.stop 95 t13984 t13847)
(.stop 127 t13984 t13846))
(.stop 127 t13985 t13838))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13986 t13835)
(.stop 127 t13987 t13835))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13986 t13927)
(.stop 127 t13987 t13927))
(.left true 446157226562500000000000000
(.stop 127 t13986 t13928)
(.left false 687500000000000000000000000
(.stop 95 t13988 t13928)
(.stop 127 t13989 t13928)))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.stop 95 t13990 t13835)
(.stop 127 t13991 t13835))
(.left false 687500000000000000000000000
(.stop 95 t13992 t13835)
(.stop 127 t13993 t13835)))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t13990 t13927)
(.stop 127 t13990 t13928))
(.right false 198750000000000000000000000
(.stop 127 t13991 t13927)
(.stop 159 t13991 t13928)))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t13992 t13927)
(.stop 95 t13992 t13928))
(.right false 198750000000000000000000000
(.stop 127 t13993 t13927)
(.stop 159 t13993 t13928))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13986 t13845)
(.stop 159 t13987 t13845))
(.left true 446157226562500000000000000
(.stop 127 t13986 t13844)
(.left false 687500000000000000000000000
(.stop 127 t13988 t13844)
(.stop 127 t13989 t13844))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13986 t13847)
(.stop 159 t13987 t13847))
(.left true 446157226562500000000000000
(.stop 127 t13986 t13846)
(.left false 687500000000000000000000000
(.stop 127 t13988 t13846)
(.stop 127 t13989 t13846)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13990 t13845)
(.stop 159 t13990 t13844))
(.right true 41250000000000000000000000
(.stop 127 t13991 t13845)
(.stop 191 t13991 t13844)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13992 t13845)
(.stop 127 t13992 t13844))
(.right true 41250000000000000000000000
(.stop 159 t13993 t13845)
(.left true 693648681640625000000000000
(.stop 159 t13994 t13844)
(.stop 127 t13995 t13844)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13990 t13847)
(.stop 159 t13990 t13846))
(.right true 41250000000000000000000000
(.stop 127 t13991 t13847)
(.stop 191 t13991 t13846)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13992 t13847)
(.stop 159 t13992 t13846))
(.right true 41250000000000000000000000
(.stop 159 t13993 t13847)
(.left true 693648681640625000000000000
(.stop 159 t13994 t13846)
(.stop 127 t13995 t13846)))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t13996 t13833)
(.stop 47 t13997 t13833))
(.left true 871118164062500000000000000
(.stop 95 t13998 t13833)
(.stop 63 t13999 t13833)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t13996 t13898)
(.stop 63 t13997 t13898))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t13998 t13837)
(.stop 95 t13998 t13838))
(.stop 95 t13999 t13898))))
(.right false 265000000000000000000000000
(.stop 95 t14000 t13833)
(.left false 562500000000000000000000000
(.stop 47 t14001 t13898)
(.stop 63 t14002 t13898))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t14003 t13835)
(.stop 95 t14003 t13836))
(.stop 63 t14004 t13833))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t14005 t13835)
(.right false 198750000000000000000000000
(.stop 95 t14005 t13927)
(.stop 127 t14005 t13928)))
(.right false 132500000000000000000000000
(.stop 63 t14006 t13835)
(.stop 95 t14006 t13836))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.stop 127 t14003 t13837)
(.stop 159 t14003 t13838))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14005 t13845)
(.stop 159 t14005 t13844))
(.right true 41250000000000000000000000
(.stop 127 t14005 t13847)
(.stop 159 t14005 t13846))))
(.left false 687500000000000000000000000
(.right false 397500000000000000000000000
(.stop 63 t14004 t13837)
(.stop 95 t14004 t13838))
(.right false 397500000000000000000000000
(.stop 95 t14006 t13837)
(.stop 95 t14006 t13838)))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t14007 t13833)
(.stop 95 t14008 t13833))
(.left false 687500000000000000000000000
(.stop 95 t14007 t13898)
(.left true 1141547851562500000000000000
(.stop 63 t14009 t13898)
(.stop 47 t14010 t13898))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t14011 t13835)
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14012 t13835)
(.stop 95 t14013 t13835))
(.stop 255 t14014 t13835)))
(.left true 132265625000000000000000000
(.stop 95 t14011 t13836)
(.left false 875000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14012 t13927)
(.stop 95 t14013 t13927))
(.left true 228847656250000000000000000
(.stop 95 t14012 t13928)
(.stop 127 t14013 t13928)))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14015 t13927)
(.stop 95 t14016 t13927))
(.left true 228847656250000000000000000
(.stop 95 t14015 t13928)
(.stop 127 t14016 t13928))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t14011 t13845)
(.stop 95 t14011 t13844))
(.right true 41250000000000000000000000
(.stop 95 t14011 t13847)
(.stop 95 t14011 t13846)))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 95 t14017 t13845)
(.stop 127 t14017 t13844))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14013 t13845)
(.left true 291625976562500000000000000
(.stop 95 t14018 t13844)
(.stop 95 t14019 t13844)))
(.right true 41250000000000000000000000
(.stop 127 t14016 t13845)
(.stop 127 t14016 t13844))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14017 t13847)
(.stop 127 t14017 t13846))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14013 t13847)
(.stop 127 t14013 t13846))
(.right true 41250000000000000000000000
(.stop 127 t14016 t13847)
(.stop 127 t14016 t13846)))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 159 t14020 t14021)
(.left true 446157226562500000000000000
(.stop 95 t14022 t14023)
(.stop 127 t14024 t14023)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14022 t13927)
(.left false 812500000000000000000000000
(.stop 95 t14025 t13927)
(.stop 127 t14026 t13927)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14022 t13971)
(.stop 127 t14024 t13971))
(.left true 446157226562500000000000000
(.stop 95 t14022 t13970)
(.stop 159 t14024 t13970)))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t14027 t13835)
(.stop 159 t14028 t13835))
(.left false 812500000000000000000000000
(.stop 159 t14029 t13835)
(.right false 66250000000000000000000000
(.stop 127 t14030 t14021)
(.stop 127 t14030 t14023))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t14027 t13927)
(.stop 159 t14028 t13927))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14027 t13971)
(.stop 127 t14027 t13970))
(.right true 41250000000000000000000000
(.stop 127 t14028 t13971)
(.stop 159 t14028 t13970))))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.stop 159 t14029 t13927)
(.right true 41250000000000000000000000
(.stop 127 t14029 t13971)
(.stop 159 t14029 t13970)))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14030 t14032)
(.stop 159 t14030 t14031))
(.right true 41250000000000000000000000
(.stop 127 t14030 t13971)
(.stop 159 t14030 t13970)))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t14033 t14021)
(.left true 446157226562500000000000000
(.stop 95 t14034 t14023)
(.stop 127 t14035 t14023)))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14034 t14032)
(.stop 127 t14035 t14032))
(.left true 446157226562500000000000000
(.stop 95 t14034 t14031)
(.stop 127 t14035 t14031)))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14034 t13971)
(.stop 127 t14035 t13971))
(.left true 446157226562500000000000000
(.stop 95 t14034 t13970)
(.stop 159 t14035 t13970)))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 191 t14036 t13835)
(.right false 66250000000000000000000000
(.stop 127 t14037 t14021)
(.stop 127 t14037 t14023)))
(.left true 639321289062500000000000000
(.stop 191 t14038 t13835)
(.right false 66250000000000000000000000
(.stop 127 t14039 t14021)
(.stop 159 t14039 t14023))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 255 t14036 t13927)
(.right true 41250000000000000000000000
(.stop 127 t14037 t14032)
(.stop 159 t14037 t14031)))
(.left true 639321289062500000000000000
(.stop 255 t14038 t13927)
(.right true 41250000000000000000000000
(.stop 159 t14039 t14032)
(.stop 159 t14039 t14031))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t14036 t13971)
(.stop 127 t14038 t13971))
(.left false 937500000000000000000000000
(.stop 159 t14036 t13970)
(.stop 127 t14038 t13970)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t14037 t13971)
(.stop 191 t14037 t13970))
(.right true 41250000000000000000000000
(.stop 159 t14039 t13971)
(.stop 191 t14039 t13970))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14022 t13845)
(.left false 812500000000000000000000000
(.stop 127 t14025 t13845)
(.stop 127 t14026 t13845)))
(.left true 446157226562500000000000000
(.stop 159 t14022 t13844)
(.left false 812500000000000000000000000
(.stop 159 t14025 t13844)
(.stop 159 t14026 t13844))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14022 t13847)
(.stop 255 t14024 t13847))
(.left true 446157226562500000000000000
(.stop 159 t14022 t13846)
(.left false 812500000000000000000000000
(.stop 159 t14025 t13846)
(.stop 159 t14026 t13846)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t14027 t13845)
(.stop 191 t14028 t13845))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t14027 t14040)
(.stop 159 t14027 t14041))
(.right false 331250000000000000000000000
(.stop 159 t14028 t14040)
(.stop 191 t14028 t14041))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t14029 t13845)
(.right false 331250000000000000000000000
(.stop 159 t14029 t14040)
(.stop 191 t14029 t14041)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t14030 t14043)
(.stop 159 t14030 t14042))
(.right false 331250000000000000000000000
(.stop 191 t14030 t14040)
(.stop 255 t14030 t14041)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t14027 t13847)
(.stop 159 t14028 t13847))
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t14044 t13846)
(.stop 159 t14045 t13846))
(.left true 587408447265625000000000000
(.stop 159 t14046 t13846)
(.stop 159 t14047 t13846))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t14029 t13847)
(.left true 693648681640625000000000000
(.stop 159 t14048 t13846)
(.stop 159 t14049 t13846)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t14030 t14053)
(.stop 159 t14030 t14052))
(.left true 693648681640625000000000000
(.stop 191 t14050 t13846)
(.stop 191 t14051 t13846)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14034 t13845)
(.left false 937500000000000000000000000
(.stop 127 t14054 t13845)
(.stop 127 t14055 t13845)))
(.left true 446157226562500000000000000
(.stop 127 t14034 t13844)
(.left false 937500000000000000000000000
(.stop 159 t14054 t13844)
(.stop 159 t14055 t13844))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14034 t13847)
(.stop 319 t14035 t13847))
(.left true 446157226562500000000000000
(.stop 127 t14034 t13846)
(.left false 937500000000000000000000000
(.stop 159 t14054 t13846)
(.stop 159 t14055 t13846)))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 255 t14036 t13845)
(.right true 24062500000000000000000000
(.stop 127 t14037 t14043)
(.stop 191 t14037 t14042)))
(.left true 639321289062500000000000000
(.stop 255 t14038 t13845)
(.right true 24062500000000000000000000
(.stop 127 t14039 t14043)
(.stop 191 t14039 t14042))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t14036 t14040)
(.stop 191 t14036 t14041))
(.right false 331250000000000000000000000
(.stop 159 t14038 t14040)
(.stop 159 t14038 t14041)))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t14037 t14040)
(.left true 693648681640625000000000000
(.stop 159 t14056 t14041)
(.stop 159 t14057 t14041)))
(.right false 331250000000000000000000000
(.stop 255 t14039 t14040)
(.left true 693648681640625000000000000
(.stop 159 t14058 t14041)
(.stop 159 t14059 t14041))))))
(.right true 41250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 191 t14036 t13847)
(.stop 191 t14038 t13847))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t14037 t14053)
(.stop 159 t14037 t14052))
(.right true 24062500000000000000000000
(.stop 127 t14039 t14053)
(.stop 159 t14039 t14052))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t14060 t13846)
(.stop 159 t14061 t13846))
(.right true 51562500000000000000000000
(.stop 191 t14038 t14063)
(.stop 191 t14038 t14062)))
(.left false 937500000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t14056 t13846)
(.stop 255 t14057 t13846))
(.left true 693648681640625000000000000
(.stop 191 t14058 t13846)
(.stop 255 t14059 t13846)))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t14064 t13835)
(.stop 95 t14065 t13835))
(.left true 871118164062500000000000000
(.stop 159 t14066 t13835)
(.stop 95 t14067 t13835)))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 127 t14064 t13927)
(.stop 159 t14064 t13928))
(.stop 127 t14065 t13836))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 159 t14066 t13927)
(.right true 41250000000000000000000000
(.stop 127 t14066 t13971)
(.stop 159 t14066 t13970)))
(.right false 198750000000000000000000000
(.stop 95 t14067 t13927)
(.stop 127 t14067 t13928)))))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t14064 t13845)
(.left true 809547119140625000000000000
(.stop 159 t14068 t13844)
(.stop 127 t14069 t13844)))
(.right true 41250000000000000000000000
(.stop 191 t14066 t13845)
(.left true 809547119140625000000000000
(.stop 159 t14070 t13844)
(.stop 159 t14071 t13844))))
(.left false 812500000000000000000000000
(.stop 127 t14065 t13837)
(.right true 41250000000000000000000000
(.stop 127 t14067 t13845)
(.stop 159 t14067 t13844))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t14064 t13847)
(.stop 191 t14064 t13846))
(.right true 41250000000000000000000000
(.stop 191 t14066 t13847)
(.left true 809547119140625000000000000
(.stop 159 t14070 t13846)
(.stop 159 t14071 t13846))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t14065 t13847)
(.stop 127 t14065 t13846))
(.right true 41250000000000000000000000
(.stop 127 t14067 t13847)
(.stop 159 t14067 t13846))))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t14072 t13833)
(.stop 47 t14073 t13833))
(.left true 1141547851562500000000000000
(.stop 95 t14074 t13833)
(.stop 47 t14075 t13833)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t14072 t13898)
(.stop 47 t14073 t13898))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t14074 t13837)
(.stop 95 t14074 t13838))
(.stop 47 t14075 t13898)))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t14076 t14021)
(.stop 127 t14076 t14023))
(.stop 127 t14077 t13835))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t14078 t14021)
(.stop 127 t14078 t14023))
(.stop 127 t14079 t13835)))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14076 t14032)
(.stop 127 t14076 t14031))
(.right true 41250000000000000000000000
(.stop 127 t14076 t13971)
(.stop 159 t14076 t13970)))
(.right false 198750000000000000000000000
(.stop 127 t14077 t13927)
(.stop 159 t14077 t13928)))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14078 t14032)
(.stop 159 t14078 t14031))
(.right true 41250000000000000000000000
(.stop 159 t14078 t13971)
(.stop 159 t14078 t13970)))
(.right false 198750000000000000000000000
(.stop 127 t14079 t13927)
(.right true 41250000000000000000000000
(.stop 127 t14079 t13971)
(.stop 127 t14079 t13970))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 63 t14080 t13835)
(.stop 95 t14080 t13836))
(.stop 47 t14081 t13833))
(.left true 1141547851562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t14082 t13835)
(.stop 95 t14082 t13836))
(.stop 63 t14083 t13833))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t14084 t13845)
(.stop 127 t14085 t13845))
(.right false 331250000000000000000000000
(.stop 191 t14076 t14040)
(.stop 191 t14076 t14041)))
(.right true 41250000000000000000000000
(.stop 127 t14077 t13845)
(.stop 191 t14077 t13844)))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t14078 t14043)
(.stop 159 t14078 t14042))
(.right false 331250000000000000000000000
(.stop 191 t14078 t14040)
(.stop 191 t14078 t14041)))
(.right true 41250000000000000000000000
(.stop 159 t14079 t13845)
(.left true 935103759765625000000000000
(.stop 159 t14086 t13844)
(.stop 127 t14087 t13844)))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 359 t14076 t13847)
(.left true 809547119140625000000000000
(.stop 191 t14084 t13846)
(.stop 159 t14085 t13846)))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t14078 t14053)
(.stop 159 t14078 t14052))
(.left true 809547119140625000000000000
(.stop 191 t14088 t13846)
(.stop 191 t14089 t13846))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t14077 t13847)
(.stop 159 t14077 t13846))
(.right true 41250000000000000000000000
(.stop 159 t14079 t13847)
(.left true 935103759765625000000000000
(.stop 159 t14086 t13846)
(.stop 127 t14087 t13846))))))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t14080 t13837)
(.stop 95 t14080 t13838))
(.stop 63 t14081 t13898))
(.left true 1141547851562500000000000000
(.right false 397500000000000000000000000
(.stop 127 t14082 t13837)
(.stop 127 t14082 t13838))
(.stop 95 t14083 t13898)))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t14090 t13913)
(.stop 23 t14091 t13913))
(.left true 1619628906250000000000000000
(.stop 47 t14092 t13913)
(.stop 31 t14093 t13913)))
(.left false 625000000000000000000000000
(.stop 23 t14094 t13913)
(.stop 23 t14095 t13913)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t14096 t13913)
(.stop 15 t14097 t13913))
(.left false 625000000000000000000000000
(.stop 15 t14098 t13913)
(.stop 15 t14099 t13913))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t14100 t13833)
(.stop 63 t14100 t13898))
(.stop 31 t14101 t13913))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t14102 t13833)
(.stop 47 t14103 t13833))
(.left false 937500000000000000000000000
(.stop 47 t14102 t13898)
(.stop 47 t14103 t13898)))
(.stop 47 t14104 t13913)))
(.left false 875000000000000000000000000
(.stop 31 t14105 t13913)
(.left true 2392285156250000000000000000
(.stop 23 t14106 t13913)
(.stop 23 t14107 t13913))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t14108 t13913)
(.stop 15 t14109 t13913))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t14110 t13913)
(.stop 15 t14111 t13913))
(.left true 4401191406250000000000000000
(.stop 15 t14112 t13913)
(.stop 11 t14113 t13913))))))))

theorem tree01_ok : Route.test 92 359 61747081101758 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t13892 t13848)
(.right true 76250000000000000000000000
(.stop 63 t13892 t13849)
(.stop 95 t13892 t13850)))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t13893 t13848)
(.stop 95 t13893 t14114))
(.stop 95 t13894 t14115)))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13892 t13856)
(.stop 255 t13892 t13857))
(.right true 76250000000000000000000000
(.stop 95 t13892 t13859)
(.left false 62500000000000000000000000
(.stop 127 t14116 t13860)
(.stop 127 t14117 t13860))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t14118 t13854)
(.stop 95 t14119 t13854))
(.left false 62500000000000000000000000
(.stop 95 t14118 t13858)
(.stop 127 t14119 t13858)))
(.left false 62500000000000000000000000
(.stop 95 t14120 t14121)
(.right false 198750000000000000000000000
(.stop 95 t14122 t13854)
(.stop 95 t14122 t13858))))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13895 t13851)
(.stop 95 t13895 t13852))
(.right true 76250000000000000000000000
(.stop 95 t13895 t13849)
(.left false 187500000000000000000000000
(.stop 95 t13899 t13850)
(.stop 95 t13900 t13850))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13895 t13856)
(.left false 187500000000000000000000000
(.stop 127 t13899 t13857)
(.right true 102812500000000000000000000
(.stop 95 t13900 t13882)
(.stop 95 t13900 t13883))))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13899 t13859)
(.left true 74316406250000000000000000
(.stop 95 t14123 t13860)
(.stop 127 t14124 t13860)))
(.right true 76250000000000000000000000
(.stop 95 t13900 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13900 t13861)
(.stop 95 t13900 t13862))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t13901 t13848)
(.stop 95 t13902 t13848))
(.left false 187500000000000000000000000
(.stop 95 t13901 t14114)
(.right true 76250000000000000000000000
(.stop 63 t13902 t13849)
(.stop 95 t13902 t13850))))
(.left false 187500000000000000000000000
(.stop 95 t13903 t14115)
(.right false 66250000000000000000000000
(.stop 95 t13904 t13848)
(.stop 95 t13904 t14114))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13901 t13856)
(.stop 95 t13901 t13857))
(.right true 76250000000000000000000000
(.stop 63 t13902 t13856)
(.stop 127 t13902 t13857)))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13901 t13859)
(.stop 127 t13901 t13860))
(.right true 76250000000000000000000000
(.stop 95 t13902 t13859)
(.left true 175727539062500000000000000
(.stop 95 t14125 t13860)
(.stop 95 t14126 t13860)))))
(.left false 187500000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t13903 t13854)
(.stop 159 t13903 t13858))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14127 t13854)
(.stop 95 t14128 t13854))
(.left true 291625976562500000000000000
(.stop 127 t14127 t13858)
(.stop 95 t14128 t13858))))))))
(.left false 125000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.left false 62500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14116 t13865)
(.stop 127 t14116 t13866))
(.right true 76250000000000000000000000
(.stop 95 t14117 t13865)
(.stop 159 t14117 t13866)))
(.left false 62500000000000000000000000
(.stop 255 t14116 t13864)
(.left true 74316406250000000000000000
(.stop 127 t14129 t13864)
(.stop 127 t14130 t13864))))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t14118 t13863)
(.stop 95 t14118 t13864))
(.right false 331250000000000000000000000
(.stop 159 t14119 t13863)
(.stop 159 t14119 t13864)))
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.stop 95 t14120 t13863)
(.stop 95 t14120 t13864))
(.left true 291625976562500000000000000
(.stop 127 t14131 t14132)
(.stop 95 t14133 t14132)))))
(.left true 132265625000000000000000000
(.left false 62500000000000000000000000
(.left true 74316406250000000000000000
(.stop 127 t14134 t13877)
(.stop 127 t14135 t13877))
(.left true 74316406250000000000000000
(.stop 127 t14129 t13877)
(.right true 76250000000000000000000000
(.stop 95 t14130 t13878)
(.stop 127 t14130 t13879))))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.stop 159 t14118 t13877)
(.left true 175727539062500000000000000
(.stop 95 t14136 t13877)
(.stop 95 t14137 t13877)))
(.left false 62500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14138 t13877)
(.stop 95 t14139 t13877))
(.left true 291625976562500000000000000
(.stop 95 t14131 t13877)
(.stop 95 t14133 t13877))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13899 t13865)
(.left true 74316406250000000000000000
(.stop 95 t14123 t13866)
(.stop 127 t14124 t13866)))
(.left true 74316406250000000000000000
(.stop 127 t14123 t13864)
(.right true 76250000000000000000000000
(.stop 95 t14124 t13869)
(.stop 127 t14124 t13870))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13900 t13865)
(.left true 74316406250000000000000000
(.stop 127 t14140 t13866)
(.stop 127 t14141 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t13900 t13869)
(.left true 74316406250000000000000000
(.stop 127 t14140 t13870)
(.stop 127 t14141 t13870)))))
(.left false 187500000000000000000000000
(.left true 74316406250000000000000000
(.stop 159 t14123 t13877)
(.right true 76250000000000000000000000
(.stop 95 t14124 t13878)
(.left true 98461914062500000000000000
(.stop 127 t14142 t13879)
(.stop 127 t14143 t13879))))
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14140 t13878)
(.stop 127 t14140 t13879))
(.right true 76250000000000000000000000
(.stop 95 t14141 t13878)
(.right false 463750000000000000000000000
(.stop 127 t14141 t14144)
(.stop 127 t14141 t14145))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t14146 t13863)
(.stop 95 t14147 t13863))
(.left true 175727539062500000000000000
(.stop 127 t14146 t13864)
(.stop 95 t14147 t13864)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13902 t13865)
(.left true 175727539062500000000000000
(.stop 95 t14125 t13866)
(.stop 95 t14126 t13866)))
(.left true 175727539062500000000000000
(.stop 127 t14125 t13864)
(.stop 127 t14126 t13864))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t14148 t13863)
(.stop 95 t14148 t13864))
(.right false 331250000000000000000000000
(.stop 95 t14149 t13863)
(.stop 95 t14149 t13864)))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t14127 t13863)
(.stop 127 t14127 t13864))
(.right false 331250000000000000000000000
(.stop 127 t14128 t13863)
(.stop 159 t14128 t13864)))))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t14146 t13877)
(.stop 127 t14147 t13877))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14125 t13878)
(.stop 127 t14125 t13879))
(.right true 76250000000000000000000000
(.stop 63 t14126 t13878)
(.stop 127 t14126 t13879))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t14148 t13877)
(.right false 463750000000000000000000000
(.stop 95 t14149 t14150)
(.stop 95 t14149 t14151)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14127 t13878)
(.stop 191 t14127 t13879))
(.right true 76250000000000000000000000
(.stop 63 t14128 t13878)
(.right false 463750000000000000000000000
(.stop 127 t14128 t14144)
(.stop 127 t14128 t14145))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13906 t14115)
(.left false 62500000000000000000000000
(.stop 63 t14152 t14121)
(.stop 63 t14153 t14121)))
(.stop 63 t13907 t14154))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t13909 t14115)
(.stop 95 t13910 t14115))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14155 t14121)
(.stop 63 t14156 t14121))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 63 t14157 t13854)
(.stop 95 t14157 t13858))
(.stop 63 t14158 t14121))))
(.right false 132500000000000000000000000
(.stop 63 t13911 t14115)
(.left false 187500000000000000000000000
(.stop 63 t14159 t14121)
(.stop 63 t14160 t14121)))))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t14152 t14132)
(.left true 446157226562500000000000000
(.stop 95 t14161 t14132)
(.stop 63 t14162 t14132)))
(.left false 62500000000000000000000000
(.stop 95 t14152 t13877)
(.left true 446157226562500000000000000
(.stop 95 t14161 t13877)
(.stop 63 t14162 t13877))))
(.right false 397500000000000000000000000
(.stop 63 t13907 t14132)
(.left false 62500000000000000000000000
(.stop 63 t14163 t13877)
(.stop 63 t14164 t13877))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14155 t14132)
(.stop 63 t14156 t14132))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t14157 t13863)
(.stop 95 t14157 t13864))
(.stop 127 t14158 t14132)))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14155 t13877)
(.stop 95 t14156 t13877))
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.stop 95 t14157 t14150)
(.right true 76250000000000000000000000
(.stop 63 t14157 t14165)
(.stop 95 t14157 t14145)))
(.right false 463750000000000000000000000
(.stop 95 t14158 t14150)
(.stop 95 t14158 t14151)))))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t14159 t14132)
(.stop 95 t14160 t14132))
(.left false 187500000000000000000000000
(.stop 95 t14159 t13877)
(.left true 639321289062500000000000000
(.stop 95 t14166 t13877)
(.stop 63 t14167 t13877)))))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.stop 63 t14168 t14154)
(.left true 1001503906250000000000000000
(.stop 47 t13912 t14169)
(.stop 47 t13914 t14169)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t13915 t14154)
(.stop 47 t13916 t14154))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 47 t13915 t14132)
(.stop 47 t13915 t13877))
(.stop 47 t13916 t14169))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13917 t13851)
(.stop 95 t13917 t13852))
(.right true 76250000000000000000000000
(.stop 95 t13917 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13917 t14170)
(.stop 95 t13917 t14171))))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13918 t13851)
(.left false 312500000000000000000000000
(.stop 95 t13922 t13852)
(.stop 95 t13923 t13852)))
(.right true 76250000000000000000000000
(.stop 95 t13918 t13849)
(.left false 312500000000000000000000000
(.stop 127 t13922 t13850)
(.stop 159 t13923 t13850))))
(.left false 312500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t13920 t13848)
(.right true 76250000000000000000000000
(.stop 63 t13920 t13849)
(.stop 95 t13920 t13850)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13921 t13851)
(.stop 95 t13921 t13852))
(.right true 76250000000000000000000000
(.stop 95 t13921 t13849)
(.left true 291625976562500000000000000
(.stop 95 t14172 t13850)
(.stop 95 t14173 t13850)))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13917 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13917 t13882)
(.stop 127 t13917 t13883)))
(.right true 76250000000000000000000000
(.stop 95 t13917 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13917 t13861)
(.left false 312500000000000000000000000
(.stop 127 t14174 t13862)
(.stop 127 t14175 t13862)))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13918 t13856)
(.left false 312500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13922 t13882)
(.stop 95 t13922 t13883))
(.right true 102812500000000000000000000
(.stop 95 t13923 t13882)
(.stop 127 t13923 t13883))))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13922 t13859)
(.left true 175727539062500000000000000
(.stop 127 t14176 t13860)
(.stop 127 t14177 t13860)))
(.right true 76250000000000000000000000
(.stop 95 t13923 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13923 t13861)
(.stop 127 t13923 t13862)))))
(.left false 312500000000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13920 t13856)
(.left true 291625976562500000000000000
(.stop 95 t14178 t13857)
(.stop 95 t14179 t13857)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14178 t13859)
(.stop 127 t14178 t13860))
(.right true 76250000000000000000000000
(.stop 63 t14179 t13859)
(.stop 95 t14179 t13860))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13921 t13856)
(.left true 291625976562500000000000000
(.stop 159 t14172 t13857)
(.stop 127 t14173 t13857)))
(.right true 76250000000000000000000000
(.stop 95 t13921 t13859)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14172 t13861)
(.stop 95 t14172 t13862))
(.right true 102812500000000000000000000
(.stop 95 t14173 t13861)
(.stop 127 t14173 t13862)))))))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13924 t13851)
(.stop 95 t13924 t13852))
(.right true 76250000000000000000000000
(.stop 95 t13924 t13849)
(.stop 255 t13924 t13850)))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13925 t13851)
(.right true 102812500000000000000000000
(.stop 95 t13925 t14180)
(.stop 95 t13925 t14181)))
(.right true 76250000000000000000000000
(.stop 95 t13925 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13925 t14170)
(.stop 127 t13925 t14171))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13926 t13851)
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14182 t13852)
(.stop 95 t14183 t13852))
(.left true 291625976562500000000000000
(.stop 95 t14184 t13852)
(.stop 127 t14185 t13852))))
(.right true 76250000000000000000000000
(.stop 95 t13926 t13849)
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t14182 t13850)
(.stop 127 t14183 t13850))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14184 t14170)
(.stop 95 t14184 t14171))
(.right true 102812500000000000000000000
(.stop 95 t14185 t14170)
(.stop 95 t14185 t14171))))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13924 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13924 t13882)
(.stop 127 t13924 t13883)))
(.right true 76250000000000000000000000
(.stop 95 t13924 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13924 t13861)
(.stop 127 t13924 t13862))))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13925 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13925 t13882)
(.right false 165625000000000000000000000
(.stop 127 t13925 t14186)
(.stop 127 t13925 t14187))))
(.right true 76250000000000000000000000
(.stop 127 t13926 t13856)
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14182 t13882)
(.stop 95 t14182 t13883))
(.right true 102812500000000000000000000
(.stop 95 t14183 t13882)
(.stop 127 t14183 t13883)))
(.right true 102812500000000000000000000
(.stop 95 t13930 t13882)
(.left true 291625976562500000000000000
(.stop 127 t14184 t13883)
(.right false 165625000000000000000000000
(.stop 127 t14185 t14186)
(.stop 127 t14185 t14187)))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13925 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13925 t13861)
(.left false 437500000000000000000000000
(.stop 159 t14188 t13862)
(.stop 159 t14189 t13862))))
(.right true 76250000000000000000000000
(.stop 127 t13926 t13859)
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14182 t13861)
(.stop 127 t14182 t13862))
(.right true 102812500000000000000000000
(.stop 95 t14183 t13861)
(.stop 159 t14183 t13862)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14184 t13861)
(.stop 127 t14184 t13862))
(.right true 102812500000000000000000000
(.stop 95 t14185 t13861)
(.right false 231875000000000000000000000
(.stop 127 t14185 t14190)
(.stop 159 t14185 t14191)))))))))))
(.left false 375000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13917 t13865)
(.left false 312500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14174 t13871)
(.stop 127 t14174 t13872))
(.right true 102812500000000000000000000
(.stop 95 t14175 t13871)
(.stop 127 t14175 t13872))))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14174 t13869)
(.left true 74316406250000000000000000
(.stop 127 t14192 t13870)
(.stop 159 t14193 t13870)))
(.right true 76250000000000000000000000
(.stop 95 t14175 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14175 t13888)
(.stop 127 t14175 t13889)))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13922 t13865)
(.left true 175727539062500000000000000
(.stop 127 t14176 t13866)
(.stop 127 t14177 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t13922 t13869)
(.left true 175727539062500000000000000
(.stop 127 t14176 t13870)
(.stop 127 t14177 t13870))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13923 t13865)
(.left true 175727539062500000000000000
(.stop 127 t14194 t13866)
(.stop 127 t14195 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t13923 t13869)
(.left true 175727539062500000000000000
(.stop 127 t14194 t13870)
(.stop 127 t14195 t13870)))))
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14178 t13865)
(.stop 127 t14178 t13866))
(.right true 76250000000000000000000000
(.stop 63 t14179 t13865)
(.stop 127 t14179 t13866)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14178 t13869)
(.stop 127 t14178 t13870))
(.right true 76250000000000000000000000
(.stop 63 t14179 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14179 t13888)
(.stop 127 t14179 t13889)))))
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14172 t13865)
(.stop 191 t14172 t13866))
(.right true 76250000000000000000000000
(.stop 63 t14173 t13865)
(.right true 102812500000000000000000000
(.stop 95 t14173 t13871)
(.stop 127 t14173 t13872))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14172 t13869)
(.stop 191 t14172 t13870))
(.right true 76250000000000000000000000
(.stop 95 t14173 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14173 t13888)
(.stop 191 t14173 t13889))))))))
(.left true 132265625000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14174 t13878)
(.left true 74316406250000000000000000
(.stop 127 t14192 t13879)
(.right false 463750000000000000000000000
(.stop 159 t14193 t14144)
(.stop 127 t14193 t14145))))
(.right true 76250000000000000000000000
(.stop 95 t14175 t13878)
(.left true 74316406250000000000000000
(.stop 159 t14196 t13879)
(.right true 102812500000000000000000000
(.stop 95 t14197 t13880)
(.stop 159 t14197 t13881)))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14176 t13878)
(.stop 159 t14176 t13879))
(.right true 76250000000000000000000000
(.stop 95 t14177 t13878)
(.stop 159 t14177 t13879)))
(.right true 76250000000000000000000000
(.stop 95 t13923 t13878)
(.left true 175727539062500000000000000
(.stop 159 t14194 t13879)
(.right false 463750000000000000000000000
(.stop 127 t14195 t14144)
(.stop 127 t14195 t14145)))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14178 t13878)
(.right false 463750000000000000000000000
(.stop 127 t14178 t14144)
(.stop 127 t14178 t14145)))
(.right true 76250000000000000000000000
(.stop 63 t14179 t13878)
(.right false 463750000000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t14198 t14144)
(.stop 127 t14199 t14144))
(.left false 281250000000000000000000000
(.stop 127 t14198 t14145)
(.stop 127 t14199 t14145)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14172 t13878)
(.right false 463750000000000000000000000
(.stop 159 t14172 t14144)
(.stop 159 t14172 t14145)))
(.right true 76250000000000000000000000
(.stop 95 t14173 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14173 t14200)
(.stop 255 t14173 t13890))
(.left true 326636962890625000000000000
(.stop 127 t14201 t14145)
(.stop 191 t14202 t14145)))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13924 t13865)
(.right true 102812500000000000000000000
(.stop 95 t13924 t13871)
(.stop 159 t13924 t13872)))
(.right true 76250000000000000000000000
(.stop 95 t13924 t13869)
(.right true 102812500000000000000000000
(.stop 95 t13924 t13888)
(.stop 159 t13924 t13889))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13925 t13865)
(.right true 102812500000000000000000000
(.stop 127 t13925 t13871)
(.left false 437500000000000000000000000
(.stop 159 t14188 t13872)
(.stop 191 t14189 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t13925 t13869)
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t14203 t13870)
(.stop 159 t14204 t13870))
(.right true 102812500000000000000000000
(.stop 95 t14189 t13888)
(.stop 191 t14189 t13889)))))
(.right false 331250000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14182 t13865)
(.right true 102812500000000000000000000
(.stop 95 t14182 t13871)
(.stop 127 t14182 t13872)))
(.right true 76250000000000000000000000
(.stop 95 t14183 t13865)
(.right true 102812500000000000000000000
(.stop 95 t14183 t13871)
(.left true 326636962890625000000000000
(.stop 127 t14205 t13872)
(.stop 127 t14206 t13872)))))
(.right true 76250000000000000000000000
(.stop 95 t13930 t13865)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14184 t13871)
(.stop 159 t14184 t13872))
(.right true 102812500000000000000000000
(.stop 95 t14185 t13871)
(.left true 326636962890625000000000000
(.stop 127 t14207 t13872)
(.stop 159 t14208 t13872))))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14182 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14182 t13888)
(.stop 127 t14182 t13889)))
(.right true 76250000000000000000000000
(.stop 95 t14183 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14183 t13888)
(.left true 326636962890625000000000000
(.stop 127 t14205 t13889)
(.stop 127 t14206 t13889)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14184 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14184 t13888)
(.stop 159 t14184 t13889)))
(.right true 76250000000000000000000000
(.stop 95 t14185 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14185 t13888)
(.left true 326636962890625000000000000
(.stop 127 t14207 t13889)
(.stop 159 t14208 t13889)))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13924 t13878)
(.right true 102812500000000000000000000
(.stop 127 t13924 t13880)
(.left true 74316406250000000000000000
(.stop 127 t14209 t13881)
(.right false 463750000000000000000000000
(.stop 127 t14210 t13890)
(.stop 127 t14210 t13891)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13925 t13878)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14211 t13880)
(.right false 463750000000000000000000000
(.stop 127 t14211 t13890)
(.stop 127 t14211 t13891)))
(.left false 437500000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t14204 t14144)
(.stop 127 t14204 t14145))
(.right false 463750000000000000000000000
(.stop 159 t14212 t14144)
(.stop 127 t14212 t14145)))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14182 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14182 t14200)
(.stop 159 t14182 t13890))
(.stop 191 t14182 t14145)))
(.right true 76250000000000000000000000
(.stop 95 t14183 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14183 t14200)
(.left true 326636962890625000000000000
(.stop 127 t14205 t13890)
(.stop 159 t14206 t13890)))
(.right true 102812500000000000000000000
(.stop 95 t14183 t14213)
(.left true 326636962890625000000000000
(.stop 127 t14205 t13891)
(.stop 159 t14206 t13891))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14184 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14184 t14200)
(.stop 159 t14184 t13890))
(.stop 191 t14184 t14145)))
(.right true 76250000000000000000000000
(.stop 95 t14185 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14185 t14200)
(.left true 326636962890625000000000000
(.stop 159 t14207 t13890)
(.stop 191 t14208 t13890)))
(.right true 102812500000000000000000000
(.stop 95 t14185 t14213)
(.left true 326636962890625000000000000
(.stop 127 t14207 t13891)
(.stop 191 t14208 t13891))))))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14214 t14115)
(.stop 63 t14215 t14115))
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t14216 t13848)
(.stop 95 t14216 t14114))
(.stop 95 t14217 t14115)))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t14214 t13854)
(.stop 127 t14214 t13858))
(.right false 198750000000000000000000000
(.stop 63 t14215 t13854)
(.stop 95 t14215 t13858)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14216 t13856)
(.stop 95 t14216 t13857))
(.stop 95 t14217 t13854))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14216 t13859)
(.stop 127 t14216 t13860))
(.right true 76250000000000000000000000
(.stop 63 t14217 t13859)
(.stop 95 t14217 t13860))))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13934 t14115)
(.stop 95 t13934 t14121))
(.right false 132500000000000000000000000
(.stop 95 t13935 t14115)
(.left true 639321289062500000000000000
(.stop 95 t14218 t14121)
(.stop 63 t14219 t14121)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t14214 t13865)
(.stop 95 t14214 t13866))
(.right true 76250000000000000000000000
(.stop 63 t14214 t13869)
(.stop 127 t14214 t13870)))
(.right false 331250000000000000000000000
(.stop 95 t14215 t13863)
(.right true 76250000000000000000000000
(.stop 63 t14215 t13869)
(.stop 95 t14215 t13870))))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t14216 t13865)
(.right true 102812500000000000000000000
(.stop 95 t14216 t13871)
(.stop 127 t14216 t13872)))
(.right true 76250000000000000000000000
(.stop 63 t14216 t13869)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14220 t13888)
(.stop 127 t14220 t13889))
(.right true 102812500000000000000000000
(.stop 95 t14221 t13888)
(.stop 127 t14221 t13889)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t14217 t13865)
(.left true 490826416015625000000000000
(.stop 95 t14222 t13866)
(.stop 95 t14223 t13866)))
(.right true 76250000000000000000000000
(.stop 63 t14217 t13869)
(.left true 490826416015625000000000000
(.stop 191 t14222 t13870)
(.stop 95 t14223 t13870))))))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14214 t13878)
(.right false 463750000000000000000000000
(.left false 281250000000000000000000000
(.stop 95 t14224 t14144)
(.stop 127 t14225 t14144))
(.left false 281250000000000000000000000
(.stop 127 t14224 t14145)
(.stop 191 t14225 t14145))))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t14215 t14226)
(.left false 281250000000000000000000000
(.stop 95 t14227 t14144)
(.stop 95 t14228 t14144)))
(.left false 281250000000000000000000000
(.stop 95 t14227 t14151)
(.right true 76250000000000000000000000
(.stop 63 t14228 t14165)
(.stop 127 t14228 t14145)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14216 t13878)
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14220 t14200)
(.stop 159 t14220 t13890))
(.left false 343750000000000000000000000
(.stop 127 t14229 t14144)
(.stop 191 t14230 t14144)))
(.left true 403902587890625000000000000
(.left false 343750000000000000000000000
(.stop 127 t14231 t14145)
(.stop 191 t14232 t14145))
(.left false 343750000000000000000000000
(.stop 127 t14229 t14145)
(.right true 102812500000000000000000000
(.stop 95 t14230 t14213)
(.stop 159 t14230 t13891))))))
(.right true 76250000000000000000000000
(.stop 63 t14217 t13878)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.left false 343750000000000000000000000
(.stop 95 t14233 t14144)
(.stop 127 t14234 t14144))
(.left false 343750000000000000000000000
(.stop 95 t14235 t14144)
(.stop 127 t14236 t14144)))
(.left true 490826416015625000000000000
(.left false 343750000000000000000000000
(.stop 127 t14233 t14145)
(.stop 255 t14234 t14145))
(.left false 343750000000000000000000000
(.stop 95 t14235 t14145)
(.stop 159 t14236 t14145))))))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t14237 t14132)
(.stop 63 t14238 t14132))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t14218 t13863)
(.stop 127 t14218 t13864))
(.stop 63 t14219 t14132)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.right false 463750000000000000000000000
(.stop 95 t14237 t14150)
(.stop 95 t14237 t14151))
(.stop 63 t14238 t13877))
(.left true 639321289062500000000000000
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t14239 t14150)
(.stop 95 t14240 t14150))
(.left true 587408447265625000000000000
(.right true 76250000000000000000000000
(.stop 63 t14239 t14165)
(.stop 127 t14239 t14145))
(.stop 95 t14240 t14151)))
(.stop 95 t14219 t13877))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t14241 t13848)
(.right true 76250000000000000000000000
(.stop 63 t14241 t13849)
(.stop 95 t14241 t13850)))
(.right false 66250000000000000000000000
(.stop 95 t14242 t13848)
(.stop 127 t14242 t14114)))
(.right false 66250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t13938 t13851)
(.stop 95 t13938 t13852))
(.stop 127 t13939 t13848))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13938 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13938 t14170)
(.stop 95 t13938 t14171)))
(.right true 76250000000000000000000000
(.stop 95 t13939 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13939 t14170)
(.stop 95 t13939 t14171))))))
(.right false 198750000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 63 t14241 t13856)
(.right true 102812500000000000000000000
(.stop 95 t14241 t13882)
(.stop 95 t14241 t13883)))
(.right true 76250000000000000000000000
(.stop 63 t14242 t13856)
(.stop 127 t14242 t13857)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13938 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13938 t13882)
(.right false 165625000000000000000000000
(.stop 127 t13938 t14186)
(.stop 127 t13938 t14187))))
(.right true 76250000000000000000000000
(.stop 95 t13939 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13939 t13882)
(.left true 490826416015625000000000000
(.stop 127 t14243 t13883)
(.stop 95 t14244 t13883))))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14241 t13859)
(.right true 102812500000000000000000000
(.stop 95 t14241 t13861)
(.left true 403902587890625000000000000
(.stop 127 t14245 t13862)
(.stop 127 t14246 t13862))))
(.right true 76250000000000000000000000
(.stop 63 t14242 t13859)
(.right true 102812500000000000000000000
(.stop 95 t14242 t13861)
(.stop 127 t14242 t13862))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13938 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13938 t13861)
(.left true 403902587890625000000000000
(.stop 255 t14247 t13862)
(.right false 231875000000000000000000000
(.stop 127 t14248 t14190)
(.stop 127 t14248 t14191)))))
(.right true 76250000000000000000000000
(.stop 95 t13939 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13939 t13861)
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 95 t14249 t13862)
(.stop 127 t14250 t13862))
(.stop 127 t14244 t13862))))))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13943 t14115)
(.stop 63 t13944 t14115))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t13941 t13848)
(.stop 95 t13941 t14114))
(.stop 63 t13942 t14115)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t13943 t13854)
(.stop 127 t13943 t13858))
(.stop 63 t13944 t14121))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13941 t13856)
(.stop 127 t13941 t13857))
(.right true 76250000000000000000000000
(.stop 63 t13941 t13859)
(.left true 587408447265625000000000000
(.stop 127 t14251 t13860)
(.stop 95 t14252 t13860))))
(.right false 198750000000000000000000000
(.stop 63 t13942 t13854)
(.stop 95 t13942 t13858))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14241 t13865)
(.right true 102812500000000000000000000
(.stop 95 t14241 t13871)
(.left true 403902587890625000000000000
(.stop 159 t14245 t13872)
(.stop 159 t14246 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t14241 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14241 t13888)
(.left true 403902587890625000000000000
(.stop 255 t14245 t13889)
(.left false 406250000000000000000000000
(.stop 127 t14253 t13889)
(.stop 159 t14254 t13889))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14242 t13865)
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14255 t13871)
(.stop 127 t14255 t13872))
(.right true 102812500000000000000000000
(.stop 95 t14256 t13871)
(.stop 95 t14256 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t14242 t13869)
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14255 t13888)
(.left false 406250000000000000000000000
(.stop 127 t14257 t13889)
(.stop 127 t14258 t13889)))
(.left false 406250000000000000000000000
(.stop 127 t14259 t13870)
(.stop 255 t14260 t13870))))))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13938 t13865)
(.right true 102812500000000000000000000
(.stop 95 t13938 t13871)
(.left true 403902587890625000000000000
(.left false 468750000000000000000000000
(.stop 159 t14261 t13872)
(.stop 159 t14262 t13872))
(.left false 468750000000000000000000000
(.stop 159 t14263 t13872)
(.stop 255 t14264 t13872)))))
(.right true 76250000000000000000000000
(.stop 95 t13938 t13869)
(.right true 102812500000000000000000000
(.stop 95 t13938 t13888)
(.left true 403902587890625000000000000
(.left false 468750000000000000000000000
(.stop 159 t14261 t13889)
(.stop 191 t14262 t13889))
(.left false 468750000000000000000000000
(.stop 255 t14263 t13889)
(.right true 120078125000000000000000000
(.stop 95 t14264 t14265)
(.stop 191 t14264 t14266)))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13939 t13865)
(.right true 102812500000000000000000000
(.stop 95 t13939 t13871)
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 127 t14249 t13872)
(.stop 191 t14250 t13872))
(.left false 468750000000000000000000000
(.stop 127 t14267 t13872)
(.stop 159 t14268 t13872)))))
(.right true 76250000000000000000000000
(.stop 95 t13939 t13869)
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14243 t13888)
(.left false 468750000000000000000000000
(.stop 191 t14249 t13889)
(.right false 364375000000000000000000000
(.stop 159 t14250 t14269)
(.stop 255 t14250 t14270))))
(.right true 102812500000000000000000000
(.stop 95 t14244 t13888)
(.left false 468750000000000000000000000
(.stop 159 t14267 t13889)
(.right false 364375000000000000000000000
(.stop 159 t14268 t14269)
(.stop 191 t14268 t14270)))))))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14241 t13878)
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14245 t14200)
(.stop 319 t14245 t13890))
(.right true 102812500000000000000000000
(.stop 95 t14246 t14200)
(.left false 406250000000000000000000000
(.stop 159 t14253 t13890)
(.stop 255 t14254 t13890))))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14245 t14213)
(.stop 359 t14245 t13891))
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14253 t14213)
(.stop 191 t14253 t13891))
(.right true 102812500000000000000000000
(.stop 95 t14254 t14213)
(.right true 120078125000000000000000000
(.stop 95 t14254 t14271)
(.stop 191 t14254 t14272)))))))
(.right true 76250000000000000000000000
(.stop 95 t14242 t13878)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14257 t14200)
(.stop 127 t14257 t13890))
(.right true 102812500000000000000000000
(.stop 95 t14258 t14200)
(.stop 255 t14258 t13890)))
(.left false 406250000000000000000000000
(.stop 191 t14259 t14144)
(.right true 102812500000000000000000000
(.stop 95 t14260 t14200)
(.stop 159 t14260 t13890))))
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14257 t14213)
(.stop 191 t14257 t13891))
(.right true 102812500000000000000000000
(.stop 95 t14258 t14213)
(.left true 468190002441406250000000000
(.stop 359 t14273 t13891)
(.right true 120078125000000000000000000
(.stop 95 t14274 t14271)
(.stop 191 t14274 t14272)))))
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14259 t14213)
(.stop 159 t14259 t13891))
(.right true 102812500000000000000000000
(.stop 95 t14260 t14213)
(.left true 514066467285156250000000000
(.stop 319 t14275 t13891)
(.stop 159 t14276 t13891))))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13938 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13938 t14200)
(.left true 403902587890625000000000000
(.left false 468750000000000000000000000
(.stop 159 t14261 t13890)
(.stop 191 t14262 t13890))
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14263 t14277)
(.stop 191 t14263 t14278))
(.right true 120078125000000000000000000
(.stop 95 t14264 t14277)
(.stop 255 t14264 t14278)))))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14247 t14213)
(.left false 468750000000000000000000000
(.stop 191 t14261 t13891)
(.stop 191 t14262 t13891)))
(.right true 102812500000000000000000000
(.stop 95 t14248 t14213)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14263 t14271)
(.stop 255 t14263 t14272))
(.right true 120078125000000000000000000
(.stop 95 t14264 t14271)
(.stop 319 t14264 t14272)))))))
(.right true 76250000000000000000000000
(.stop 95 t13939 t13878)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14243 t14200)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14249 t14277)
(.stop 359 t14249 t14278))
(.right true 120078125000000000000000000
(.stop 95 t14250 t14277)
(.right false 430625000000000000000000000
(.stop 191 t14250 t14279)
(.stop 319 t14250 t14280)))))
(.right true 102812500000000000000000000
(.stop 95 t14244 t14200)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14267 t14277)
(.stop 255 t14267 t14278))
(.right true 120078125000000000000000000
(.stop 95 t14268 t14277)
(.right false 430625000000000000000000000
(.stop 191 t14268 t14279)
(.stop 255 t14268 t14280))))))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14243 t14213)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14249 t14271)
(.left true 468190002441406250000000000
(.stop 255 t14281 t14272)
(.right false 496875000000000000000000000
(.stop 191 t14282 t14283)
(.stop 255 t14282 t14284))))
(.right true 120078125000000000000000000
(.stop 127 t14250 t14271)
(.left true 468190002441406250000000000
(.stop 319 t14285 t14272)
(.right false 496875000000000000000000000
(.stop 255 t14286 t14283)
(.stop 319 t14286 t14284))))))
(.left false 468750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14267 t14213)
(.left true 514066467285156250000000000
(.right true 120078125000000000000000000
(.stop 95 t14287 t14271)
(.right false 496875000000000000000000000
(.stop 159 t14287 t14283)
(.stop 191 t14287 t14284)))
(.right true 120078125000000000000000000
(.stop 95 t14288 t14271)
(.stop 319 t14288 t14272))))
(.right true 102812500000000000000000000
(.stop 95 t14268 t14213)
(.left true 514066467285156250000000000
(.right true 120078125000000000000000000
(.stop 95 t14289 t14271)
(.right false 496875000000000000000000000
(.stop 255 t14289 t14283)
(.stop 359 t14289 t14284)))
(.right true 120078125000000000000000000
(.stop 95 t14290 t14271)
(.right false 496875000000000000000000000
(.stop 191 t14290 t14283)
(.stop 319 t14290 t14284))))))))))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 63 t13943 t13865)
(.stop 127 t13943 t13866))
(.right true 76250000000000000000000000
(.stop 63 t13943 t13869)
(.left true 587408447265625000000000000
(.stop 127 t14291 t13870)
(.stop 95 t14292 t13870))))
(.stop 95 t13944 t14132))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13941 t13865)
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14251 t13871)
(.stop 127 t14251 t13872))
(.stop 95 t14252 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t13941 t13869)
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14251 t13888)
(.left false 468750000000000000000000000
(.stop 127 t14293 t13889)
(.stop 127 t14294 t13889)))
(.stop 127 t14252 t13870))))
(.right false 331250000000000000000000000
(.stop 95 t13942 t13863)
(.stop 127 t13942 t13864))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13943 t13878)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.left false 406250000000000000000000000
(.stop 95 t14295 t14144)
(.stop 127 t14296 t14144))
(.stop 95 t14292 t14144))
(.left true 587408447265625000000000000
(.left false 406250000000000000000000000
(.stop 127 t14295 t14145)
(.right true 102812500000000000000000000
(.stop 95 t14296 t14213)
(.stop 159 t14296 t13891)))
(.stop 127 t14292 t14145))))
(.left true 693648681640625000000000000
(.stop 95 t14297 t13877)
(.stop 63 t14298 t13877)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13941 t13878)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.left false 468750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14293 t14200)
(.stop 159 t14293 t13890))
(.right true 102812500000000000000000000
(.stop 95 t14294 t14200)
(.left true 562357482910156250000000000
(.stop 191 t14299 t13890)
(.stop 127 t14300 t13890))))
(.left false 468750000000000000000000000
(.stop 95 t14301 t14144)
(.stop 127 t14302 t14144)))
(.left true 587408447265625000000000000
(.left false 468750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14293 t14213)
(.left true 562357482910156250000000000
(.stop 191 t14303 t13891)
(.stop 127 t14304 t13891)))
(.right true 102812500000000000000000000
(.stop 95 t14294 t14213)
(.left true 562357482910156250000000000
(.right true 120078125000000000000000000
(.stop 95 t14299 t14271)
(.right false 496875000000000000000000000
(.stop 159 t14299 t14283)
(.stop 191 t14299 t14284)))
(.stop 191 t14300 t13891))))
(.left false 468750000000000000000000000
(.stop 127 t14301 t14145)
(.right true 102812500000000000000000000
(.stop 95 t14302 t14213)
(.stop 159 t14302 t13891))))))
(.right true 76250000000000000000000000
(.stop 95 t13942 t13878)
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 95 t14305 t14144)
(.stop 127 t14305 t14145))
(.stop 95 t14306 t13879)))))))))
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 63 t13945 t14154)
(.stop 47 t13948 t14154))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.stop 63 t13945 t14132)
(.left false 312500000000000000000000000
(.stop 47 t13946 t13877)
(.stop 63 t13947 t13877)))
(.stop 47 t13948 t14169)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t13949 t14154)
(.right false 132500000000000000000000000
(.stop 63 t13950 t14115)
(.stop 63 t13950 t14121)))
(.stop 47 t13953 t14154))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t13949 t14132)
(.stop 95 t13950 t14132))
(.left false 437500000000000000000000000
(.stop 63 t13949 t13877)
(.left true 871118164062500000000000000
(.stop 63 t13951 t13877)
(.stop 47 t13952 t13877))))
(.stop 95 t13953 t14169)))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t13954 t14307)
(.stop 47 t13955 t14307))
(.stop 31 t13956 t14307))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t14308 t14307)
(.stop 23 t14309 t14307))
(.left true 1619628906250000000000000000
(.stop 47 t13958 t14307)
(.stop 23 t13959 t14307)))
(.left false 375000000000000000000000000
(.stop 23 t14310 t14307)
(.stop 23 t14311 t14307))))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t13961 t14307)
(.stop 15 t13962 t14307))
(.left true 3841015625000000000000000000
(.stop 23 t13963 t14307)
(.stop 15 t13964 t14307)))))
(.left true 1291250000000000000000000000
(.left false 750000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13965 t13851)
(.left false 625000000000000000000000000
(.stop 95 t14312 t13852)
(.stop 95 t14313 t13852)))
(.right true 76250000000000000000000000
(.stop 95 t13965 t13849)
(.left false 625000000000000000000000000
(.stop 159 t14312 t13850)
(.stop 159 t14313 t13850))))
(.left false 625000000000000000000000000
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13966 t13851)
(.right true 102812500000000000000000000
(.stop 95 t13966 t14180)
(.stop 95 t13966 t14181)))
(.right true 76250000000000000000000000
(.stop 95 t13967 t13851)
(.left false 562500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t14314 t13852)
(.right true 102812500000000000000000000
(.stop 95 t14315 t14180)
(.stop 95 t14315 t14181)))
(.left true 291625976562500000000000000
(.stop 127 t14316 t13852)
(.right true 102812500000000000000000000
(.stop 95 t14317 t14180)
(.stop 95 t14317 t14181))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13966 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13966 t14170)
(.stop 127 t13966 t14171)))
(.right true 76250000000000000000000000
(.stop 95 t13967 t13849)
(.right true 102812500000000000000000000
(.stop 127 t13967 t14170)
(.left false 562500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14314 t14171)
(.stop 127 t14315 t14171))
(.left true 291625976562500000000000000
(.stop 95 t14316 t14171)
(.right false 99375000000000000000000000
(.stop 127 t14317 t14318)
(.stop 127 t14317 t14319))))))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13968 t13851)
(.right true 102812500000000000000000000
(.stop 95 t13968 t14180)
(.stop 95 t13968 t14181)))
(.right true 76250000000000000000000000
(.stop 95 t13969 t13851)
(.right true 102812500000000000000000000
(.stop 95 t13969 t14180)
(.left false 687500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14320 t14181)
(.stop 127 t14321 t14181))
(.left true 291625976562500000000000000
(.stop 95 t14322 t14181)
(.stop 127 t14323 t14181))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13968 t13849)
(.stop 95 t13969 t13849))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13968 t14170)
(.stop 127 t13968 t14171))
(.right true 102812500000000000000000000
(.stop 127 t13969 t14170)
(.left true 291625976562500000000000000
(.stop 191 t13974 t14171)
(.left false 687500000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t14321 t14318)
(.stop 127 t14321 t14319))
(.right false 99375000000000000000000000
(.stop 127 t14323 t14318)
(.stop 127 t14323 t14319))))))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13965 t13856)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14312 t13882)
(.stop 127 t14312 t13883))
(.right true 102812500000000000000000000
(.stop 95 t14313 t13882)
(.stop 95 t14313 t13883))))
(.right true 76250000000000000000000000
(.stop 95 t13965 t13859)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14312 t13861)
(.stop 127 t14312 t13862))
(.right true 102812500000000000000000000
(.stop 95 t14313 t13861)
(.stop 127 t14313 t13862)))))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13966 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13966 t13882)
(.right false 165625000000000000000000000
(.stop 127 t13966 t14186)
(.stop 127 t13966 t14187))))
(.right true 76250000000000000000000000
(.stop 127 t13967 t13856)
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13972 t13882)
(.stop 95 t13973 t13882))
(.left true 291625976562500000000000000
(.right false 165625000000000000000000000
(.stop 127 t13972 t14186)
(.stop 159 t13972 t14187))
(.left false 562500000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t14315 t14186)
(.stop 127 t14315 t14187))
(.right false 165625000000000000000000000
(.stop 127 t14317 t14186)
(.stop 159 t14317 t14187)))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13966 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13966 t13861)
(.right false 231875000000000000000000000
(.stop 159 t13966 t14190)
(.stop 159 t13966 t14191))))
(.right true 76250000000000000000000000
(.stop 127 t13967 t13859)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13972 t13861)
(.left false 562500000000000000000000000
(.stop 159 t14314 t13862)
(.stop 159 t14316 t13862)))
(.right true 102812500000000000000000000
(.stop 127 t13973 t13861)
(.left false 562500000000000000000000000
(.right false 231875000000000000000000000
(.stop 159 t14315 t14190)
(.stop 159 t14315 t14191))
(.right false 231875000000000000000000000
(.stop 159 t14317 t14190)
(.stop 191 t14317 t14191))))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13968 t13856)
(.stop 127 t13969 t13856))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13968 t13882)
(.right false 165625000000000000000000000
(.stop 127 t13968 t14186)
(.stop 127 t13968 t14187)))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13974 t13882)
(.stop 127 t13975 t13882))
(.right false 165625000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13974 t14186)
(.left false 687500000000000000000000000
(.stop 127 t14321 t14186)
(.stop 159 t14323 t14186)))
(.left true 291625976562500000000000000
(.stop 159 t13974 t14187)
(.left false 687500000000000000000000000
(.stop 159 t14321 t14187)
(.stop 159 t14323 t14187)))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13968 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13968 t13861)
(.right false 231875000000000000000000000
(.stop 127 t13968 t14190)
(.stop 159 t13968 t14191))))
(.right true 76250000000000000000000000
(.stop 127 t13969 t13859)
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13974 t13861)
(.stop 127 t13975 t13861))
(.left true 291625976562500000000000000
(.right false 231875000000000000000000000
(.stop 159 t13974 t14190)
(.stop 159 t13974 t14191))
(.left false 687500000000000000000000000
(.right false 231875000000000000000000000
(.stop 159 t14321 t14190)
(.stop 191 t14321 t14191))
(.right false 231875000000000000000000000
(.stop 159 t14323 t14190)
(.stop 159 t14323 t14191)))))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13965 t13865)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14312 t13871)
(.stop 159 t14312 t13872))
(.right true 102812500000000000000000000
(.stop 95 t14313 t13871)
(.stop 127 t14313 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t13965 t13869)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14312 t13888)
(.stop 159 t14312 t13889))
(.right true 102812500000000000000000000
(.stop 95 t14313 t13888)
(.stop 127 t14313 t13889)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13966 t13865)
(.right true 102812500000000000000000000
(.stop 127 t13966 t13871)
(.left true 175727539062500000000000000
(.stop 127 t14324 t13872)
(.stop 159 t14325 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t13966 t13869)
(.right true 102812500000000000000000000
(.stop 127 t13966 t13888)
(.left true 175727539062500000000000000
(.stop 127 t14324 t13889)
(.stop 159 t14325 t13889)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13972 t13865)
(.stop 95 t13973 t13865))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13972 t13871)
(.left false 562500000000000000000000000
(.stop 159 t14314 t13872)
(.stop 159 t14316 t13872)))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14315 t13871)
(.left true 326636962890625000000000000
(.stop 159 t14326 t13872)
(.stop 191 t14327 t13872)))
(.right true 102812500000000000000000000
(.stop 95 t14317 t13871)
(.right false 298125000000000000000000000
(.stop 191 t14317 t14328)
(.stop 191 t14317 t14329))))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13972 t13869)
(.stop 95 t13973 t13869))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13972 t13888)
(.left false 562500000000000000000000000
(.stop 159 t14314 t13889)
(.stop 159 t14316 t13889)))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14315 t13888)
(.left true 326636962890625000000000000
(.stop 159 t14326 t13889)
(.stop 191 t14327 t13889)))
(.right true 102812500000000000000000000
(.stop 127 t14317 t13888)
(.left true 326636962890625000000000000
(.stop 159 t14330 t13889)
(.stop 191 t14331 t13889))))))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13968 t13865)
(.right true 102812500000000000000000000
(.stop 127 t13968 t13871)
(.left true 175727539062500000000000000
(.stop 127 t14332 t13872)
(.stop 159 t14333 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t13968 t13869)
(.right true 102812500000000000000000000
(.stop 127 t13968 t13888)
(.stop 191 t13968 t13889))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13969 t13865)
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13974 t13871)
(.stop 127 t13975 t13871))
(.left true 291625976562500000000000000
(.left false 687500000000000000000000000
(.stop 159 t14320 t13872)
(.stop 159 t14322 t13872))
(.left false 687500000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t14321 t14328)
(.stop 159 t14321 t14329))
(.stop 255 t14323 t13872)))))
(.right true 76250000000000000000000000
(.stop 159 t13969 t13869)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13974 t13888)
(.stop 191 t13974 t13889))
(.right true 102812500000000000000000000
(.stop 127 t13975 t13888)
(.left false 687500000000000000000000000
(.stop 255 t14321 t13889)
(.stop 191 t14323 t13889)))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13965 t13878)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14312 t13880)
(.right false 463750000000000000000000000
(.stop 159 t14312 t13890)
(.stop 127 t14312 t13891)))
(.right true 102812500000000000000000000
(.stop 95 t14313 t13880)
(.right false 463750000000000000000000000
(.stop 127 t14313 t13890)
(.stop 127 t14313 t13891)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13966 t13878)
(.right true 102812500000000000000000000
(.stop 127 t13966 t13880)
(.right false 463750000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t14324 t13890)
(.stop 159 t14325 t13890))
(.left true 175727539062500000000000000
(.stop 127 t14324 t13891)
(.stop 127 t14325 t13891)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13972 t13878)
(.right false 463750000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14314 t14200)
(.stop 159 t14314 t13890))
(.stop 191 t14316 t14144))
(.left false 562500000000000000000000000
(.stop 191 t14314 t14145)
(.stop 159 t14316 t14145))))
(.right true 76250000000000000000000000
(.stop 127 t13973 t13878)
(.left false 562500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14315 t14200)
(.left true 326636962890625000000000000
(.stop 159 t14326 t13890)
(.stop 191 t14327 t13890)))
(.right true 102812500000000000000000000
(.stop 127 t14315 t14213)
(.left true 326636962890625000000000000
(.stop 127 t14326 t13891)
(.stop 159 t14327 t13891))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14317 t14200)
(.stop 255 t14317 t13890))
(.right true 102812500000000000000000000
(.stop 127 t14317 t14213)
(.stop 255 t14317 t13891)))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13968 t13878)
(.right true 102812500000000000000000000
(.stop 127 t13968 t13880)
(.right false 463750000000000000000000000
(.stop 159 t13968 t13890)
(.stop 159 t13968 t13891))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13974 t13878)
(.stop 127 t13975 t13878))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13974 t13880)
(.right false 463750000000000000000000000
(.stop 159 t13974 t13890)
(.stop 159 t13974 t13891)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13975 t14200)
(.left false 687500000000000000000000000
(.stop 191 t14321 t13890)
(.stop 159 t14323 t13890)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14321 t14213)
(.stop 159 t14321 t13891))
(.stop 255 t14323 t14145))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14334 t13851)
(.right true 102812500000000000000000000
(.stop 95 t14334 t14180)
(.stop 95 t14334 t14181)))
(.right true 76250000000000000000000000
(.stop 95 t13978 t13851)
(.stop 159 t13978 t13852)))
(.right true 76250000000000000000000000
(.stop 127 t14335 t13851)
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14336 t14180)
(.stop 159 t14336 t14181))
(.right true 102812500000000000000000000
(.stop 95 t13979 t14180)
(.stop 127 t13979 t14181)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13976 t13849)
(.stop 127 t13977 t13849))
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14334 t14170)
(.right false 99375000000000000000000000
(.stop 95 t14334 t14318)
(.stop 127 t14334 t14319)))
(.right true 102812500000000000000000000
(.stop 95 t13978 t14170)
(.left true 490826416015625000000000000
(.stop 127 t14337 t14171)
(.stop 95 t14338 t14171))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14336 t14170)
(.right false 99375000000000000000000000
(.stop 159 t14336 t14318)
(.left true 403902587890625000000000000
(.stop 127 t14339 t14319)
(.stop 127 t14340 t14319))))
(.right true 102812500000000000000000000
(.stop 95 t13979 t14170)
(.right false 99375000000000000000000000
(.stop 159 t13979 t14318)
(.left true 490826416015625000000000000
(.stop 127 t14341 t14319)
(.stop 127 t14342 t14319))))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13976 t13856)
(.stop 191 t13977 t13856))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14334 t13882)
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t14343 t14186)
(.stop 127 t14344 t14186))
(.left true 403902587890625000000000000
(.stop 127 t14343 t14187)
(.stop 127 t14344 t14187))))
(.right true 102812500000000000000000000
(.stop 95 t14336 t13882)
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t14339 t14186)
(.stop 159 t14340 t14186))
(.left true 403902587890625000000000000
(.stop 159 t14339 t14187)
(.stop 191 t14340 t14187)))))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13978 t13882)
(.right false 165625000000000000000000000
(.stop 191 t13978 t14186)
(.left true 490826416015625000000000000
(.stop 127 t14337 t14187)
(.stop 127 t14338 t14187))))
(.right true 102812500000000000000000000
(.stop 95 t13979 t13882)
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t14341 t14186)
(.stop 159 t14342 t14186))
(.left true 490826416015625000000000000
(.left false 593750000000000000000000000
(.stop 127 t14345 t14187)
(.stop 159 t14346 t14187))
(.left false 593750000000000000000000000
(.stop 127 t14347 t14187)
(.stop 127 t14348 t14187))))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13976 t13859)
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14334 t13861)
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14343 t14190)
(.stop 159 t14344 t14190))
(.left true 403902587890625000000000000
(.stop 159 t14343 t14191)
(.stop 255 t14344 t14191))))
(.right true 102812500000000000000000000
(.stop 127 t14336 t13861)
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14339 t14190)
(.stop 359 t14340 t14190))
(.left true 403902587890625000000000000
(.stop 159 t14339 t14191)
(.left false 593750000000000000000000000
(.stop 159 t14349 t14191)
(.stop 159 t14350 t14191)))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13978 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13978 t13861)
(.left true 490826416015625000000000000
(.right false 231875000000000000000000000
(.stop 159 t14337 t14190)
(.left false 531250000000000000000000000
(.stop 127 t14351 t14191)
(.stop 159 t14352 t14191)))
(.left false 531250000000000000000000000
(.stop 127 t14353 t13862)
(.right false 231875000000000000000000000
(.stop 127 t14354 t14190)
(.stop 127 t14354 t14191))))))
(.right true 76250000000000000000000000
(.stop 95 t13979 t13859)
(.right true 102812500000000000000000000
(.stop 127 t13979 t13861)
(.left true 490826416015625000000000000
(.right false 231875000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t14345 t14190)
(.stop 159 t14346 t14190))
(.left false 593750000000000000000000000
(.stop 159 t14345 t14191)
(.stop 191 t14346 t14191)))
(.right false 231875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t14347 t14190)
(.stop 159 t14348 t14190))
(.left false 593750000000000000000000000
(.stop 159 t14347 t14191)
(.stop 159 t14348 t14191))))))))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t13982 t13848)
(.right true 76250000000000000000000000
(.stop 95 t13982 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13982 t14170)
(.stop 95 t13982 t14171))))
(.stop 95 t13983 t14115))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13984 t13851)
(.right true 102812500000000000000000000
(.stop 95 t13984 t14180)
(.stop 95 t13984 t14181)))
(.right true 76250000000000000000000000
(.stop 95 t13984 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13984 t14170)
(.left true 587408447265625000000000000
(.stop 95 t14355 t14171)
(.stop 95 t14356 t14171)))))
(.right false 66250000000000000000000000
(.stop 95 t13985 t13848)
(.stop 159 t13985 t14114))))
(.right false 198750000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13982 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13982 t13882)
(.left true 587408447265625000000000000
(.stop 95 t14357 t13883)
(.stop 95 t14358 t13883))))
(.stop 95 t13983 t13854))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13984 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13984 t13882)
(.left true 587408447265625000000000000
(.right false 165625000000000000000000000
(.stop 127 t14355 t14186)
(.stop 127 t14355 t14187))
(.stop 95 t14356 t13883))))
(.right true 76250000000000000000000000
(.stop 95 t13985 t13856)
(.stop 127 t13985 t13857))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13982 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13982 t13861)
(.left true 587408447265625000000000000
(.stop 255 t14357 t13862)
(.stop 95 t14358 t13862))))
(.stop 159 t13983 t13858))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13984 t13859)
(.right true 102812500000000000000000000
(.stop 95 t13984 t13861)
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 159 t14359 t13862)
(.right false 231875000000000000000000000
(.stop 127 t14360 t14190)
(.stop 127 t14360 t14191)))
(.stop 159 t14356 t13862))))
(.right true 76250000000000000000000000
(.stop 95 t13985 t13859)
(.left true 693648681640625000000000000
(.stop 127 t14361 t13860)
(.stop 95 t14362 t13860))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13986 t13851)
(.stop 127 t13987 t13851))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14363 t14180)
(.right false 33125000000000000000000000
(.stop 127 t14363 t14364)
(.left true 403902587890625000000000000
(.stop 95 t14365 t14366)
(.stop 127 t14367 t14366))))
(.right true 102812500000000000000000000
(.stop 95 t14368 t14180)
(.right false 33125000000000000000000000
(.left true 403902587890625000000000000
(.stop 95 t14369 t14364)
(.stop 127 t14370 t14364))
(.left true 403902587890625000000000000
(.stop 127 t14369 t14366)
(.stop 127 t14370 t14366)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13988 t14180)
(.left true 490826416015625000000000000
(.right false 33125000000000000000000000
(.stop 95 t14371 t14364)
(.stop 127 t14371 t14366))
(.stop 127 t14372 t14181)))
(.right true 102812500000000000000000000
(.stop 95 t13989 t14180)
(.left true 490826416015625000000000000
(.right false 33125000000000000000000000
(.stop 127 t14373 t14364)
(.left false 718750000000000000000000000
(.stop 127 t14374 t14366)
(.stop 127 t14375 t14366)))
(.right false 33125000000000000000000000
(.stop 127 t14376 t14364)
(.left false 718750000000000000000000000
(.stop 95 t14377 t14366)
(.stop 127 t14378 t14366))))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13986 t13849)
(.stop 127 t13987 t13849))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13986 t14170)
(.left false 687500000000000000000000000
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t14365 t14318)
(.stop 127 t14367 t14318))
(.left true 403902587890625000000000000
(.stop 127 t14365 t14319)
(.stop 255 t14367 t14319)))
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t14369 t14318)
(.stop 191 t14370 t14318))
(.left true 403902587890625000000000000
(.stop 127 t14369 t14319)
(.right true 120078125000000000000000000
(.stop 95 t14370 t14379)
(.stop 127 t14370 t14380))))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13988 t14170)
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t14371 t14318)
(.stop 127 t14372 t14318))
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 127 t14381 t14319)
(.stop 127 t14382 t14319))
(.left false 656250000000000000000000000
(.stop 127 t14383 t14319)
(.stop 127 t14384 t14319)))))
(.right true 102812500000000000000000000
(.stop 127 t13989 t14170)
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.left false 718750000000000000000000000
(.stop 127 t14374 t14318)
(.stop 127 t14375 t14318))
(.left false 718750000000000000000000000
(.stop 127 t14377 t14318)
(.stop 127 t14378 t14318)))
(.left true 490826416015625000000000000
(.left false 718750000000000000000000000
(.stop 159 t14374 t14319)
(.stop 159 t14375 t14319))
(.left false 718750000000000000000000000
(.stop 127 t14377 t14319)
(.stop 159 t14378 t14319)))))))))
(.right false 66250000000000000000000000
(.left false 687500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13990 t13851)
(.right true 102812500000000000000000000
(.stop 95 t13990 t14180)
(.left true 587408447265625000000000000
(.stop 95 t14385 t14181)
(.stop 95 t14386 t14181))))
(.right true 76250000000000000000000000
(.stop 95 t13992 t13851)
(.stop 95 t13992 t13852)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13991 t13851)
(.right true 102812500000000000000000000
(.stop 95 t13991 t14180)
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 95 t14387 t14181)
(.stop 127 t14388 t14181))
(.stop 95 t14389 t14181))))
(.right true 76250000000000000000000000
(.stop 95 t13993 t13851)
(.stop 191 t13993 t13852))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t13990 t13849)
(.stop 127 t13991 t13849))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13990 t14170)
(.left true 587408447265625000000000000
(.right false 99375000000000000000000000
(.stop 127 t14385 t14318)
(.stop 127 t14385 t14319))
(.stop 95 t14386 t14171)))
(.right true 102812500000000000000000000
(.stop 95 t13991 t14170)
(.left true 587408447265625000000000000
(.right false 99375000000000000000000000
(.left false 718750000000000000000000000
(.stop 95 t14387 t14318)
(.stop 127 t14388 t14318))
(.left false 718750000000000000000000000
(.stop 127 t14387 t14319)
(.stop 127 t14388 t14319)))
(.right false 99375000000000000000000000
(.stop 95 t14389 t14318)
(.stop 127 t14389 t14319))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13992 t13849)
(.stop 159 t13992 t13850))
(.right true 76250000000000000000000000
(.stop 95 t13993 t13849)
(.right true 102812500000000000000000000
(.stop 95 t13993 t14170)
(.stop 127 t13993 t14171)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13986 t13856)
(.left false 687500000000000000000000000
(.stop 95 t13988 t13856)
(.stop 127 t13989 t13856)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t14363 t13882)
(.stop 127 t14368 t13882))
(.left false 687500000000000000000000000
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14365 t14186)
(.right true 120078125000000000000000000
(.stop 95 t14367 t14390)
(.stop 127 t14367 t14391)))
(.left true 403902587890625000000000000
(.stop 159 t14365 t14187)
(.right true 120078125000000000000000000
(.stop 95 t14367 t14392)
(.stop 159 t14367 t14393))))
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14369 t14186)
(.right true 120078125000000000000000000
(.stop 95 t14370 t14390)
(.stop 127 t14370 t14391)))
(.left true 403902587890625000000000000
(.stop 159 t14369 t14187)
(.right true 120078125000000000000000000
(.stop 95 t14370 t14392)
(.stop 159 t14370 t14393))))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13988 t13882)
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 127 t14381 t14186)
(.stop 159 t14382 t14186))
(.left false 656250000000000000000000000
(.stop 127 t14383 t14186)
(.stop 159 t14384 t14186)))
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 159 t14381 t14187)
(.stop 191 t14382 t14187))
(.left false 656250000000000000000000000
(.stop 159 t14383 t14187)
(.stop 159 t14384 t14187)))))
(.right true 102812500000000000000000000
(.stop 127 t13989 t13882)
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.left false 718750000000000000000000000
(.stop 191 t14374 t14186)
(.stop 191 t14375 t14186))
(.left false 718750000000000000000000000
(.stop 159 t14377 t14186)
(.stop 159 t14378 t14186)))
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 95 t14373 t14392)
(.stop 191 t14373 t14393))
(.left false 718750000000000000000000000
(.stop 191 t14377 t14187)
(.stop 191 t14378 t14187))))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13986 t13859)
(.left false 687500000000000000000000000
(.stop 127 t13988 t13859)
(.stop 127 t13989 t13859)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t14363 t13861)
(.stop 127 t14368 t13861))
(.left false 687500000000000000000000000
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14365 t14190)
(.right true 120078125000000000000000000
(.stop 95 t14367 t14394)
(.stop 159 t14367 t14395)))
(.left true 403902587890625000000000000
(.stop 191 t14365 t14191)
(.right true 120078125000000000000000000
(.stop 95 t14367 t14396)
(.stop 159 t14367 t14397))))
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14369 t14190)
(.right true 120078125000000000000000000
(.stop 95 t14370 t14394)
(.stop 159 t14370 t14395)))
(.left true 403902587890625000000000000
(.stop 159 t14369 t14191)
(.stop 255 t14370 t14191)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13988 t13861)
(.right false 231875000000000000000000000
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 191 t14381 t14190)
(.stop 191 t14382 t14190))
(.left false 656250000000000000000000000
(.stop 159 t14383 t14190)
(.stop 191 t14384 t14190)))
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 255 t14381 t14191)
(.stop 255 t14382 t14191))
(.left false 656250000000000000000000000
(.stop 191 t14383 t14191)
(.stop 191 t14384 t14191)))))
(.right true 102812500000000000000000000
(.stop 159 t13989 t13861)
(.right false 231875000000000000000000000
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14373 t14394)
(.stop 191 t14373 t14395))
(.left false 718750000000000000000000000
(.stop 191 t14377 t14190)
(.stop 191 t14378 t14190)))
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14373 t14396)
(.stop 191 t14373 t14397))
(.left false 718750000000000000000000000
(.stop 191 t14377 t14191)
(.stop 191 t14378 t14191)))))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t13990 t13856)
(.stop 127 t13991 t13856))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13990 t13882)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t14385 t14186)
(.stop 127 t14386 t14186))
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 127 t14398 t14187)
(.stop 127 t14399 t14187))
(.stop 127 t14386 t14187))))
(.right true 102812500000000000000000000
(.stop 127 t13991 t13882)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 127 t14387 t14186)
(.stop 159 t14388 t14186))
(.stop 127 t14389 t14186))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 159 t14387 t14187)
(.stop 159 t14388 t14187))
(.stop 159 t14389 t14187))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13992 t13856)
(.right true 102812500000000000000000000
(.stop 95 t13992 t13882)
(.stop 127 t13992 t13883)))
(.right true 76250000000000000000000000
(.stop 127 t13993 t13856)
(.right true 102812500000000000000000000
(.stop 127 t13993 t13882)
(.left true 693648681640625000000000000
(.stop 127 t13994 t13883)
(.stop 95 t13995 t13883))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13990 t13859)
(.right true 102812500000000000000000000
(.stop 127 t13990 t13861)
(.left true 587408447265625000000000000
(.right false 231875000000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t14398 t14190)
(.stop 159 t14399 t14190))
(.left false 656250000000000000000000000
(.stop 159 t14398 t14191)
(.stop 159 t14399 t14191)))
(.left false 656250000000000000000000000
(.stop 127 t14400 t13862)
(.stop 159 t14401 t13862)))))
(.right true 76250000000000000000000000
(.stop 159 t13991 t13859)
(.right true 102812500000000000000000000
(.stop 159 t13991 t13861)
(.left true 587408447265625000000000000
(.right false 231875000000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t14387 t14190)
(.stop 159 t14388 t14190))
(.left false 718750000000000000000000000
(.stop 191 t14387 t14191)
(.stop 191 t14388 t14191)))
(.right false 231875000000000000000000000
(.stop 159 t14389 t14190)
(.stop 191 t14389 t14191))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13992 t13859)
(.right true 102812500000000000000000000
(.stop 127 t13992 t13861)
(.left true 693648681640625000000000000
(.stop 127 t14402 t13862)
(.stop 95 t14403 t13862))))
(.right true 76250000000000000000000000
(.stop 127 t13993 t13859)
(.right true 102812500000000000000000000
(.stop 127 t13993 t13861)
(.left true 693648681640625000000000000
(.stop 127 t13994 t13862)
(.stop 95 t13995 t13862))))))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13976 t13865)
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14334 t13871)
(.left true 403902587890625000000000000
(.right false 298125000000000000000000000
(.stop 159 t14343 t14328)
(.stop 191 t14343 t14329))
(.left false 531250000000000000000000000
(.right false 298125000000000000000000000
(.stop 159 t14404 t14328)
(.stop 159 t14404 t14329))
(.right false 298125000000000000000000000
(.stop 159 t14405 t14328)
(.stop 191 t14405 t14329)))))
(.right true 102812500000000000000000000
(.stop 127 t14336 t13871)
(.left true 403902587890625000000000000
(.right false 298125000000000000000000000
(.stop 191 t14339 t14328)
(.stop 191 t14339 t14329))
(.right false 298125000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t14349 t14328)
(.stop 191 t14350 t14328))
(.left false 593750000000000000000000000
(.stop 191 t14349 t14329)
(.stop 191 t14350 t14329)))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13978 t13865)
(.right true 102812500000000000000000000
(.stop 127 t13978 t13871)
(.left true 490826416015625000000000000
(.left false 531250000000000000000000000
(.right false 298125000000000000000000000
(.stop 159 t14351 t14328)
(.stop 191 t14351 t14329))
(.right false 298125000000000000000000000
(.stop 191 t14352 t14328)
(.stop 255 t14352 t14329)))
(.left false 531250000000000000000000000
(.right false 298125000000000000000000000
(.stop 127 t14353 t14328)
(.stop 159 t14353 t14329))
(.right false 298125000000000000000000000
(.stop 159 t14354 t14328)
(.stop 191 t14354 t14329))))))
(.right true 76250000000000000000000000
(.stop 127 t13979 t13865)
(.right true 102812500000000000000000000
(.stop 127 t13979 t13871)
(.left true 490826416015625000000000000
(.right false 298125000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t14345 t14328)
(.stop 255 t14346 t14328))
(.left false 593750000000000000000000000
(.stop 319 t14345 t14329)
(.right true 120078125000000000000000000
(.stop 127 t14346 t14406)
(.stop 191 t14346 t14407))))
(.left false 593750000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t14347 t14328)
(.stop 255 t14347 t14329))
(.right false 298125000000000000000000000
(.stop 191 t14348 t14328)
(.stop 255 t14348 t14329))))))))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14334 t13869)
(.right true 102812500000000000000000000
(.stop 127 t14334 t13888)
(.left true 403902587890625000000000000
(.left false 531250000000000000000000000
(.stop 191 t14408 t13889)
(.stop 191 t14409 t13889))
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14404 t14265)
(.stop 255 t14404 t14266))
(.right true 120078125000000000000000000
(.stop 127 t14405 t14265)
(.stop 255 t14405 t14266))))))
(.right true 76250000000000000000000000
(.stop 95 t14336 t13869)
(.right true 102812500000000000000000000
(.stop 127 t14336 t13888)
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14339 t14265)
(.stop 191 t14339 t14266))
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14349 t14265)
(.stop 255 t14349 t14266))
(.right true 120078125000000000000000000
(.stop 127 t14350 t14265)
(.stop 191 t14350 t14266)))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13978 t13869)
(.right true 102812500000000000000000000
(.stop 127 t13978 t13888)
(.left true 490826416015625000000000000
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14351 t14265)
(.right false 364375000000000000000000000
(.stop 159 t14351 t14410)
(.stop 191 t14351 t14411)))
(.right true 120078125000000000000000000
(.stop 127 t14352 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14352 t14410)
(.stop 255 t14352 t14411))))
(.left false 531250000000000000000000000
(.right false 364375000000000000000000000
(.stop 191 t14353 t14269)
(.stop 319 t14353 t14270))
(.right true 120078125000000000000000000
(.stop 127 t14354 t14265)
(.right false 364375000000000000000000000
(.stop 159 t14354 t14410)
(.stop 191 t14354 t14411)))))))
(.right true 76250000000000000000000000
(.stop 127 t13979 t13869)
(.right true 102812500000000000000000000
(.stop 159 t13979 t13888)
(.left true 490826416015625000000000000
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14345 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14345 t14410)
(.stop 255 t14345 t14411)))
(.right true 120078125000000000000000000
(.stop 127 t14346 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14346 t14410)
(.stop 255 t14346 t14411))))
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14347 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14347 t14410)
(.stop 255 t14347 t14411)))
(.right true 120078125000000000000000000
(.stop 127 t14348 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14348 t14410)
(.stop 255 t14348 t14411))))))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13982 t13865)
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14357 t13871)
(.left false 531250000000000000000000000
(.stop 127 t14412 t13872)
(.stop 191 t14413 t13872)))
(.right true 102812500000000000000000000
(.stop 95 t14358 t13871)
(.stop 127 t14358 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t13982 t13869)
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14357 t13888)
(.left false 531250000000000000000000000
(.stop 255 t14412 t13889)
(.right false 364375000000000000000000000
(.stop 159 t14413 t14269)
(.stop 255 t14413 t14270))))
(.right true 102812500000000000000000000
(.stop 95 t14358 t13888)
(.left false 531250000000000000000000000
(.stop 127 t14414 t13889)
(.stop 127 t14415 t13889))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13983 t13865)
(.stop 127 t13983 t13866))
(.right true 76250000000000000000000000
(.stop 95 t13983 t13869)
(.left true 693648681640625000000000000
(.stop 127 t14416 t13870)
(.stop 95 t14417 t13870)))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13984 t13865)
(.right true 102812500000000000000000000
(.stop 127 t13984 t13871)
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.right false 298125000000000000000000000
(.stop 127 t14359 t14328)
(.stop 159 t14359 t14329))
(.right false 298125000000000000000000000
(.stop 159 t14360 t14328)
(.stop 191 t14360 t14329)))
(.left false 593750000000000000000000000
(.stop 127 t14418 t13872)
(.stop 159 t14419 t13872)))))
(.right true 76250000000000000000000000
(.stop 127 t13984 t13869)
(.right true 102812500000000000000000000
(.stop 127 t13984 t13888)
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14359 t14265)
(.right false 364375000000000000000000000
(.stop 159 t14359 t14410)
(.stop 191 t14359 t14411)))
(.right true 120078125000000000000000000
(.stop 127 t14360 t14265)
(.right false 364375000000000000000000000
(.stop 159 t14360 t14410)
(.stop 255 t14360 t14411))))
(.left false 593750000000000000000000000
(.stop 159 t14418 t13889)
(.stop 255 t14419 t13889))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13985 t13865)
(.left true 693648681640625000000000000
(.stop 159 t14361 t13866)
(.stop 95 t14362 t13866)))
(.right true 76250000000000000000000000
(.stop 95 t13985 t13869)
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14361 t13888)
(.stop 127 t14361 t13889))
(.stop 95 t14362 t13870)))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14334 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14334 t14200)
(.left true 403902587890625000000000000
(.left false 531250000000000000000000000
(.stop 191 t14408 t13890)
(.stop 191 t14409 t13890))
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14404 t14277)
(.stop 255 t14404 t14278))
(.right true 120078125000000000000000000
(.stop 127 t14405 t14277)
(.stop 255 t14405 t14278)))))
(.right true 102812500000000000000000000
(.stop 127 t14334 t14213)
(.left true 403902587890625000000000000
(.left false 531250000000000000000000000
(.stop 191 t14408 t13891)
(.stop 191 t14409 t13891))
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14404 t14271)
(.stop 255 t14404 t14272))
(.right true 120078125000000000000000000
(.stop 127 t14405 t14271)
(.stop 255 t14405 t14272)))))))
(.right true 76250000000000000000000000
(.stop 127 t14336 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14336 t14200)
(.left true 403902587890625000000000000
(.stop 319 t14339 t13890)
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14349 t14277)
(.stop 255 t14349 t14278))
(.stop 359 t14350 t13890))))
(.right true 102812500000000000000000000
(.stop 127 t14336 t14213)
(.left true 403902587890625000000000000
(.stop 255 t14339 t13891)
(.left false 593750000000000000000000000
(.stop 359 t14349 t13891)
(.stop 255 t14350 t13891)))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13978 t13878)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14337 t14200)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14351 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14351 t14279)
(.left true 468190002441406250000000000
(.stop 191 t14420 t14280)
(.stop 255 t14421 t14280))))
(.right true 120078125000000000000000000
(.stop 127 t14352 t14277)
(.right false 430625000000000000000000000
(.stop 319 t14352 t14279)
(.left true 468190002441406250000000000
(.stop 191 t14422 t14280)
(.stop 255 t14423 t14280))))))
(.right true 102812500000000000000000000
(.stop 127 t14338 t14200)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14353 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14353 t14279)
(.stop 319 t14353 t14280)))
(.right true 120078125000000000000000000
(.stop 127 t14354 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14354 t14279)
(.left true 514066467285156250000000000
(.stop 255 t14424 t14280)
(.stop 255 t14425 t14280)))))))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 127 t14337 t14213)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14351 t14271)
(.left true 468190002441406250000000000
(.stop 319 t14420 t14272)
(.right false 496875000000000000000000000
(.stop 255 t14421 t14283)
(.stop 359 t14421 t14284))))
(.right true 120078125000000000000000000
(.stop 127 t14352 t14271)
(.left true 468190002441406250000000000
(.stop 255 t14422 t14272)
(.right false 496875000000000000000000000
(.stop 255 t14423 t14283)
(.stop 319 t14423 t14284))))))
(.right true 102812500000000000000000000
(.stop 127 t14338 t14213)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14353 t14271)
(.left true 514066467285156250000000000
(.right false 496875000000000000000000000
(.stop 319 t14426 t14283)
(.left false 515625000000000000000000000
(.stop 255 t14427 t14284)
(.stop 319 t14428 t14284)))
(.right false 496875000000000000000000000
(.stop 255 t14429 t14283)
(.left false 515625000000000000000000000
(.stop 255 t14430 t14284)
(.stop 255 t14431 t14284)))))
(.right true 120078125000000000000000000
(.stop 127 t14354 t14271)
(.left true 514066467285156250000000000
(.right false 496875000000000000000000000
(.stop 359 t14424 t14283)
(.left false 546875000000000000000000000
(.stop 319 t14432 t14284)
(.stop 319 t14433 t14284)))
(.right false 496875000000000000000000000
(.stop 319 t14425 t14283)
(.left false 546875000000000000000000000
(.stop 255 t14434 t14284)
(.stop 319 t14435 t14284))))))))))
(.right true 76250000000000000000000000
(.stop 127 t13979 t13878)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13979 t14200)
(.left true 490826416015625000000000000
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14345 t14277)
(.right false 430625000000000000000000000
(.stop 319 t14345 t14279)
(.stop 359 t14345 t14280)))
(.right true 120078125000000000000000000
(.stop 127 t14346 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14346 t14279)
(.stop 255 t14346 t14280))))
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14347 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14347 t14279)
(.left true 514066467285156250000000000
(.stop 255 t14436 t14280)
(.stop 255 t14437 t14280))))
(.right true 120078125000000000000000000
(.stop 127 t14348 t14277)
(.right false 430625000000000000000000000
(.stop 319 t14348 t14279)
(.left true 514066467285156250000000000
(.stop 255 t14438 t14280)
(.stop 255 t14439 t14280)))))))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 127 t14341 t14213)
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14345 t14271)
(.left true 468190002441406250000000000
(.stop 255 t14440 t14272)
(.right false 496875000000000000000000000
(.stop 255 t14441 t14283)
(.stop 255 t14441 t14284))))
(.right true 120078125000000000000000000
(.stop 127 t14346 t14271)
(.left true 468190002441406250000000000
(.stop 255 t14442 t14272)
(.stop 255 t14443 t14272)))))
(.right true 102812500000000000000000000
(.stop 127 t14342 t14213)
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14347 t14271)
(.left true 514066467285156250000000000
(.right false 496875000000000000000000000
(.stop 319 t14436 t14283)
(.left false 578125000000000000000000000
(.stop 255 t14444 t14284)
(.stop 255 t14445 t14284)))
(.right false 496875000000000000000000000
(.stop 319 t14437 t14283)
(.left false 578125000000000000000000000
(.stop 319 t14446 t14284)
(.stop 255 t14447 t14284)))))
(.right true 120078125000000000000000000
(.stop 159 t14348 t14271)
(.left true 514066467285156250000000000
(.right false 496875000000000000000000000
(.stop 255 t14438 t14283)
(.stop 255 t14438 t14284))
(.right false 496875000000000000000000000
(.stop 319 t14439 t14283)
(.stop 359 t14439 t14284)))))))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13982 t13878)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 95 t14357 t14200)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14412 t14277)
(.left true 562357482910156250000000000
(.stop 255 t14448 t14278)
(.stop 159 t14449 t14278)))
(.right true 120078125000000000000000000
(.stop 127 t14413 t14277)
(.left true 562357482910156250000000000
(.stop 359 t14450 t14278)
(.stop 191 t14451 t14278)))))
(.left false 531250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14414 t14200)
(.stop 127 t14414 t13890))
(.right true 102812500000000000000000000
(.stop 95 t14415 t14200)
(.stop 191 t14415 t13890))))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14412 t14213)
(.left true 562357482910156250000000000
(.right true 120078125000000000000000000
(.stop 95 t14448 t14271)
(.right false 496875000000000000000000000
(.stop 255 t14448 t14283)
(.stop 359 t14448 t14284)))
(.right true 120078125000000000000000000
(.stop 95 t14449 t14271)
(.stop 255 t14449 t14272))))
(.right true 102812500000000000000000000
(.stop 95 t14413 t14213)
(.left true 562357482910156250000000000
(.right true 120078125000000000000000000
(.stop 127 t14450 t14271)
(.right false 496875000000000000000000000
(.stop 255 t14450 t14283)
(.left false 546875000000000000000000000
(.stop 255 t14452 t14284)
(.stop 255 t14453 t14284))))
(.right true 120078125000000000000000000
(.stop 127 t14451 t14271)
(.right false 496875000000000000000000000
(.stop 191 t14451 t14283)
(.stop 255 t14451 t14284))))))
(.left false 531250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14414 t14213)
(.stop 191 t14414 t13891))
(.right true 102812500000000000000000000
(.stop 95 t14415 t14213)
(.left true 613063049316406250000000000
(.stop 255 t14454 t13891)
(.stop 159 t14455 t13891)))))))
(.right true 76250000000000000000000000
(.stop 95 t13983 t13878)
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 159 t14416 t14144)
(.left false 531250000000000000000000000
(.stop 127 t14456 t14145)
(.stop 127 t14457 t14145)))
(.stop 127 t14417 t13879))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t13984 t13878)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 127 t14355 t14200)
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14359 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14359 t14279)
(.left true 562357482910156250000000000
(.stop 255 t14458 t14280)
(.stop 191 t14459 t14280))))
(.right true 120078125000000000000000000
(.stop 127 t14360 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14360 t14279)
(.left true 562357482910156250000000000
(.stop 255 t14460 t14280)
(.stop 191 t14461 t14280))))))
(.right true 102812500000000000000000000
(.stop 127 t14356 t14200)
(.left false 593750000000000000000000000
(.stop 319 t14418 t13890)
(.right true 120078125000000000000000000
(.stop 127 t14419 t14277)
(.stop 255 t14419 t14278)))))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 127 t14355 t14213)
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14359 t14271)
(.left true 562357482910156250000000000
(.right false 496875000000000000000000000
(.stop 319 t14458 t14283)
(.left false 578125000000000000000000000
(.stop 255 t14462 t14284)
(.stop 255 t14463 t14284)))
(.right false 496875000000000000000000000
(.stop 255 t14459 t14283)
(.stop 255 t14459 t14284))))
(.right true 120078125000000000000000000
(.stop 159 t14360 t14271)
(.left true 562357482910156250000000000
(.right false 496875000000000000000000000
(.stop 255 t14460 t14283)
(.stop 319 t14460 t14284))
(.right false 496875000000000000000000000
(.stop 255 t14461 t14283)
(.stop 255 t14461 t14284))))))
(.right true 102812500000000000000000000
(.stop 127 t14356 t14213)
(.left false 593750000000000000000000000
(.left true 613063049316406250000000000
(.stop 359 t14464 t13891)
(.stop 159 t14465 t13891))
(.left true 613063049316406250000000000
(.right true 120078125000000000000000000
(.stop 127 t14466 t14271)
(.stop 255 t14466 t14272))
(.stop 191 t14467 t13891)))))))
(.right true 76250000000000000000000000
(.stop 127 t13985 t13878)
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 159 t14468 t14144)
(.stop 191 t14469 t14144))
(.stop 127 t14362 t14144))
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 191 t14468 t14145)
(.stop 255 t14469 t14145))
(.stop 127 t14362 t14145))))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13986 t13865)
(.left false 687500000000000000000000000
(.stop 127 t13988 t13865)
(.stop 127 t13989 t13865)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t14363 t13871)
(.stop 127 t14368 t13871))
(.left false 687500000000000000000000000
(.left true 403902587890625000000000000
(.right false 298125000000000000000000000
(.stop 191 t14365 t14328)
(.stop 191 t14365 t14329))
(.right false 298125000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14367 t14470)
(.stop 191 t14367 t14471))
(.right true 120078125000000000000000000
(.stop 127 t14367 t14406)
(.stop 191 t14367 t14407))))
(.right false 298125000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14369 t14328)
(.stop 255 t14370 t14328))
(.left true 403902587890625000000000000
(.stop 159 t14369 t14329)
(.stop 191 t14370 t14329)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13988 t13871)
(.left true 490826416015625000000000000
(.right false 298125000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t14381 t14328)
(.stop 255 t14382 t14328))
(.left false 656250000000000000000000000
(.stop 319 t14381 t14329)
(.stop 255 t14382 t14329)))
(.right false 298125000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t14383 t14328)
(.stop 255 t14384 t14328))
(.left false 656250000000000000000000000
(.stop 319 t14383 t14329)
(.stop 319 t14384 t14329)))))
(.right true 102812500000000000000000000
(.stop 159 t13989 t13871)
(.left true 490826416015625000000000000
(.right false 298125000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14373 t14470)
(.stop 191 t14373 t14471))
(.right true 120078125000000000000000000
(.stop 127 t14373 t14406)
(.stop 191 t14373 t14407)))
(.right false 298125000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t14377 t14328)
(.stop 255 t14378 t14328))
(.left false 718750000000000000000000000
(.stop 255 t14377 t14329)
(.stop 255 t14378 t14329))))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t13986 t13869)
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14363 t13888)
(.left true 403902587890625000000000000
(.stop 255 t14365 t13889)
(.right true 120078125000000000000000000
(.stop 127 t14367 t14265)
(.stop 319 t14367 t14266))))
(.right true 102812500000000000000000000
(.stop 127 t14368 t13888)
(.left true 403902587890625000000000000
(.stop 191 t14369 t13889)
(.right true 120078125000000000000000000
(.stop 127 t14370 t14265)
(.stop 191 t14370 t14266))))))
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t13988 t13869)
(.stop 159 t13989 t13869))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13988 t13888)
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14381 t14265)
(.stop 359 t14381 t14266))
(.right true 120078125000000000000000000
(.stop 127 t14382 t14265)
(.stop 255 t14382 t14266)))
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14383 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14383 t14410)
(.stop 255 t14383 t14411)))
(.right true 120078125000000000000000000
(.stop 127 t14384 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14384 t14410)
(.stop 255 t14384 t14411))))))
(.right true 102812500000000000000000000
(.stop 191 t13989 t13888)
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14373 t14265)
(.left false 718750000000000000000000000
(.stop 191 t14374 t14266)
(.stop 191 t14375 t14266)))
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14377 t14265)
(.stop 255 t14377 t14266))
(.right true 120078125000000000000000000
(.stop 127 t14378 t14265)
(.stop 255 t14378 t14266)))))))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13990 t13865)
(.right true 102812500000000000000000000
(.stop 159 t13990 t13871)
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t14398 t14328)
(.stop 255 t14398 t14329))
(.right false 298125000000000000000000000
(.stop 191 t14399 t14328)
(.stop 255 t14399 t14329)))
(.left false 656250000000000000000000000
(.stop 191 t14400 t13872)
(.stop 255 t14401 t13872)))))
(.right true 76250000000000000000000000
(.stop 159 t13991 t13865)
(.right true 102812500000000000000000000
(.stop 191 t13991 t13871)
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t14387 t14328)
(.stop 255 t14387 t14329))
(.right false 298125000000000000000000000
(.stop 191 t14388 t14328)
(.stop 191 t14388 t14329)))
(.left false 718750000000000000000000000
(.stop 255 t14472 t13872)
(.stop 255 t14473 t13872))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13990 t13869)
(.right true 102812500000000000000000000
(.stop 191 t13990 t13888)
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14398 t14265)
(.right false 364375000000000000000000000
(.stop 191 t14398 t14410)
(.stop 255 t14398 t14411)))
(.right true 120078125000000000000000000
(.stop 127 t14399 t14265)
(.stop 319 t14399 t14266)))
(.left false 656250000000000000000000000
(.stop 255 t14400 t13889)
(.right true 120078125000000000000000000
(.stop 127 t14401 t14265)
(.stop 191 t14401 t14266))))))
(.right true 76250000000000000000000000
(.stop 191 t13991 t13869)
(.right true 102812500000000000000000000
(.stop 255 t13991 t13888)
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14387 t14265)
(.stop 255 t14387 t14266))
(.right true 120078125000000000000000000
(.stop 127 t14388 t14265)
(.stop 191 t14388 t14266)))
(.left false 718750000000000000000000000
(.stop 359 t14472 t13889)
(.stop 255 t14473 t13889)))))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13992 t13865)
(.right true 102812500000000000000000000
(.stop 127 t13992 t13871)
(.left true 693648681640625000000000000
(.stop 127 t14402 t13872)
(.stop 95 t14403 t13872))))
(.right true 76250000000000000000000000
(.stop 127 t13992 t13869)
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 127 t14402 t13888)
(.stop 191 t14402 t13889))
(.stop 127 t14403 t13870))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13993 t13865)
(.right true 102812500000000000000000000
(.stop 159 t13993 t13871)
(.left true 693648681640625000000000000
(.stop 159 t13994 t13872)
(.stop 95 t13995 t13872))))
(.right true 76250000000000000000000000
(.stop 159 t13993 t13869)
(.right true 102812500000000000000000000
(.stop 191 t13993 t13888)
(.left true 693648681640625000000000000
(.stop 255 t13994 t13889)
(.stop 127 t13995 t13889))))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 255 t13986 t13878)
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14363 t14200)
(.left true 403902587890625000000000000
(.stop 191 t14365 t13890)
(.right true 120078125000000000000000000
(.stop 127 t14367 t14277)
(.stop 255 t14367 t14278))))
(.right true 102812500000000000000000000
(.stop 127 t14363 t14213)
(.left true 403902587890625000000000000
(.stop 191 t14365 t13891)
(.left false 656250000000000000000000000
(.stop 255 t14474 t13891)
(.stop 191 t14475 t13891)))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14368 t14200)
(.left true 403902587890625000000000000
(.stop 159 t14369 t13890)
(.stop 255 t14370 t13890)))
(.right true 102812500000000000000000000
(.stop 127 t14368 t14213)
(.left true 403902587890625000000000000
(.stop 159 t14369 t13891)
(.stop 255 t14370 t13891))))))
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t13988 t13878)
(.stop 191 t13989 t13878))
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13988 t14200)
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14381 t14277)
(.stop 319 t14381 t14278))
(.right true 120078125000000000000000000
(.stop 127 t14382 t14277)
(.stop 255 t14382 t14278)))
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14383 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14383 t14279)
(.stop 319 t14383 t14280)))
(.right true 120078125000000000000000000
(.stop 159 t14384 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14384 t14279)
(.stop 255 t14384 t14280))))))
(.right true 102812500000000000000000000
(.stop 255 t13988 t14213)
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14381 t14271)
(.stop 319 t14381 t14272))
(.stop 359 t14382 t13891))
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14383 t14271)
(.left true 514066467285156250000000000
(.stop 319 t14476 t14272)
(.stop 359 t14477 t14272)))
(.right true 120078125000000000000000000
(.stop 159 t14384 t14271)
(.left true 514066467285156250000000000
(.stop 255 t14478 t14272)
(.stop 255 t14479 t14272)))))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13989 t14200)
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 159 t14373 t14277)
(.stop 319 t14373 t14278))
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14377 t14277)
(.stop 255 t14377 t14278))
(.right true 120078125000000000000000000
(.stop 127 t14378 t14277)
(.stop 255 t14378 t14278)))))
(.right true 102812500000000000000000000
(.stop 255 t13989 t14213)
(.left true 490826416015625000000000000
(.left false 718750000000000000000000000
(.stop 255 t14374 t13891)
(.stop 191 t14375 t13891))
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14377 t14271)
(.stop 255 t14377 t14272))
(.stop 319 t14378 t13891))))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t13990 t13878)
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 159 t14385 t14200)
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14398 t14277)
(.right false 430625000000000000000000000
(.stop 255 t14398 t14279)
(.stop 255 t14398 t14280)))
(.right true 120078125000000000000000000
(.stop 159 t14399 t14277)
(.stop 319 t14399 t14278))))
(.right true 102812500000000000000000000
(.stop 127 t14386 t14200)
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14400 t14277)
(.stop 255 t14400 t14278))
(.right true 120078125000000000000000000
(.stop 127 t14401 t14277)
(.stop 255 t14401 t14278)))))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 159 t14385 t14213)
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14398 t14271)
(.left true 562357482910156250000000000
(.right false 496875000000000000000000000
(.stop 255 t14480 t14283)
(.stop 255 t14480 t14284))
(.stop 319 t14481 t14272)))
(.right true 120078125000000000000000000
(.stop 159 t14399 t14271)
(.stop 359 t14399 t14272))))
(.right true 102812500000000000000000000
(.stop 159 t14386 t14213)
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14400 t14271)
(.left true 613063049316406250000000000
(.stop 255 t14482 t14272)
(.stop 191 t14483 t14272)))
(.right true 120078125000000000000000000
(.stop 159 t14401 t14271)
(.stop 319 t14401 t14272)))))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t14484 t13878)
(.stop 159 t14389 t13878))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 319 t13991 t14200)
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14387 t14277)
(.stop 255 t14387 t14278))
(.stop 359 t14388 t13890))
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14472 t14277)
(.stop 255 t14472 t14278))
(.stop 255 t14473 t13890))))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 159 t14484 t14213)
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14387 t14271)
(.stop 255 t14387 t14272))
(.stop 319 t14388 t13891)))
(.right true 102812500000000000000000000
(.stop 159 t14389 t14213)
(.left false 718750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t14472 t14271)
(.stop 255 t14472 t14272))
(.stop 255 t14473 t13891)))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13992 t13878)
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 127 t14402 t14200)
(.stop 255 t14402 t13890))
(.stop 159 t14403 t14144))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 127 t14402 t14213)
(.left false 656250000000000000000000000
(.stop 159 t14485 t13891)
(.stop 191 t14486 t13891)))
(.stop 159 t14403 t14145))))
(.right true 76250000000000000000000000
(.stop 255 t13993 t13878)
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13994 t14200)
(.left false 718750000000000000000000000
(.stop 159 t14487 t13890)
(.stop 159 t14488 t13890)))
(.stop 191 t13995 t14144))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13994 t14213)
(.left false 718750000000000000000000000
(.stop 191 t14487 t13891)
(.stop 191 t14488 t13891)))
(.stop 255 t13995 t14145))))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t14489 t14115)
(.left true 871118164062500000000000000
(.stop 95 t13998 t14115)
(.stop 63 t13999 t14115)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t13996 t14121)
(.stop 47 t13997 t14121))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t13998 t13854)
(.stop 95 t13998 t13858))
(.stop 63 t13999 t14121))))
(.left false 562500000000000000000000000
(.stop 47 t14001 t14154)
(.stop 63 t14002 t14154)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t13996 t14132)
(.stop 63 t13997 t14132))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t13998 t13863)
(.stop 95 t13998 t13864))
(.stop 63 t13999 t14132)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t13996 t13877)
(.stop 63 t13997 t13877))
(.left true 871118164062500000000000000
(.stop 127 t13998 t13877)
(.stop 63 t13999 t13877))))
(.left false 562500000000000000000000000
(.stop 63 t14001 t14169)
(.right false 397500000000000000000000000
(.stop 47 t14002 t14132)
(.stop 63 t14002 t13877)))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.stop 159 t14003 t14115)
(.stop 63 t14004 t14115))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t14005 t13848)
(.right true 76250000000000000000000000
(.stop 95 t14005 t13849)
(.stop 95 t14005 t13850)))
(.stop 95 t14006 t14115)))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t14003 t13854)
(.stop 127 t14003 t13858))
(.stop 95 t14004 t14121))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14005 t13856)
(.stop 95 t14005 t13857))
(.right true 76250000000000000000000000
(.stop 127 t14005 t13859)
(.stop 95 t14005 t13860)))
(.right false 198750000000000000000000000
(.stop 95 t14006 t13854)
(.stop 95 t14006 t13858)))))
(.left false 687500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t14490 t14154)
(.stop 47 t14491 t14154))
(.right false 132500000000000000000000000
(.stop 63 t14008 t14115)
(.stop 95 t14008 t14121))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t14003 t13863)
(.stop 127 t14003 t13864))
(.stop 95 t14004 t14132))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14005 t13865)
(.stop 127 t14005 t13866))
(.right true 76250000000000000000000000
(.stop 127 t14005 t13869)
(.stop 127 t14005 t13870)))
(.right false 331250000000000000000000000
(.stop 95 t14006 t13863)
(.stop 95 t14006 t13864))))
(.left true 871118164062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14003 t13878)
(.stop 159 t14003 t13879))
(.right true 76250000000000000000000000
(.stop 159 t14005 t13878)
(.left true 809547119140625000000000000
(.stop 159 t14492 t13879)
(.stop 127 t14493 t13879))))
(.left false 687500000000000000000000000
(.stop 95 t14004 t13877)
(.stop 127 t14006 t13877))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t14007 t14132)
(.stop 127 t14008 t14132))
(.left false 687500000000000000000000000
(.stop 63 t14007 t13877)
(.stop 127 t14008 t13877))))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14011 t13851)
(.stop 127 t14011 t13852))
(.right true 76250000000000000000000000
(.stop 95 t14011 t13849)
(.right true 102812500000000000000000000
(.stop 95 t14011 t14170)
(.stop 127 t14011 t14171))))
(.left false 875000000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14494 t13851)
(.left true 228847656250000000000000000
(.stop 159 t14012 t13852)
(.right true 102812500000000000000000000
(.stop 95 t14013 t14180)
(.left false 812500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14495 t14181)
(.stop 127 t14496 t14181))
(.left true 291625976562500000000000000
(.stop 95 t14497 t14181)
(.stop 127 t14498 t14181))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14012 t13849)
(.stop 95 t14013 t13849))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14012 t14170)
(.stop 127 t14012 t14171))
(.right true 102812500000000000000000000
(.stop 127 t14013 t14170)
(.left false 812500000000000000000000000
(.right false 99375000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14495 t14318)
(.stop 127 t14496 t14318))
(.left true 291625976562500000000000000
(.stop 95 t14495 t14319)
(.stop 127 t14496 t14319)))
(.right false 99375000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14497 t14318)
(.stop 127 t14498 t14318))
(.left true 291625976562500000000000000
(.stop 95 t14497 t14319)
(.stop 127 t14498 t14319))))))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14014 t13851)
(.left true 228847656250000000000000000
(.stop 127 t14015 t13852)
(.right true 102812500000000000000000000
(.stop 95 t14016 t14180)
(.left false 937500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t14499 t14181)
(.stop 127 t14500 t14181))
(.stop 127 t14501 t14181)))))
(.right true 76250000000000000000000000
(.stop 191 t14014 t13849)
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14015 t14170)
(.stop 95 t14015 t14171))
(.right true 102812500000000000000000000
(.stop 127 t14016 t14170)
(.left false 937500000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t14502 t14318)
(.stop 159 t14502 t14319))
(.right false 99375000000000000000000000
(.stop 127 t14501 t14318)
(.stop 127 t14501 t14319)))))))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14011 t13856)
(.right true 102812500000000000000000000
(.stop 95 t14011 t13882)
(.stop 191 t14011 t13883)))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14012 t13856)
(.stop 127 t14013 t13856))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14012 t13882)
(.stop 359 t14012 t13883))
(.right true 102812500000000000000000000
(.stop 159 t14013 t13882)
(.right false 165625000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t14018 t14186)
(.left false 812500000000000000000000000
(.stop 127 t14496 t14186)
(.stop 127 t14498 t14186)))
(.left true 291625976562500000000000000
(.stop 127 t14018 t14187)
(.left false 812500000000000000000000000
(.stop 159 t14496 t14187)
(.stop 127 t14498 t14187)))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14015 t13856)
(.stop 127 t14016 t13856))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14015 t13882)
(.stop 159 t14015 t13883))
(.right true 102812500000000000000000000
(.stop 127 t14016 t13882)
(.right false 165625000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t14502 t14186)
(.stop 159 t14501 t14186))
(.left false 937500000000000000000000000
(.stop 191 t14502 t14187)
(.stop 159 t14501 t14187))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14011 t13859)
(.right true 102812500000000000000000000
(.stop 95 t14011 t13861)
(.left false 875000000000000000000000000
(.stop 127 t14503 t13862)
(.stop 127 t14504 t13862))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14012 t13859)
(.stop 127 t14013 t13859))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14012 t13861)
(.stop 191 t14012 t13862))
(.right true 102812500000000000000000000
(.stop 159 t14013 t13861)
(.left true 291625976562500000000000000
(.right false 231875000000000000000000000
(.stop 127 t14018 t14190)
(.stop 127 t14018 t14191))
(.right false 231875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t14496 t14190)
(.stop 127 t14498 t14190))
(.left false 812500000000000000000000000
(.stop 159 t14496 t14191)
(.stop 127 t14498 t14191)))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14015 t13859)
(.stop 127 t14016 t13859))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14015 t13861)
(.stop 159 t14015 t13862))
(.right true 102812500000000000000000000
(.stop 127 t14016 t13861)
(.right false 231875000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t14505 t14190)
(.stop 191 t14506 t14190))
(.left true 291625976562500000000000000
(.stop 127 t14505 t14191)
(.stop 159 t14506 t14191))))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14011 t13865)
(.right true 102812500000000000000000000
(.stop 95 t14011 t13871)
(.left false 875000000000000000000000000
(.stop 127 t14503 t13872)
(.stop 127 t14504 t13872))))
(.right true 76250000000000000000000000
(.stop 95 t14011 t13869)
(.right true 102812500000000000000000000
(.stop 95 t14011 t13888)
(.stop 191 t14011 t13889))))
(.right false 331250000000000000000000000
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14012 t13865)
(.right true 102812500000000000000000000
(.stop 95 t14012 t13871)
(.stop 159 t14012 t13872)))
(.right true 76250000000000000000000000
(.stop 127 t14013 t13865)
(.right true 102812500000000000000000000
(.stop 159 t14013 t13871)
(.left true 291625976562500000000000000
(.stop 191 t14018 t13872)
(.left false 812500000000000000000000000
(.stop 191 t14496 t13872)
(.stop 159 t14498 t13872))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t14015 t13865)
(.stop 127 t14016 t13865))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14015 t13871)
(.stop 159 t14015 t13872))
(.right true 102812500000000000000000000
(.stop 127 t14016 t13871)
(.left true 291625976562500000000000000
(.stop 159 t14505 t13872)
(.left false 937500000000000000000000000
(.stop 159 t14500 t13872)
(.stop 127 t14507 t13872)))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14017 t13869)
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t14012 t13888)
(.stop 159 t14012 t13889))
(.right true 102812500000000000000000000
(.stop 95 t14015 t13888)
(.stop 127 t14015 t13889))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14013 t13869)
(.right true 102812500000000000000000000
(.stop 159 t14013 t13888)
(.left true 291625976562500000000000000
(.stop 159 t14018 t13889)
(.stop 319 t14019 t13889))))
(.right true 76250000000000000000000000
(.stop 127 t14016 t13869)
(.right true 102812500000000000000000000
(.stop 127 t14016 t13888)
(.left true 291625976562500000000000000
(.stop 127 t14505 t13889)
(.stop 159 t14506 t13889))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14011 t13878)
(.right true 102812500000000000000000000
(.stop 127 t14011 t13880)
(.right false 463750000000000000000000000
(.stop 159 t14011 t13890)
(.stop 159 t14011 t13891))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14017 t13878)
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14012 t13880)
(.right false 463750000000000000000000000
(.stop 159 t14012 t13890)
(.stop 127 t14012 t13891)))
(.right true 102812500000000000000000000
(.stop 127 t14015 t13880)
(.right false 463750000000000000000000000
(.stop 127 t14015 t13890)
(.stop 127 t14015 t13891)))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t14013 t13878)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t14018 t13880)
(.stop 255 t14018 t13881))
(.right true 102812500000000000000000000
(.stop 159 t14019 t13880)
(.right false 463750000000000000000000000
(.stop 191 t14019 t13890)
(.stop 191 t14019 t13891)))))
(.right true 76250000000000000000000000
(.stop 127 t14016 t13878)
(.right true 102812500000000000000000000
(.stop 159 t14016 t13880)
(.right false 463750000000000000000000000
(.stop 255 t14016 t13890)
(.stop 191 t14016 t13891)))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14022 t13851)
(.stop 127 t14024 t13851))
(.left false 812500000000000000000000000
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14508 t14180)
(.right false 33125000000000000000000000
(.left true 403902587890625000000000000
(.stop 95 t14509 t14364)
(.stop 127 t14510 t14364))
(.left true 403902587890625000000000000
(.stop 127 t14509 t14366)
(.stop 127 t14510 t14366))))
(.right true 102812500000000000000000000
(.stop 95 t14025 t14180)
(.left true 490826416015625000000000000
(.right false 33125000000000000000000000
(.stop 159 t14511 t14364)
(.left false 781250000000000000000000000
(.stop 127 t14512 t14366)
(.stop 127 t14513 t14366)))
(.right false 33125000000000000000000000
(.stop 159 t14514 t14364)
(.left false 781250000000000000000000000
(.stop 127 t14515 t14366)
(.stop 127 t14516 t14366))))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14517 t14180)
(.right false 33125000000000000000000000
(.left true 403902587890625000000000000
(.stop 95 t14518 t14364)
(.stop 127 t14519 t14364))
(.left true 403902587890625000000000000
(.stop 127 t14518 t14366)
(.stop 127 t14519 t14366))))
(.right true 102812500000000000000000000
(.stop 95 t14026 t14180)
(.right false 33125000000000000000000000
(.left true 490826416015625000000000000
(.left false 843750000000000000000000000
(.stop 127 t14520 t14364)
(.stop 127 t14521 t14364))
(.left false 843750000000000000000000000
(.stop 127 t14522 t14364)
(.stop 127 t14523 t14364)))
(.left true 490826416015625000000000000
(.left false 843750000000000000000000000
(.stop 127 t14520 t14366)
(.stop 127 t14521 t14366))
(.left false 843750000000000000000000000
(.stop 127 t14522 t14366)
(.stop 127 t14523 t14366))))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14022 t13849)
(.stop 319 t14024 t13849))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t14022 t14170)
(.left false 812500000000000000000000000
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t14509 t14318)
(.right true 120078125000000000000000000
(.stop 95 t14510 t14524)
(.stop 127 t14510 t14525)))
(.left true 403902587890625000000000000
(.stop 127 t14509 t14319)
(.right true 120078125000000000000000000
(.stop 95 t14510 t14379)
(.stop 127 t14510 t14380))))
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t14518 t14318)
(.stop 159 t14519 t14318))
(.right true 120078125000000000000000000
(.stop 95 t14517 t14379)
(.stop 159 t14517 t14380)))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14025 t14170)
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.left false 781250000000000000000000000
(.stop 159 t14512 t14318)
(.stop 159 t14513 t14318))
(.left false 781250000000000000000000000
(.stop 127 t14515 t14318)
(.stop 127 t14516 t14318)))
(.left true 490826416015625000000000000
(.left false 781250000000000000000000000
(.stop 191 t14512 t14319)
(.stop 255 t14513 t14319))
(.left false 781250000000000000000000000
(.stop 159 t14515 t14319)
(.stop 159 t14516 t14319)))))
(.right true 102812500000000000000000000
(.stop 127 t14026 t14170)
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.left false 843750000000000000000000000
(.stop 159 t14520 t14318)
(.stop 159 t14521 t14318))
(.left false 843750000000000000000000000
(.stop 127 t14522 t14318)
(.stop 127 t14523 t14318)))
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 95 t14526 t14379)
(.stop 159 t14526 t14380))
(.left false 843750000000000000000000000
(.stop 159 t14522 t14319)
(.stop 159 t14523 t14319)))))))))
(.right false 66250000000000000000000000
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t14027 t13851)
(.right true 102812500000000000000000000
(.stop 95 t14027 t14180)
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 127 t14527 t14181)
(.right false 33125000000000000000000000
(.stop 95 t14528 t14364)
(.stop 127 t14528 t14366)))
(.left false 781250000000000000000000000
(.stop 95 t14529 t14181)
(.stop 95 t14530 t14181)))))
(.right true 76250000000000000000000000
(.stop 95 t14029 t13851)
(.right true 102812500000000000000000000
(.stop 95 t14029 t14180)
(.stop 127 t14029 t14181))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t14028 t13851)
(.right true 102812500000000000000000000
(.stop 127 t14028 t14180)
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.right false 33125000000000000000000000
(.stop 127 t14531 t14364)
(.stop 127 t14531 t14366))
(.right false 33125000000000000000000000
(.stop 127 t14532 t14364)
(.stop 127 t14532 t14366)))
(.left false 843750000000000000000000000
(.stop 127 t14533 t14181)
(.stop 127 t14534 t14181)))))
(.right true 76250000000000000000000000
(.stop 127 t14030 t13851)
(.right true 102812500000000000000000000
(.stop 95 t14030 t14180)
(.left true 693648681640625000000000000
(.stop 95 t14050 t14181)
(.stop 95 t14051 t14181))))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 127 t14027 t13849)
(.stop 127 t14028 t13849))
(.left false 812500000000000000000000000
(.stop 127 t14029 t13849)
(.stop 127 t14030 t13849)))
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t14027 t14170)
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 127 t14527 t14318)
(.stop 127 t14528 t14318))
(.stop 127 t14045 t14318))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 127 t14527 t14319)
(.stop 159 t14528 t14319))
(.stop 127 t14045 t14319))))
(.right true 102812500000000000000000000
(.stop 127 t14029 t14170)
(.left true 693648681640625000000000000
(.stop 127 t14048 t14171)
(.stop 95 t14049 t14171))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t14028 t14170)
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 127 t14531 t14318)
(.stop 127 t14532 t14318))
(.stop 127 t14047 t14318))
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 159 t14531 t14319)
(.stop 159 t14532 t14319))
(.stop 159 t14047 t14319))))
(.right true 102812500000000000000000000
(.stop 127 t14030 t14170)
(.left true 693648681640625000000000000
(.stop 127 t14050 t14171)
(.stop 95 t14051 t14171))))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14022 t13856)
(.left false 812500000000000000000000000
(.stop 127 t14025 t13856)
(.stop 127 t14026 t13856)))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 127 t14508 t13882)
(.stop 127 t14517 t13882))
(.left false 812500000000000000000000000
(.stop 159 t14025 t13882)
(.stop 159 t14026 t13882)))
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14508 t14390)
(.left true 403902587890625000000000000
(.stop 127 t14509 t14391)
(.stop 127 t14510 t14391)))
(.right true 120078125000000000000000000
(.stop 127 t14508 t14392)
(.stop 255 t14508 t14393)))
(.right false 165625000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14517 t14390)
(.stop 159 t14517 t14391))
(.right true 120078125000000000000000000
(.stop 127 t14517 t14392)
(.stop 159 t14517 t14393))))
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 95 t14511 t14390)
(.stop 191 t14511 t14391))
(.left false 781250000000000000000000000
(.stop 191 t14515 t14186)
(.stop 191 t14516 t14186)))
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14511 t14392)
(.stop 191 t14511 t14393))
(.left false 781250000000000000000000000
(.stop 191 t14515 t14187)
(.stop 191 t14516 t14187))))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 95 t14526 t14390)
(.stop 159 t14526 t14391))
(.left false 843750000000000000000000000
(.stop 191 t14522 t14186)
(.stop 159 t14523 t14186)))
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 95 t14526 t14392)
(.stop 159 t14526 t14393))
(.right true 120078125000000000000000000
(.stop 127 t14535 t14392)
(.stop 159 t14535 t14393))))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14022 t13859)
(.left false 812500000000000000000000000
(.stop 127 t14025 t13859)
(.stop 127 t14026 t13859)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 191 t14022 t13861)
(.left false 812500000000000000000000000
(.right false 231875000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14508 t14394)
(.stop 191 t14508 t14395))
(.right true 120078125000000000000000000
(.stop 127 t14508 t14396)
(.stop 191 t14508 t14397)))
(.right false 231875000000000000000000000
(.stop 255 t14517 t14190)
(.stop 191 t14517 t14191))))
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t14025 t13861)
(.stop 159 t14026 t13861))
(.left false 812500000000000000000000000
(.right false 231875000000000000000000000
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14511 t14394)
(.stop 159 t14511 t14395))
(.right true 120078125000000000000000000
(.stop 127 t14514 t14394)
(.stop 191 t14514 t14395)))
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14511 t14396)
(.stop 159 t14511 t14397))
(.right true 120078125000000000000000000
(.stop 127 t14514 t14396)
(.stop 191 t14514 t14397))))
(.right false 231875000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t14526 t14190)
(.right true 120078125000000000000000000
(.stop 127 t14535 t14394)
(.stop 159 t14535 t14395)))
(.left true 490826416015625000000000000
(.stop 191 t14526 t14191)
(.stop 255 t14535 t14191))))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.stop 159 t14027 t13856)
(.stop 159 t14028 t13856))
(.left false 812500000000000000000000000
(.stop 127 t14029 t13856)
(.stop 159 t14030 t13856)))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t14027 t13882)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 159 t14527 t14186)
(.stop 159 t14528 t14186))
(.stop 159 t14045 t14186))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 159 t14527 t14187)
(.stop 159 t14528 t14187))
(.stop 159 t14045 t14187))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t14028 t14536)
(.stop 127 t14028 t14537))
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 159 t14531 t14186)
(.stop 159 t14532 t14186))
(.stop 191 t14047 t14186))
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 159 t14531 t14187)
(.stop 159 t14532 t14187))
(.stop 191 t14047 t14187)))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t14029 t13882)
(.right false 165625000000000000000000000
(.stop 127 t14029 t14186)
(.stop 159 t14029 t14187)))
(.right true 102812500000000000000000000
(.stop 159 t14030 t13882)
(.right false 165625000000000000000000000
(.stop 159 t14030 t14186)
(.stop 191 t14030 t14187))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t14027 t13859)
(.stop 191 t14028 t13859))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14027 t13861)
(.right false 231875000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 159 t14527 t14190)
(.stop 159 t14528 t14190))
(.stop 191 t14045 t14190))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 159 t14527 t14191)
(.stop 159 t14528 t14191))
(.stop 255 t14045 t14191))))
(.right true 102812500000000000000000000
(.stop 255 t14028 t13861)
(.right false 231875000000000000000000000
(.left true 587408447265625000000000000
(.stop 319 t14046 t14190)
(.stop 191 t14047 t14190))
(.left true 587408447265625000000000000
(.stop 191 t14046 t14191)
(.stop 191 t14047 t14191))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t14029 t13859)
(.right true 102812500000000000000000000
(.stop 159 t14029 t13861)
(.left true 693648681640625000000000000
(.stop 159 t14048 t13862)
(.stop 95 t14049 t13862))))
(.right true 76250000000000000000000000
(.stop 191 t14030 t13859)
(.right true 102812500000000000000000000
(.stop 159 t14030 t13861)
(.left true 693648681640625000000000000
(.stop 319 t14050 t13862)
(.stop 127 t14051 t13862)))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t14538 t13851)
(.stop 127 t14539 t13851))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14540 t14180)
(.right false 33125000000000000000000000
(.left true 403902587890625000000000000
(.stop 95 t14541 t14364)
(.stop 127 t14542 t14364))
(.left true 403902587890625000000000000
(.stop 127 t14541 t14366)
(.stop 127 t14542 t14366))))
(.right true 102812500000000000000000000
(.stop 95 t14054 t14180)
(.right false 33125000000000000000000000
(.left true 490826416015625000000000000
(.left false 906250000000000000000000000
(.stop 127 t14543 t14364)
(.stop 127 t14544 t14364))
(.left false 906250000000000000000000000
(.stop 127 t14545 t14364)
(.stop 127 t14546 t14364)))
(.left true 490826416015625000000000000
(.left false 906250000000000000000000000
(.stop 127 t14543 t14366)
(.stop 127 t14544 t14366))
(.left false 906250000000000000000000000
(.stop 127 t14545 t14366)
(.stop 127 t14546 t14366))))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t14547 t14180)
(.right false 33125000000000000000000000
(.stop 127 t14547 t14364)
(.stop 127 t14547 t14366)))
(.right true 102812500000000000000000000
(.stop 95 t14055 t14180)
(.right false 33125000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t14548 t14364)
(.stop 159 t14549 t14364))
(.left true 490826416015625000000000000
(.stop 127 t14548 t14366)
(.left false 968750000000000000000000000
(.stop 127 t14550 t14366)
(.stop 127 t14551 t14366))))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14034 t13849)
(.stop 255 t14035 t13849))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14540 t14170)
(.stop 127 t14054 t14170))
(.left true 446157226562500000000000000
(.right false 99375000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14540 t14524)
(.stop 127 t14540 t14525))
(.right true 120078125000000000000000000
(.stop 95 t14540 t14379)
(.stop 127 t14540 t14380)))
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.left false 906250000000000000000000000
(.stop 127 t14543 t14318)
(.stop 127 t14544 t14318))
(.left false 906250000000000000000000000
(.stop 127 t14545 t14318)
(.stop 127 t14546 t14318)))
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 95 t14552 t14379)
(.stop 127 t14552 t14380))
(.left false 906250000000000000000000000
(.stop 159 t14545 t14319)
(.stop 127 t14546 t14319))))))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t14547 t14170)
(.stop 127 t14055 t14170))
(.left true 446157226562500000000000000
(.right false 99375000000000000000000000
(.stop 127 t14547 t14318)
(.stop 159 t14547 t14319))
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t14548 t14318)
(.left false 968750000000000000000000000
(.stop 127 t14550 t14318)
(.stop 127 t14551 t14318)))
(.left true 490826416015625000000000000
(.stop 159 t14548 t14319)
(.stop 191 t14549 t14319))))))))
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t14036 t13851)
(.right true 102812500000000000000000000
(.stop 127 t14036 t14180)
(.left true 587408447265625000000000000
(.left false 906250000000000000000000000
(.right false 33125000000000000000000000
(.stop 127 t14553 t14364)
(.stop 127 t14553 t14366))
(.right false 33125000000000000000000000
(.stop 127 t14554 t14364)
(.stop 127 t14554 t14366)))
(.left false 906250000000000000000000000
(.stop 127 t14555 t14181)
(.stop 127 t14556 t14181)))))
(.right true 76250000000000000000000000
(.stop 127 t14037 t13851)
(.right true 102812500000000000000000000
(.stop 127 t14037 t14180)
(.left true 693648681640625000000000000
(.stop 127 t14056 t14181)
(.stop 95 t14057 t14181)))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t14038 t13851)
(.stop 127 t14039 t13851))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t14038 t14180)
(.left false 968750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t14557 t14181)
(.stop 127 t14558 t14181))
(.left true 587408447265625000000000000
(.stop 127 t14559 t14181)
(.stop 127 t14560 t14181))))
(.right true 102812500000000000000000000
(.stop 127 t14039 t14180)
(.left false 968750000000000000000000000
(.stop 127 t14561 t14181)
(.stop 127 t14562 t14181))))))
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t14036 t13849)
(.stop 127 t14037 t13849))
(.left true 639321289062500000000000000
(.stop 127 t14038 t13849)
(.stop 159 t14039 t13849)))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t14036 t14170)
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.left false 906250000000000000000000000
(.stop 127 t14553 t14318)
(.stop 127 t14554 t14318))
(.stop 191 t14061 t14318))
(.left true 587408447265625000000000000
(.left false 906250000000000000000000000
(.stop 127 t14553 t14319)
(.stop 127 t14554 t14319))
(.stop 255 t14061 t14319))))
(.right true 102812500000000000000000000
(.stop 127 t14037 t14170)
(.left true 693648681640625000000000000
(.stop 159 t14056 t14171)
(.stop 95 t14057 t14171))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t14038 t14170)
(.right false 99375000000000000000000000
(.left false 968750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t14557 t14318)
(.stop 127 t14558 t14318))
(.stop 127 t14563 t14318))
(.left false 968750000000000000000000000
(.stop 159 t14564 t14319)
(.stop 127 t14563 t14319))))
(.right true 102812500000000000000000000
(.stop 127 t14039 t14170)
(.left false 968750000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t14561 t14318)
(.stop 127 t14561 t14319))
(.stop 159 t14562 t14171))))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14034 t13856)
(.left false 937500000000000000000000000
(.stop 127 t14054 t13856)
(.stop 127 t14055 t13856)))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t14034 t13882)
(.left false 937500000000000000000000000
(.stop 127 t14054 t13882)
(.stop 127 t14055 t13882)))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.right false 165625000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t14540 t14390)
(.stop 127 t14540 t14391))
(.stop 191 t14540 t14187))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t14552 t14186)
(.left false 906250000000000000000000000
(.stop 159 t14545 t14186)
(.stop 127 t14546 t14186)))
(.left true 490826416015625000000000000
(.stop 159 t14552 t14187)
(.stop 191 t14565 t14187))))
(.left true 446157226562500000000000000
(.right false 165625000000000000000000000
(.stop 159 t14547 t14186)
(.stop 159 t14547 t14187))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t14548 t14186)
(.stop 159 t14549 t14186))
(.stop 255 t14055 t14187))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14034 t13859)
(.stop 255 t14035 t13859))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t14034 t13861)
(.left false 937500000000000000000000000
(.stop 127 t14054 t13861)
(.stop 127 t14055 t13861)))
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.right false 231875000000000000000000000
(.stop 159 t14540 t14190)
(.stop 159 t14540 t14191))
(.right false 231875000000000000000000000
(.stop 159 t14547 t14190)
(.stop 159 t14547 t14191)))
(.left false 937500000000000000000000000
(.right false 231875000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t14552 t14190)
(.stop 191 t14565 t14190))
(.stop 255 t14054 t14191))
(.right false 231875000000000000000000000
(.stop 191 t14055 t14190)
(.stop 159 t14055 t14191)))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 159 t14036 t13856)
(.stop 255 t14037 t13856))
(.left true 639321289062500000000000000
(.stop 159 t14038 t13856)
(.stop 319 t14039 t13856)))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t14036 t14536)
(.stop 127 t14036 t14537))
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.left false 906250000000000000000000000
(.stop 127 t14553 t14186)
(.stop 127 t14554 t14186))
(.stop 191 t14061 t14186))
(.left true 587408447265625000000000000
(.stop 191 t14060 t14187)
(.stop 159 t14061 t14187))))
(.right true 102812500000000000000000000
(.stop 159 t14037 t13882)
(.right false 165625000000000000000000000
(.stop 255 t14037 t14186)
(.stop 191 t14037 t14187))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 191 t14038 t13882)
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t14566 t14186)
(.stop 159 t14567 t14186))
(.left true 587408447265625000000000000
(.stop 159 t14566 t14187)
(.stop 127 t14567 t14187))))
(.right true 102812500000000000000000000
(.stop 159 t14039 t13882)
(.right false 165625000000000000000000000
(.stop 159 t14039 t14186)
(.stop 159 t14039 t14187))))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.stop 159 t14036 t13859)
(.stop 159 t14038 t13859))
(.left false 937500000000000000000000000
(.stop 191 t14037 t13859)
(.stop 255 t14039 t13859)))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 191 t14036 t13861)
(.right false 231875000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t14060 t14190)
(.stop 159 t14061 t14190))
(.stop 255 t14036 t14191)))
(.right true 102812500000000000000000000
(.stop 159 t14037 t13861)
(.left true 693648681640625000000000000
(.stop 255 t14056 t13862)
(.stop 127 t14057 t13862))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 159 t14038 t13861)
(.right false 231875000000000000000000000
(.stop 159 t14038 t14190)
(.stop 159 t14038 t14191)))
(.right true 102812500000000000000000000
(.stop 159 t14039 t13861)
(.right false 231875000000000000000000000
(.stop 159 t14039 t14190)
(.stop 159 t14039 t14191))))))))))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14022 t13865)
(.left false 812500000000000000000000000
(.stop 127 t14025 t13865)
(.stop 127 t14026 t13865)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t14022 t13871)
(.left false 812500000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t14508 t14328)
(.stop 255 t14508 t14329))
(.right false 298125000000000000000000000
(.stop 191 t14517 t14328)
(.stop 159 t14517 t14329))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t14025 t13871)
(.left true 490826416015625000000000000
(.right false 298125000000000000000000000
(.stop 255 t14511 t14328)
(.stop 255 t14511 t14329))
(.right false 298125000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t14514 t14470)
(.stop 191 t14514 t14471))
(.right true 120078125000000000000000000
(.stop 127 t14514 t14406)
(.stop 191 t14514 t14407)))))
(.right true 102812500000000000000000000
(.stop 159 t14026 t13871)
(.right false 298125000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t14526 t14328)
(.stop 191 t14535 t14328))
(.left true 490826416015625000000000000
(.stop 159 t14526 t14329)
(.stop 191 t14535 t14329)))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14022 t13869)
(.left false 812500000000000000000000000
(.stop 159 t14025 t13869)
(.stop 159 t14026 t13869)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 191 t14022 t13888)
(.left false 812500000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t14509 t13889)
(.stop 191 t14510 t13889))
(.stop 191 t14517 t13889)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14025 t13888)
(.left true 490826416015625000000000000
(.right true 120078125000000000000000000
(.stop 127 t14511 t14265)
(.stop 191 t14511 t14266))
(.right true 120078125000000000000000000
(.stop 159 t14514 t14265)
(.stop 319 t14514 t14266))))
(.right true 102812500000000000000000000
(.stop 159 t14026 t13888)
(.left true 490826416015625000000000000
(.stop 191 t14526 t13889)
(.stop 319 t14535 t13889)))))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t14027 t13865)
(.stop 191 t14028 t13865))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t14027 t13871)
(.left true 587408447265625000000000000
(.right false 298125000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t14527 t14328)
(.stop 159 t14528 t14328))
(.left false 781250000000000000000000000
(.stop 159 t14527 t14329)
(.stop 159 t14528 t14329)))
(.left false 781250000000000000000000000
(.stop 255 t14529 t13872)
(.stop 191 t14530 t13872))))
(.right true 102812500000000000000000000
(.stop 255 t14028 t13871)
(.left true 587408447265625000000000000
(.right false 298125000000000000000000000
(.stop 191 t14046 t14328)
(.stop 191 t14046 t14329))
(.right false 298125000000000000000000000
(.stop 191 t14047 t14328)
(.stop 191 t14047 t14329))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t14029 t13865)
(.right true 102812500000000000000000000
(.stop 191 t14029 t13871)
(.left true 693648681640625000000000000
(.stop 191 t14048 t13872)
(.stop 127 t14049 t13872))))
(.right true 76250000000000000000000000
(.stop 191 t14030 t13865)
(.right true 102812500000000000000000000
(.stop 191 t14030 t13871)
(.left true 693648681640625000000000000
(.stop 191 t14050 t13872)
(.stop 127 t14051 t13872))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t14027 t13869)
(.stop 255 t14028 t13869))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t14027 t13888)
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 319 t14527 t13889)
(.stop 255 t14528 t13889))
(.left false 781250000000000000000000000
(.stop 255 t14529 t13889)
(.stop 191 t14530 t13889))))
(.right true 102812500000000000000000000
(.stop 255 t14028 t13888)
(.left true 587408447265625000000000000
(.right true 120078125000000000000000000
(.stop 159 t14046 t14265)
(.stop 191 t14046 t14266))
(.stop 319 t14047 t13889)))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t14029 t13869)
(.right true 102812500000000000000000000
(.stop 191 t14029 t13888)
(.left true 693648681640625000000000000
(.stop 255 t14048 t13889)
(.stop 127 t14049 t13889))))
(.right true 76250000000000000000000000
(.stop 255 t14030 t13869)
(.right true 102812500000000000000000000
(.stop 191 t14030 t13888)
(.left true 693648681640625000000000000
(.stop 191 t14050 t13889)
(.stop 127 t14051 t13889))))))))
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14034 t13865)
(.stop 255 t14035 t13865))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t14034 t13871)
(.left false 937500000000000000000000000
(.stop 255 t14540 t13872)
(.stop 159 t14547 t13872)))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t14054 t13871)
(.stop 127 t14055 t13871))
(.left false 937500000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t14054 t14328)
(.stop 191 t14054 t14329))
(.right false 298125000000000000000000000
(.stop 159 t14055 t14328)
(.stop 159 t14055 t14329))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t14034 t13869)
(.stop 255 t14035 t13869))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t14034 t13888)
(.left false 937500000000000000000000000
(.stop 159 t14540 t13889)
(.stop 159 t14547 t13889)))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t14054 t13888)
(.stop 127 t14055 t13888))
(.left false 937500000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t14552 t13889)
(.stop 191 t14565 t13889))
(.stop 191 t14055 t13889))))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t14036 t13865)
(.stop 159 t14038 t13865))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14036 t13871)
(.left true 587408447265625000000000000
(.stop 319 t14060 t13872)
(.stop 255 t14061 t13872)))
(.right true 102812500000000000000000000
(.stop 159 t14038 t13871)
(.left true 587408447265625000000000000
(.stop 159 t14566 t13872)
(.stop 159 t14567 t13872)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t14037 t13865)
(.right true 102812500000000000000000000
(.stop 191 t14037 t13871)
(.left true 693648681640625000000000000
(.stop 159 t14056 t13872)
(.stop 127 t14057 t13872))))
(.right true 76250000000000000000000000
(.stop 255 t14039 t13865)
(.right true 102812500000000000000000000
(.stop 159 t14039 t13871)
(.stop 255 t14039 t13872)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t14036 t13869)
(.stop 191 t14038 t13869))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t14036 t13888)
(.left true 587408447265625000000000000
(.stop 191 t14060 t13889)
(.stop 191 t14061 t13889)))
(.right true 102812500000000000000000000
(.stop 191 t14038 t13888)
(.stop 255 t14038 t13889))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t14037 t13869)
(.right true 102812500000000000000000000
(.stop 191 t14037 t13888)
(.left true 693648681640625000000000000
(.stop 159 t14056 t13889)
(.stop 127 t14057 t13889))))
(.right true 76250000000000000000000000
(.stop 255 t14039 t13869)
(.right true 102812500000000000000000000
(.stop 191 t14039 t13888)
(.stop 191 t14039 t13889))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 191 t14022 t13878)
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t14508 t13880)
(.stop 159 t14517 t13880))
(.right false 463750000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t14508 t13890)
(.stop 191 t14517 t13890))
(.left false 812500000000000000000000000
(.stop 255 t14508 t13891)
(.stop 159 t14517 t13891)))))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t14025 t13878)
(.stop 191 t14026 t13878))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14025 t14200)
(.left true 490826416015625000000000000
(.stop 255 t14511 t13890)
(.left false 781250000000000000000000000
(.stop 255 t14515 t13890)
(.stop 191 t14516 t13890))))
(.right true 102812500000000000000000000
(.stop 191 t14025 t14213)
(.left true 490826416015625000000000000
(.stop 255 t14511 t13891)
(.left false 781250000000000000000000000
(.stop 255 t14515 t13891)
(.stop 191 t14516 t13891)))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t14026 t14200)
(.left true 490826416015625000000000000
(.stop 191 t14526 t13890)
(.stop 255 t14535 t13890)))
(.right true 102812500000000000000000000
(.stop 191 t14026 t14213)
(.left true 490826416015625000000000000
(.stop 159 t14526 t13891)
(.stop 255 t14535 t13891)))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t14044 t13878)
(.stop 191 t14045 t13878))
(.left true 587408447265625000000000000
(.stop 191 t14046 t13878)
(.stop 191 t14047 t13878)))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t14044 t14200)
(.stop 159 t14045 t14200))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 255 t14527 t13890)
(.stop 255 t14528 t13890))
(.left false 781250000000000000000000000
(.stop 255 t14529 t13890)
(.stop 191 t14530 t13890))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t14044 t14213)
(.stop 191 t14045 t14213))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 255 t14527 t13891)
(.stop 255 t14528 t13891))
(.left false 781250000000000000000000000
(.stop 255 t14529 t13891)
(.stop 191 t14530 t13891)))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t14028 t14200)
(.left true 587408447265625000000000000
(.stop 319 t14046 t13890)
(.stop 255 t14047 t13890)))
(.right true 102812500000000000000000000
(.stop 319 t14028 t14213)
(.left true 587408447265625000000000000
(.stop 255 t14046 t13891)
(.stop 255 t14047 t13891))))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t14048 t13878)
(.stop 159 t14049 t13878))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t14029 t14200)
(.left true 693648681640625000000000000
(.stop 255 t14048 t13890)
(.stop 159 t14049 t13890)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t14048 t14213)
(.stop 319 t14048 t13891))
(.stop 255 t14049 t14145))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t14050 t13878)
(.stop 191 t14051 t13878))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t14030 t14200)
(.left true 693648681640625000000000000
(.stop 191 t14050 t13890)
(.stop 159 t14051 t13890)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t14050 t14213)
(.stop 255 t14050 t13891))
(.stop 255 t14051 t14145)))))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t14034 t13878)
(.left false 937500000000000000000000000
(.stop 159 t14054 t13878)
(.stop 159 t14055 t13878)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 191 t14034 t13880)
(.right false 463750000000000000000000000
(.stop 255 t14034 t13890)
(.stop 255 t14034 t13891)))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t14054 t13880)
(.stop 159 t14055 t13880))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t14054 t13890)
(.stop 255 t14054 t13891))
(.right false 463750000000000000000000000
(.stop 159 t14055 t13890)
(.stop 159 t14055 t13891))))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t14060 t13878)
(.stop 191 t14061 t13878))
(.stop 255 t14038 t13878))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t14036 t14200)
(.left true 587408447265625000000000000
(.stop 191 t14060 t13890)
(.stop 191 t14061 t13890)))
(.right true 102812500000000000000000000
(.stop 255 t14036 t14213)
(.left true 587408447265625000000000000
(.stop 191 t14060 t13891)
(.stop 191 t14061 t13891))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14038 t14200)
(.stop 255 t14038 t13890))
(.right true 102812500000000000000000000
(.stop 191 t14038 t14213)
(.stop 255 t14038 t13891)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t14056 t13878)
(.stop 255 t14057 t13878))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14037 t14200)
(.stop 319 t14037 t13890))
(.right true 102812500000000000000000000
(.stop 255 t14037 t14213)
(.stop 255 t14037 t13891))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t14058 t13878)
(.stop 255 t14059 t13878))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14039 t14200)
(.stop 159 t14039 t13890))
(.right true 102812500000000000000000000
(.stop 191 t14039 t14213)
(.stop 191 t14039 t13891))))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14064 t13851)
(.stop 95 t14064 t13852))
(.right true 76250000000000000000000000
(.stop 95 t14064 t13849)
(.stop 95 t14064 t13850)))
(.right false 66250000000000000000000000
(.stop 95 t14065 t13848)
(.stop 95 t14065 t14114)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14066 t13851)
(.stop 95 t14066 t13852))
(.right true 76250000000000000000000000
(.stop 127 t14066 t13849)
(.stop 127 t14066 t13850)))
(.right false 66250000000000000000000000
(.stop 127 t14067 t13848)
(.right true 76250000000000000000000000
(.stop 95 t14067 t13849)
(.stop 95 t14067 t13850)))))
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t14064 t13856)
(.stop 127 t14064 t13857))
(.stop 127 t14065 t13854))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t14066 t13856)
(.right true 102812500000000000000000000
(.stop 95 t14066 t13882)
(.stop 95 t14066 t13883)))
(.right true 76250000000000000000000000
(.stop 95 t14067 t13856)
(.stop 95 t14067 t13857))))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t14064 t13859)
(.stop 159 t14064 t13860))
(.stop 127 t14065 t13858))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t14066 t13859)
(.right true 102812500000000000000000000
(.stop 127 t14066 t13861)
(.stop 95 t14066 t13862)))
(.right true 76250000000000000000000000
(.stop 127 t14067 t13859)
(.stop 95 t14067 t13860))))))
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t14568 t14115)
(.left true 1141547851562500000000000000
(.stop 63 t14074 t14115)
(.stop 47 t14075 t14115)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t14072 t14121)
(.stop 47 t14073 t14121))
(.left true 1141547851562500000000000000
(.stop 127 t14074 t14121)
(.stop 47 t14075 t14121)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t14064 t13865)
(.stop 159 t14064 t13866))
(.right true 76250000000000000000000000
(.stop 159 t14064 t13869)
(.stop 159 t14064 t13870)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t14066 t13865)
(.right true 102812500000000000000000000
(.stop 127 t14066 t13871)
(.stop 127 t14066 t13872)))
(.right true 76250000000000000000000000
(.stop 191 t14066 t13869)
(.right true 102812500000000000000000000
(.stop 159 t14066 t13888)
(.stop 127 t14066 t13889)))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t14065 t13863)
(.stop 127 t14065 t13864))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14067 t13865)
(.stop 95 t14067 t13866))
(.right true 76250000000000000000000000
(.stop 127 t14067 t13869)
(.stop 95 t14067 t13870)))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t14064 t13878)
(.right false 463750000000000000000000000
(.stop 191 t14064 t14144)
(.stop 191 t14064 t14145)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t14070 t13878)
(.stop 159 t14071 t13878))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t14070 t14144)
(.stop 127 t14071 t14144))
(.left true 809547119140625000000000000
(.stop 159 t14070 t14145)
(.stop 127 t14071 t14145)))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14065 t13878)
(.stop 127 t14065 t13879))
(.right true 76250000000000000000000000
(.stop 159 t14067 t13878)
(.stop 159 t14067 t13879)))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t14072 t14132)
(.stop 47 t14073 t14132))
(.left true 1141547851562500000000000000
(.stop 95 t14074 t14132)
(.stop 47 t14075 t14132)))
(.left false 812500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t14072 t13877)
(.stop 47 t14073 t13877))
(.left true 1141547851562500000000000000
(.stop 95 t14074 t13877)
(.stop 47 t14075 t13877))))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14076 t13851)
(.stop 127 t14076 t13852))
(.right true 76250000000000000000000000
(.stop 127 t14076 t13849)
(.stop 159 t14076 t13850)))
(.right false 66250000000000000000000000
(.stop 159 t14077 t13848)
(.right true 76250000000000000000000000
(.stop 95 t14077 t13849)
(.stop 95 t14077 t13850))))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14078 t13851)
(.stop 127 t14078 t13852))
(.right true 76250000000000000000000000
(.stop 127 t14078 t13849)
(.right true 102812500000000000000000000
(.stop 95 t14078 t14170)
(.stop 95 t14078 t14171))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t14079 t13851)
(.stop 95 t14079 t13852))
(.right true 76250000000000000000000000
(.stop 127 t14079 t13849)
(.stop 95 t14079 t13850)))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t14076 t13856)
(.right true 102812500000000000000000000
(.stop 127 t14076 t13882)
(.stop 95 t14076 t13883)))
(.right true 76250000000000000000000000
(.stop 127 t14077 t13856)
(.stop 95 t14077 t13857)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t14078 t13856)
(.right true 102812500000000000000000000
(.stop 127 t14078 t13882)
(.stop 95 t14078 t13883)))
(.right true 76250000000000000000000000
(.stop 127 t14079 t13856)
(.stop 95 t14079 t13857))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t14076 t13859)
(.right true 102812500000000000000000000
(.stop 127 t14076 t13861)
(.stop 95 t14076 t13862)))
(.right true 76250000000000000000000000
(.stop 127 t14077 t13859)
(.stop 95 t14077 t13860)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 191 t14078 t13859)
(.right true 102812500000000000000000000
(.stop 127 t14078 t13861)
(.stop 127 t14078 t13862)))
(.right true 76250000000000000000000000
(.stop 159 t14079 t13859)
(.stop 127 t14079 t13860))))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t14080 t14115)
(.stop 47 t14081 t14115))
(.left true 1141547851562500000000000000
(.stop 127 t14082 t14115)
(.stop 63 t14083 t14115)))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t14080 t13854)
(.stop 95 t14080 t13858))
(.stop 47 t14081 t14121))
(.left true 1141547851562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t14082 t13854)
(.stop 95 t14082 t13858))
(.stop 63 t14083 t14121)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t14076 t13865)
(.right true 102812500000000000000000000
(.stop 159 t14076 t13871)
(.stop 127 t14076 t13872)))
(.right true 76250000000000000000000000
(.stop 191 t14076 t13869)
(.right true 102812500000000000000000000
(.stop 159 t14076 t13888)
(.stop 127 t14076 t13889))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t14077 t13865)
(.stop 127 t14077 t13866))
(.right true 76250000000000000000000000
(.stop 159 t14077 t13869)
(.stop 127 t14077 t13870))))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t14078 t13865)
(.right true 102812500000000000000000000
(.stop 159 t14078 t13871)
(.stop 127 t14078 t13872)))
(.right true 76250000000000000000000000
(.stop 191 t14078 t13869)
(.right true 102812500000000000000000000
(.stop 159 t14078 t13888)
(.stop 127 t14078 t13889))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t14079 t13865)
(.stop 127 t14079 t13866))
(.right true 76250000000000000000000000
(.stop 159 t14079 t13869)
(.stop 127 t14079 t13870)))))
(.left true 871118164062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t14084 t13878)
(.stop 159 t14085 t13878))
(.right false 463750000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t14084 t14144)
(.stop 159 t14085 t14144))
(.left true 809547119140625000000000000
(.stop 159 t14084 t14145)
(.stop 159 t14085 t14145))))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t14088 t13878)
(.stop 191 t14089 t13878))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t14078 t14200)
(.stop 127 t14078 t13890))
(.left true 809547119140625000000000000
(.stop 191 t14088 t14145)
(.stop 159 t14089 t14145)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t14077 t13878)
(.left true 935103759765625000000000000
(.stop 127 t14569 t13879)
(.stop 95 t14570 t13879)))
(.right true 76250000000000000000000000
(.stop 255 t14079 t13878)
(.right false 463750000000000000000000000
(.stop 159 t14079 t14144)
(.stop 159 t14079 t14145))))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t14080 t13863)
(.stop 95 t14080 t13864))
(.stop 63 t14081 t14132))
(.left true 1141547851562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t14082 t13863)
(.stop 127 t14082 t13864))
(.stop 63 t14083 t14132)))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 127 t14080 t13877)
(.stop 63 t14081 t13877))
(.left true 1141547851562500000000000000
(.stop 159 t14082 t13877)
(.stop 63 t14083 t13877))))))))))
(.left false 750000000000000000000000000
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t14090 t14307)
(.stop 31 t14091 t14307))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t14092 t14154)
(.stop 47 t14092 t14169))
(.stop 31 t14093 t14307)))
(.left false 625000000000000000000000000
(.stop 23 t14094 t14307)
(.stop 31 t14095 t14307)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t14096 t14307)
(.stop 23 t14097 t14307))
(.left false 625000000000000000000000000
(.stop 15 t14098 t14307)
(.stop 15 t14099 t14307))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 875000000000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t14100 t14154)
(.left false 812500000000000000000000000
(.stop 47 t14571 t14169)
(.stop 47 t14572 t14169)))
(.stop 31 t14101 t14307))
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t14102 t14154)
(.stop 47 t14103 t14154))
(.left false 937500000000000000000000000
(.stop 47 t14102 t14169)
(.right false 397500000000000000000000000
(.stop 47 t14103 t14132)
(.stop 47 t14103 t13877))))
(.left false 937500000000000000000000000
(.stop 31 t14573 t14307)
(.stop 31 t14574 t14307))))
(.left false 875000000000000000000000000
(.left true 2392285156250000000000000000
(.stop 23 t14575 t14307)
(.stop 23 t14576 t14307))
(.left true 2392285156250000000000000000
(.stop 23 t14106 t14307)
(.stop 23 t14107 t14307))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t14108 t14307)
(.stop 15 t14109 t14307))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t14110 t14307)
(.stop 15 t14111 t14307))
(.left true 4401191406250000000000000000
(.stop 15 t14112 t14307)
(.stop 11 t14113 t14307))))))))

theorem tree00_ok : Route.test 92 359 61747081101758 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R030
