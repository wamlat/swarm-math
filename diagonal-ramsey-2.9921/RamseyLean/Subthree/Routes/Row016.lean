import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part058
import Subthree.Sides.Part085
import Subthree.Sides.Part086
import Subthree.Sides.Part087
import Subthree.Sides.Part088
import Subthree.Sides.Part089
import Subthree.Sides.Part090

/-! All 1029 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R016
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,12,0,-3,84729129,59622828194651⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,30⟩
def gy : Grid := ⟨0,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,0,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,0,0,55000000000000000000000000,0,332000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t05882 : Card gx false := ⟨Group087.side05882,Group087.side05882_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t05883 : Card gx false := ⟨Group087.side05883,Group087.side05883_sound⟩
def t05884 : Card gx false := ⟨Group087.side05884,Group087.side05884_sound⟩
def t01962 : Card gy true := ⟨Group054.side01962,Group054.side01962_sound⟩
def t01963 : Card gy true := ⟨Group054.side01963,Group054.side01963_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t05885 : Card gx false := ⟨Group087.side05885,Group087.side05885_sound⟩
def t05886 : Card gx false := ⟨Group087.side05886,Group087.side05886_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t05887 : Card gx false := ⟨Group087.side05887,Group087.side05887_sound⟩
def t05888 : Card gx false := ⟨Group087.side05888,Group087.side05888_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t05889 : Card gx false := ⟨Group087.side05889,Group087.side05889_sound⟩
def t05890 : Card gx false := ⟨Group087.side05890,Group087.side05890_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t05891 : Card gx false := ⟨Group087.side05891,Group087.side05891_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t05892 : Card gx false := ⟨Group087.side05892,Group087.side05892_sound⟩
def t05893 : Card gx false := ⟨Group087.side05893,Group087.side05893_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t05894 : Card gx false := ⟨Group087.side05894,Group087.side05894_sound⟩
def t05895 : Card gx false := ⟨Group087.side05895,Group087.side05895_sound⟩
def t05896 : Card gx false := ⟨Group087.side05896,Group087.side05896_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t05897 : Card gx false := ⟨Group087.side05897,Group087.side05897_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t05898 : Card gx false := ⟨Group087.side05898,Group087.side05898_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t05899 : Card gx false := ⟨Group087.side05899,Group087.side05899_sound⟩
def t05900 : Card gx false := ⟨Group087.side05900,Group087.side05900_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t05901 : Card gx false := ⟨Group087.side05901,Group087.side05901_sound⟩
def t05902 : Card gx false := ⟨Group087.side05902,Group087.side05902_sound⟩
def t05903 : Card gx false := ⟨Group087.side05903,Group087.side05903_sound⟩
def t05904 : Card gx false := ⟨Group087.side05904,Group087.side05904_sound⟩
def t05905 : Card gx false := ⟨Group087.side05905,Group087.side05905_sound⟩
def t05906 : Card gx false := ⟨Group087.side05906,Group087.side05906_sound⟩
def t05907 : Card gx false := ⟨Group087.side05907,Group087.side05907_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t05908 : Card gx false := ⟨Group087.side05908,Group087.side05908_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t05909 : Card gx false := ⟨Group087.side05909,Group087.side05909_sound⟩
def t05910 : Card gx false := ⟨Group087.side05910,Group087.side05910_sound⟩
def t05911 : Card gx false := ⟨Group087.side05911,Group087.side05911_sound⟩
def t05912 : Card gx false := ⟨Group087.side05912,Group087.side05912_sound⟩
def t05913 : Card gx false := ⟨Group087.side05913,Group087.side05913_sound⟩
def t05914 : Card gx false := ⟨Group087.side05914,Group087.side05914_sound⟩
def t05915 : Card gx false := ⟨Group087.side05915,Group087.side05915_sound⟩
def t05916 : Card gx false := ⟨Group087.side05916,Group087.side05916_sound⟩
def t05917 : Card gx false := ⟨Group087.side05917,Group087.side05917_sound⟩
def t05918 : Card gx false := ⟨Group087.side05918,Group087.side05918_sound⟩
def t05919 : Card gx false := ⟨Group087.side05919,Group087.side05919_sound⟩
def t05920 : Card gx false := ⟨Group087.side05920,Group087.side05920_sound⟩
def t05921 : Card gx false := ⟨Group087.side05921,Group087.side05921_sound⟩
def t05922 : Card gx false := ⟨Group087.side05922,Group087.side05922_sound⟩
def t05923 : Card gx false := ⟨Group087.side05923,Group087.side05923_sound⟩
def t05924 : Card gx false := ⟨Group087.side05924,Group087.side05924_sound⟩
def t05925 : Card gx false := ⟨Group087.side05925,Group087.side05925_sound⟩
def t05926 : Card gx false := ⟨Group087.side05926,Group087.side05926_sound⟩
def t05927 : Card gx false := ⟨Group087.side05927,Group087.side05927_sound⟩
def t05928 : Card gx false := ⟨Group087.side05928,Group087.side05928_sound⟩
def t05929 : Card gx false := ⟨Group087.side05929,Group087.side05929_sound⟩
def t05930 : Card gx false := ⟨Group087.side05930,Group087.side05930_sound⟩
def t05931 : Card gx false := ⟨Group087.side05931,Group087.side05931_sound⟩
def t05932 : Card gx false := ⟨Group087.side05932,Group087.side05932_sound⟩
def t05933 : Card gx false := ⟨Group087.side05933,Group087.side05933_sound⟩
def t05934 : Card gx false := ⟨Group087.side05934,Group087.side05934_sound⟩
def t05935 : Card gx false := ⟨Group087.side05935,Group087.side05935_sound⟩
def t05936 : Card gx false := ⟨Group087.side05936,Group087.side05936_sound⟩
def t05937 : Card gx false := ⟨Group087.side05937,Group087.side05937_sound⟩
def t05938 : Card gx false := ⟨Group087.side05938,Group087.side05938_sound⟩
def t05939 : Card gx false := ⟨Group087.side05939,Group087.side05939_sound⟩
def t05940 : Card gx false := ⟨Group087.side05940,Group087.side05940_sound⟩
def t05941 : Card gx false := ⟨Group087.side05941,Group087.side05941_sound⟩
def t05942 : Card gx false := ⟨Group087.side05942,Group087.side05942_sound⟩
def t05943 : Card gx false := ⟨Group087.side05943,Group087.side05943_sound⟩
def t05944 : Card gx false := ⟨Group087.side05944,Group087.side05944_sound⟩
def t05945 : Card gx false := ⟨Group087.side05945,Group087.side05945_sound⟩
def t05946 : Card gx false := ⟨Group087.side05946,Group087.side05946_sound⟩
def t05947 : Card gx false := ⟨Group087.side05947,Group087.side05947_sound⟩
def t05948 : Card gx false := ⟨Group087.side05948,Group087.side05948_sound⟩
def t05949 : Card gx false := ⟨Group087.side05949,Group087.side05949_sound⟩
def t05950 : Card gx false := ⟨Group087.side05950,Group087.side05950_sound⟩
def t05951 : Card gx false := ⟨Group087.side05951,Group087.side05951_sound⟩
def t05952 : Card gx false := ⟨Group087.side05952,Group087.side05952_sound⟩
def t05953 : Card gx false := ⟨Group087.side05953,Group087.side05953_sound⟩
def t05954 : Card gx false := ⟨Group087.side05954,Group087.side05954_sound⟩
def t05955 : Card gx false := ⟨Group087.side05955,Group087.side05955_sound⟩
def t05956 : Card gx false := ⟨Group087.side05956,Group087.side05956_sound⟩
def t05957 : Card gx false := ⟨Group087.side05957,Group087.side05957_sound⟩
def t05958 : Card gx false := ⟨Group087.side05958,Group087.side05958_sound⟩
def t05959 : Card gx false := ⟨Group087.side05959,Group087.side05959_sound⟩
def t05960 : Card gx false := ⟨Group087.side05960,Group087.side05960_sound⟩
def t05961 : Card gx false := ⟨Group087.side05961,Group087.side05961_sound⟩
def t05962 : Card gx false := ⟨Group087.side05962,Group087.side05962_sound⟩
def t05963 : Card gx false := ⟨Group087.side05963,Group087.side05963_sound⟩
def t05964 : Card gx false := ⟨Group087.side05964,Group087.side05964_sound⟩
def t05965 : Card gx false := ⟨Group087.side05965,Group087.side05965_sound⟩
def t05966 : Card gx false := ⟨Group087.side05966,Group087.side05966_sound⟩
def t05967 : Card gx false := ⟨Group087.side05967,Group087.side05967_sound⟩
def t05968 : Card gx false := ⟨Group087.side05968,Group087.side05968_sound⟩
def t05969 : Card gx false := ⟨Group087.side05969,Group087.side05969_sound⟩
def t05970 : Card gx false := ⟨Group087.side05970,Group087.side05970_sound⟩
def t05971 : Card gx false := ⟨Group087.side05971,Group087.side05971_sound⟩
def t05972 : Card gx false := ⟨Group087.side05972,Group087.side05972_sound⟩
def t05973 : Card gx false := ⟨Group087.side05973,Group087.side05973_sound⟩
def t02569 : Card gy true := ⟨Group058.side02569,Group058.side02569_sound⟩
def t02570 : Card gy true := ⟨Group058.side02570,Group058.side02570_sound⟩
def t01982 : Card gy true := ⟨Group055.side01982,Group055.side01982_sound⟩
def t01983 : Card gy true := ⟨Group055.side01983,Group055.side01983_sound⟩
def t05974 : Card gx false := ⟨Group087.side05974,Group087.side05974_sound⟩
def t05975 : Card gx false := ⟨Group087.side05975,Group087.side05975_sound⟩
def t05976 : Card gx false := ⟨Group087.side05976,Group087.side05976_sound⟩
def t05977 : Card gx false := ⟨Group087.side05977,Group087.side05977_sound⟩
def t05978 : Card gx false := ⟨Group087.side05978,Group087.side05978_sound⟩
def t05979 : Card gx false := ⟨Group087.side05979,Group087.side05979_sound⟩
def t05980 : Card gx false := ⟨Group087.side05980,Group087.side05980_sound⟩
def t05981 : Card gx false := ⟨Group087.side05981,Group087.side05981_sound⟩
def t05982 : Card gx false := ⟨Group087.side05982,Group087.side05982_sound⟩
def t05983 : Card gx false := ⟨Group087.side05983,Group087.side05983_sound⟩
def t05984 : Card gx false := ⟨Group087.side05984,Group087.side05984_sound⟩
def t05985 : Card gx false := ⟨Group087.side05985,Group087.side05985_sound⟩
def t05986 : Card gx false := ⟨Group087.side05986,Group087.side05986_sound⟩
def t05987 : Card gx false := ⟨Group087.side05987,Group087.side05987_sound⟩
def t05988 : Card gx false := ⟨Group087.side05988,Group087.side05988_sound⟩
def t05989 : Card gx false := ⟨Group087.side05989,Group087.side05989_sound⟩
def t05990 : Card gx false := ⟨Group087.side05990,Group087.side05990_sound⟩
def t05991 : Card gx false := ⟨Group087.side05991,Group087.side05991_sound⟩
def t05992 : Card gx false := ⟨Group087.side05992,Group087.side05992_sound⟩
def t05993 : Card gx false := ⟨Group087.side05993,Group087.side05993_sound⟩
def t05994 : Card gx false := ⟨Group087.side05994,Group087.side05994_sound⟩
def t05995 : Card gx false := ⟨Group087.side05995,Group087.side05995_sound⟩
def t05996 : Card gx false := ⟨Group087.side05996,Group087.side05996_sound⟩
def t05997 : Card gx false := ⟨Group087.side05997,Group087.side05997_sound⟩
def t05998 : Card gx false := ⟨Group088.side05998,Group088.side05998_sound⟩
def t05999 : Card gx false := ⟨Group088.side05999,Group088.side05999_sound⟩
def t06000 : Card gx false := ⟨Group088.side06000,Group088.side06000_sound⟩
def t06001 : Card gx false := ⟨Group088.side06001,Group088.side06001_sound⟩
def t06002 : Card gx false := ⟨Group088.side06002,Group088.side06002_sound⟩
def t06003 : Card gx false := ⟨Group088.side06003,Group088.side06003_sound⟩
def t06004 : Card gx false := ⟨Group088.side06004,Group088.side06004_sound⟩
def t06005 : Card gx false := ⟨Group088.side06005,Group088.side06005_sound⟩
def t06006 : Card gx false := ⟨Group088.side06006,Group088.side06006_sound⟩
def t06007 : Card gx false := ⟨Group088.side06007,Group088.side06007_sound⟩
def t06008 : Card gx false := ⟨Group088.side06008,Group088.side06008_sound⟩
def t06009 : Card gx false := ⟨Group088.side06009,Group088.side06009_sound⟩
def t06010 : Card gx false := ⟨Group088.side06010,Group088.side06010_sound⟩
def t06011 : Card gx false := ⟨Group088.side06011,Group088.side06011_sound⟩
def t06012 : Card gx false := ⟨Group088.side06012,Group088.side06012_sound⟩
def t06013 : Card gx false := ⟨Group088.side06013,Group088.side06013_sound⟩
def t06014 : Card gx false := ⟨Group088.side06014,Group088.side06014_sound⟩
def t06015 : Card gx false := ⟨Group088.side06015,Group088.side06015_sound⟩
def t06016 : Card gx false := ⟨Group088.side06016,Group088.side06016_sound⟩
def t06017 : Card gx false := ⟨Group088.side06017,Group088.side06017_sound⟩
def t06018 : Card gx false := ⟨Group088.side06018,Group088.side06018_sound⟩
def t06019 : Card gx false := ⟨Group088.side06019,Group088.side06019_sound⟩
def t06020 : Card gx false := ⟨Group088.side06020,Group088.side06020_sound⟩
def t06021 : Card gx false := ⟨Group088.side06021,Group088.side06021_sound⟩
def t06022 : Card gx false := ⟨Group088.side06022,Group088.side06022_sound⟩
def t06023 : Card gx false := ⟨Group088.side06023,Group088.side06023_sound⟩
def t06024 : Card gx false := ⟨Group088.side06024,Group088.side06024_sound⟩
def t06025 : Card gx false := ⟨Group088.side06025,Group088.side06025_sound⟩
def t06026 : Card gx false := ⟨Group088.side06026,Group088.side06026_sound⟩
def t06027 : Card gx false := ⟨Group088.side06027,Group088.side06027_sound⟩
def t06028 : Card gx false := ⟨Group088.side06028,Group088.side06028_sound⟩
def t06029 : Card gx false := ⟨Group088.side06029,Group088.side06029_sound⟩
def t06030 : Card gx false := ⟨Group088.side06030,Group088.side06030_sound⟩
def t06031 : Card gx false := ⟨Group088.side06031,Group088.side06031_sound⟩
def t06032 : Card gx false := ⟨Group088.side06032,Group088.side06032_sound⟩
def t06033 : Card gx false := ⟨Group088.side06033,Group088.side06033_sound⟩
def t06034 : Card gx false := ⟨Group088.side06034,Group088.side06034_sound⟩
def t06035 : Card gx false := ⟨Group088.side06035,Group088.side06035_sound⟩
def t06036 : Card gx false := ⟨Group088.side06036,Group088.side06036_sound⟩
def t06037 : Card gx false := ⟨Group088.side06037,Group088.side06037_sound⟩
def t06038 : Card gx false := ⟨Group088.side06038,Group088.side06038_sound⟩
def t06039 : Card gx false := ⟨Group088.side06039,Group088.side06039_sound⟩
def t06040 : Card gx false := ⟨Group088.side06040,Group088.side06040_sound⟩
def t06041 : Card gx false := ⟨Group088.side06041,Group088.side06041_sound⟩
def t06042 : Card gx false := ⟨Group088.side06042,Group088.side06042_sound⟩
def t06043 : Card gx false := ⟨Group088.side06043,Group088.side06043_sound⟩
def t06044 : Card gx false := ⟨Group088.side06044,Group088.side06044_sound⟩
def t06045 : Card gx false := ⟨Group088.side06045,Group088.side06045_sound⟩
def t06046 : Card gx false := ⟨Group088.side06046,Group088.side06046_sound⟩
def t06047 : Card gx false := ⟨Group088.side06047,Group088.side06047_sound⟩
def t06048 : Card gx false := ⟨Group088.side06048,Group088.side06048_sound⟩
def t06049 : Card gx false := ⟨Group088.side06049,Group088.side06049_sound⟩
def t06050 : Card gx false := ⟨Group088.side06050,Group088.side06050_sound⟩
def t02008 : Card gy true := ⟨Group055.side02008,Group055.side02008_sound⟩
def t02009 : Card gy true := ⟨Group055.side02009,Group055.side02009_sound⟩
def t02573 : Card gy true := ⟨Group058.side02573,Group058.side02573_sound⟩
def t02574 : Card gy true := ⟨Group058.side02574,Group058.side02574_sound⟩
def t06051 : Card gx false := ⟨Group088.side06051,Group088.side06051_sound⟩
def t06052 : Card gx false := ⟨Group088.side06052,Group088.side06052_sound⟩
def t06053 : Card gx false := ⟨Group088.side06053,Group088.side06053_sound⟩
def t06054 : Card gx false := ⟨Group088.side06054,Group088.side06054_sound⟩
def t06055 : Card gx false := ⟨Group088.side06055,Group088.side06055_sound⟩
def t06056 : Card gx false := ⟨Group088.side06056,Group088.side06056_sound⟩
def t06057 : Card gy true := ⟨Group088.side06057,Group088.side06057_sound⟩
def t06058 : Card gy true := ⟨Group088.side06058,Group088.side06058_sound⟩
def t06059 : Card gx false := ⟨Group088.side06059,Group088.side06059_sound⟩
def t06060 : Card gx false := ⟨Group088.side06060,Group088.side06060_sound⟩
def t06061 : Card gx false := ⟨Group088.side06061,Group088.side06061_sound⟩
def t06062 : Card gx false := ⟨Group088.side06062,Group088.side06062_sound⟩
def t06063 : Card gx false := ⟨Group088.side06063,Group088.side06063_sound⟩
def t06064 : Card gx false := ⟨Group088.side06064,Group088.side06064_sound⟩
def t06065 : Card gx false := ⟨Group088.side06065,Group088.side06065_sound⟩
def t06066 : Card gx false := ⟨Group088.side06066,Group088.side06066_sound⟩
def t06067 : Card gx false := ⟨Group088.side06067,Group088.side06067_sound⟩
def t05651 : Card gy true := ⟨Group085.side05651,Group085.side05651_sound⟩
def t05652 : Card gy true := ⟨Group086.side05652,Group086.side05652_sound⟩
def t06068 : Card gx false := ⟨Group088.side06068,Group088.side06068_sound⟩
def t06069 : Card gx false := ⟨Group088.side06069,Group088.side06069_sound⟩
def t06070 : Card gx false := ⟨Group088.side06070,Group088.side06070_sound⟩
def t06071 : Card gx false := ⟨Group088.side06071,Group088.side06071_sound⟩
def t06072 : Card gx false := ⟨Group088.side06072,Group088.side06072_sound⟩
def t06073 : Card gx false := ⟨Group088.side06073,Group088.side06073_sound⟩
def t06074 : Card gx false := ⟨Group088.side06074,Group088.side06074_sound⟩
def t06075 : Card gy true := ⟨Group088.side06075,Group088.side06075_sound⟩
def t06076 : Card gy true := ⟨Group088.side06076,Group088.side06076_sound⟩
def t06077 : Card gy true := ⟨Group088.side06077,Group088.side06077_sound⟩
def t06078 : Card gy true := ⟨Group088.side06078,Group088.side06078_sound⟩
def t06079 : Card gx false := ⟨Group088.side06079,Group088.side06079_sound⟩
def t06080 : Card gx false := ⟨Group088.side06080,Group088.side06080_sound⟩
def t06081 : Card gx false := ⟨Group088.side06081,Group088.side06081_sound⟩
def t06082 : Card gx false := ⟨Group088.side06082,Group088.side06082_sound⟩
def t06083 : Card gx false := ⟨Group089.side06083,Group089.side06083_sound⟩
def t06084 : Card gx false := ⟨Group089.side06084,Group089.side06084_sound⟩
def t06085 : Card gy true := ⟨Group089.side06085,Group089.side06085_sound⟩
def t06086 : Card gy true := ⟨Group089.side06086,Group089.side06086_sound⟩
def t06087 : Card gy true := ⟨Group089.side06087,Group089.side06087_sound⟩
def t06088 : Card gy true := ⟨Group089.side06088,Group089.side06088_sound⟩
def t06089 : Card gx false := ⟨Group089.side06089,Group089.side06089_sound⟩
def t06090 : Card gx false := ⟨Group089.side06090,Group089.side06090_sound⟩
def t06091 : Card gx false := ⟨Group089.side06091,Group089.side06091_sound⟩
def t06092 : Card gx false := ⟨Group089.side06092,Group089.side06092_sound⟩
def t06093 : Card gx false := ⟨Group089.side06093,Group089.side06093_sound⟩
def t06094 : Card gx false := ⟨Group089.side06094,Group089.side06094_sound⟩
def t06095 : Card gx false := ⟨Group089.side06095,Group089.side06095_sound⟩
def t06096 : Card gx false := ⟨Group089.side06096,Group089.side06096_sound⟩
def t06097 : Card gx false := ⟨Group089.side06097,Group089.side06097_sound⟩
def t06098 : Card gx false := ⟨Group089.side06098,Group089.side06098_sound⟩
def t06099 : Card gx false := ⟨Group089.side06099,Group089.side06099_sound⟩
def t06100 : Card gx false := ⟨Group089.side06100,Group089.side06100_sound⟩
def t06101 : Card gx false := ⟨Group089.side06101,Group089.side06101_sound⟩
def t06102 : Card gx false := ⟨Group089.side06102,Group089.side06102_sound⟩
def t06103 : Card gx false := ⟨Group089.side06103,Group089.side06103_sound⟩
def t06104 : Card gx false := ⟨Group089.side06104,Group089.side06104_sound⟩
def t06105 : Card gx false := ⟨Group089.side06105,Group089.side06105_sound⟩
def t06106 : Card gx false := ⟨Group089.side06106,Group089.side06106_sound⟩
def t06107 : Card gx false := ⟨Group089.side06107,Group089.side06107_sound⟩
def t06108 : Card gx false := ⟨Group089.side06108,Group089.side06108_sound⟩
def t06109 : Card gx false := ⟨Group089.side06109,Group089.side06109_sound⟩
def t06110 : Card gx false := ⟨Group089.side06110,Group089.side06110_sound⟩
def t06111 : Card gx false := ⟨Group089.side06111,Group089.side06111_sound⟩
def t06112 : Card gx false := ⟨Group089.side06112,Group089.side06112_sound⟩
def t06113 : Card gx false := ⟨Group089.side06113,Group089.side06113_sound⟩
def t06114 : Card gx false := ⟨Group089.side06114,Group089.side06114_sound⟩
def t06115 : Card gx false := ⟨Group089.side06115,Group089.side06115_sound⟩
def t06116 : Card gx false := ⟨Group089.side06116,Group089.side06116_sound⟩
def t06117 : Card gx false := ⟨Group089.side06117,Group089.side06117_sound⟩
def t06118 : Card gx false := ⟨Group089.side06118,Group089.side06118_sound⟩
def t06119 : Card gx false := ⟨Group089.side06119,Group089.side06119_sound⟩
def t06120 : Card gx false := ⟨Group089.side06120,Group089.side06120_sound⟩
def t06121 : Card gx false := ⟨Group089.side06121,Group089.side06121_sound⟩
def t06122 : Card gx false := ⟨Group089.side06122,Group089.side06122_sound⟩
def t06123 : Card gx false := ⟨Group089.side06123,Group089.side06123_sound⟩
def t06124 : Card gx false := ⟨Group089.side06124,Group089.side06124_sound⟩
def t06125 : Card gx false := ⟨Group089.side06125,Group089.side06125_sound⟩
def t06126 : Card gx false := ⟨Group089.side06126,Group089.side06126_sound⟩
def t06127 : Card gx false := ⟨Group089.side06127,Group089.side06127_sound⟩
def t06128 : Card gx false := ⟨Group089.side06128,Group089.side06128_sound⟩
def t06129 : Card gx false := ⟨Group089.side06129,Group089.side06129_sound⟩
def t06130 : Card gx false := ⟨Group089.side06130,Group089.side06130_sound⟩
def t06131 : Card gx false := ⟨Group089.side06131,Group089.side06131_sound⟩
def t06132 : Card gx false := ⟨Group089.side06132,Group089.side06132_sound⟩
def t06133 : Card gx false := ⟨Group089.side06133,Group089.side06133_sound⟩
def t06134 : Card gx false := ⟨Group089.side06134,Group089.side06134_sound⟩
def t06135 : Card gx false := ⟨Group089.side06135,Group089.side06135_sound⟩
def t06136 : Card gy true := ⟨Group089.side06136,Group089.side06136_sound⟩
def t06137 : Card gy true := ⟨Group089.side06137,Group089.side06137_sound⟩
def t06138 : Card gx false := ⟨Group089.side06138,Group089.side06138_sound⟩
def t06139 : Card gx false := ⟨Group089.side06139,Group089.side06139_sound⟩
def t06140 : Card gx false := ⟨Group089.side06140,Group089.side06140_sound⟩
def t06141 : Card gx false := ⟨Group089.side06141,Group089.side06141_sound⟩
def t06142 : Card gx false := ⟨Group089.side06142,Group089.side06142_sound⟩
def t06143 : Card gx false := ⟨Group089.side06143,Group089.side06143_sound⟩
def t06144 : Card gx false := ⟨Group089.side06144,Group089.side06144_sound⟩
def t06145 : Card gx false := ⟨Group090.side06145,Group090.side06145_sound⟩
def t06146 : Card gy true := ⟨Group090.side06146,Group090.side06146_sound⟩
def t06147 : Card gy true := ⟨Group090.side06147,Group090.side06147_sound⟩
def t06148 : Card gx false := ⟨Group090.side06148,Group090.side06148_sound⟩
def t06149 : Card gx false := ⟨Group090.side06149,Group090.side06149_sound⟩
def t06150 : Card gx false := ⟨Group090.side06150,Group090.side06150_sound⟩
def t06151 : Card gx false := ⟨Group090.side06151,Group090.side06151_sound⟩
def t06152 : Card gx false := ⟨Group090.side06152,Group090.side06152_sound⟩
def t06153 : Card gx false := ⟨Group090.side06153,Group090.side06153_sound⟩
def t06154 : Card gx false := ⟨Group090.side06154,Group090.side06154_sound⟩
def t06155 : Card gx false := ⟨Group090.side06155,Group090.side06155_sound⟩
def t06156 : Card gx false := ⟨Group090.side06156,Group090.side06156_sound⟩
def t06157 : Card gx false := ⟨Group090.side06157,Group090.side06157_sound⟩
def t06158 : Card gx false := ⟨Group090.side06158,Group090.side06158_sound⟩
def t06159 : Card gx false := ⟨Group090.side06159,Group090.side06159_sound⟩
def t06160 : Card gx false := ⟨Group090.side06160,Group090.side06160_sound⟩
def t06161 : Card gx false := ⟨Group090.side06161,Group090.side06161_sound⟩
def t06162 : Card gx false := ⟨Group090.side06162,Group090.side06162_sound⟩
def t06163 : Card gx false := ⟨Group090.side06163,Group090.side06163_sound⟩
def t06164 : Card gx false := ⟨Group090.side06164,Group090.side06164_sound⟩
def t06165 : Card gx false := ⟨Group090.side06165,Group090.side06165_sound⟩
def t06166 : Card gx false := ⟨Group090.side06166,Group090.side06166_sound⟩
def t06167 : Card gx false := ⟨Group090.side06167,Group090.side06167_sound⟩
def t06168 : Card gx false := ⟨Group090.side06168,Group090.side06168_sound⟩
def t06169 : Card gx false := ⟨Group090.side06169,Group090.side06169_sound⟩
def t06170 : Card gx false := ⟨Group090.side06170,Group090.side06170_sound⟩
def t06171 : Card gx false := ⟨Group090.side06171,Group090.side06171_sound⟩
def t06172 : Card gx false := ⟨Group090.side06172,Group090.side06172_sound⟩
def t06173 : Card gx false := ⟨Group090.side06173,Group090.side06173_sound⟩
def t06174 : Card gx false := ⟨Group090.side06174,Group090.side06174_sound⟩
def t06175 : Card gx false := ⟨Group090.side06175,Group090.side06175_sound⟩
def t06176 : Card gx false := ⟨Group090.side06176,Group090.side06176_sound⟩
def t06177 : Card gx false := ⟨Group090.side06177,Group090.side06177_sound⟩
def t06178 : Card gx false := ⟨Group090.side06178,Group090.side06178_sound⟩
def t06179 : Card gx false := ⟨Group090.side06179,Group090.side06179_sound⟩
def t06180 : Card gx false := ⟨Group090.side06180,Group090.side06180_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 625000000000000000000000000
(.left false 250000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.left false 125000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t05882 t01957)
(.stop 63 t05883 t01957))
(.right true 23203125000000000000000000
(.stop 63 t05884 t01962)
(.stop 63 t05884 t01963)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t05882 t01964)
(.stop 63 t05883 t01964))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05882 t01965)
(.stop 63 t05883 t01965))
(.stop 63 t05884 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t05885 t01957)
(.stop 63 t05886 t01957))
(.left true 9765625000000000000000000
(.stop 63 t05885 t01960)
(.left false 187500000000000000000000000
(.stop 63 t05887 t01960)
(.stop 63 t05888 t01960))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 47 t05885 t01964)
(.stop 63 t05886 t01964))
(.left true 9765625000000000000000000
(.stop 63 t05885 t02012)
(.right true 23203125000000000000000000
(.stop 63 t05886 t01965)
(.stop 63 t05886 t01966))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05882 t01972)
(.stop 63 t05882 t01979))
(.left false 62500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05889 t01972)
(.stop 63 t05889 t01979))
(.left true 32958984375000000000000000
(.stop 63 t05890 t01976)
(.stop 63 t05891 t01976))))
(.left true 9765625000000000000000000
(.stop 63 t05882 t01984)
(.left false 62500000000000000000000000
(.stop 95 t05889 t01984)
(.left true 32958984375000000000000000
(.stop 63 t05890 t01984)
(.stop 63 t05891 t01984)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05885 t01972)
(.stop 63 t05885 t01979))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05887 t01972)
(.left true 32958984375000000000000000
(.stop 63 t05892 t01979)
(.stop 63 t05893 t01979)))
(.right true 6875000000000000000000000
(.stop 63 t05888 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05888 t01973)
(.stop 63 t05888 t01974)))))
(.left true 9765625000000000000000000
(.stop 63 t05885 t01984)
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 63 t05892 t01984)
(.stop 63 t05893 t01984))
(.left true 32958984375000000000000000
(.stop 63 t05894 t01984)
(.stop 63 t05895 t01984)))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05896 t01989)
(.stop 63 t05897 t01989))
(.left true 152587890625000000000000000
(.stop 63 t05896 t01991)
(.stop 63 t05897 t01991)))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05898 t02011)
(.stop 63 t05898 t02016))
(.stop 63 t05899 t01989))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05898 t01976)
(.stop 63 t05898 t01984))
(.stop 63 t05899 t01991))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.stop 63 t05900 t01998)
(.stop 47 t05901 t01998))
(.left true 418701171875000000000000000
(.stop 63 t05902 t01998)
(.stop 63 t05903 t01998)))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05904 t01957)
(.right true 23203125000000000000000000
(.stop 63 t05904 t01962)
(.stop 63 t05904 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t05905 t01957)
(.stop 95 t05905 t01960)))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05904 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05904 t01965)
(.stop 63 t05904 t01966)))
(.right true 6875000000000000000000000
(.stop 63 t05905 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05905 t01965)
(.stop 63 t05905 t01966)))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05904 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05904 t01973)
(.stop 63 t05904 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t05905 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05905 t01973)
(.stop 63 t05905 t01974))))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05906 t01984)
(.right true 6875000000000000000000000
(.stop 63 t05907 t01981)
(.left true 32958984375000000000000000
(.stop 63 t05908 t01985)
(.stop 63 t05909 t01985))))
(.right true 6875000000000000000000000
(.stop 63 t05905 t01981)
(.stop 95 t05905 t01985)))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05910 t01957)
(.stop 63 t05910 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05910 t01964)
(.stop 63 t05910 t02012)))
(.right false 83000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t05911 t02011)
(.stop 63 t05912 t02011))
(.left false 312500000000000000000000000
(.stop 63 t05911 t02016)
(.stop 63 t05912 t02016))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05910 t01972)
(.stop 63 t05910 t01979))
(.stop 63 t05910 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05913 t01976)
(.stop 63 t05913 t01984))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05914 t01957)
(.stop 63 t05914 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05915 t01957)
(.stop 63 t05915 t01960)))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05914 t01964)
(.stop 63 t05914 t02012))
(.right true 6875000000000000000000000
(.stop 63 t05915 t01964)
(.stop 63 t05915 t02012))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05914 t01972)
(.stop 63 t05914 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05915 t01972)
(.stop 63 t05915 t01979)))
(.left true 152587890625000000000000000
(.stop 95 t05914 t01984)
(.stop 95 t05915 t01984)))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05916 t01989)
(.left false 312500000000000000000000000
(.stop 63 t05917 t01991)
(.stop 63 t05918 t01991)))
(.left false 312500000000000000000000000
(.stop 63 t05919 t01998)
(.stop 63 t05920 t01998)))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t05921 t02011)
(.stop 63 t05922 t02011))
(.left false 437500000000000000000000000
(.stop 63 t05921 t02016)
(.stop 95 t05922 t02016)))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t05921 t01976)
(.stop 63 t05922 t01976))
(.stop 95 t05923 t01984)))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t05924 t01989)
(.stop 95 t05925 t01989))
(.left false 437500000000000000000000000
(.stop 63 t05924 t01991)
(.stop 95 t05925 t01991))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t05926 t01998)
(.stop 47 t05927 t01998))
(.left true 889892578125000000000000000
(.stop 47 t05928 t01998)
(.stop 47 t05929 t01998)))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.stop 31 t05930 t01998)
(.stop 31 t05931 t01998))
(.stop 47 t05932 t01998)))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.stop 95 t05933 t01998)
(.stop 47 t05934 t01998))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.stop 63 t05935 t01998)
(.right false 166000000000000000000000000
(.stop 63 t05936 t01989)
(.stop 63 t05936 t01991)))
(.left true 1046600341796875000000000000
(.stop 47 t05937 t01998)
(.stop 47 t05938 t01998))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.stop 47 t05939 t01998)
(.stop 31 t05940 t01998))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t05941 t01998)
(.stop 47 t05942 t01998))
(.stop 31 t05943 t01998)))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t05944 t01998)
(.stop 23 t05945 t01998))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.stop 23 t05946 t01998)
(.stop 23 t05947 t01998))
(.stop 31 t05948 t01998)))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t05949 t01998)
(.stop 23 t05950 t01998))
(.left true 4119873046875000000000000000
(.stop 23 t05951 t01998)
(.stop 23 t05952 t01998))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05953 t01957)
(.stop 95 t05953 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05953 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05953 t01965)
(.stop 63 t05953 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05953 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05953 t01973)
(.stop 63 t05953 t01974)))
(.right true 6875000000000000000000000
(.stop 63 t05953 t01981)
(.stop 95 t05953 t01985))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05954 t01957)
(.stop 63 t05955 t01957))
(.left true 152587890625000000000000000
(.stop 63 t05954 t01960)
(.stop 95 t05955 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t05956 t01957)
(.right true 23203125000000000000000000
(.stop 95 t05956 t01962)
(.stop 95 t05956 t01963))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05954 t01964)
(.stop 63 t05955 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05954 t01965)
(.stop 63 t05955 t01965))
(.left true 152587890625000000000000000
(.stop 63 t05954 t01966)
(.stop 63 t05955 t01966))))
(.right true 6875000000000000000000000
(.stop 95 t05956 t01964)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05957 t01965)
(.stop 63 t05958 t01965))
(.stop 95 t05956 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05954 t01972)
(.stop 63 t05954 t01979))
(.right true 6875000000000000000000000
(.stop 63 t05955 t01972)
(.stop 95 t05955 t01979)))
(.right true 6875000000000000000000000
(.stop 95 t05956 t01972)
(.left true 152587890625000000000000000
(.stop 63 t05957 t01979)
(.stop 95 t05958 t01979))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t05954 t01984)
(.stop 95 t05955 t01984))
(.left true 152587890625000000000000000
(.stop 95 t05957 t01984)
(.stop 95 t05958 t01984)))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05959 t01957)
(.stop 95 t05959 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05959 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05959 t01965)
(.stop 63 t05959 t01966))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t05960 t02011)
(.stop 95 t05961 t02011))
(.left true 514984130859375000000000000
(.stop 95 t05960 t02016)
(.stop 95 t05961 t02016))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05959 t01972)
(.left true 335235595703125000000000000
(.stop 63 t05962 t01979)
(.stop 63 t05963 t01979)))
(.left true 335235595703125000000000000
(.stop 63 t05962 t01984)
(.stop 63 t05963 t01984)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t05960 t01976)
(.stop 95 t05961 t01976))
(.left true 514984130859375000000000000
(.stop 63 t05960 t01984)
(.stop 95 t05961 t01984)))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05964 t01957)
(.right true 23203125000000000000000000
(.stop 63 t05964 t01962)
(.stop 95 t05964 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t05964 t01964)
(.right true 23203125000000000000000000
(.stop 95 t05964 t01965)
(.stop 95 t05964 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05965 t01957)
(.left true 514984130859375000000000000
(.stop 95 t05966 t01960)
(.stop 95 t05967 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t05965 t01964)
(.left true 514984130859375000000000000
(.stop 95 t05966 t02012)
(.stop 95 t05967 t02012)))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05964 t01972)
(.right true 23203125000000000000000000
(.stop 95 t05964 t01973)
(.stop 95 t05964 t01974)))
(.left true 335235595703125000000000000
(.stop 95 t05968 t01984)
(.stop 95 t05969 t01984)))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t05966 t01976)
(.right true 6875000000000000000000000
(.stop 63 t05967 t01972)
(.stop 95 t05967 t01979)))
(.left true 514984130859375000000000000
(.stop 95 t05966 t01984)
(.stop 95 t05967 t01984))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05970 t01957)
(.stop 63 t05970 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05970 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05970 t01965)
(.stop 63 t05970 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05970 t01972)
(.stop 95 t05970 t01979))
(.stop 95 t05970 t01984)))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05971 t01957)
(.stop 63 t05972 t01957))
(.right true 23203125000000000000000000
(.stop 95 t05973 t01962)
(.stop 95 t05973 t01963)))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05971 t01964)
(.stop 63 t05972 t01964))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05971 t01965)
(.stop 95 t05972 t01965))
(.right false 124500000000000000000000000
(.stop 95 t05973 t02569)
(.stop 95 t05973 t02570)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05973 t01972)
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05971 t01973)
(.stop 95 t05972 t01973))
(.left true 152587890625000000000000000
(.stop 63 t05971 t01974)
(.stop 95 t05972 t01974))))
(.left true 152587890625000000000000000
(.stop 95 t05971 t01984)
(.right true 6875000000000000000000000
(.stop 63 t05972 t01981)
(.right true 23203125000000000000000000
(.stop 95 t05972 t01982)
(.stop 95 t05972 t01983))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t05974 t01957)
(.stop 95 t05975 t01957))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t05974 t01962)
(.stop 95 t05974 t01963))
(.right true 23203125000000000000000000
(.stop 95 t05975 t01962)
(.stop 95 t05975 t01963))))
(.right true 6875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t05974 t01964)
(.stop 95 t05975 t01964))
(.left false 875000000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t05974 t01965)
(.stop 95 t05974 t01966))
(.right true 23203125000000000000000000
(.stop 95 t05975 t01965)
(.stop 95 t05975 t01966)))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t05976 t01957)
(.stop 95 t05977 t01957))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t05976 t01962)
(.stop 95 t05977 t01962))
(.stop 127 t05978 t01963)))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t05976 t01964)
(.stop 95 t05977 t01964))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t05976 t01965)
(.stop 95 t05977 t01965))
(.left true 514984130859375000000000000
(.stop 95 t05976 t01966)
(.stop 95 t05977 t01966)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t05979 t01957)
(.stop 95 t05980 t01957))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t05979 t01962)
(.stop 95 t05980 t01962))
(.stop 127 t05981 t01963)))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 63 t05979 t01964)
(.stop 95 t05980 t01964))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t05979 t01965)
(.stop 95 t05980 t01965))
(.right false 124500000000000000000000000
(.stop 127 t05981 t02569)
(.stop 127 t05981 t02570)))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05974 t01972)
(.right true 23203125000000000000000000
(.stop 95 t05974 t01973)
(.stop 95 t05974 t01974)))
(.right true 6875000000000000000000000
(.stop 95 t05975 t01972)
(.right true 23203125000000000000000000
(.stop 95 t05975 t01973)
(.stop 95 t05975 t01974))))
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05974 t01981)
(.left true 335235595703125000000000000
(.stop 95 t05982 t01985)
(.stop 95 t05983 t01985)))
(.right true 6875000000000000000000000
(.stop 95 t05975 t01981)
(.stop 95 t05975 t01985))))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05978 t01972)
(.left true 514984130859375000000000000
(.stop 95 t05976 t01979)
(.right true 23203125000000000000000000
(.stop 95 t05977 t01973)
(.stop 95 t05977 t01974))))
(.left true 514984130859375000000000000
(.stop 95 t05976 t01984)
(.right true 6875000000000000000000000
(.stop 95 t05977 t01981)
(.stop 127 t05977 t01985))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05981 t01972)
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t05979 t01973)
(.stop 95 t05980 t01973))
(.left true 514984130859375000000000000
(.stop 95 t05979 t01974)
(.stop 95 t05980 t01974))))
(.left true 514984130859375000000000000
(.stop 95 t05979 t01984)
(.right true 6875000000000000000000000
(.stop 95 t05980 t01981)
(.stop 127 t05980 t01985))))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.stop 63 t05984 t01989)
(.stop 63 t05985 t01989))
(.left false 562500000000000000000000000
(.stop 63 t05986 t01989)
(.stop 63 t05987 t01989)))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.stop 63 t05984 t01991)
(.stop 95 t05985 t01991))
(.left false 562500000000000000000000000
(.stop 63 t05986 t01991)
(.stop 63 t05987 t01991))))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.stop 63 t05988 t01998)
(.stop 95 t05989 t01998))
(.left false 562500000000000000000000000
(.stop 47 t05990 t01998)
(.stop 63 t05991 t01998))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05992 t01957)
(.left false 687500000000000000000000000
(.stop 95 t05993 t01960)
(.stop 95 t05994 t01960)))
(.right true 6875000000000000000000000
(.stop 95 t05992 t01964)
(.left false 687500000000000000000000000
(.stop 95 t05993 t02012)
(.stop 95 t05994 t02012))))
(.left false 687500000000000000000000000
(.stop 95 t05995 t01989)
(.right false 83000000000000000000000000
(.stop 95 t05996 t02011)
(.right true 6875000000000000000000000
(.stop 95 t05996 t01964)
(.stop 95 t05996 t02012)))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t05993 t01976)
(.stop 95 t05994 t01976))
(.left false 687500000000000000000000000
(.stop 95 t05993 t01984)
(.stop 95 t05994 t01984)))
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t05995 t01976)
(.stop 127 t05996 t01976))
(.left false 687500000000000000000000000
(.stop 95 t05995 t01984)
(.stop 95 t05996 t01984)))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t05997 t01989)
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05998 t01957)
(.stop 95 t05998 t01960))
(.right true 6875000000000000000000000
(.stop 95 t05998 t01964)
(.stop 95 t05998 t02012))))
(.left false 687500000000000000000000000
(.stop 95 t05997 t01991)
(.right false 249000000000000000000000000
(.stop 127 t05998 t01976)
(.stop 95 t05998 t01984))))
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t05999 t01989)
(.right false 83000000000000000000000000
(.stop 127 t06000 t02011)
(.left true 1131420135498046875000000000
(.stop 95 t06001 t02016)
(.stop 95 t06002 t02016))))
(.left false 687500000000000000000000000
(.stop 95 t05999 t01991)
(.right false 249000000000000000000000000
(.stop 127 t06000 t01976)
(.stop 95 t06000 t01984)))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.stop 47 t06003 t01998)
(.stop 47 t06004 t01998))
(.stop 47 t06005 t01998))
(.left true 1856536865234375000000000000
(.stop 47 t06006 t01998)
(.stop 31 t06007 t01998)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.stop 95 t06008 t01998)
(.right false 166000000000000000000000000
(.stop 95 t06009 t01989)
(.left true 1314563751220703125000000000
(.stop 95 t06010 t01991)
(.stop 63 t06011 t01991))))
(.left false 687500000000000000000000000
(.stop 47 t06012 t01998)
(.stop 95 t06013 t01998)))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.stop 47 t06014 t01998)
(.stop 47 t06015 t01998))
(.stop 31 t06016 t01998)))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 31 t06017 t01998)
(.stop 23 t06018 t01998))
(.left true 2681884765625000000000000000
(.stop 47 t06019 t01998)
(.stop 23 t06020 t01998)))
(.left true 4119873046875000000000000000
(.left false 625000000000000000000000000
(.stop 15 t06021 t01998)
(.stop 15 t06022 t01998))
(.left false 625000000000000000000000000
(.stop 15 t06023 t01998)
(.stop 15 t06024 t01998)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t06025 t01957)
(.right true 23203125000000000000000000
(.stop 95 t06025 t01962)
(.stop 95 t06025 t01963)))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t06026 t01957)
(.stop 127 t06027 t01957))
(.left false 812500000000000000000000000
(.stop 127 t06026 t01960)
(.right true 23203125000000000000000000
(.stop 127 t06027 t01962)
(.stop 95 t06027 t01963)))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t06025 t01964)
(.right true 23203125000000000000000000
(.stop 95 t06025 t01965)
(.stop 127 t06025 t01966)))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t06026 t01964)
(.stop 127 t06027 t01964))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t06026 t01965)
(.stop 95 t06026 t01966))
(.right true 23203125000000000000000000
(.stop 127 t06027 t01965)
(.stop 127 t06027 t01966))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 95 t06025 t01972)
(.right true 23203125000000000000000000
(.stop 127 t06025 t01973)
(.stop 127 t06025 t01974)))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t06026 t01972)
(.right true 23203125000000000000000000
(.stop 95 t06026 t01973)
(.stop 95 t06026 t01974)))
(.right true 6875000000000000000000000
(.stop 127 t06027 t01972)
(.right true 23203125000000000000000000
(.stop 127 t06027 t01973)
(.stop 127 t06027 t01974)))))
(.left true 749664306640625000000000000
(.left false 812500000000000000000000000
(.stop 127 t06028 t01984)
(.stop 127 t06029 t01984))
(.left false 812500000000000000000000000
(.stop 159 t06026 t01984)
(.right true 6875000000000000000000000
(.stop 127 t06027 t01981)
(.left true 817775726318359375000000000
(.stop 95 t06030 t01985)
(.stop 127 t06031 t01985)))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06032 t01957)
(.right true 23203125000000000000000000
(.stop 127 t06032 t01962)
(.stop 95 t06032 t01963)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06033 t01957)
(.stop 127 t06034 t01957))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t06033 t01962)
(.stop 127 t06034 t01962))
(.stop 127 t06035 t01963))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06032 t01964)
(.right true 23203125000000000000000000
(.stop 127 t06032 t01965)
(.stop 95 t06032 t01966)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06033 t01964)
(.stop 127 t06034 t01964))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t06033 t01965)
(.stop 127 t06034 t01965))
(.left true 966129302978515625000000000
(.stop 95 t06033 t01966)
(.stop 95 t06034 t01966))))))
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 95 t06036 t01957)
(.stop 95 t06036 t01960))
(.right true 6875000000000000000000000
(.stop 95 t06037 t01957)
(.stop 95 t06037 t01960)))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 95 t06036 t01964)
(.stop 127 t06036 t02012))
(.right true 6875000000000000000000000
(.stop 95 t06037 t01964)
(.stop 95 t06037 t02012))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 159 t06038 t01957)
(.stop 191 t06039 t01957))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.stop 127 t06038 t01962)
(.stop 95 t06038 t01963))
(.right true 23203125000000000000000000
(.stop 127 t06039 t01962)
(.stop 95 t06039 t01963))))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.stop 159 t06038 t01964)
(.stop 191 t06039 t01964))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.stop 127 t06038 t01965)
(.stop 127 t06038 t01966))
(.right true 23203125000000000000000000
(.stop 159 t06039 t01965)
(.stop 95 t06039 t01966)))))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06032 t01972)
(.left true 966129302978515625000000000
(.stop 95 t06040 t01979)
(.stop 95 t06041 t01979)))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06033 t01972)
(.stop 127 t06034 t01972))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t06033 t01973)
(.stop 127 t06034 t01973))
(.left true 966129302978515625000000000
(.stop 95 t06033 t01974)
(.stop 127 t06034 t01974)))))
(.left false 812500000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t06040 t01984)
(.stop 127 t06041 t01984))
(.left true 966129302978515625000000000
(.stop 127 t06033 t01984)
(.stop 191 t06034 t01984))))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.stop 127 t06036 t01976)
(.stop 127 t06037 t01976))
(.left true 1131420135498046875000000000
(.stop 127 t06036 t01984)
(.stop 127 t06037 t01984)))
(.right false 249000000000000000000000000
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 159 t06038 t01972)
(.right true 23203125000000000000000000
(.stop 127 t06038 t01973)
(.stop 127 t06038 t01974)))
(.right true 6875000000000000000000000
(.stop 191 t06039 t01972)
(.right true 23203125000000000000000000
(.stop 159 t06039 t01973)
(.stop 95 t06039 t01974))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.stop 159 t06038 t01981)
(.left false 843750000000000000000000000
(.stop 127 t06042 t01985)
(.stop 127 t06043 t01985)))
(.left false 843750000000000000000000000
(.stop 127 t06044 t01984)
(.right true 6875000000000000000000000
(.stop 127 t06045 t01981)
(.stop 127 t06045 t01985)))))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 127 t06046 t01957)
(.right true 23203125000000000000000000
(.stop 127 t06046 t01962)
(.stop 127 t06046 t01963)))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t06047 t01957)
(.stop 159 t06048 t01957))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t06047 t01962)
(.stop 127 t06048 t01962))
(.left false 937500000000000000000000000
(.stop 127 t06047 t01963)
(.stop 127 t06048 t01963)))))
(.right true 6875000000000000000000000
(.left true 749664306640625000000000000
(.stop 127 t06046 t01964)
(.left false 937500000000000000000000000
(.stop 127 t06047 t01964)
(.stop 159 t06048 t01964)))
(.left true 749664306640625000000000000
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t06049 t01965)
(.stop 95 t06050 t01965))
(.right false 124500000000000000000000000
(.stop 127 t06046 t02569)
(.stop 127 t06046 t02570)))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t06047 t01965)
(.right false 124500000000000000000000000
(.stop 127 t06048 t02008)
(.stop 127 t06048 t02009)))
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.stop 127 t06047 t02569)
(.stop 127 t06047 t02570))
(.right false 124500000000000000000000000
(.stop 127 t06048 t02569)
(.stop 127 t06048 t02570)))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 127 t06046 t01972)
(.right true 23203125000000000000000000
(.stop 159 t06046 t01973)
(.left false 937500000000000000000000000
(.stop 95 t06049 t01974)
(.stop 95 t06050 t01974))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t06047 t01972)
(.stop 159 t06048 t01972))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t06047 t01973)
(.stop 159 t06047 t01974))
(.right true 23203125000000000000000000
(.stop 159 t06048 t01973)
(.right false 207500000000000000000000000
(.stop 127 t06048 t02573)
(.stop 159 t06048 t02574))))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.stop 127 t06046 t01981)
(.left false 937500000000000000000000000
(.stop 127 t06049 t01985)
(.stop 159 t06050 t01985)))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06047 t01981)
(.right true 23203125000000000000000000
(.stop 127 t06047 t01982)
(.stop 159 t06047 t01983)))
(.right true 6875000000000000000000000
(.stop 159 t06048 t01981)
(.right true 23203125000000000000000000
(.stop 159 t06048 t01982)
(.stop 159 t06048 t01983)))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06051 t01957)
(.stop 159 t06052 t01957))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06051 t01962)
(.stop 127 t06052 t01962))
(.left true 966129302978515625000000000
(.stop 95 t06051 t01963)
(.stop 127 t06052 t01963))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06053 t01957)
(.left false 968750000000000000000000000
(.stop 127 t06054 t01957)
(.stop 159 t06055 t01957)))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06053 t01962)
(.right false 41500000000000000000000000
(.stop 159 t06056 t06057)
(.stop 159 t06056 t06058)))
(.left true 966129302978515625000000000
(.stop 127 t06053 t01963)
(.stop 127 t06056 t01963)))))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06051 t01964)
(.stop 159 t06052 t01964))
(.left true 966129302978515625000000000
(.stop 127 t06053 t01964)
(.stop 255 t06056 t01964)))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06051 t01965)
(.stop 159 t06052 t01965))
(.right false 124500000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t06051 t02569)
(.stop 127 t06052 t02569))
(.left true 966129302978515625000000000
(.stop 95 t06051 t02570)
(.stop 127 t06052 t02570))))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06053 t01965)
(.right false 124500000000000000000000000
(.stop 159 t06056 t02008)
(.stop 159 t06056 t02009)))
(.right false 124500000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06053 t02569)
(.stop 127 t06056 t02569))
(.left true 966129302978515625000000000
(.stop 127 t06053 t02570)
(.stop 127 t06056 t02570)))))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.stop 127 t06059 t01957)
(.stop 191 t06060 t01957))
(.left false 906250000000000000000000000
(.stop 159 t06061 t01957)
(.left true 1175496578216552734375000000
(.stop 159 t06062 t01957)
(.stop 191 t06063 t01957))))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06059 t01962)
(.stop 127 t06060 t01962))
(.stop 127 t06064 t01963))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06061 t01962)
(.stop 191 t06065 t01962))
(.stop 127 t06066 t01963))))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.stop 127 t06059 t01964)
(.stop 191 t06060 t01964))
(.left false 906250000000000000000000000
(.stop 159 t06061 t01964)
(.left true 1175496578216552734375000000
(.stop 159 t06062 t01964)
(.stop 191 t06063 t01964))))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.stop 127 t06059 t01965)
(.stop 191 t06060 t01965))
(.left false 906250000000000000000000000
(.stop 127 t06061 t01965)
(.right false 124500000000000000000000000
(.stop 159 t06065 t02008)
(.stop 159 t06065 t02009))))
(.left true 1131420135498046875000000000
(.right false 124500000000000000000000000
(.stop 127 t06064 t02569)
(.stop 127 t06064 t02570))
(.left false 906250000000000000000000000
(.stop 95 t06061 t01966)
(.stop 127 t06065 t01966))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.stop 191 t06067 t05651)
(.stop 191 t06067 t05652))
(.right false 41500000000000000000000000
(.left true 1088459491729736328125000000
(.stop 159 t06068 t05651)
(.stop 191 t06069 t05651))
(.left true 1088459491729736328125000000
(.stop 159 t06068 t05652)
(.stop 191 t06069 t05652))))
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06070 t01957)
(.right false 41500000000000000000000000
(.stop 255 t06071 t05651)
(.stop 255 t06071 t05652)))
(.left true 1175496578216552734375000000
(.right false 41500000000000000000000000
(.stop 255 t06072 t05651)
(.stop 319 t06072 t05652))
(.right false 41500000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t06073 t05651)
(.right true 859375000000000000000000
(.stop 255 t06074 t06075)
(.stop 255 t06074 t06076)))
(.left false 984375000000000000000000000
(.stop 255 t06073 t05652)
(.right true 859375000000000000000000
(.stop 255 t06074 t06077)
(.stop 255 t06074 t06078)))))))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 319 t06067 t01962)
(.right false 41500000000000000000000000
(.stop 191 t06079 t06057)
(.stop 191 t06079 t06058)))
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.stop 191 t06080 t06057)
(.left true 1175496578216552734375000000
(.stop 159 t06070 t06058)
(.stop 159 t06071 t06058)))
(.right false 41500000000000000000000000
(.left true 1175496578216552734375000000
(.stop 159 t06072 t06057)
(.stop 191 t06081 t06057))
(.left true 1175496578216552734375000000
(.stop 191 t06072 t06058)
(.stop 319 t06081 t06058)))))
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 127 t06067 t01963)
(.stop 127 t06079 t01963))
(.left false 968750000000000000000000000
(.stop 127 t06080 t01963)
(.stop 159 t06082 t01963)))))
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 255 t06067 t01964)
(.left true 1088459491729736328125000000
(.stop 159 t06068 t01964)
(.stop 191 t06069 t01964)))
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06070 t01964)
(.left false 953125000000000000000000000
(.stop 191 t06083 t01964)
(.stop 255 t06084 t01964)))
(.left true 1175496578216552734375000000
(.right false 124500000000000000000000000
(.stop 255 t06072 t06085)
(.stop 255 t06072 t06086))
(.right false 124500000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t06073 t06085)
(.stop 319 t06074 t06085))
(.left false 984375000000000000000000000
(.stop 255 t06073 t06086)
(.stop 255 t06074 t06086))))))
(.right true 23203125000000000000000000
(.left true 1131420135498046875000000000
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t06067 t02008)
(.stop 255 t06079 t02008))
(.left false 968750000000000000000000000
(.stop 159 t06067 t02009)
(.stop 255 t06079 t02009)))
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.left true 1175496578216552734375000000
(.stop 159 t06070 t02008)
(.stop 159 t06071 t02008))
(.stop 319 t06080 t02009))
(.right false 124500000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06072 t02008)
(.stop 359 t06081 t02008))
(.left true 1175496578216552734375000000
(.stop 191 t06072 t02009)
(.stop 255 t06081 t02009)))))
(.left true 1131420135498046875000000000
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t06067 t02569)
(.stop 127 t06079 t02569))
(.left false 968750000000000000000000000
(.stop 127 t06067 t02570)
(.stop 127 t06079 t02570)))
(.right false 124500000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t06080 t02569)
(.stop 127 t06082 t02569))
(.left false 968750000000000000000000000
(.stop 127 t06080 t02570)
(.stop 159 t06082 t02570)))))))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06051 t01972)
(.stop 159 t06052 t01972))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06051 t01973)
(.stop 159 t06052 t01973))
(.left true 966129302978515625000000000
(.stop 127 t06051 t01974)
(.stop 159 t06052 t01974))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06053 t01972)
(.stop 191 t06056 t01972))
(.right true 23203125000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06053 t01973)
(.stop 255 t06056 t01973))
(.left true 966129302978515625000000000
(.stop 159 t06053 t01974)
(.right false 207500000000000000000000000
(.stop 159 t06056 t02573)
(.stop 159 t06056 t02574))))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06051 t01981)
(.stop 159 t06052 t01981))
(.left true 966129302978515625000000000
(.stop 159 t06051 t01985)
(.right true 23203125000000000000000000
(.stop 159 t06052 t01982)
(.stop 127 t06052 t01983))))
(.right true 6875000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t06053 t01981)
(.stop 191 t06056 t01981))
(.left true 966129302978515625000000000
(.right true 23203125000000000000000000
(.stop 127 t06053 t01982)
(.stop 127 t06053 t01983))
(.right true 23203125000000000000000000
(.stop 191 t06056 t01982)
(.stop 191 t06056 t01983))))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 906250000000000000000000000
(.stop 127 t06059 t01972)
(.stop 191 t06060 t01972))
(.left false 906250000000000000000000000
(.stop 159 t06061 t01972)
(.stop 255 t06065 t01972)))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06059 t01973)
(.stop 159 t06060 t01973))
(.left false 906250000000000000000000000
(.stop 127 t06059 t01974)
(.stop 127 t06060 t01974)))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06061 t01973)
(.stop 191 t06065 t01973))
(.left false 906250000000000000000000000
(.stop 95 t06061 t01974)
(.stop 127 t06065 t01974)))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06059 t01981)
(.stop 159 t06060 t01981))
(.right true 23203125000000000000000000
(.stop 319 t06064 t01982)
(.stop 191 t06064 t01983)))
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06061 t01981)
(.stop 255 t06065 t01981))
(.left false 906250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t06061 t01982)
(.stop 95 t06061 t01983))
(.right true 23203125000000000000000000
(.stop 191 t06065 t01982)
(.stop 127 t06065 t01983))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1131420135498046875000000000
(.left false 968750000000000000000000000
(.stop 191 t06067 t01972)
(.stop 255 t06079 t01972))
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06070 t01972)
(.stop 255 t06071 t01972))
(.left true 1175496578216552734375000000
(.stop 255 t06072 t01972)
(.left false 984375000000000000000000000
(.stop 255 t06073 t01972)
(.stop 319 t06074 t01972)))))
(.left true 1131420135498046875000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t06067 t01973)
(.left true 1088459491729736328125000000
(.stop 159 t06068 t01973)
(.stop 191 t06069 t01973)))
(.left false 968750000000000000000000000
(.stop 191 t06067 t01974)
(.right false 207500000000000000000000000
(.stop 159 t06079 t02573)
(.stop 159 t06079 t02574))))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06070 t01973)
(.stop 191 t06071 t01973))
(.left true 1175496578216552734375000000
(.stop 255 t06072 t01973)
(.right false 207500000000000000000000000
(.stop 255 t06081 t06087)
(.stop 255 t06081 t06088))))
(.left false 968750000000000000000000000
(.stop 191 t06080 t01974)
(.right false 207500000000000000000000000
(.stop 159 t06082 t02573)
(.stop 159 t06082 t02574))))))
(.left true 1131420135498046875000000000
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t06067 t01981)
(.stop 255 t06079 t01981))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t06067 t01982)
(.stop 255 t06079 t01982))
(.left false 968750000000000000000000000
(.stop 159 t06067 t01983)
(.stop 191 t06079 t01983))))
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06070 t01981)
(.stop 255 t06071 t01981))
(.left true 1175496578216552734375000000
(.stop 255 t06072 t01981)
(.left false 984375000000000000000000000
(.stop 255 t06073 t01981)
(.stop 255 t06074 t01981))))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.stop 319 t06080 t01982)
(.stop 159 t06080 t01983))
(.right true 23203125000000000000000000
(.left true 1175496578216552734375000000
(.stop 191 t06072 t01982)
(.stop 255 t06081 t01982))
(.stop 255 t06082 t01983)))))))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.right false 83000000000000000000000000
(.stop 95 t06089 t02011)
(.stop 127 t06089 t02016))
(.stop 95 t06090 t01989))
(.left true 1314563751220703125000000000
(.right false 249000000000000000000000000
(.stop 95 t06089 t01976)
(.stop 95 t06089 t01984))
(.right false 249000000000000000000000000
(.stop 95 t06090 t01976)
(.stop 95 t06090 t01984))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 191 t06091 t01957)
(.left false 843750000000000000000000000
(.stop 95 t06092 t01960)
(.stop 127 t06093 t01960)))
(.left false 843750000000000000000000000
(.stop 95 t06094 t02011)
(.right true 6875000000000000000000000
(.stop 95 t06095 t01957)
(.stop 95 t06095 t01960))))
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 191 t06091 t01964)
(.right true 23203125000000000000000000
(.stop 127 t06091 t01965)
(.stop 95 t06091 t01966)))
(.right true 6875000000000000000000000
(.stop 159 t06096 t01964)
(.left false 843750000000000000000000000
(.stop 95 t06094 t02012)
(.stop 95 t06095 t02012)))))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.stop 159 t06091 t01972)
(.left false 843750000000000000000000000
(.stop 95 t06092 t01979)
(.stop 127 t06093 t01979)))
(.left false 843750000000000000000000000
(.stop 95 t06094 t01976)
(.stop 127 t06095 t01976)))
(.left true 1314563751220703125000000000
(.left false 843750000000000000000000000
(.stop 95 t06092 t01984)
(.stop 159 t06093 t01984))
(.left false 843750000000000000000000000
(.stop 95 t06094 t01984)
(.stop 127 t06095 t01984))))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 63 t06097 t01989)
(.stop 47 t06098 t01989))
(.left true 1516475677490234375000000000
(.stop 95 t06097 t01991)
(.stop 47 t06098 t01991)))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.stop 159 t06099 t02011)
(.left false 843750000000000000000000000
(.stop 63 t06100 t02016)
(.stop 95 t06101 t02016)))
(.stop 95 t06102 t01989))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.stop 127 t06099 t01976)
(.stop 95 t06099 t01984))
(.stop 95 t06102 t01991)))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.stop 47 t06103 t01998)
(.right false 166000000000000000000000000
(.stop 63 t06104 t01989)
(.stop 63 t06104 t01991)))
(.left false 812500000000000000000000000
(.stop 31 t06105 t01998)
(.stop 47 t06106 t01998))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06107 t01957)
(.left true 1267054080963134765625000000
(.stop 159 t06108 t01957)
(.stop 159 t06109 t01957)))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06107 t01962)
(.stop 159 t06110 t01962))
(.stop 127 t06111 t01963)))
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06112 t01957)
(.stop 255 t06113 t01957))
(.left false 906250000000000000000000000
(.stop 127 t06112 t01960)
(.right true 23203125000000000000000000
(.stop 127 t06113 t01962)
(.stop 95 t06113 t01963)))))
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06107 t01964)
(.left true 1267054080963134765625000000
(.stop 191 t06108 t01964)
(.stop 159 t06109 t01964)))
(.right true 23203125000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06107 t01965)
(.right false 124500000000000000000000000
(.stop 127 t06110 t02008)
(.stop 159 t06110 t02009)))
(.left false 906250000000000000000000000
(.stop 95 t06107 t01966)
(.stop 95 t06110 t01966))))
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06112 t01964)
(.stop 255 t06113 t01964))
(.left false 906250000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t06112 t01965)
(.stop 95 t06112 t01966))
(.right true 23203125000000000000000000
(.stop 127 t06113 t01965)
(.stop 95 t06113 t01966))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.left false 968750000000000000000000000
(.left true 1267054080963134765625000000
(.right false 41500000000000000000000000
(.left false 953125000000000000000000000
(.stop 191 t06114 t05651)
(.stop 191 t06115 t05651))
(.left false 953125000000000000000000000
(.stop 191 t06114 t05652)
(.stop 191 t06115 t05652)))
(.left false 953125000000000000000000000
(.stop 159 t06116 t01957)
(.stop 191 t06117 t01957)))
(.left true 1267054080963134765625000000
(.right false 41500000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t06118 t05651)
(.right true 859375000000000000000000
(.stop 319 t06119 t06075)
(.stop 359 t06119 t06076)))
(.left false 984375000000000000000000000
(.stop 319 t06118 t05652)
(.right true 859375000000000000000000
(.stop 319 t06119 t06077)
(.left true 1243734657764434814453125000
(.stop 255 t06120 t06078)
(.stop 255 t06121 t06078)))))
(.right false 41500000000000000000000000
(.left false 984375000000000000000000000
(.stop 255 t06122 t05651)
(.left true 1290663182735443115234375000
(.right true 859375000000000000000000
(.stop 255 t06123 t06075)
(.stop 255 t06123 t06076))
(.stop 319 t06124 t05651)))
(.left false 984375000000000000000000000
(.stop 255 t06122 t05652)
(.left true 1290663182735443115234375000
(.right true 859375000000000000000000
(.stop 255 t06123 t06077)
(.stop 255 t06123 t06078))
(.right true 859375000000000000000000
(.stop 255 t06124 t06077)
(.stop 255 t06124 t06078)))))))
(.left false 968750000000000000000000000
(.left true 1363246440887451171875000000
(.left false 953125000000000000000000000
(.stop 159 t06125 t01957)
(.stop 191 t06126 t01957))
(.stop 159 t06127 t01957))
(.left true 1363246440887451171875000000
(.left false 984375000000000000000000000
(.right false 41500000000000000000000000
(.stop 255 t06128 t05651)
(.stop 255 t06128 t05652))
(.right false 41500000000000000000000000
(.left true 1338757574558258056640625000
(.stop 255 t06129 t05651)
(.stop 255 t06130 t05651))
(.left true 1338757574558258056640625000
(.stop 255 t06129 t05652)
(.stop 255 t06130 t05652))))
(.left false 984375000000000000000000000
(.stop 191 t06131 t01957)
(.stop 255 t06132 t01957)))))
(.left true 1314563751220703125000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.right false 41500000000000000000000000
(.stop 191 t06133 t06057)
(.stop 191 t06133 t06058))
(.right false 41500000000000000000000000
(.left true 1267054080963134765625000000
(.stop 191 t06134 t06057)
(.stop 191 t06135 t06057))
(.left true 1267054080963134765625000000
(.right true 13427734375000000000000000
(.stop 191 t06134 t06136)
(.stop 127 t06134 t06137))
(.stop 319 t06135 t06058))))
(.left false 968750000000000000000000000
(.stop 127 t06133 t01963)
(.stop 127 t06138 t01963)))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.left true 1363246440887451171875000000
(.stop 127 t06139 t01962)
(.stop 127 t06127 t01962))
(.stop 95 t06140 t01963))
(.right true 23203125000000000000000000
(.left true 1363246440887451171875000000
(.right false 41500000000000000000000000
(.stop 159 t06141 t06057)
(.stop 191 t06141 t06058))
(.stop 159 t06142 t01962))
(.stop 95 t06143 t01963)))))
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.left false 968750000000000000000000000
(.left true 1267054080963134765625000000
(.left false 953125000000000000000000000
(.stop 191 t06114 t01964)
(.stop 255 t06115 t01964))
(.left false 953125000000000000000000000
(.stop 159 t06116 t01964)
(.stop 191 t06117 t01964)))
(.left true 1267054080963134765625000000
(.left false 984375000000000000000000000
(.right false 124500000000000000000000000
(.stop 255 t06118 t06085)
(.stop 255 t06118 t06086))
(.right false 124500000000000000000000000
(.left true 1243734657764434814453125000
(.stop 255 t06120 t06085)
(.stop 319 t06121 t06085))
(.stop 359 t06119 t06086)))
(.left false 984375000000000000000000000
(.right false 124500000000000000000000000
(.stop 255 t06122 t06085)
(.stop 255 t06122 t06086))
(.right false 124500000000000000000000000
(.left true 1290663182735443115234375000
(.stop 319 t06123 t06085)
(.stop 255 t06124 t06085))
(.stop 319 t06144 t06086)))))
(.left false 968750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 319 t06139 t01964)
(.stop 159 t06127 t01964))
(.left true 1363246440887451171875000000
(.left false 984375000000000000000000000
(.stop 255 t06128 t01964)
(.right false 124500000000000000000000000
(.stop 319 t06145 t06085)
(.stop 319 t06145 t06086)))
(.left false 984375000000000000000000000
(.stop 191 t06131 t01964)
(.stop 255 t06132 t01964)))))
(.left true 1314563751220703125000000000
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.right false 124500000000000000000000000
(.stop 255 t06133 t02008)
(.stop 255 t06133 t02009))
(.right false 124500000000000000000000000
(.left true 1267054080963134765625000000
(.right true 13427734375000000000000000
(.stop 191 t06134 t06146)
(.stop 127 t06134 t06147))
(.stop 319 t06135 t02008))
(.left true 1267054080963134765625000000
(.stop 255 t06134 t02009)
(.stop 255 t06135 t02009))))
(.left false 968750000000000000000000000
(.stop 127 t06133 t01966)
(.right false 124500000000000000000000000
(.stop 127 t06138 t02569)
(.stop 127 t06138 t02570))))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 159 t06139 t01965)
(.stop 127 t06127 t01965))
(.right false 124500000000000000000000000
(.left true 1363246440887451171875000000
(.stop 191 t06141 t02008)
(.stop 159 t06142 t02008))
(.left true 1363246440887451171875000000
(.stop 191 t06141 t02009)
(.stop 159 t06142 t02009))))
(.left false 968750000000000000000000000
(.stop 95 t06140 t01966)
(.stop 127 t06143 t01966)))))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t06107 t01972)
(.stop 255 t06110 t01972))
(.left false 906250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t06107 t01973)
(.stop 95 t06107 t01974))
(.right true 23203125000000000000000000
(.stop 159 t06110 t01973)
(.stop 127 t06110 t01974))))
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06112 t01972)
(.stop 127 t06112 t01979))
(.right true 6875000000000000000000000
(.stop 191 t06113 t01972)
(.right true 23203125000000000000000000
(.stop 127 t06113 t01973)
(.stop 95 t06113 t01974)))))
(.left true 1314563751220703125000000000
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06107 t01981)
(.stop 159 t06107 t01985))
(.right true 6875000000000000000000000
(.stop 255 t06110 t01981)
(.right true 23203125000000000000000000
(.stop 159 t06110 t01982)
(.stop 127 t06110 t01983))))
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t06112 t01981)
(.stop 127 t06112 t01985))
(.right true 6875000000000000000000000
(.stop 191 t06113 t01981)
(.right true 23203125000000000000000000
(.stop 127 t06113 t01982)
(.stop 95 t06113 t01983))))))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1267054080963134765625000000
(.stop 255 t06148 t01972)
(.stop 255 t06149 t01972))
(.left true 1267054080963134765625000000
(.left false 984375000000000000000000000
(.stop 255 t06118 t01972)
(.left true 1243734657764434814453125000
(.stop 255 t06120 t01972)
(.stop 319 t06121 t01972)))
(.left false 984375000000000000000000000
(.stop 255 t06122 t01972)
(.stop 359 t06144 t01972))))
(.right true 23203125000000000000000000
(.left false 968750000000000000000000000
(.left true 1267054080963134765625000000
(.stop 191 t06148 t01973)
(.stop 191 t06149 t01973))
(.left true 1267054080963134765625000000
(.left false 984375000000000000000000000
(.stop 191 t06118 t01973)
(.stop 255 t06119 t01973))
(.left false 984375000000000000000000000
(.stop 191 t06122 t01973)
(.stop 255 t06144 t01973))))
(.left false 968750000000000000000000000
(.stop 127 t06133 t01974)
(.right false 207500000000000000000000000
(.stop 127 t06138 t02573)
(.stop 127 t06138 t02574)))))
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.left true 1363246440887451171875000000
(.stop 255 t06139 t01972)
(.stop 159 t06127 t01972))
(.left true 1363246440887451171875000000
(.left false 984375000000000000000000000
(.stop 255 t06128 t01972)
(.stop 319 t06145 t01972))
(.left false 984375000000000000000000000
(.stop 159 t06131 t01972)
(.stop 255 t06132 t01972))))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.stop 255 t06140 t01973)
(.stop 95 t06140 t01974))
(.right true 23203125000000000000000000
(.left true 1363246440887451171875000000
(.stop 255 t06141 t01973)
(.stop 159 t06142 t01973))
(.stop 127 t06143 t01974)))))
(.left true 1314563751220703125000000000
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.stop 255 t06148 t01981)
(.stop 255 t06149 t01981))
(.right true 23203125000000000000000000
(.stop 255 t06133 t01982)
(.stop 127 t06133 t01983)))
(.right true 6875000000000000000000000
(.left true 1267054080963134765625000000
(.left false 984375000000000000000000000
(.stop 255 t06118 t01981)
(.stop 319 t06119 t01981))
(.left false 984375000000000000000000000
(.stop 255 t06122 t01981)
(.stop 319 t06144 t01981)))
(.right true 23203125000000000000000000
(.left true 1267054080963134765625000000
(.stop 319 t06134 t01982)
(.stop 255 t06135 t01982))
(.stop 191 t06138 t01983))))
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1363246440887451171875000000
(.stop 255 t06139 t01981)
(.stop 159 t06127 t01981))
(.right true 23203125000000000000000000
(.stop 191 t06140 t01982)
(.stop 127 t06140 t01983)))
(.right true 6875000000000000000000000
(.left true 1363246440887451171875000000
(.left false 984375000000000000000000000
(.stop 255 t06128 t01981)
(.stop 319 t06145 t01981))
(.stop 359 t06142 t01981))
(.right true 23203125000000000000000000
(.left true 1363246440887451171875000000
(.stop 255 t06141 t01982)
(.stop 159 t06142 t01982))
(.stop 127 t06143 t01983))))))))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t06150 t02011)
(.right true 6875000000000000000000000
(.stop 127 t06151 t01957)
(.stop 95 t06151 t01960)))
(.left false 906250000000000000000000000
(.stop 127 t06150 t02016)
(.right true 6875000000000000000000000
(.stop 127 t06151 t01964)
(.stop 95 t06151 t02012))))
(.left false 906250000000000000000000000
(.stop 95 t06152 t01989)
(.stop 95 t06153 t01989)))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t06150 t01976)
(.right true 6875000000000000000000000
(.stop 127 t06151 t01972)
(.stop 95 t06151 t01979)))
(.left false 906250000000000000000000000
(.stop 95 t06150 t01984)
(.stop 159 t06151 t01984)))
(.left false 906250000000000000000000000
(.stop 95 t06152 t01991)
(.stop 95 t06153 t01991))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t06154 t01957)
(.left true 1464188098907470703125000000
(.stop 191 t06155 t01957)
(.stop 127 t06156 t01957)))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t06154 t01962)
(.stop 95 t06154 t01963))
(.right true 23203125000000000000000000
(.stop 159 t06157 t01962)
(.stop 95 t06157 t01963))))
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t06154 t01964)
(.left true 1464188098907470703125000000
(.stop 191 t06155 t01964)
(.stop 127 t06156 t01964)))
(.left false 968750000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t06154 t01965)
(.stop 95 t06154 t01966))
(.right true 23203125000000000000000000
(.stop 191 t06157 t01965)
(.stop 95 t06157 t01966)))))
(.right false 83000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t06158 t02011)
(.right true 6875000000000000000000000
(.stop 95 t06159 t01957)
(.stop 95 t06159 t01960)))
(.left false 968750000000000000000000000
(.stop 95 t06158 t02016)
(.right true 6875000000000000000000000
(.stop 95 t06159 t01964)
(.stop 95 t06159 t02012)))))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06154 t01972)
(.right true 23203125000000000000000000
(.stop 127 t06154 t01973)
(.stop 95 t06154 t01974)))
(.right true 6875000000000000000000000
(.left true 1464188098907470703125000000
(.stop 191 t06155 t01972)
(.stop 127 t06156 t01972))
(.right true 23203125000000000000000000
(.stop 159 t06157 t01973)
(.stop 95 t06157 t01974))))
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t06154 t01981)
(.stop 127 t06154 t01985))
(.right true 6875000000000000000000000
(.left true 1464188098907470703125000000
(.stop 191 t06155 t01981)
(.stop 127 t06156 t01981))
(.right true 23203125000000000000000000
(.stop 159 t06157 t01982)
(.stop 95 t06157 t01983)))))
(.right false 249000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t06158 t01976)
(.right true 6875000000000000000000000
(.stop 95 t06159 t01972)
(.stop 95 t06159 t01979)))
(.left false 968750000000000000000000000
(.stop 95 t06158 t01984)
(.stop 159 t06159 t01984)))))))
(.left false 937500000000000000000000000
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.stop 63 t06160 t01989)
(.stop 47 t06161 t01989))
(.left true 1738071441650390625000000000
(.stop 95 t06160 t01991)
(.stop 47 t06161 t01991)))
(.stop 47 t06162 t01998))
(.left true 1856536865234375000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 968750000000000000000000000
(.stop 63 t06163 t01989)
(.stop 95 t06164 t01989))
(.stop 63 t06165 t01989))
(.left true 1738071441650390625000000000
(.left false 968750000000000000000000000
(.stop 63 t06163 t01991)
(.stop 95 t06164 t01991))
(.stop 63 t06165 t01991)))
(.stop 63 t06166 t01998))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t06167 t01998)
(.stop 23 t06168 t01998))
(.stop 31 t06169 t01998))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.stop 63 t06170 t01998)
(.left true 2384185791015625000000000000
(.stop 31 t06171 t01998)
(.stop 23 t06172 t01998)))
(.left false 937500000000000000000000000
(.stop 23 t06173 t01998)
(.stop 23 t06174 t01998))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t06175 t01998)
(.stop 15 t06176 t01998))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.stop 15 t06177 t01998)
(.stop 23 t06178 t01998))
(.left false 937500000000000000000000000
(.stop 15 t06179 t01998)
(.stop 15 t06180 t01998)))))))))

theorem tree00_ok : Route.test 92 359 59622828194651 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R016
