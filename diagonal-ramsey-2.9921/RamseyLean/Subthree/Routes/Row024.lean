import Subthree.CheckedTree
import Subthree.Sides.Part128
import Subthree.Sides.Part129
import Subthree.Sides.Part130
import Subthree.Sides.Part131
import Subthree.Sides.Part132
import Subthree.Sides.Part133
import Subthree.Sides.Part134
import Subthree.Sides.Part135
import Subthree.Sides.Part136
import Subthree.Sides.Part137
import Subthree.Sides.Part138

/-! All 3711 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R024
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,16,11,-3,90081992,63389574566711⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨320,92,0,30⟩
def gy : Grid := ⟨220,92,0,0⟩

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

def t09975 : Card gx false := ⟨Group128.side09975,Group128.side09975_sound⟩
def t09976 : Card gy true := ⟨Group128.side09976,Group128.side09976_sound⟩
def t09977 : Card gy true := ⟨Group128.side09977,Group128.side09977_sound⟩
def t09978 : Card gx false := ⟨Group128.side09978,Group128.side09978_sound⟩
def t09979 : Card gx false := ⟨Group128.side09979,Group128.side09979_sound⟩
def t09980 : Card gx false := ⟨Group128.side09980,Group128.side09980_sound⟩
def t09981 : Card gx false := ⟨Group128.side09981,Group128.side09981_sound⟩
def t09982 : Card gy true := ⟨Group128.side09982,Group128.side09982_sound⟩
def t09983 : Card gx false := ⟨Group128.side09983,Group128.side09983_sound⟩
def t09984 : Card gy true := ⟨Group128.side09984,Group128.side09984_sound⟩
def t09985 : Card gy true := ⟨Group128.side09985,Group128.side09985_sound⟩
def t09986 : Card gy true := ⟨Group128.side09986,Group128.side09986_sound⟩
def t09987 : Card gy true := ⟨Group128.side09987,Group128.side09987_sound⟩
def t09988 : Card gy true := ⟨Group128.side09988,Group128.side09988_sound⟩
def t09989 : Card gy true := ⟨Group128.side09989,Group128.side09989_sound⟩
def t09990 : Card gx false := ⟨Group128.side09990,Group128.side09990_sound⟩
def t09991 : Card gx false := ⟨Group128.side09991,Group128.side09991_sound⟩
def t09992 : Card gy true := ⟨Group128.side09992,Group128.side09992_sound⟩
def t09993 : Card gy true := ⟨Group128.side09993,Group128.side09993_sound⟩
def t09994 : Card gx false := ⟨Group128.side09994,Group128.side09994_sound⟩
def t09995 : Card gx false := ⟨Group128.side09995,Group128.side09995_sound⟩
def t09996 : Card gy true := ⟨Group128.side09996,Group128.side09996_sound⟩
def t09997 : Card gy true := ⟨Group128.side09997,Group128.side09997_sound⟩
def t09998 : Card gy true := ⟨Group128.side09998,Group128.side09998_sound⟩
def t09999 : Card gy true := ⟨Group128.side09999,Group128.side09999_sound⟩
def t10000 : Card gy true := ⟨Group128.side10000,Group128.side10000_sound⟩
def t10001 : Card gy true := ⟨Group128.side10001,Group128.side10001_sound⟩
def t10002 : Card gy true := ⟨Group128.side10002,Group128.side10002_sound⟩
def t10003 : Card gy true := ⟨Group128.side10003,Group128.side10003_sound⟩
def t10004 : Card gy true := ⟨Group128.side10004,Group128.side10004_sound⟩
def t10005 : Card gy true := ⟨Group129.side10005,Group129.side10005_sound⟩
def t10006 : Card gx false := ⟨Group129.side10006,Group129.side10006_sound⟩
def t10007 : Card gx false := ⟨Group129.side10007,Group129.side10007_sound⟩
def t10008 : Card gy true := ⟨Group129.side10008,Group129.side10008_sound⟩
def t10009 : Card gy true := ⟨Group129.side10009,Group129.side10009_sound⟩
def t10010 : Card gy true := ⟨Group129.side10010,Group129.side10010_sound⟩
def t10011 : Card gy true := ⟨Group129.side10011,Group129.side10011_sound⟩
def t10012 : Card gy true := ⟨Group129.side10012,Group129.side10012_sound⟩
def t10013 : Card gy true := ⟨Group129.side10013,Group129.side10013_sound⟩
def t10014 : Card gy true := ⟨Group129.side10014,Group129.side10014_sound⟩
def t10015 : Card gy true := ⟨Group129.side10015,Group129.side10015_sound⟩
def t10016 : Card gx false := ⟨Group129.side10016,Group129.side10016_sound⟩
def t10017 : Card gx false := ⟨Group129.side10017,Group129.side10017_sound⟩
def t10018 : Card gx false := ⟨Group129.side10018,Group129.side10018_sound⟩
def t10019 : Card gy true := ⟨Group129.side10019,Group129.side10019_sound⟩
def t10020 : Card gx false := ⟨Group129.side10020,Group129.side10020_sound⟩
def t10021 : Card gy true := ⟨Group129.side10021,Group129.side10021_sound⟩
def t10022 : Card gy true := ⟨Group129.side10022,Group129.side10022_sound⟩
def t10023 : Card gx false := ⟨Group129.side10023,Group129.side10023_sound⟩
def t10024 : Card gx false := ⟨Group129.side10024,Group129.side10024_sound⟩
def t10025 : Card gy true := ⟨Group129.side10025,Group129.side10025_sound⟩
def t10026 : Card gy true := ⟨Group129.side10026,Group129.side10026_sound⟩
def t10027 : Card gx false := ⟨Group129.side10027,Group129.side10027_sound⟩
def t10028 : Card gx false := ⟨Group129.side10028,Group129.side10028_sound⟩
def t10029 : Card gy true := ⟨Group129.side10029,Group129.side10029_sound⟩
def t10030 : Card gy true := ⟨Group129.side10030,Group129.side10030_sound⟩
def t10031 : Card gx false := ⟨Group129.side10031,Group129.side10031_sound⟩
def t10032 : Card gx false := ⟨Group129.side10032,Group129.side10032_sound⟩
def t10033 : Card gy true := ⟨Group129.side10033,Group129.side10033_sound⟩
def t10034 : Card gy true := ⟨Group129.side10034,Group129.side10034_sound⟩
def t10035 : Card gy true := ⟨Group129.side10035,Group129.side10035_sound⟩
def t10036 : Card gy true := ⟨Group129.side10036,Group129.side10036_sound⟩
def t10037 : Card gy true := ⟨Group129.side10037,Group129.side10037_sound⟩
def t10038 : Card gy true := ⟨Group129.side10038,Group129.side10038_sound⟩
def t10039 : Card gy true := ⟨Group129.side10039,Group129.side10039_sound⟩
def t10040 : Card gy true := ⟨Group129.side10040,Group129.side10040_sound⟩
def t10041 : Card gy true := ⟨Group129.side10041,Group129.side10041_sound⟩
def t10042 : Card gx false := ⟨Group129.side10042,Group129.side10042_sound⟩
def t10043 : Card gx false := ⟨Group129.side10043,Group129.side10043_sound⟩
def t10044 : Card gx false := ⟨Group129.side10044,Group129.side10044_sound⟩
def t10045 : Card gx false := ⟨Group129.side10045,Group129.side10045_sound⟩
def t10046 : Card gx false := ⟨Group129.side10046,Group129.side10046_sound⟩
def t10047 : Card gx false := ⟨Group129.side10047,Group129.side10047_sound⟩
def t10048 : Card gx false := ⟨Group129.side10048,Group129.side10048_sound⟩
def t10049 : Card gx false := ⟨Group129.side10049,Group129.side10049_sound⟩
def t10050 : Card gy true := ⟨Group129.side10050,Group129.side10050_sound⟩
def t10051 : Card gx false := ⟨Group129.side10051,Group129.side10051_sound⟩
def t10052 : Card gx false := ⟨Group129.side10052,Group129.side10052_sound⟩
def t10053 : Card gx false := ⟨Group129.side10053,Group129.side10053_sound⟩
def t10054 : Card gx false := ⟨Group129.side10054,Group129.side10054_sound⟩
def t10055 : Card gx false := ⟨Group129.side10055,Group129.side10055_sound⟩
def t10056 : Card gx false := ⟨Group129.side10056,Group129.side10056_sound⟩
def t10057 : Card gx false := ⟨Group129.side10057,Group129.side10057_sound⟩
def t10058 : Card gx false := ⟨Group129.side10058,Group129.side10058_sound⟩
def t10059 : Card gx false := ⟨Group129.side10059,Group129.side10059_sound⟩
def t10060 : Card gx false := ⟨Group129.side10060,Group129.side10060_sound⟩
def t10061 : Card gx false := ⟨Group129.side10061,Group129.side10061_sound⟩
def t10062 : Card gx false := ⟨Group129.side10062,Group129.side10062_sound⟩
def t10063 : Card gx false := ⟨Group129.side10063,Group129.side10063_sound⟩
def t10064 : Card gx false := ⟨Group129.side10064,Group129.side10064_sound⟩
def t10065 : Card gx false := ⟨Group129.side10065,Group129.side10065_sound⟩
def t10066 : Card gx false := ⟨Group129.side10066,Group129.side10066_sound⟩
def t10067 : Card gx false := ⟨Group129.side10067,Group129.side10067_sound⟩
def t10068 : Card gx false := ⟨Group129.side10068,Group129.side10068_sound⟩
def t10069 : Card gx false := ⟨Group129.side10069,Group129.side10069_sound⟩
def t10070 : Card gx false := ⟨Group130.side10070,Group130.side10070_sound⟩
def t10071 : Card gx false := ⟨Group130.side10071,Group130.side10071_sound⟩
def t10072 : Card gx false := ⟨Group130.side10072,Group130.side10072_sound⟩
def t10073 : Card gx false := ⟨Group130.side10073,Group130.side10073_sound⟩
def t10074 : Card gx false := ⟨Group130.side10074,Group130.side10074_sound⟩
def t10075 : Card gx false := ⟨Group130.side10075,Group130.side10075_sound⟩
def t10076 : Card gx false := ⟨Group130.side10076,Group130.side10076_sound⟩
def t10077 : Card gx false := ⟨Group130.side10077,Group130.side10077_sound⟩
def t10078 : Card gx false := ⟨Group130.side10078,Group130.side10078_sound⟩
def t10079 : Card gx false := ⟨Group130.side10079,Group130.side10079_sound⟩
def t10080 : Card gx false := ⟨Group130.side10080,Group130.side10080_sound⟩
def t10081 : Card gx false := ⟨Group130.side10081,Group130.side10081_sound⟩
def t10082 : Card gy true := ⟨Group130.side10082,Group130.side10082_sound⟩
def t10083 : Card gx false := ⟨Group130.side10083,Group130.side10083_sound⟩
def t10084 : Card gx false := ⟨Group130.side10084,Group130.side10084_sound⟩
def t10085 : Card gx false := ⟨Group130.side10085,Group130.side10085_sound⟩
def t10086 : Card gx false := ⟨Group130.side10086,Group130.side10086_sound⟩
def t10087 : Card gx false := ⟨Group130.side10087,Group130.side10087_sound⟩
def t10088 : Card gx false := ⟨Group130.side10088,Group130.side10088_sound⟩
def t10089 : Card gx false := ⟨Group130.side10089,Group130.side10089_sound⟩
def t10090 : Card gx false := ⟨Group130.side10090,Group130.side10090_sound⟩
def t10091 : Card gx false := ⟨Group130.side10091,Group130.side10091_sound⟩
def t10092 : Card gx false := ⟨Group130.side10092,Group130.side10092_sound⟩
def t10093 : Card gx false := ⟨Group130.side10093,Group130.side10093_sound⟩
def t10094 : Card gx false := ⟨Group130.side10094,Group130.side10094_sound⟩
def t10095 : Card gx false := ⟨Group130.side10095,Group130.side10095_sound⟩
def t10096 : Card gx false := ⟨Group130.side10096,Group130.side10096_sound⟩
def t10097 : Card gx false := ⟨Group130.side10097,Group130.side10097_sound⟩
def t10098 : Card gx false := ⟨Group130.side10098,Group130.side10098_sound⟩
def t10099 : Card gx false := ⟨Group130.side10099,Group130.side10099_sound⟩
def t10100 : Card gx false := ⟨Group130.side10100,Group130.side10100_sound⟩
def t10101 : Card gx false := ⟨Group130.side10101,Group130.side10101_sound⟩
def t10102 : Card gy true := ⟨Group130.side10102,Group130.side10102_sound⟩
def t10103 : Card gy true := ⟨Group130.side10103,Group130.side10103_sound⟩
def t10104 : Card gx false := ⟨Group130.side10104,Group130.side10104_sound⟩
def t10105 : Card gx false := ⟨Group130.side10105,Group130.side10105_sound⟩
def t10106 : Card gx false := ⟨Group130.side10106,Group130.side10106_sound⟩
def t10107 : Card gx false := ⟨Group130.side10107,Group130.side10107_sound⟩
def t10108 : Card gx false := ⟨Group130.side10108,Group130.side10108_sound⟩
def t10109 : Card gx false := ⟨Group130.side10109,Group130.side10109_sound⟩
def t10110 : Card gx false := ⟨Group130.side10110,Group130.side10110_sound⟩
def t10111 : Card gx false := ⟨Group130.side10111,Group130.side10111_sound⟩
def t10112 : Card gx false := ⟨Group130.side10112,Group130.side10112_sound⟩
def t10113 : Card gx false := ⟨Group130.side10113,Group130.side10113_sound⟩
def t10114 : Card gx false := ⟨Group130.side10114,Group130.side10114_sound⟩
def t10115 : Card gx false := ⟨Group130.side10115,Group130.side10115_sound⟩
def t10116 : Card gx false := ⟨Group130.side10116,Group130.side10116_sound⟩
def t10117 : Card gx false := ⟨Group130.side10117,Group130.side10117_sound⟩
def t10118 : Card gx false := ⟨Group130.side10118,Group130.side10118_sound⟩
def t10119 : Card gx false := ⟨Group130.side10119,Group130.side10119_sound⟩
def t10120 : Card gx false := ⟨Group130.side10120,Group130.side10120_sound⟩
def t10121 : Card gx false := ⟨Group130.side10121,Group130.side10121_sound⟩
def t10122 : Card gx false := ⟨Group130.side10122,Group130.side10122_sound⟩
def t10123 : Card gx false := ⟨Group130.side10123,Group130.side10123_sound⟩
def t10124 : Card gx false := ⟨Group130.side10124,Group130.side10124_sound⟩
def t10125 : Card gx false := ⟨Group130.side10125,Group130.side10125_sound⟩
def t10126 : Card gx false := ⟨Group130.side10126,Group130.side10126_sound⟩
def t10127 : Card gx false := ⟨Group130.side10127,Group130.side10127_sound⟩
def t10128 : Card gx false := ⟨Group130.side10128,Group130.side10128_sound⟩
def t10129 : Card gx false := ⟨Group130.side10129,Group130.side10129_sound⟩
def t10130 : Card gx false := ⟨Group130.side10130,Group130.side10130_sound⟩
def t10131 : Card gx false := ⟨Group130.side10131,Group130.side10131_sound⟩
def t10132 : Card gx false := ⟨Group130.side10132,Group130.side10132_sound⟩
def t10133 : Card gx false := ⟨Group130.side10133,Group130.side10133_sound⟩
def t10134 : Card gx false := ⟨Group130.side10134,Group130.side10134_sound⟩
def t10135 : Card gx false := ⟨Group130.side10135,Group130.side10135_sound⟩
def t10136 : Card gx false := ⟨Group130.side10136,Group130.side10136_sound⟩
def t10137 : Card gx false := ⟨Group130.side10137,Group130.side10137_sound⟩
def t10138 : Card gx false := ⟨Group130.side10138,Group130.side10138_sound⟩
def t10139 : Card gx false := ⟨Group130.side10139,Group130.side10139_sound⟩
def t10140 : Card gx false := ⟨Group130.side10140,Group130.side10140_sound⟩
def t10141 : Card gx false := ⟨Group130.side10141,Group130.side10141_sound⟩
def t10142 : Card gx false := ⟨Group130.side10142,Group130.side10142_sound⟩
def t10143 : Card gx false := ⟨Group130.side10143,Group130.side10143_sound⟩
def t10144 : Card gx false := ⟨Group130.side10144,Group130.side10144_sound⟩
def t10145 : Card gx false := ⟨Group130.side10145,Group130.side10145_sound⟩
def t10146 : Card gx false := ⟨Group130.side10146,Group130.side10146_sound⟩
def t10147 : Card gx false := ⟨Group130.side10147,Group130.side10147_sound⟩
def t10148 : Card gx false := ⟨Group130.side10148,Group130.side10148_sound⟩
def t10149 : Card gx false := ⟨Group130.side10149,Group130.side10149_sound⟩
def t10150 : Card gx false := ⟨Group130.side10150,Group130.side10150_sound⟩
def t10151 : Card gx false := ⟨Group131.side10151,Group131.side10151_sound⟩
def t10152 : Card gy true := ⟨Group131.side10152,Group131.side10152_sound⟩
def t10153 : Card gy true := ⟨Group131.side10153,Group131.side10153_sound⟩
def t10154 : Card gx false := ⟨Group131.side10154,Group131.side10154_sound⟩
def t10155 : Card gx false := ⟨Group131.side10155,Group131.side10155_sound⟩
def t10156 : Card gx false := ⟨Group131.side10156,Group131.side10156_sound⟩
def t10157 : Card gx false := ⟨Group131.side10157,Group131.side10157_sound⟩
def t10158 : Card gx false := ⟨Group131.side10158,Group131.side10158_sound⟩
def t10159 : Card gx false := ⟨Group131.side10159,Group131.side10159_sound⟩
def t10160 : Card gy true := ⟨Group131.side10160,Group131.side10160_sound⟩
def t10161 : Card gy true := ⟨Group131.side10161,Group131.side10161_sound⟩
def t10162 : Card gx false := ⟨Group131.side10162,Group131.side10162_sound⟩
def t10163 : Card gx false := ⟨Group131.side10163,Group131.side10163_sound⟩
def t10164 : Card gx false := ⟨Group131.side10164,Group131.side10164_sound⟩
def t10165 : Card gx false := ⟨Group131.side10165,Group131.side10165_sound⟩
def t10166 : Card gx false := ⟨Group131.side10166,Group131.side10166_sound⟩
def t10167 : Card gx false := ⟨Group131.side10167,Group131.side10167_sound⟩
def t10168 : Card gx false := ⟨Group131.side10168,Group131.side10168_sound⟩
def t10169 : Card gx false := ⟨Group131.side10169,Group131.side10169_sound⟩
def t10170 : Card gx false := ⟨Group131.side10170,Group131.side10170_sound⟩
def t10171 : Card gx false := ⟨Group131.side10171,Group131.side10171_sound⟩
def t10172 : Card gx false := ⟨Group131.side10172,Group131.side10172_sound⟩
def t10173 : Card gx false := ⟨Group131.side10173,Group131.side10173_sound⟩
def t10174 : Card gx false := ⟨Group131.side10174,Group131.side10174_sound⟩
def t10175 : Card gx false := ⟨Group131.side10175,Group131.side10175_sound⟩
def t10176 : Card gx false := ⟨Group131.side10176,Group131.side10176_sound⟩
def t10177 : Card gx false := ⟨Group131.side10177,Group131.side10177_sound⟩
def t10178 : Card gx false := ⟨Group131.side10178,Group131.side10178_sound⟩
def t10179 : Card gx false := ⟨Group131.side10179,Group131.side10179_sound⟩
def t10180 : Card gx false := ⟨Group131.side10180,Group131.side10180_sound⟩
def t10181 : Card gx false := ⟨Group131.side10181,Group131.side10181_sound⟩
def t10182 : Card gx false := ⟨Group131.side10182,Group131.side10182_sound⟩
def t10183 : Card gx false := ⟨Group131.side10183,Group131.side10183_sound⟩
def t10184 : Card gx false := ⟨Group131.side10184,Group131.side10184_sound⟩
def t10185 : Card gx false := ⟨Group131.side10185,Group131.side10185_sound⟩
def t10186 : Card gx false := ⟨Group131.side10186,Group131.side10186_sound⟩
def t10187 : Card gx false := ⟨Group131.side10187,Group131.side10187_sound⟩
def t10188 : Card gx false := ⟨Group131.side10188,Group131.side10188_sound⟩
def t10189 : Card gx false := ⟨Group131.side10189,Group131.side10189_sound⟩
def t10190 : Card gx false := ⟨Group131.side10190,Group131.side10190_sound⟩
def t10191 : Card gx false := ⟨Group131.side10191,Group131.side10191_sound⟩
def t10192 : Card gx false := ⟨Group131.side10192,Group131.side10192_sound⟩
def t10193 : Card gx false := ⟨Group131.side10193,Group131.side10193_sound⟩
def t10194 : Card gx false := ⟨Group131.side10194,Group131.side10194_sound⟩
def t10195 : Card gx false := ⟨Group131.side10195,Group131.side10195_sound⟩
def t10196 : Card gx false := ⟨Group131.side10196,Group131.side10196_sound⟩
def t10197 : Card gy true := ⟨Group131.side10197,Group131.side10197_sound⟩
def t10198 : Card gx false := ⟨Group131.side10198,Group131.side10198_sound⟩
def t10199 : Card gy true := ⟨Group131.side10199,Group131.side10199_sound⟩
def t10200 : Card gx false := ⟨Group131.side10200,Group131.side10200_sound⟩
def t10201 : Card gy true := ⟨Group131.side10201,Group131.side10201_sound⟩
def t10202 : Card gy true := ⟨Group131.side10202,Group131.side10202_sound⟩
def t10203 : Card gx false := ⟨Group131.side10203,Group131.side10203_sound⟩
def t10204 : Card gx false := ⟨Group131.side10204,Group131.side10204_sound⟩
def t10205 : Card gx false := ⟨Group131.side10205,Group131.side10205_sound⟩
def t10206 : Card gx false := ⟨Group131.side10206,Group131.side10206_sound⟩
def t10207 : Card gx false := ⟨Group131.side10207,Group131.side10207_sound⟩
def t10208 : Card gx false := ⟨Group131.side10208,Group131.side10208_sound⟩
def t10209 : Card gx false := ⟨Group131.side10209,Group131.side10209_sound⟩
def t10210 : Card gx false := ⟨Group131.side10210,Group131.side10210_sound⟩
def t10211 : Card gx false := ⟨Group131.side10211,Group131.side10211_sound⟩
def t10212 : Card gx false := ⟨Group131.side10212,Group131.side10212_sound⟩
def t10213 : Card gx false := ⟨Group131.side10213,Group131.side10213_sound⟩
def t10214 : Card gx false := ⟨Group131.side10214,Group131.side10214_sound⟩
def t10215 : Card gx false := ⟨Group131.side10215,Group131.side10215_sound⟩
def t10216 : Card gx false := ⟨Group131.side10216,Group131.side10216_sound⟩
def t10217 : Card gx false := ⟨Group131.side10217,Group131.side10217_sound⟩
def t10218 : Card gx false := ⟨Group132.side10218,Group132.side10218_sound⟩
def t10219 : Card gx false := ⟨Group132.side10219,Group132.side10219_sound⟩
def t10220 : Card gx false := ⟨Group132.side10220,Group132.side10220_sound⟩
def t10221 : Card gx false := ⟨Group132.side10221,Group132.side10221_sound⟩
def t10222 : Card gx false := ⟨Group132.side10222,Group132.side10222_sound⟩
def t10223 : Card gx false := ⟨Group132.side10223,Group132.side10223_sound⟩
def t10224 : Card gx false := ⟨Group132.side10224,Group132.side10224_sound⟩
def t10225 : Card gx false := ⟨Group132.side10225,Group132.side10225_sound⟩
def t10226 : Card gx false := ⟨Group132.side10226,Group132.side10226_sound⟩
def t10227 : Card gx false := ⟨Group132.side10227,Group132.side10227_sound⟩
def t10228 : Card gx false := ⟨Group132.side10228,Group132.side10228_sound⟩
def t10229 : Card gx false := ⟨Group132.side10229,Group132.side10229_sound⟩
def t10230 : Card gx false := ⟨Group132.side10230,Group132.side10230_sound⟩
def t10231 : Card gx false := ⟨Group132.side10231,Group132.side10231_sound⟩
def t10232 : Card gx false := ⟨Group132.side10232,Group132.side10232_sound⟩
def t10233 : Card gx false := ⟨Group132.side10233,Group132.side10233_sound⟩
def t10234 : Card gy true := ⟨Group132.side10234,Group132.side10234_sound⟩
def t10235 : Card gy true := ⟨Group132.side10235,Group132.side10235_sound⟩
def t10236 : Card gx false := ⟨Group132.side10236,Group132.side10236_sound⟩
def t10237 : Card gx false := ⟨Group132.side10237,Group132.side10237_sound⟩
def t10238 : Card gx false := ⟨Group132.side10238,Group132.side10238_sound⟩
def t10239 : Card gx false := ⟨Group132.side10239,Group132.side10239_sound⟩
def t10240 : Card gx false := ⟨Group132.side10240,Group132.side10240_sound⟩
def t10241 : Card gx false := ⟨Group132.side10241,Group132.side10241_sound⟩
def t10242 : Card gx false := ⟨Group132.side10242,Group132.side10242_sound⟩
def t10243 : Card gx false := ⟨Group132.side10243,Group132.side10243_sound⟩
def t10244 : Card gx false := ⟨Group132.side10244,Group132.side10244_sound⟩
def t10245 : Card gx false := ⟨Group132.side10245,Group132.side10245_sound⟩
def t10246 : Card gy true := ⟨Group132.side10246,Group132.side10246_sound⟩
def t10247 : Card gy true := ⟨Group132.side10247,Group132.side10247_sound⟩
def t10248 : Card gx false := ⟨Group132.side10248,Group132.side10248_sound⟩
def t10249 : Card gx false := ⟨Group132.side10249,Group132.side10249_sound⟩
def t10250 : Card gx false := ⟨Group132.side10250,Group132.side10250_sound⟩
def t10251 : Card gx false := ⟨Group132.side10251,Group132.side10251_sound⟩
def t10252 : Card gx false := ⟨Group132.side10252,Group132.side10252_sound⟩
def t10253 : Card gx false := ⟨Group132.side10253,Group132.side10253_sound⟩
def t10254 : Card gx false := ⟨Group132.side10254,Group132.side10254_sound⟩
def t10255 : Card gx false := ⟨Group132.side10255,Group132.side10255_sound⟩
def t10256 : Card gx false := ⟨Group132.side10256,Group132.side10256_sound⟩
def t10257 : Card gx false := ⟨Group132.side10257,Group132.side10257_sound⟩
def t10258 : Card gx false := ⟨Group132.side10258,Group132.side10258_sound⟩
def t10259 : Card gx false := ⟨Group132.side10259,Group132.side10259_sound⟩
def t10260 : Card gx false := ⟨Group132.side10260,Group132.side10260_sound⟩
def t10261 : Card gx false := ⟨Group132.side10261,Group132.side10261_sound⟩
def t10262 : Card gx false := ⟨Group132.side10262,Group132.side10262_sound⟩
def t10263 : Card gx false := ⟨Group132.side10263,Group132.side10263_sound⟩
def t10264 : Card gx false := ⟨Group132.side10264,Group132.side10264_sound⟩
def t10265 : Card gx false := ⟨Group132.side10265,Group132.side10265_sound⟩
def t10266 : Card gx false := ⟨Group132.side10266,Group132.side10266_sound⟩
def t10267 : Card gx false := ⟨Group132.side10267,Group132.side10267_sound⟩
def t10268 : Card gx false := ⟨Group133.side10268,Group133.side10268_sound⟩
def t10269 : Card gx false := ⟨Group133.side10269,Group133.side10269_sound⟩
def t10270 : Card gx false := ⟨Group133.side10270,Group133.side10270_sound⟩
def t10271 : Card gx false := ⟨Group133.side10271,Group133.side10271_sound⟩
def t10272 : Card gx false := ⟨Group133.side10272,Group133.side10272_sound⟩
def t10273 : Card gx false := ⟨Group133.side10273,Group133.side10273_sound⟩
def t10274 : Card gx false := ⟨Group133.side10274,Group133.side10274_sound⟩
def t10275 : Card gx false := ⟨Group133.side10275,Group133.side10275_sound⟩
def t10276 : Card gx false := ⟨Group133.side10276,Group133.side10276_sound⟩
def t10277 : Card gx false := ⟨Group133.side10277,Group133.side10277_sound⟩
def t10278 : Card gx false := ⟨Group133.side10278,Group133.side10278_sound⟩
def t10279 : Card gx false := ⟨Group133.side10279,Group133.side10279_sound⟩
def t10280 : Card gx false := ⟨Group133.side10280,Group133.side10280_sound⟩
def t10281 : Card gx false := ⟨Group133.side10281,Group133.side10281_sound⟩
def t10282 : Card gx false := ⟨Group133.side10282,Group133.side10282_sound⟩
def t10283 : Card gx false := ⟨Group133.side10283,Group133.side10283_sound⟩
def t10284 : Card gx false := ⟨Group133.side10284,Group133.side10284_sound⟩
def t10285 : Card gx false := ⟨Group133.side10285,Group133.side10285_sound⟩
def t10286 : Card gx false := ⟨Group133.side10286,Group133.side10286_sound⟩
def t10287 : Card gx false := ⟨Group133.side10287,Group133.side10287_sound⟩
def t10288 : Card gx false := ⟨Group133.side10288,Group133.side10288_sound⟩
def t10289 : Card gx false := ⟨Group133.side10289,Group133.side10289_sound⟩
def t10290 : Card gx false := ⟨Group133.side10290,Group133.side10290_sound⟩
def t10291 : Card gx false := ⟨Group133.side10291,Group133.side10291_sound⟩
def t10292 : Card gx false := ⟨Group133.side10292,Group133.side10292_sound⟩
def t10293 : Card gx false := ⟨Group133.side10293,Group133.side10293_sound⟩
def t10294 : Card gx false := ⟨Group133.side10294,Group133.side10294_sound⟩
def t10295 : Card gx false := ⟨Group133.side10295,Group133.side10295_sound⟩
def t10296 : Card gx false := ⟨Group133.side10296,Group133.side10296_sound⟩
def t10297 : Card gx false := ⟨Group133.side10297,Group133.side10297_sound⟩
def t10298 : Card gx false := ⟨Group133.side10298,Group133.side10298_sound⟩
def t10299 : Card gx false := ⟨Group133.side10299,Group133.side10299_sound⟩
def t10300 : Card gx false := ⟨Group133.side10300,Group133.side10300_sound⟩
def t10301 : Card gx false := ⟨Group133.side10301,Group133.side10301_sound⟩
def t10302 : Card gx false := ⟨Group133.side10302,Group133.side10302_sound⟩
def t10303 : Card gx false := ⟨Group133.side10303,Group133.side10303_sound⟩
def t10304 : Card gx false := ⟨Group133.side10304,Group133.side10304_sound⟩
def t10305 : Card gx false := ⟨Group133.side10305,Group133.side10305_sound⟩
def t10306 : Card gx false := ⟨Group133.side10306,Group133.side10306_sound⟩
def t10307 : Card gx false := ⟨Group133.side10307,Group133.side10307_sound⟩
def t10308 : Card gx false := ⟨Group133.side10308,Group133.side10308_sound⟩
def t10309 : Card gx false := ⟨Group133.side10309,Group133.side10309_sound⟩
def t10310 : Card gx false := ⟨Group133.side10310,Group133.side10310_sound⟩
def t10311 : Card gx false := ⟨Group133.side10311,Group133.side10311_sound⟩
def t10312 : Card gx false := ⟨Group133.side10312,Group133.side10312_sound⟩
def t10313 : Card gx false := ⟨Group133.side10313,Group133.side10313_sound⟩
def t10314 : Card gx false := ⟨Group133.side10314,Group133.side10314_sound⟩
def t10315 : Card gx false := ⟨Group133.side10315,Group133.side10315_sound⟩
def t10316 : Card gx false := ⟨Group133.side10316,Group133.side10316_sound⟩
def t10317 : Card gx false := ⟨Group133.side10317,Group133.side10317_sound⟩
def t10318 : Card gx false := ⟨Group133.side10318,Group133.side10318_sound⟩
def t10319 : Card gx false := ⟨Group133.side10319,Group133.side10319_sound⟩
def t10320 : Card gx false := ⟨Group133.side10320,Group133.side10320_sound⟩
def t10321 : Card gx false := ⟨Group133.side10321,Group133.side10321_sound⟩
def t10322 : Card gx false := ⟨Group133.side10322,Group133.side10322_sound⟩
def t10323 : Card gx false := ⟨Group133.side10323,Group133.side10323_sound⟩
def t10324 : Card gx false := ⟨Group133.side10324,Group133.side10324_sound⟩
def t10325 : Card gx false := ⟨Group133.side10325,Group133.side10325_sound⟩
def t10326 : Card gx false := ⟨Group133.side10326,Group133.side10326_sound⟩
def t10327 : Card gx false := ⟨Group133.side10327,Group133.side10327_sound⟩
def t10328 : Card gx false := ⟨Group133.side10328,Group133.side10328_sound⟩
def t10329 : Card gx false := ⟨Group133.side10329,Group133.side10329_sound⟩
def t10330 : Card gx false := ⟨Group133.side10330,Group133.side10330_sound⟩
def t10331 : Card gx false := ⟨Group133.side10331,Group133.side10331_sound⟩
def t10332 : Card gx false := ⟨Group133.side10332,Group133.side10332_sound⟩
def t10333 : Card gx false := ⟨Group133.side10333,Group133.side10333_sound⟩
def t10334 : Card gx false := ⟨Group134.side10334,Group134.side10334_sound⟩
def t10335 : Card gx false := ⟨Group134.side10335,Group134.side10335_sound⟩
def t10336 : Card gx false := ⟨Group134.side10336,Group134.side10336_sound⟩
def t10337 : Card gx false := ⟨Group134.side10337,Group134.side10337_sound⟩
def t10338 : Card gx false := ⟨Group134.side10338,Group134.side10338_sound⟩
def t10339 : Card gx false := ⟨Group134.side10339,Group134.side10339_sound⟩
def t10340 : Card gx false := ⟨Group134.side10340,Group134.side10340_sound⟩
def t10341 : Card gx false := ⟨Group134.side10341,Group134.side10341_sound⟩
def t10342 : Card gx false := ⟨Group134.side10342,Group134.side10342_sound⟩
def t10343 : Card gx false := ⟨Group134.side10343,Group134.side10343_sound⟩
def t10344 : Card gx false := ⟨Group134.side10344,Group134.side10344_sound⟩
def t10345 : Card gx false := ⟨Group134.side10345,Group134.side10345_sound⟩
def t10346 : Card gx false := ⟨Group134.side10346,Group134.side10346_sound⟩
def t10347 : Card gx false := ⟨Group134.side10347,Group134.side10347_sound⟩
def t10348 : Card gx false := ⟨Group134.side10348,Group134.side10348_sound⟩
def t10349 : Card gx false := ⟨Group134.side10349,Group134.side10349_sound⟩
def t10350 : Card gx false := ⟨Group134.side10350,Group134.side10350_sound⟩
def t10351 : Card gx false := ⟨Group134.side10351,Group134.side10351_sound⟩
def t10352 : Card gx false := ⟨Group134.side10352,Group134.side10352_sound⟩
def t10353 : Card gx false := ⟨Group134.side10353,Group134.side10353_sound⟩
def t10354 : Card gx false := ⟨Group134.side10354,Group134.side10354_sound⟩
def t10355 : Card gx false := ⟨Group134.side10355,Group134.side10355_sound⟩
def t10356 : Card gx false := ⟨Group134.side10356,Group134.side10356_sound⟩
def t10357 : Card gx false := ⟨Group134.side10357,Group134.side10357_sound⟩
def t10358 : Card gx false := ⟨Group134.side10358,Group134.side10358_sound⟩
def t10359 : Card gx false := ⟨Group134.side10359,Group134.side10359_sound⟩
def t10360 : Card gx false := ⟨Group134.side10360,Group134.side10360_sound⟩
def t10361 : Card gx false := ⟨Group134.side10361,Group134.side10361_sound⟩
def t10362 : Card gx false := ⟨Group134.side10362,Group134.side10362_sound⟩
def t10363 : Card gx false := ⟨Group134.side10363,Group134.side10363_sound⟩
def t10364 : Card gx false := ⟨Group134.side10364,Group134.side10364_sound⟩
def t10365 : Card gx false := ⟨Group134.side10365,Group134.side10365_sound⟩
def t10366 : Card gx false := ⟨Group134.side10366,Group134.side10366_sound⟩
def t10367 : Card gx false := ⟨Group134.side10367,Group134.side10367_sound⟩
def t10368 : Card gx false := ⟨Group134.side10368,Group134.side10368_sound⟩
def t10369 : Card gx false := ⟨Group134.side10369,Group134.side10369_sound⟩
def t10370 : Card gx false := ⟨Group134.side10370,Group134.side10370_sound⟩
def t10371 : Card gx false := ⟨Group134.side10371,Group134.side10371_sound⟩
def t10372 : Card gx false := ⟨Group134.side10372,Group134.side10372_sound⟩
def t10373 : Card gx false := ⟨Group134.side10373,Group134.side10373_sound⟩
def t10374 : Card gx false := ⟨Group134.side10374,Group134.side10374_sound⟩
def t10375 : Card gx false := ⟨Group134.side10375,Group134.side10375_sound⟩
def t10376 : Card gx false := ⟨Group134.side10376,Group134.side10376_sound⟩
def t10377 : Card gx false := ⟨Group134.side10377,Group134.side10377_sound⟩
def t10378 : Card gx false := ⟨Group134.side10378,Group134.side10378_sound⟩
def t10379 : Card gx false := ⟨Group134.side10379,Group134.side10379_sound⟩
def t10380 : Card gx false := ⟨Group134.side10380,Group134.side10380_sound⟩
def t10381 : Card gx false := ⟨Group134.side10381,Group134.side10381_sound⟩
def t10382 : Card gx false := ⟨Group134.side10382,Group134.side10382_sound⟩
def t10383 : Card gx false := ⟨Group134.side10383,Group134.side10383_sound⟩
def t10384 : Card gx false := ⟨Group134.side10384,Group134.side10384_sound⟩
def t10385 : Card gx false := ⟨Group134.side10385,Group134.side10385_sound⟩
def t10386 : Card gx false := ⟨Group134.side10386,Group134.side10386_sound⟩
def t10387 : Card gy true := ⟨Group134.side10387,Group134.side10387_sound⟩
def t10388 : Card gy true := ⟨Group134.side10388,Group134.side10388_sound⟩
def t10389 : Card gx false := ⟨Group134.side10389,Group134.side10389_sound⟩
def t10390 : Card gy true := ⟨Group134.side10390,Group134.side10390_sound⟩
def t10391 : Card gx false := ⟨Group134.side10391,Group134.side10391_sound⟩
def t10392 : Card gx false := ⟨Group134.side10392,Group134.side10392_sound⟩
def t10393 : Card gy true := ⟨Group134.side10393,Group134.side10393_sound⟩
def t10394 : Card gx false := ⟨Group134.side10394,Group134.side10394_sound⟩
def t10395 : Card gx false := ⟨Group134.side10395,Group134.side10395_sound⟩
def t10396 : Card gx false := ⟨Group134.side10396,Group134.side10396_sound⟩
def t10397 : Card gx false := ⟨Group134.side10397,Group134.side10397_sound⟩
def t10398 : Card gx false := ⟨Group134.side10398,Group134.side10398_sound⟩
def t10399 : Card gx false := ⟨Group134.side10399,Group134.side10399_sound⟩
def t10400 : Card gx false := ⟨Group134.side10400,Group134.side10400_sound⟩
def t10401 : Card gx false := ⟨Group134.side10401,Group134.side10401_sound⟩
def t10402 : Card gx false := ⟨Group134.side10402,Group134.side10402_sound⟩
def t10403 : Card gx false := ⟨Group134.side10403,Group134.side10403_sound⟩
def t10404 : Card gx false := ⟨Group134.side10404,Group134.side10404_sound⟩
def t10405 : Card gx false := ⟨Group134.side10405,Group134.side10405_sound⟩
def t10406 : Card gx false := ⟨Group134.side10406,Group134.side10406_sound⟩
def t10407 : Card gy true := ⟨Group134.side10407,Group134.side10407_sound⟩
def t10408 : Card gx false := ⟨Group134.side10408,Group134.side10408_sound⟩
def t10409 : Card gx false := ⟨Group134.side10409,Group134.side10409_sound⟩
def t10410 : Card gx false := ⟨Group134.side10410,Group134.side10410_sound⟩
def t10411 : Card gy true := ⟨Group134.side10411,Group134.side10411_sound⟩
def t10412 : Card gx false := ⟨Group134.side10412,Group134.side10412_sound⟩
def t10413 : Card gy true := ⟨Group134.side10413,Group134.side10413_sound⟩
def t10414 : Card gy true := ⟨Group134.side10414,Group134.side10414_sound⟩
def t10415 : Card gx false := ⟨Group134.side10415,Group134.side10415_sound⟩
def t10416 : Card gx false := ⟨Group134.side10416,Group134.side10416_sound⟩
def t10417 : Card gx false := ⟨Group134.side10417,Group134.side10417_sound⟩
def t10418 : Card gx false := ⟨Group134.side10418,Group134.side10418_sound⟩
def t10419 : Card gy true := ⟨Group134.side10419,Group134.side10419_sound⟩
def t10420 : Card gx false := ⟨Group134.side10420,Group134.side10420_sound⟩
def t10421 : Card gx false := ⟨Group135.side10421,Group135.side10421_sound⟩
def t10422 : Card gx false := ⟨Group135.side10422,Group135.side10422_sound⟩
def t10423 : Card gx false := ⟨Group135.side10423,Group135.side10423_sound⟩
def t10424 : Card gx false := ⟨Group135.side10424,Group135.side10424_sound⟩
def t10425 : Card gx false := ⟨Group135.side10425,Group135.side10425_sound⟩
def t10426 : Card gx false := ⟨Group135.side10426,Group135.side10426_sound⟩
def t10427 : Card gx false := ⟨Group135.side10427,Group135.side10427_sound⟩
def t10428 : Card gx false := ⟨Group135.side10428,Group135.side10428_sound⟩
def t10429 : Card gx false := ⟨Group135.side10429,Group135.side10429_sound⟩
def t10430 : Card gx false := ⟨Group135.side10430,Group135.side10430_sound⟩
def t10431 : Card gx false := ⟨Group135.side10431,Group135.side10431_sound⟩
def t10432 : Card gx false := ⟨Group135.side10432,Group135.side10432_sound⟩
def t10433 : Card gx false := ⟨Group135.side10433,Group135.side10433_sound⟩
def t10434 : Card gx false := ⟨Group135.side10434,Group135.side10434_sound⟩
def t10435 : Card gx false := ⟨Group135.side10435,Group135.side10435_sound⟩
def t10436 : Card gx false := ⟨Group135.side10436,Group135.side10436_sound⟩
def t10437 : Card gx false := ⟨Group135.side10437,Group135.side10437_sound⟩
def t10438 : Card gx false := ⟨Group135.side10438,Group135.side10438_sound⟩
def t10439 : Card gx false := ⟨Group135.side10439,Group135.side10439_sound⟩
def t10440 : Card gx false := ⟨Group135.side10440,Group135.side10440_sound⟩
def t10441 : Card gx false := ⟨Group135.side10441,Group135.side10441_sound⟩
def t10442 : Card gx false := ⟨Group135.side10442,Group135.side10442_sound⟩
def t10443 : Card gx false := ⟨Group135.side10443,Group135.side10443_sound⟩
def t10444 : Card gx false := ⟨Group135.side10444,Group135.side10444_sound⟩
def t10445 : Card gx false := ⟨Group135.side10445,Group135.side10445_sound⟩
def t10446 : Card gx false := ⟨Group135.side10446,Group135.side10446_sound⟩
def t10447 : Card gx false := ⟨Group135.side10447,Group135.side10447_sound⟩
def t10448 : Card gx false := ⟨Group135.side10448,Group135.side10448_sound⟩
def t10449 : Card gx false := ⟨Group135.side10449,Group135.side10449_sound⟩
def t10450 : Card gx false := ⟨Group135.side10450,Group135.side10450_sound⟩
def t10451 : Card gx false := ⟨Group135.side10451,Group135.side10451_sound⟩
def t10452 : Card gx false := ⟨Group135.side10452,Group135.side10452_sound⟩
def t10453 : Card gx false := ⟨Group135.side10453,Group135.side10453_sound⟩
def t10454 : Card gx false := ⟨Group135.side10454,Group135.side10454_sound⟩
def t10455 : Card gx false := ⟨Group135.side10455,Group135.side10455_sound⟩
def t10456 : Card gx false := ⟨Group135.side10456,Group135.side10456_sound⟩
def t10457 : Card gx false := ⟨Group135.side10457,Group135.side10457_sound⟩
def t10458 : Card gx false := ⟨Group135.side10458,Group135.side10458_sound⟩
def t10459 : Card gx false := ⟨Group135.side10459,Group135.side10459_sound⟩
def t10460 : Card gx false := ⟨Group135.side10460,Group135.side10460_sound⟩
def t10461 : Card gx false := ⟨Group135.side10461,Group135.side10461_sound⟩
def t10462 : Card gx false := ⟨Group135.side10462,Group135.side10462_sound⟩
def t10463 : Card gx false := ⟨Group135.side10463,Group135.side10463_sound⟩
def t10464 : Card gx false := ⟨Group135.side10464,Group135.side10464_sound⟩
def t10465 : Card gy true := ⟨Group135.side10465,Group135.side10465_sound⟩
def t10466 : Card gy true := ⟨Group135.side10466,Group135.side10466_sound⟩
def t10467 : Card gx false := ⟨Group135.side10467,Group135.side10467_sound⟩
def t10468 : Card gx false := ⟨Group135.side10468,Group135.side10468_sound⟩
def t10469 : Card gx false := ⟨Group135.side10469,Group135.side10469_sound⟩
def t10470 : Card gx false := ⟨Group135.side10470,Group135.side10470_sound⟩
def t10471 : Card gy true := ⟨Group135.side10471,Group135.side10471_sound⟩
def t10472 : Card gy true := ⟨Group135.side10472,Group135.side10472_sound⟩
def t10473 : Card gy true := ⟨Group135.side10473,Group135.side10473_sound⟩
def t10474 : Card gy true := ⟨Group135.side10474,Group135.side10474_sound⟩
def t10475 : Card gy true := ⟨Group135.side10475,Group135.side10475_sound⟩
def t10476 : Card gy true := ⟨Group135.side10476,Group135.side10476_sound⟩
def t10477 : Card gx false := ⟨Group135.side10477,Group135.side10477_sound⟩
def t10478 : Card gx false := ⟨Group135.side10478,Group135.side10478_sound⟩
def t10479 : Card gx false := ⟨Group135.side10479,Group135.side10479_sound⟩
def t10480 : Card gx false := ⟨Group135.side10480,Group135.side10480_sound⟩
def t10481 : Card gy true := ⟨Group135.side10481,Group135.side10481_sound⟩
def t10482 : Card gx false := ⟨Group135.side10482,Group135.side10482_sound⟩
def t10483 : Card gx false := ⟨Group135.side10483,Group135.side10483_sound⟩
def t10484 : Card gx false := ⟨Group135.side10484,Group135.side10484_sound⟩
def t10485 : Card gx false := ⟨Group135.side10485,Group135.side10485_sound⟩
def t10486 : Card gx false := ⟨Group135.side10486,Group135.side10486_sound⟩
def t10487 : Card gx false := ⟨Group135.side10487,Group135.side10487_sound⟩
def t10488 : Card gx false := ⟨Group135.side10488,Group135.side10488_sound⟩
def t10489 : Card gx false := ⟨Group135.side10489,Group135.side10489_sound⟩
def t10490 : Card gy true := ⟨Group135.side10490,Group135.side10490_sound⟩
def t10491 : Card gx false := ⟨Group135.side10491,Group135.side10491_sound⟩
def t10492 : Card gy true := ⟨Group135.side10492,Group135.side10492_sound⟩
def t10493 : Card gx false := ⟨Group135.side10493,Group135.side10493_sound⟩
def t10494 : Card gx false := ⟨Group135.side10494,Group135.side10494_sound⟩
def t10495 : Card gx false := ⟨Group135.side10495,Group135.side10495_sound⟩
def t10496 : Card gy true := ⟨Group135.side10496,Group135.side10496_sound⟩
def t10497 : Card gx false := ⟨Group135.side10497,Group135.side10497_sound⟩
def t10498 : Card gx false := ⟨Group135.side10498,Group135.side10498_sound⟩
def t10499 : Card gx false := ⟨Group135.side10499,Group135.side10499_sound⟩
def t10500 : Card gx false := ⟨Group135.side10500,Group135.side10500_sound⟩
def t10501 : Card gx false := ⟨Group135.side10501,Group135.side10501_sound⟩
def t10502 : Card gx false := ⟨Group135.side10502,Group135.side10502_sound⟩
def t10503 : Card gx false := ⟨Group136.side10503,Group136.side10503_sound⟩
def t10504 : Card gx false := ⟨Group136.side10504,Group136.side10504_sound⟩
def t10505 : Card gx false := ⟨Group136.side10505,Group136.side10505_sound⟩
def t10506 : Card gx false := ⟨Group136.side10506,Group136.side10506_sound⟩
def t10507 : Card gy true := ⟨Group136.side10507,Group136.side10507_sound⟩
def t10508 : Card gy true := ⟨Group136.side10508,Group136.side10508_sound⟩
def t10509 : Card gx false := ⟨Group136.side10509,Group136.side10509_sound⟩
def t10510 : Card gx false := ⟨Group136.side10510,Group136.side10510_sound⟩
def t10511 : Card gx false := ⟨Group136.side10511,Group136.side10511_sound⟩
def t10512 : Card gx false := ⟨Group136.side10512,Group136.side10512_sound⟩
def t10513 : Card gx false := ⟨Group136.side10513,Group136.side10513_sound⟩
def t10514 : Card gx false := ⟨Group136.side10514,Group136.side10514_sound⟩
def t10515 : Card gy true := ⟨Group136.side10515,Group136.side10515_sound⟩
def t10516 : Card gy true := ⟨Group136.side10516,Group136.side10516_sound⟩
def t10517 : Card gx false := ⟨Group136.side10517,Group136.side10517_sound⟩
def t10518 : Card gx false := ⟨Group136.side10518,Group136.side10518_sound⟩
def t10519 : Card gx false := ⟨Group136.side10519,Group136.side10519_sound⟩
def t10520 : Card gx false := ⟨Group136.side10520,Group136.side10520_sound⟩
def t10521 : Card gy true := ⟨Group136.side10521,Group136.side10521_sound⟩
def t10522 : Card gy true := ⟨Group136.side10522,Group136.side10522_sound⟩
def t10523 : Card gx false := ⟨Group136.side10523,Group136.side10523_sound⟩
def t10524 : Card gx false := ⟨Group136.side10524,Group136.side10524_sound⟩
def t10525 : Card gx false := ⟨Group136.side10525,Group136.side10525_sound⟩
def t10526 : Card gx false := ⟨Group136.side10526,Group136.side10526_sound⟩
def t10527 : Card gx false := ⟨Group136.side10527,Group136.side10527_sound⟩
def t10528 : Card gx false := ⟨Group136.side10528,Group136.side10528_sound⟩
def t10529 : Card gx false := ⟨Group136.side10529,Group136.side10529_sound⟩
def t10530 : Card gx false := ⟨Group136.side10530,Group136.side10530_sound⟩
def t10531 : Card gx false := ⟨Group136.side10531,Group136.side10531_sound⟩
def t10532 : Card gx false := ⟨Group136.side10532,Group136.side10532_sound⟩
def t10533 : Card gx false := ⟨Group136.side10533,Group136.side10533_sound⟩
def t10534 : Card gx false := ⟨Group136.side10534,Group136.side10534_sound⟩
def t10535 : Card gx false := ⟨Group136.side10535,Group136.side10535_sound⟩
def t10536 : Card gx false := ⟨Group136.side10536,Group136.side10536_sound⟩
def t10537 : Card gx false := ⟨Group136.side10537,Group136.side10537_sound⟩
def t10538 : Card gx false := ⟨Group136.side10538,Group136.side10538_sound⟩
def t10539 : Card gx false := ⟨Group136.side10539,Group136.side10539_sound⟩
def t10540 : Card gx false := ⟨Group136.side10540,Group136.side10540_sound⟩
def t10541 : Card gx false := ⟨Group136.side10541,Group136.side10541_sound⟩
def t10542 : Card gx false := ⟨Group136.side10542,Group136.side10542_sound⟩
def t10543 : Card gx false := ⟨Group136.side10543,Group136.side10543_sound⟩
def t10544 : Card gx false := ⟨Group136.side10544,Group136.side10544_sound⟩
def t10545 : Card gx false := ⟨Group136.side10545,Group136.side10545_sound⟩
def t10546 : Card gx false := ⟨Group136.side10546,Group136.side10546_sound⟩
def t10547 : Card gx false := ⟨Group136.side10547,Group136.side10547_sound⟩
def t10548 : Card gx false := ⟨Group136.side10548,Group136.side10548_sound⟩
def t10549 : Card gx false := ⟨Group136.side10549,Group136.side10549_sound⟩
def t10550 : Card gx false := ⟨Group136.side10550,Group136.side10550_sound⟩
def t10551 : Card gx false := ⟨Group136.side10551,Group136.side10551_sound⟩
def t10552 : Card gx false := ⟨Group136.side10552,Group136.side10552_sound⟩
def t10553 : Card gx false := ⟨Group136.side10553,Group136.side10553_sound⟩
def t10554 : Card gx false := ⟨Group136.side10554,Group136.side10554_sound⟩
def t10555 : Card gx false := ⟨Group136.side10555,Group136.side10555_sound⟩
def t10556 : Card gx false := ⟨Group136.side10556,Group136.side10556_sound⟩
def t10557 : Card gx false := ⟨Group136.side10557,Group136.side10557_sound⟩
def t10558 : Card gx false := ⟨Group136.side10558,Group136.side10558_sound⟩
def t10559 : Card gx false := ⟨Group136.side10559,Group136.side10559_sound⟩
def t10560 : Card gx false := ⟨Group136.side10560,Group136.side10560_sound⟩
def t10561 : Card gx false := ⟨Group136.side10561,Group136.side10561_sound⟩
def t10562 : Card gy true := ⟨Group136.side10562,Group136.side10562_sound⟩
def t10563 : Card gy true := ⟨Group136.side10563,Group136.side10563_sound⟩
def t10564 : Card gy true := ⟨Group136.side10564,Group136.side10564_sound⟩
def t10565 : Card gy true := ⟨Group136.side10565,Group136.side10565_sound⟩
def t10566 : Card gx false := ⟨Group137.side10566,Group137.side10566_sound⟩
def t10567 : Card gx false := ⟨Group137.side10567,Group137.side10567_sound⟩
def t10568 : Card gx false := ⟨Group137.side10568,Group137.side10568_sound⟩
def t10569 : Card gx false := ⟨Group137.side10569,Group137.side10569_sound⟩
def t10570 : Card gx false := ⟨Group137.side10570,Group137.side10570_sound⟩
def t10571 : Card gx false := ⟨Group137.side10571,Group137.side10571_sound⟩
def t10572 : Card gx false := ⟨Group137.side10572,Group137.side10572_sound⟩
def t10573 : Card gx false := ⟨Group137.side10573,Group137.side10573_sound⟩
def t10574 : Card gx false := ⟨Group137.side10574,Group137.side10574_sound⟩
def t10575 : Card gx false := ⟨Group137.side10575,Group137.side10575_sound⟩
def t10576 : Card gx false := ⟨Group137.side10576,Group137.side10576_sound⟩
def t10577 : Card gx false := ⟨Group137.side10577,Group137.side10577_sound⟩
def t10578 : Card gx false := ⟨Group137.side10578,Group137.side10578_sound⟩
def t10579 : Card gx false := ⟨Group137.side10579,Group137.side10579_sound⟩
def t10580 : Card gx false := ⟨Group137.side10580,Group137.side10580_sound⟩
def t10581 : Card gx false := ⟨Group137.side10581,Group137.side10581_sound⟩
def t10582 : Card gx false := ⟨Group137.side10582,Group137.side10582_sound⟩
def t10583 : Card gx false := ⟨Group137.side10583,Group137.side10583_sound⟩
def t10584 : Card gx false := ⟨Group137.side10584,Group137.side10584_sound⟩
def t10585 : Card gx false := ⟨Group137.side10585,Group137.side10585_sound⟩
def t10586 : Card gx false := ⟨Group137.side10586,Group137.side10586_sound⟩
def t10587 : Card gy true := ⟨Group137.side10587,Group137.side10587_sound⟩
def t10588 : Card gy true := ⟨Group137.side10588,Group137.side10588_sound⟩
def t10589 : Card gx false := ⟨Group137.side10589,Group137.side10589_sound⟩
def t10590 : Card gx false := ⟨Group137.side10590,Group137.side10590_sound⟩
def t10591 : Card gx false := ⟨Group137.side10591,Group137.side10591_sound⟩
def t10592 : Card gx false := ⟨Group137.side10592,Group137.side10592_sound⟩
def t10593 : Card gx false := ⟨Group137.side10593,Group137.side10593_sound⟩
def t10594 : Card gx false := ⟨Group137.side10594,Group137.side10594_sound⟩
def t10595 : Card gx false := ⟨Group137.side10595,Group137.side10595_sound⟩
def t10596 : Card gx false := ⟨Group137.side10596,Group137.side10596_sound⟩
def t10597 : Card gx false := ⟨Group137.side10597,Group137.side10597_sound⟩
def t10598 : Card gx false := ⟨Group137.side10598,Group137.side10598_sound⟩
def t10599 : Card gx false := ⟨Group137.side10599,Group137.side10599_sound⟩
def t10600 : Card gy true := ⟨Group137.side10600,Group137.side10600_sound⟩
def t10601 : Card gy true := ⟨Group137.side10601,Group137.side10601_sound⟩
def t10602 : Card gx false := ⟨Group137.side10602,Group137.side10602_sound⟩
def t10603 : Card gx false := ⟨Group137.side10603,Group137.side10603_sound⟩
def t10604 : Card gx false := ⟨Group137.side10604,Group137.side10604_sound⟩
def t10605 : Card gx false := ⟨Group137.side10605,Group137.side10605_sound⟩
def t10606 : Card gx false := ⟨Group137.side10606,Group137.side10606_sound⟩
def t10607 : Card gx false := ⟨Group137.side10607,Group137.side10607_sound⟩
def t10608 : Card gx false := ⟨Group137.side10608,Group137.side10608_sound⟩
def t10609 : Card gx false := ⟨Group137.side10609,Group137.side10609_sound⟩
def t10610 : Card gx false := ⟨Group137.side10610,Group137.side10610_sound⟩
def t10611 : Card gx false := ⟨Group137.side10611,Group137.side10611_sound⟩
def t10612 : Card gx false := ⟨Group137.side10612,Group137.side10612_sound⟩
def t10613 : Card gx false := ⟨Group137.side10613,Group137.side10613_sound⟩
def t10614 : Card gx false := ⟨Group137.side10614,Group137.side10614_sound⟩
def t10615 : Card gx false := ⟨Group137.side10615,Group137.side10615_sound⟩
def t10616 : Card gx false := ⟨Group137.side10616,Group137.side10616_sound⟩
def t10617 : Card gx false := ⟨Group137.side10617,Group137.side10617_sound⟩
def t10618 : Card gx false := ⟨Group137.side10618,Group137.side10618_sound⟩
def t10619 : Card gx false := ⟨Group137.side10619,Group137.side10619_sound⟩
def t10620 : Card gx false := ⟨Group137.side10620,Group137.side10620_sound⟩
def t10621 : Card gx false := ⟨Group137.side10621,Group137.side10621_sound⟩
def t10622 : Card gx false := ⟨Group137.side10622,Group137.side10622_sound⟩
def t10623 : Card gx false := ⟨Group137.side10623,Group137.side10623_sound⟩
def t10624 : Card gx false := ⟨Group137.side10624,Group137.side10624_sound⟩
def t10625 : Card gx false := ⟨Group137.side10625,Group137.side10625_sound⟩
def t10626 : Card gx false := ⟨Group137.side10626,Group137.side10626_sound⟩
def t10627 : Card gx false := ⟨Group137.side10627,Group137.side10627_sound⟩
def t10628 : Card gx false := ⟨Group138.side10628,Group138.side10628_sound⟩
def t10629 : Card gx false := ⟨Group138.side10629,Group138.side10629_sound⟩
def t10630 : Card gx false := ⟨Group138.side10630,Group138.side10630_sound⟩
def t10631 : Card gx false := ⟨Group138.side10631,Group138.side10631_sound⟩
def t10632 : Card gx false := ⟨Group138.side10632,Group138.side10632_sound⟩
def t10633 : Card gx false := ⟨Group138.side10633,Group138.side10633_sound⟩
def t10634 : Card gx false := ⟨Group138.side10634,Group138.side10634_sound⟩
def t10635 : Card gx false := ⟨Group138.side10635,Group138.side10635_sound⟩
def t10636 : Card gx false := ⟨Group138.side10636,Group138.side10636_sound⟩
def t10637 : Card gx false := ⟨Group138.side10637,Group138.side10637_sound⟩
def t10638 : Card gx false := ⟨Group138.side10638,Group138.side10638_sound⟩
def t10639 : Card gx false := ⟨Group138.side10639,Group138.side10639_sound⟩
def t10640 : Card gx false := ⟨Group138.side10640,Group138.side10640_sound⟩
def t10641 : Card gx false := ⟨Group138.side10641,Group138.side10641_sound⟩
def t10642 : Card gx false := ⟨Group138.side10642,Group138.side10642_sound⟩
def t10643 : Card gx false := ⟨Group138.side10643,Group138.side10643_sound⟩
def t10644 : Card gx false := ⟨Group138.side10644,Group138.side10644_sound⟩
def t10645 : Card gx false := ⟨Group138.side10645,Group138.side10645_sound⟩
def t10646 : Card gx false := ⟨Group138.side10646,Group138.side10646_sound⟩
def t10647 : Card gx false := ⟨Group138.side10647,Group138.side10647_sound⟩
def t10648 : Card gy true := ⟨Group138.side10648,Group138.side10648_sound⟩
def t10649 : Card gy true := ⟨Group138.side10649,Group138.side10649_sound⟩
def t10650 : Card gy true := ⟨Group138.side10650,Group138.side10650_sound⟩
def t10651 : Card gy true := ⟨Group138.side10651,Group138.side10651_sound⟩
def t10652 : Card gx false := ⟨Group138.side10652,Group138.side10652_sound⟩
def t10653 : Card gx false := ⟨Group138.side10653,Group138.side10653_sound⟩
def t10654 : Card gx false := ⟨Group138.side10654,Group138.side10654_sound⟩
def t10655 : Card gx false := ⟨Group138.side10655,Group138.side10655_sound⟩
def t10656 : Card gx false := ⟨Group138.side10656,Group138.side10656_sound⟩
def t10657 : Card gx false := ⟨Group138.side10657,Group138.side10657_sound⟩
def t10658 : Card gx false := ⟨Group138.side10658,Group138.side10658_sound⟩
def t10659 : Card gx false := ⟨Group138.side10659,Group138.side10659_sound⟩
def t10660 : Card gx false := ⟨Group138.side10660,Group138.side10660_sound⟩
def t10661 : Card gx false := ⟨Group138.side10661,Group138.side10661_sound⟩
def t10662 : Card gx false := ⟨Group138.side10662,Group138.side10662_sound⟩
def t10663 : Card gx false := ⟨Group138.side10663,Group138.side10663_sound⟩
def t10664 : Card gx false := ⟨Group138.side10664,Group138.side10664_sound⟩
def t10665 : Card gx false := ⟨Group138.side10665,Group138.side10665_sound⟩
def t10666 : Card gx false := ⟨Group138.side10666,Group138.side10666_sound⟩
def t10667 : Card gy true := ⟨Group138.side10667,Group138.side10667_sound⟩
def t10668 : Card gy true := ⟨Group138.side10668,Group138.side10668_sound⟩
def t10669 : Card gx false := ⟨Group138.side10669,Group138.side10669_sound⟩
def t10670 : Card gy true := ⟨Group138.side10670,Group138.side10670_sound⟩
def t10671 : Card gy true := ⟨Group138.side10671,Group138.side10671_sound⟩
def t10672 : Card gx false := ⟨Group138.side10672,Group138.side10672_sound⟩
def t10673 : Card gx false := ⟨Group138.side10673,Group138.side10673_sound⟩
def t10674 : Card gx false := ⟨Group138.side10674,Group138.side10674_sound⟩
def t10675 : Card gx false := ⟨Group138.side10675,Group138.side10675_sound⟩
def t10676 : Card gx false := ⟨Group138.side10676,Group138.side10676_sound⟩
def t10677 : Card gx false := ⟨Group138.side10677,Group138.side10677_sound⟩
def t10678 : Card gx false := ⟨Group138.side10678,Group138.side10678_sound⟩
def t10679 : Card gx false := ⟨Group138.side10679,Group138.side10679_sound⟩
def t10680 : Card gx false := ⟨Group138.side10680,Group138.side10680_sound⟩
def t10681 : Card gx false := ⟨Group138.side10681,Group138.side10681_sound⟩
def t10682 : Card gx false := ⟨Group138.side10682,Group138.side10682_sound⟩
def t10683 : Card gy true := ⟨Group138.side10683,Group138.side10683_sound⟩
def t10684 : Card gy true := ⟨Group138.side10684,Group138.side10684_sound⟩
def t10685 : Card gx false := ⟨Group138.side10685,Group138.side10685_sound⟩
def t10686 : Card gx false := ⟨Group138.side10686,Group138.side10686_sound⟩
def t10687 : Card gx false := ⟨Group138.side10687,Group138.side10687_sound⟩
def t10688 : Card gx false := ⟨Group138.side10688,Group138.side10688_sound⟩
def t10689 : Card gy true := ⟨Group138.side10689,Group138.side10689_sound⟩
def t10690 : Card gx false := ⟨Group138.side10690,Group138.side10690_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t09975 t09976)
(.stop 95 t09975 t09977))
(.right false 132500000000000000000000000
(.stop 95 t09978 t09976)
(.left false 375000000000000000000000000
(.stop 95 t09979 t09977)
(.stop 95 t09980 t09977))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t09981 t09982)
(.right false 397500000000000000000000000
(.stop 95 t09983 t09984)
(.stop 95 t09983 t09985)))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t09979 t09984)
(.right true 41250000000000000000000000
(.stop 95 t09980 t09987)
(.stop 95 t09980 t09986)))
(.left false 375000000000000000000000000
(.stop 95 t09979 t09985)
(.right true 41250000000000000000000000
(.stop 95 t09980 t09989)
(.stop 95 t09980 t09988))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.stop 95 t09990 t09976)
(.stop 95 t09991 t09976))
(.left false 750000000000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t09990 t09992)
(.stop 95 t09990 t09993))
(.right false 198750000000000000000000000
(.stop 95 t09991 t09992)
(.stop 95 t09991 t09993))))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09990 t09987)
(.stop 95 t09990 t09986))
(.right true 41250000000000000000000000
(.stop 95 t09991 t09987)
(.stop 95 t09991 t09986)))
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t09990 t09989)
(.stop 95 t09990 t09988))
(.right true 41250000000000000000000000
(.stop 95 t09991 t09989)
(.left true 41250000000000000000000000
(.stop 95 t09995 t09988)
(.stop 95 t09994 t09988)))))))

theorem tree11_ok : Route.test 92 359 63389574566711 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t09981 t09996)
(.stop 127 t09983 t09996))
(.left false 125000000000000000000000000
(.stop 127 t09981 t09997)
(.right true 76250000000000000000000000
(.stop 95 t09983 t09998)
(.stop 95 t09983 t09999))))
(.right false 198750000000000000000000000
(.left false 125000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09981 t10000)
(.stop 127 t09981 t10001))
(.right true 76250000000000000000000000
(.stop 95 t09983 t10000)
(.right true 102812500000000000000000000
(.stop 95 t09983 t10002)
(.stop 95 t09983 t10003))))
(.left false 125000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09981 t10004)
(.stop 127 t09981 t10005))
(.right true 76250000000000000000000000
(.stop 95 t09983 t10004)
(.left false 187500000000000000000000000
(.stop 127 t10006 t10005)
(.stop 159 t10007 t10005))))))
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 375000000000000000000000000
(.stop 127 t09979 t09996)
(.stop 127 t09980 t09996))
(.right true 76250000000000000000000000
(.stop 95 t09978 t09998)
(.left false 375000000000000000000000000
(.stop 127 t09979 t09999)
(.stop 127 t09980 t09999))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09978 t10000)
(.left false 375000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t09979 t10002)
(.stop 95 t09979 t10003))
(.right true 102812500000000000000000000
(.stop 95 t09980 t10002)
(.stop 95 t09980 t10003))))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09979 t10004)
(.right true 102812500000000000000000000
(.stop 95 t09979 t10008)
(.stop 127 t09979 t10009)))
(.right true 76250000000000000000000000
(.stop 95 t09980 t10004)
(.right true 102812500000000000000000000
(.stop 95 t09980 t10008)
(.stop 127 t09980 t10009)))))))
(.left false 250000000000000000000000000
(.right false 397500000000000000000000000
(.left false 125000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09981 t10010)
(.stop 127 t09981 t10011))
(.right true 76250000000000000000000000
(.stop 95 t09981 t10012)
(.stop 127 t09981 t10013)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09983 t10010)
(.left false 187500000000000000000000000
(.stop 127 t10006 t10011)
(.right true 102812500000000000000000000
(.stop 95 t10007 t10014)
(.stop 127 t10007 t10015))))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10006 t10012)
(.stop 159 t10006 t10013))
(.right true 76250000000000000000000000
(.stop 95 t10007 t10012)
(.left true 41250000000000000000000000
(.stop 159 t10017 t10013)
(.stop 159 t10016 t10013))))))
(.left false 125000000000000000000000000
(.left false 62500000000000000000000000
(.stop 159 t10018 t10019)
(.right true 76250000000000000000000000
(.stop 95 t10020 t10021)
(.stop 159 t10020 t10022)))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10006 t10021)
(.left true 41250000000000000000000000
(.stop 159 t10024 t10022)
(.stop 191 t10023 t10022)))
(.right true 76250000000000000000000000
(.stop 95 t10007 t10021)
(.left true 41250000000000000000000000
(.stop 191 t10017 t10022)
(.right false 463750000000000000000000000
(.stop 159 t10016 t10025)
(.stop 159 t10016 t10026)))))))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09979 t10010)
(.left true 41250000000000000000000000
(.stop 191 t10028 t10011)
(.right true 102812500000000000000000000
(.stop 95 t10027 t10014)
(.stop 127 t10027 t10015))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10028 t10012)
(.stop 191 t10028 t10013))
(.right true 76250000000000000000000000
(.stop 95 t10027 t10012)
(.right true 102812500000000000000000000
(.stop 95 t10027 t10029)
(.stop 159 t10027 t10030)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09980 t10010)
(.left true 41250000000000000000000000
(.stop 191 t10032 t10011)
(.right true 102812500000000000000000000
(.stop 95 t10031 t10014)
(.stop 127 t10031 t10015))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10032 t10012)
(.stop 191 t10032 t10013))
(.right true 76250000000000000000000000
(.stop 95 t10031 t10012)
(.right true 102812500000000000000000000
(.stop 95 t10031 t10029)
(.stop 159 t10031 t10030))))))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10028 t10021)
(.right false 463750000000000000000000000
(.stop 191 t10028 t10025)
(.stop 191 t10028 t10026)))
(.right true 76250000000000000000000000
(.stop 95 t10027 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10027 t10033)
(.stop 159 t10027 t10034))
(.right true 102812500000000000000000000
(.stop 95 t10027 t10035)
(.stop 159 t10027 t10036)))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10032 t10021)
(.right false 463750000000000000000000000
(.stop 191 t10032 t10025)
(.stop 191 t10032 t10026)))
(.right true 76250000000000000000000000
(.stop 95 t10031 t10021)
(.right true 102812500000000000000000000
(.stop 127 t10031 t10037)
(.right false 463750000000000000000000000
(.stop 159 t10031 t10034)
(.stop 159 t10031 t10036)))))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09990 t10038)
(.stop 127 t09990 t10039))
(.right true 76250000000000000000000000
(.stop 95 t09990 t09998)
(.right true 102812500000000000000000000
(.stop 95 t09990 t10040)
(.stop 95 t09990 t10041))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09991 t10038)
(.stop 95 t09991 t10039))
(.right true 76250000000000000000000000
(.stop 95 t09991 t09998)
(.stop 159 t09991 t09999))))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09990 t10000)
(.right true 102812500000000000000000000
(.stop 95 t09990 t10002)
(.stop 127 t09990 t10003)))
(.right true 76250000000000000000000000
(.stop 95 t09991 t10000)
(.right true 102812500000000000000000000
(.stop 95 t09991 t10002)
(.stop 127 t09991 t10003))))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09990 t10004)
(.right true 102812500000000000000000000
(.stop 127 t09990 t10008)
(.left true 41250000000000000000000000
(.stop 127 t10043 t10009)
(.stop 159 t10042 t10009))))
(.right true 76250000000000000000000000
(.stop 95 t09991 t10004)
(.right true 102812500000000000000000000
(.stop 127 t09991 t10008)
(.left true 41250000000000000000000000
(.stop 127 t09995 t10009)
(.stop 159 t09994 t10009)))))))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09990 t10010)
(.left true 41250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10043 t10014)
(.stop 159 t10043 t10015))
(.right true 102812500000000000000000000
(.stop 127 t10042 t10014)
(.stop 191 t10042 t10015))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10043 t10012)
(.left true 24062500000000000000000000
(.stop 159 t10045 t10013)
(.stop 255 t10044 t10013)))
(.right true 76250000000000000000000000
(.stop 95 t10042 t10012)
(.right true 102812500000000000000000000
(.stop 127 t10042 t10029)
(.stop 255 t10042 t10030)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09991 t10010)
(.left true 41250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t09995 t10014)
(.stop 159 t09995 t10015))
(.right true 102812500000000000000000000
(.stop 127 t09994 t10014)
(.stop 191 t09994 t10015))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t09995 t10012)
(.left true 24062500000000000000000000
(.stop 159 t10047 t10013)
(.stop 191 t10046 t10013)))
(.right true 76250000000000000000000000
(.stop 95 t09994 t10012)
(.right true 102812500000000000000000000
(.stop 127 t09994 t10029)
(.stop 191 t09994 t10030))))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10043 t10021)
(.left true 24062500000000000000000000
(.stop 191 t10045 t10022)
(.right false 463750000000000000000000000
(.stop 191 t10044 t10025)
(.stop 191 t10044 t10026))))
(.right true 76250000000000000000000000
(.stop 127 t10042 t10021)
(.right true 102812500000000000000000000
(.stop 127 t10042 t10037)
(.right false 463750000000000000000000000
(.stop 255 t10042 t10034)
(.stop 255 t10042 t10036)))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t09995 t10021)
(.left true 24062500000000000000000000
(.stop 191 t10047 t10022)
(.right false 463750000000000000000000000
(.stop 191 t10046 t10025)
(.stop 191 t10046 t10026))))
(.right true 76250000000000000000000000
(.stop 127 t09994 t10021)
(.right true 102812500000000000000000000
(.stop 127 t09994 t10037)
(.right false 463750000000000000000000000
(.stop 255 t09994 t10034)
(.stop 191 t09994 t10036)))))))))

theorem tree10_ok : Route.test 92 359 63389574566711 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10048 t09976)
(.stop 95 t10048 t09977))
(.left true 228847656250000000000000000
(.stop 95 t10049 t10050)
(.left false 62500000000000000000000000
(.stop 95 t10051 t10050)
(.stop 95 t10052 t10050))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10053 t09976)
(.left false 187500000000000000000000000
(.stop 95 t10054 t09977)
(.stop 95 t10055 t09977)))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10056 t09976)
(.left false 187500000000000000000000000
(.stop 95 t10057 t09977)
(.stop 95 t10058 t09977)))
(.left false 187500000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10059 t09976)
(.stop 95 t10059 t09977))
(.right false 132500000000000000000000000
(.stop 95 t10060 t09976)
(.left true 291625976562500000000000000
(.stop 95 t10061 t09977)
(.stop 95 t10062 t09977)))))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10048 t09984)
(.stop 127 t10048 t09985))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10049 t09984)
(.stop 95 t10049 t09985))
(.right false 397500000000000000000000000
(.stop 127 t10063 t09984)
(.left false 62500000000000000000000000
(.stop 95 t10051 t09985)
(.stop 95 t10052 t09985)))))
(.left true 132265625000000000000000000
(.left false 187500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10054 t09984)
(.stop 127 t10054 t09985))
(.right false 397500000000000000000000000
(.stop 127 t10055 t09984)
(.right true 41250000000000000000000000
(.stop 95 t10055 t09989)
(.stop 127 t10055 t09988))))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t10057 t09984)
(.stop 95 t10057 t09985))
(.right false 397500000000000000000000000
(.stop 95 t10058 t09984)
(.stop 127 t10058 t09985)))
(.left false 187500000000000000000000000
(.right false 397500000000000000000000000
(.stop 127 t10059 t09984)
(.stop 127 t10059 t09985))
(.right false 397500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10061 t09984)
(.stop 95 t10062 t09984))
(.left true 291625976562500000000000000
(.stop 95 t10061 t09985)
(.stop 95 t10062 t09985))))))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 95 t10064 t10050)
(.left false 62500000000000000000000000
(.stop 95 t10065 t09982)
(.stop 127 t10066 t09982)))
(.right false 265000000000000000000000000
(.stop 63 t10067 t10050)
(.left false 62500000000000000000000000
(.stop 63 t10068 t09982)
(.stop 63 t10069 t09982))))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t10070 t10050)
(.left true 446157226562500000000000000
(.stop 95 t10071 t10050)
(.stop 95 t10072 t10050)))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t10073 t09984)
(.stop 95 t10073 t09985))
(.stop 95 t10074 t09982))
(.left true 446157226562500000000000000
(.right false 397500000000000000000000000
(.stop 95 t10071 t09984)
(.stop 95 t10071 t09985))
(.right false 397500000000000000000000000
(.stop 95 t10072 t09984)
(.stop 95 t10072 t09985)))))
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t10075 t10050)
(.stop 95 t10076 t10050))
(.left false 187500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t10077 t09982)
(.stop 63 t10078 t09982))
(.left true 639321289062500000000000000
(.stop 95 t10079 t09982)
(.stop 63 t10080 t09982))))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 63 t10081 t10082)
(.stop 47 t10083 t10082))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t10084 t10050)
(.stop 63 t10084 t09982))
(.stop 47 t10085 t10082)))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10086 t09976)
(.right false 198750000000000000000000000
(.stop 95 t10086 t09992)
(.stop 127 t10086 t09993)))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 127 t10087 t09976)
(.left false 312500000000000000000000000
(.stop 127 t10088 t09977)
(.right false 198750000000000000000000000
(.stop 95 t10089 t09992)
(.stop 95 t10089 t09993))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.stop 127 t10090 t09976)
(.left true 291625976562500000000000000
(.stop 95 t10091 t09977)
(.stop 95 t10092 t09977)))
(.right false 132500000000000000000000000
(.stop 191 t10093 t09976)
(.left true 291625976562500000000000000
(.stop 95 t10094 t09977)
(.stop 127 t10095 t09977))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10086 t09987)
(.left false 312500000000000000000000000
(.stop 127 t10096 t09986)
(.stop 127 t10097 t09986)))
(.right true 41250000000000000000000000
(.stop 127 t10086 t09989)
(.left false 312500000000000000000000000
(.stop 127 t10096 t09988)
(.stop 127 t10097 t09988))))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t10088 t09984)
(.right true 41250000000000000000000000
(.stop 127 t10089 t09987)
(.stop 127 t10089 t09986)))
(.left false 312500000000000000000000000
(.left true 175727539062500000000000000
(.stop 95 t10098 t09985)
(.stop 95 t10099 t09985))
(.right true 41250000000000000000000000
(.stop 127 t10089 t09989)
(.stop 127 t10089 t09988))))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10091 t09984)
(.stop 95 t10092 t09984))
(.left true 291625976562500000000000000
(.stop 95 t10091 t09985)
(.stop 127 t10092 t09985)))
(.right false 397500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10094 t09984)
(.stop 127 t10095 t09984))
(.left true 291625976562500000000000000
(.stop 127 t10094 t09985)
(.stop 159 t10095 t09985)))))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10100 t09976)
(.right false 198750000000000000000000000
(.stop 95 t10100 t09992)
(.stop 95 t10100 t09993)))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 127 t10101 t09976)
(.right false 198750000000000000000000000
(.stop 127 t10101 t09992)
(.right true 41250000000000000000000000
(.stop 127 t10101 t10103)
(.stop 127 t10101 t10102))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10104 t09976)
(.stop 95 t10105 t09976))
(.left true 291625976562500000000000000
(.stop 95 t10106 t09976)
(.stop 127 t10107 t09976)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10104 t09977)
(.right false 198750000000000000000000000
(.stop 95 t10105 t09992)
(.stop 127 t10105 t09993)))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10106 t09992)
(.stop 127 t10107 t09992))
(.left true 291625976562500000000000000
(.stop 95 t10106 t09993)
(.stop 127 t10107 t09993)))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t10100 t09987)
(.stop 127 t10100 t09986))
(.right true 41250000000000000000000000
(.stop 127 t10100 t09989)
(.stop 127 t10100 t09988)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10101 t09987)
(.left true 175727539062500000000000000
(.stop 95 t10108 t09986)
(.stop 127 t10109 t09986)))
(.right true 41250000000000000000000000
(.stop 159 t10101 t09989)
(.left true 175727539062500000000000000
(.stop 127 t10108 t09988)
(.stop 127 t10109 t09988))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10104 t09984)
(.right true 41250000000000000000000000
(.stop 127 t10105 t09987)
(.stop 159 t10105 t09986)))
(.left true 291625976562500000000000000
(.stop 127 t10106 t09984)
(.right true 41250000000000000000000000
(.stop 127 t10107 t09987)
(.stop 159 t10107 t09986))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10104 t09985)
(.right true 41250000000000000000000000
(.stop 127 t10105 t09989)
(.stop 159 t10105 t09988)))
(.left true 291625976562500000000000000
(.stop 127 t10106 t09985)
(.right true 41250000000000000000000000
(.stop 127 t10107 t09989)
(.stop 159 t10107 t09988)))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t10110 t09976)
(.stop 95 t10110 t09977))
(.stop 95 t10111 t10050))
(.left true 446157226562500000000000000
(.right false 132500000000000000000000000
(.stop 95 t10112 t09976)
(.right false 198750000000000000000000000
(.stop 95 t10112 t09992)
(.stop 127 t10112 t09993)))
(.right false 132500000000000000000000000
(.stop 95 t10113 t09976)
(.stop 127 t10113 t09977))))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t10110 t09984)
(.stop 95 t10111 t09984))
(.left true 446157226562500000000000000
(.left false 281250000000000000000000000
(.stop 95 t10114 t09985)
(.stop 127 t10115 t09985))
(.stop 127 t10111 t09985)))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.left true 403902587890625000000000000
(.stop 127 t10116 t09984)
(.stop 127 t10117 t09984))
(.left true 490826416015625000000000000
(.stop 159 t10118 t09984)
(.stop 127 t10119 t09984)))
(.left true 446157226562500000000000000
(.left true 403902587890625000000000000
(.stop 127 t10116 t09985)
(.stop 191 t10117 t09985))
(.left true 490826416015625000000000000
(.left false 343750000000000000000000000
(.stop 95 t10120 t09985)
(.stop 127 t10121 t09985))
(.left false 343750000000000000000000000
(.stop 95 t10122 t09985)
(.stop 127 t10123 t09985)))))))
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10124 t10050)
(.stop 63 t10125 t10050))
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t10126 t09976)
(.stop 95 t10126 t09977))
(.stop 63 t10127 t10050)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t10124 t09984)
(.stop 95 t10124 t09985))
(.stop 63 t10125 t09982))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 159 t10126 t09984)
(.left true 587408447265625000000000000
(.stop 127 t10128 t09985)
(.stop 95 t10129 t09985)))
(.right false 397500000000000000000000000
(.stop 63 t10127 t09984)
(.stop 95 t10127 t09985))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t10130 t09976)
(.stop 127 t10131 t09976))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 127 t10130 t09992)
(.left true 403902587890625000000000000
(.stop 95 t10132 t09993)
(.stop 127 t10133 t09993)))
(.right false 198750000000000000000000000
(.stop 127 t10131 t09992)
(.left true 490826416015625000000000000
(.stop 127 t10134 t09993)
(.stop 127 t10135 t09993)))))
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.stop 191 t10136 t09976)
(.left true 490826416015625000000000000
(.stop 127 t10137 t09976)
(.stop 127 t10138 t09976)))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 255 t10136 t09992)
(.right true 41250000000000000000000000
(.stop 159 t10136 t10103)
(.stop 191 t10136 t10102)))
(.right false 198750000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t10137 t09992)
(.stop 127 t10138 t09992))
(.left true 490826416015625000000000000
(.stop 255 t10137 t09993)
(.stop 255 t10138 t09993))))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t10139 t09976)
(.left true 587408447265625000000000000
(.stop 127 t10140 t09977)
(.stop 95 t10141 t09977)))
(.stop 95 t10142 t10050))
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.left true 587408447265625000000000000
(.stop 95 t10143 t09976)
(.stop 95 t10144 t09976))
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t10143 t09992)
(.stop 95 t10144 t09992))
(.left true 587408447265625000000000000
(.stop 159 t10143 t09993)
(.stop 127 t10144 t09993))))
(.right false 132500000000000000000000000
(.stop 95 t10145 t09976)
(.stop 95 t10145 t09977)))))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10132 t09987)
(.stop 127 t10133 t09987))
(.left true 403902587890625000000000000
(.stop 127 t10132 t09986)
(.stop 159 t10133 t09986)))
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.stop 159 t10146 t09984)
(.right true 41250000000000000000000000
(.stop 127 t10147 t09987)
(.stop 159 t10147 t09986)))
(.left false 406250000000000000000000000
(.stop 127 t10148 t09984)
(.stop 191 t10149 t09984))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10132 t09989)
(.stop 127 t10133 t09989))
(.left true 403902587890625000000000000
(.stop 127 t10132 t09988)
(.stop 191 t10133 t09988)))
(.left true 490826416015625000000000000
(.right true 41250000000000000000000000
(.stop 159 t10134 t09989)
(.left false 406250000000000000000000000
(.stop 159 t10146 t09988)
(.stop 159 t10147 t09988)))
(.left false 406250000000000000000000000
(.stop 159 t10148 t09985)
(.right true 41250000000000000000000000
(.stop 127 t10149 t09989)
(.stop 159 t10149 t09988))))))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10150 t09987)
(.stop 159 t10151 t09987))
(.left true 403902587890625000000000000
(.stop 159 t10150 t09986)
(.right false 331250000000000000000000000
(.stop 159 t10151 t10152)
(.stop 159 t10151 t10153))))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 319 t10137 t09987)
(.left false 468750000000000000000000000
(.stop 127 t10154 t09987)
(.stop 159 t10155 t09987)))
(.left true 490826416015625000000000000
(.right false 331250000000000000000000000
(.stop 191 t10137 t10152)
(.stop 255 t10137 t10153))
(.left false 468750000000000000000000000
(.stop 191 t10154 t09986)
(.right false 331250000000000000000000000
(.stop 159 t10155 t10152)
(.stop 159 t10155 t10153))))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10150 t09989)
(.stop 159 t10151 t09989))
(.left true 403902587890625000000000000
(.stop 159 t10150 t09988)
(.left false 468750000000000000000000000
(.stop 159 t10156 t09988)
(.stop 191 t10157 t09988))))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 127 t10158 t09989)
(.stop 159 t10159 t09989))
(.left false 468750000000000000000000000
(.stop 127 t10154 t09989)
(.stop 159 t10155 t09989)))
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 255 t10158 t09988)
(.stop 319 t10159 t09988))
(.left false 468750000000000000000000000
(.stop 255 t10154 t09988)
(.right false 463750000000000000000000000
(.stop 191 t10155 t10160)
(.stop 191 t10155 t10161))))))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.left true 587408447265625000000000000
(.left false 406250000000000000000000000
(.stop 95 t10162 t09984)
(.stop 127 t10163 t09984))
(.stop 127 t10141 t09984))
(.left true 587408447265625000000000000
(.left false 406250000000000000000000000
(.stop 127 t10162 t09985)
(.right true 41250000000000000000000000
(.stop 95 t10163 t09989)
(.stop 159 t10163 t09988)))
(.stop 191 t10141 t09985)))
(.right false 397500000000000000000000000
(.stop 95 t10142 t09984)
(.stop 95 t10142 t09985)))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.left true 587408447265625000000000000
(.left false 468750000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10164 t09987)
(.stop 159 t10164 t09986))
(.right true 41250000000000000000000000
(.stop 127 t10165 t09987)
(.stop 191 t10165 t09986)))
(.left false 468750000000000000000000000
(.stop 127 t10166 t09984)
(.stop 159 t10167 t09984)))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t10164 t09989)
(.stop 127 t10165 t09989))
(.left false 468750000000000000000000000
(.stop 191 t10164 t09988)
(.stop 319 t10165 t09988)))
(.left false 468750000000000000000000000
(.stop 159 t10166 t09985)
(.right true 41250000000000000000000000
(.stop 127 t10167 t09989)
(.stop 159 t10167 t09988)))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t10168 t09984)
(.stop 95 t10169 t09984))
(.left true 693648681640625000000000000
(.stop 127 t10168 t09985)
(.stop 95 t10169 t09985))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t10170 t10050)
(.stop 63 t10171 t10050))
(.left false 312500000000000000000000000
(.stop 63 t10170 t09982)
(.stop 63 t10171 t09982)))
(.stop 47 t10172 t10082))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t10173 t10050)
(.stop 95 t10174 t10050))
(.left false 437500000000000000000000000
(.stop 127 t10173 t09982)
(.left true 871118164062500000000000000
(.stop 95 t10175 t09982)
(.stop 47 t10176 t09982))))
(.stop 47 t10177 t10082))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t10178 t10082)
(.stop 31 t10179 t10082))
(.stop 23 t10180 t10082))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t10181 t10082)
(.stop 47 t10182 t10082))
(.stop 31 t10183 t10082)))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t10184 t10082)
(.stop 15 t10185 t10082))
(.left true 3841015625000000000000000000
(.stop 23 t10186 t10082)
(.stop 15 t10187 t10082)))))
(.left false 750000000000000000000000000
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t10188 t09976)
(.right false 198750000000000000000000000
(.stop 127 t10188 t09992)
(.left false 625000000000000000000000000
(.stop 95 t10189 t09993)
(.stop 95 t10190 t09993))))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10191 t09976)
(.left true 291625976562500000000000000
(.stop 127 t10192 t09976)
(.left false 562500000000000000000000000
(.stop 127 t10193 t09976)
(.stop 127 t10194 t09976))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 127 t10191 t09992)
(.stop 127 t10191 t09993))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10192 t09992)
(.left false 562500000000000000000000000
(.stop 127 t10193 t09992)
(.stop 127 t10194 t09992)))
(.left true 291625976562500000000000000
(.stop 127 t10192 t09993)
(.left false 562500000000000000000000000
(.stop 127 t10193 t09993)
(.stop 127 t10194 t09993))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10195 t09976)
(.right false 66250000000000000000000000
(.stop 159 t10196 t10197)
(.left true 291625976562500000000000000
(.stop 95 t10198 t10199)
(.stop 127 t10200 t10199))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 127 t10195 t09992)
(.stop 127 t10195 t09993))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t09992)
(.right true 41250000000000000000000000
(.stop 127 t10200 t10202)
(.stop 159 t10200 t10201)))
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t10103)
(.stop 159 t10200 t10103))
(.left true 291625976562500000000000000
(.stop 127 t10198 t10102)
(.stop 159 t10200 t10102))))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10188 t09987)
(.left false 625000000000000000000000000
(.stop 127 t10189 t09986)
(.stop 127 t10190 t09986)))
(.right true 41250000000000000000000000
(.stop 127 t10188 t09989)
(.left false 625000000000000000000000000
(.stop 127 t10189 t09988)
(.stop 127 t10190 t09988))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10191 t09987)
(.left true 175727539062500000000000000
(.stop 95 t10203 t09986)
(.stop 127 t10204 t09986)))
(.right true 41250000000000000000000000
(.stop 127 t10191 t09989)
(.left true 175727539062500000000000000
(.stop 127 t10203 t09988)
(.stop 127 t10204 t09988))))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10192 t09987)
(.left false 562500000000000000000000000
(.stop 127 t10193 t09987)
(.stop 127 t10194 t09987)))
(.left true 291625976562500000000000000
(.stop 159 t10192 t09986)
(.left false 562500000000000000000000000
(.stop 191 t10193 t09986)
(.stop 191 t10194 t09986))))
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10192 t09989)
(.left false 562500000000000000000000000
(.stop 127 t10193 t09989)
(.stop 159 t10194 t09989)))
(.left true 291625976562500000000000000
(.stop 159 t10192 t09988)
(.left false 562500000000000000000000000
(.stop 191 t10193 t09988)
(.stop 191 t10194 t09988))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10195 t09987)
(.stop 127 t10195 t09986))
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t09987)
(.stop 319 t10200 t09987))
(.left true 291625976562500000000000000
(.stop 159 t10198 t09986)
(.left false 687500000000000000000000000
(.stop 159 t10205 t09986)
(.stop 159 t10206 t09986)))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10195 t09989)
(.stop 127 t10195 t09988))
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t09989)
(.stop 255 t10200 t09989))
(.left true 291625976562500000000000000
(.stop 159 t10198 t09988)
(.left false 687500000000000000000000000
(.stop 159 t10205 t09988)
(.stop 159 t10206 t09988)))))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 127 t10207 t10197)
(.stop 127 t10207 t10199))
(.right false 66250000000000000000000000
(.stop 127 t10208 t10197)
(.left true 490826416015625000000000000
(.stop 127 t10209 t10199)
(.stop 127 t10210 t10199))))
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 127 t10211 t10197)
(.stop 159 t10211 t10199))
(.right false 66250000000000000000000000
(.stop 159 t10212 t10197)
(.left true 490826416015625000000000000
(.stop 127 t10213 t10199)
(.stop 159 t10214 t10199)))))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10207 t10202)
(.stop 159 t10207 t10201))
(.right true 41250000000000000000000000
(.stop 159 t10211 t10202)
(.stop 191 t10211 t10201)))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10207 t10103)
(.stop 255 t10207 t10102))
(.right true 41250000000000000000000000
(.stop 159 t10211 t10103)
(.stop 255 t10211 t10102))))
(.left false 562500000000000000000000000
(.right false 198750000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10209 t09992)
(.stop 255 t10210 t09992))
(.left true 490826416015625000000000000
(.right true 41250000000000000000000000
(.stop 159 t10209 t10103)
(.stop 191 t10209 t10102))
(.right true 41250000000000000000000000
(.stop 159 t10210 t10103)
(.stop 191 t10210 t10102))))
(.right false 198750000000000000000000000
(.left true 490826416015625000000000000
(.right true 41250000000000000000000000
(.stop 159 t10213 t10202)
(.stop 159 t10213 t10201))
(.right true 41250000000000000000000000
(.stop 159 t10214 t10202)
(.stop 191 t10214 t10201)))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10213 t10103)
(.stop 191 t10214 t10103))
(.left true 490826416015625000000000000
(.stop 191 t10213 t10102)
(.stop 255 t10214 t10102)))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t10215 t09976)
(.stop 127 t10216 t09976))
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t10215 t09992)
(.stop 127 t10216 t09992))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 127 t10217 t09993)
(.stop 159 t10218 t09993))
(.stop 159 t10216 t09993))))
(.right false 132500000000000000000000000
(.stop 95 t10219 t09976)
(.left true 693648681640625000000000000
(.stop 127 t10220 t09977)
(.stop 95 t10221 t09977))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t10222 t10197)
(.left true 587408447265625000000000000
(.stop 127 t10223 t10199)
(.stop 127 t10224 t10199)))
(.stop 127 t10225 t09976))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 127 t10226 t09992)
(.stop 159 t10227 t09992))
(.stop 159 t10224 t09992))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.stop 159 t10223 t10103)
(.stop 255 t10223 t10102))
(.left false 593750000000000000000000000
(.stop 127 t10228 t09993)
(.stop 159 t10229 t09993))))
(.right false 198750000000000000000000000
(.stop 159 t10225 t09992)
(.left true 693648681640625000000000000
(.stop 127 t10230 t09993)
(.stop 95 t10231 t09993)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10207 t10235)
(.stop 255 t10207 t10234))
(.right false 331250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10232 t10152)
(.stop 159 t10233 t10152))
(.left true 403902587890625000000000000
(.stop 159 t10232 t10153)
(.stop 191 t10233 t10153))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10211 t10235)
(.stop 255 t10211 t10234))
(.right false 331250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10236 t10152)
(.stop 159 t10237 t10152))
(.left true 403902587890625000000000000
(.stop 159 t10236 t10153)
(.stop 191 t10237 t10153)))))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.right true 24062500000000000000000000
(.stop 127 t10209 t10235)
(.stop 191 t10209 t10234))
(.left false 531250000000000000000000000
(.stop 159 t10240 t09987)
(.stop 191 t10241 t09987)))
(.left true 490826416015625000000000000
(.right false 331250000000000000000000000
(.stop 255 t10209 t10152)
(.left false 531250000000000000000000000
(.stop 159 t10238 t10153)
(.stop 191 t10239 t10153)))
(.right false 331250000000000000000000000
(.stop 255 t10210 t10152)
(.left false 531250000000000000000000000
(.stop 191 t10240 t10153)
(.stop 191 t10241 t10153)))))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.right true 24062500000000000000000000
(.stop 159 t10213 t10235)
(.stop 191 t10213 t10234))
(.right true 24062500000000000000000000
(.stop 159 t10214 t10235)
(.left false 593750000000000000000000000
(.stop 159 t10242 t10234)
(.stop 191 t10243 t10234))))
(.left true 490826416015625000000000000
(.right false 331250000000000000000000000
(.stop 255 t10213 t10152)
(.stop 319 t10213 t10153))
(.right false 331250000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t10242 t10152)
(.stop 191 t10243 t10152))
(.left false 593750000000000000000000000
(.stop 191 t10242 t10153)
(.stop 191 t10243 t10153)))))))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10207 t10247)
(.stop 255 t10207 t10246))
(.left true 403902587890625000000000000
(.stop 191 t10232 t09988)
(.left false 531250000000000000000000000
(.stop 191 t10244 t09988)
(.stop 191 t10245 t09988))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10211 t10247)
(.stop 191 t10211 t10246))
(.left true 403902587890625000000000000
(.stop 159 t10236 t09988)
(.stop 255 t10237 t09988))))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.right true 24062500000000000000000000
(.stop 127 t10209 t10247)
(.stop 191 t10209 t10246))
(.left false 531250000000000000000000000
(.stop 191 t10240 t09989)
(.stop 255 t10241 t09989)))
(.left true 490826416015625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10238 t10160)
(.stop 191 t10238 t10161))
(.right false 463750000000000000000000000
(.stop 191 t10239 t10160)
(.stop 255 t10239 t10161)))
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10240 t10160)
(.stop 255 t10240 t10161))
(.right false 463750000000000000000000000
(.stop 255 t10241 t10160)
(.stop 255 t10241 t10161)))))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.right true 24062500000000000000000000
(.stop 159 t10213 t10247)
(.stop 191 t10213 t10246))
(.right true 24062500000000000000000000
(.stop 159 t10214 t10247)
(.left false 593750000000000000000000000
(.stop 159 t10242 t10246)
(.stop 159 t10243 t10246))))
(.left true 490826416015625000000000000
(.left false 593750000000000000000000000
(.stop 319 t10248 t09988)
(.stop 255 t10249 t09988))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10242 t10160)
(.stop 255 t10242 t10161))
(.right false 463750000000000000000000000
(.stop 255 t10243 t10160)
(.stop 255 t10243 t10161))))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t10217 t09987)
(.stop 159 t10218 t09987))
(.left false 531250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t10217 t10152)
(.stop 159 t10217 t10153))
(.right false 331250000000000000000000000
(.stop 159 t10218 t10152)
(.stop 159 t10218 t10153))))
(.right true 41250000000000000000000000
(.stop 191 t10216 t09987)
(.left false 531250000000000000000000000
(.stop 159 t10250 t09986)
(.stop 191 t10251 t09986))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t10217 t09989)
(.stop 159 t10218 t09989))
(.left false 531250000000000000000000000
(.stop 127 t10250 t09989)
(.stop 159 t10251 t09989)))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10217 t10160)
(.stop 191 t10217 t10161))
(.right false 463750000000000000000000000
(.stop 191 t10218 t10160)
(.stop 255 t10218 t10161)))
(.left false 531250000000000000000000000
(.stop 191 t10250 t09988)
(.stop 191 t10251 t09988)))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t10220 t09984)
(.stop 95 t10221 t09984))
(.left true 693648681640625000000000000
(.left false 531250000000000000000000000
(.stop 127 t10252 t09985)
(.stop 159 t10253 t09985))
(.stop 95 t10221 t09985))))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 191 t10226 t09987)
(.stop 191 t10227 t09987))
(.left false 593750000000000000000000000
(.stop 159 t10228 t09987)
(.stop 159 t10229 t09987)))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t10226 t10152)
(.stop 159 t10227 t10152))
(.left false 593750000000000000000000000
(.stop 191 t10226 t10153)
(.stop 191 t10227 t10153)))
(.left false 593750000000000000000000000
(.stop 255 t10228 t09986)
(.stop 319 t10229 t09986))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 191 t10226 t09989)
(.stop 191 t10227 t09989))
(.left false 593750000000000000000000000
(.stop 159 t10228 t09989)
(.stop 159 t10229 t09989)))
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10226 t10160)
(.stop 255 t10226 t10161))
(.right false 463750000000000000000000000
(.stop 191 t10227 t10160)
(.stop 255 t10227 t10161)))
(.left false 593750000000000000000000000
(.stop 255 t10228 t09988)
(.stop 255 t10229 t09988)))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 127 t10230 t09987)
(.stop 159 t10230 t09986))
(.stop 95 t10231 t09984))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 127 t10230 t09989)
(.stop 191 t10230 t09988))
(.stop 127 t10231 t09985)))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t10254 t10197)
(.stop 127 t10254 t10199))
(.stop 191 t10255 t09976))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.stop 159 t10256 t10197)
(.left true 490826416015625000000000000
(.stop 127 t10257 t10199)
(.stop 159 t10258 t10199)))
(.right false 66250000000000000000000000
(.stop 159 t10259 t10197)
(.left true 490826416015625000000000000
(.stop 127 t10260 t10199)
(.stop 159 t10261 t10199)))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10254 t10202)
(.stop 159 t10254 t10201))
(.stop 255 t10255 t09992))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t10257 t10202)
(.stop 159 t10258 t10202))
(.left true 490826416015625000000000000
(.stop 159 t10257 t10201)
(.stop 191 t10258 t10201)))
(.right true 41250000000000000000000000
(.stop 255 t10259 t10202)
(.left true 490826416015625000000000000
(.stop 159 t10260 t10201)
(.stop 159 t10261 t10201)))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10254 t10103)
(.stop 191 t10254 t10102))
(.right true 41250000000000000000000000
(.stop 159 t10255 t10103)
(.stop 159 t10255 t10102)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10257 t10103)
(.stop 191 t10258 t10103))
(.left true 490826416015625000000000000
(.stop 191 t10257 t10102)
(.stop 255 t10258 t10102)))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10260 t10103)
(.stop 159 t10261 t10103))
(.left true 490826416015625000000000000
(.stop 159 t10260 t10102)
(.stop 191 t10261 t10102)))))))
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 159 t10262 t10197)
(.left true 587408447265625000000000000
(.stop 159 t10263 t10199)
(.stop 127 t10264 t10199)))
(.left true 693648681640625000000000000
(.stop 127 t10265 t09976)
(.stop 95 t10266 t09976)))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t10267 t10197)
(.stop 255 t10267 t10199))
(.right false 66250000000000000000000000
(.stop 127 t10268 t10197)
(.stop 159 t10268 t10199))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.stop 159 t10263 t10202)
(.stop 159 t10263 t10201))
(.stop 319 t10264 t09992))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t10263 t10103)
(.stop 159 t10264 t10103))
(.left true 587408447265625000000000000
(.stop 191 t10263 t10102)
(.stop 191 t10264 t10102))))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t10267 t10202)
(.stop 255 t10267 t10201))
(.right true 41250000000000000000000000
(.stop 255 t10267 t10103)
(.left true 587408447265625000000000000
(.stop 191 t10269 t10102)
(.stop 191 t10270 t10102)))))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t10265 t09992)
(.stop 95 t10266 t09992))
(.left true 693648681640625000000000000
(.stop 159 t10265 t09993)
(.stop 95 t10266 t09993)))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t10271 t09992)
(.stop 95 t10272 t09992))
(.left true 693648681640625000000000000
(.stop 159 t10271 t09993)
(.stop 127 t10272 t09993)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10254 t10235)
(.stop 191 t10254 t10234))
(.stop 255 t10255 t09987))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t10254 t10152)
(.stop 255 t10254 t10153))
(.right false 331250000000000000000000000
(.stop 191 t10255 t10152)
(.stop 191 t10255 t10153))))
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.right true 24062500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t10257 t10235)
(.stop 159 t10258 t10235))
(.left true 490826416015625000000000000
(.stop 191 t10257 t10234)
(.stop 255 t10258 t10234)))
(.right true 24062500000000000000000000
(.stop 191 t10259 t10235)
(.left true 490826416015625000000000000
(.stop 159 t10260 t10234)
(.stop 191 t10261 t10234))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10257 t10152)
(.stop 319 t10258 t10152))
(.left true 490826416015625000000000000
(.stop 255 t10257 t10153)
(.left false 656250000000000000000000000
(.stop 191 t10273 t10153)
(.stop 191 t10274 t10153))))
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10260 t10152)
(.stop 255 t10261 t10152))
(.left true 490826416015625000000000000
(.stop 191 t10260 t10153)
(.stop 255 t10261 t10153))))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.stop 319 t10254 t09989)
(.stop 255 t10255 t09989))
(.left false 687500000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10275 t09988)
(.stop 255 t10276 t09988))
(.left true 403902587890625000000000000
(.stop 159 t10277 t09988)
(.stop 191 t10278 t09988))))
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.right true 24062500000000000000000000
(.stop 255 t10256 t10247)
(.left true 490826416015625000000000000
(.stop 191 t10257 t10246)
(.stop 255 t10258 t10246)))
(.right true 24062500000000000000000000
(.stop 159 t10259 t10247)
(.stop 319 t10259 t10246)))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 255 t10279 t09988)
(.stop 255 t10280 t09988))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10273 t10160)
(.stop 255 t10273 t10161))
(.stop 255 t10274 t09988)))
(.left true 490826416015625000000000000
(.stop 255 t10260 t09988)
(.left false 718750000000000000000000000
(.stop 255 t10281 t09988)
(.stop 255 t10282 t09988)))))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 159 t10263 t10235)
(.stop 255 t10263 t10234))
(.left false 656250000000000000000000000
(.stop 159 t10285 t09987)
(.stop 159 t10286 t09987)))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.stop 255 t10263 t10152)
(.left false 656250000000000000000000000
(.stop 191 t10283 t10153)
(.stop 191 t10284 t10153)))
(.right false 331250000000000000000000000
(.stop 255 t10264 t10152)
(.stop 319 t10264 t10153))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 159 t10269 t10235)
(.stop 191 t10269 t10234))
(.right true 24062500000000000000000000
(.stop 127 t10270 t10235)
(.stop 191 t10270 t10234)))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.stop 255 t10269 t10152)
(.stop 255 t10269 t10153))
(.right false 331250000000000000000000000
(.stop 191 t10270 t10152)
(.stop 255 t10270 t10153)))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10265 t09987)
(.stop 95 t10266 t09987))
(.left true 693648681640625000000000000
(.stop 319 t10265 t09986)
(.stop 127 t10266 t09986)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10271 t09987)
(.stop 127 t10272 t09987))
(.left true 693648681640625000000000000
(.stop 255 t10271 t09986)
(.stop 127 t10272 t09986)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 159 t10263 t10247)
(.stop 255 t10263 t10246))
(.left false 656250000000000000000000000
(.stop 159 t10285 t09989)
(.stop 159 t10286 t09989)))
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10283 t10160)
(.stop 191 t10283 t10161))
(.stop 255 t10284 t09988))
(.left false 656250000000000000000000000
(.stop 255 t10285 t09988)
(.stop 191 t10286 t09988))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 159 t10269 t10247)
(.stop 191 t10269 t10246))
(.stop 255 t10270 t09989))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 255 t10287 t09988)
(.stop 255 t10288 t09988))
(.left false 718750000000000000000000000
(.stop 191 t10289 t09988)
(.stop 191 t10290 t09988)))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10265 t09989)
(.stop 127 t10266 t09989))
(.left true 693648681640625000000000000
(.stop 255 t10265 t09988)
(.stop 127 t10266 t09988)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10271 t09989)
(.stop 127 t10272 t09989))
(.left true 693648681640625000000000000
(.stop 255 t10271 t09988)
(.stop 159 t10272 t09988)))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10291 t10050)
(.stop 47 t10292 t10050))
(.left true 871118164062500000000000000
(.stop 95 t10293 t10050)
(.stop 47 t10294 t10050)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10291 t09982)
(.stop 47 t10292 t09982))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t10293 t09984)
(.stop 95 t10293 t09985))
(.stop 63 t10294 t09982))))
(.stop 63 t10295 t10082))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t10296 t10050)
(.stop 63 t10297 t10050))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t10298 t09976)
(.stop 95 t10298 t09977))
(.stop 63 t10299 t10050)))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t10296 t09984)
(.stop 95 t10296 t09985))
(.stop 63 t10297 t09982))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 127 t10298 t09984)
(.stop 127 t10298 t09985))
(.stop 63 t10299 t09982))))
(.right false 265000000000000000000000000
(.stop 63 t10300 t10050)
(.stop 63 t10300 t09982))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.stop 47 t10301 t10082)
(.left true 1619628906250000000000000000
(.stop 31 t10302 t10082)
(.stop 23 t10303 t10082)))
(.left false 625000000000000000000000000
(.stop 23 t10304 t10082)
(.stop 23 t10305 t10082)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t10306 t10082)
(.stop 15 t10307 t10082))
(.left false 625000000000000000000000000
(.stop 15 t10308 t10082)
(.stop 15 t10309 t10082)))))
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t10310 t09976)
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10311 t09976)
(.right false 66250000000000000000000000
(.stop 127 t10312 t10197)
(.stop 159 t10312 t10199)))
(.left true 228847656250000000000000000
(.stop 95 t10313 t09976)
(.stop 127 t10314 t09976))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t10310 t09992)
(.stop 95 t10310 t09993))
(.left false 875000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10311 t09992)
(.right true 41250000000000000000000000
(.stop 159 t10312 t10202)
(.stop 159 t10312 t10201)))
(.left true 228847656250000000000000000
(.stop 127 t10311 t09993)
(.right true 41250000000000000000000000
(.stop 159 t10312 t10103)
(.stop 191 t10312 t10102))))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10313 t09992)
(.stop 159 t10314 t09992))
(.left true 228847656250000000000000000
(.stop 95 t10313 t09993)
(.right true 41250000000000000000000000
(.stop 127 t10314 t10103)
(.stop 127 t10314 t10102)))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10310 t09987)
(.stop 127 t10310 t09986))
(.right true 41250000000000000000000000
(.stop 127 t10310 t09989)
(.stop 127 t10310 t09988)))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10311 t09987)
(.stop 127 t10311 t09986))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10312 t10235)
(.stop 191 t10312 t10234))
(.left true 291625976562500000000000000
(.stop 127 t10315 t09986)
(.right false 331250000000000000000000000
(.stop 159 t10316 t10152)
(.stop 159 t10316 t10153)))))
(.right true 41250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t10313 t09987)
(.stop 191 t10314 t09987))
(.left true 228847656250000000000000000
(.stop 127 t10313 t09986)
(.left true 291625976562500000000000000
(.stop 127 t10317 t09986)
(.stop 159 t10318 t09986)))))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t10311 t09989)
(.stop 127 t10311 t09988))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10312 t10247)
(.stop 191 t10312 t10246))
(.left true 291625976562500000000000000
(.stop 127 t10315 t09988)
(.stop 191 t10316 t09988))))
(.right true 41250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t10313 t09989)
(.stop 191 t10314 t09989))
(.left true 228847656250000000000000000
(.stop 127 t10313 t09988)
(.left true 291625976562500000000000000
(.stop 127 t10317 t09988)
(.stop 159 t10318 t09988))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 127 t10319 t10197)
(.left false 812500000000000000000000000
(.stop 127 t10320 t10199)
(.stop 127 t10321 t10199)))
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t10322 t10197)
(.stop 159 t10322 t10199))
(.right false 66250000000000000000000000
(.stop 127 t10323 t10197)
(.stop 127 t10323 t10199))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 159 t10320 t09992)
(.stop 127 t10321 t09992))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10322 t10202)
(.stop 191 t10322 t10201))
(.right true 41250000000000000000000000
(.stop 159 t10323 t10202)
(.stop 159 t10323 t10201))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 319 t10319 t10103)
(.left false 812500000000000000000000000
(.stop 159 t10320 t10102)
(.stop 127 t10321 t10102)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t10322 t10103)
(.stop 255 t10322 t10102))
(.right true 41250000000000000000000000
(.stop 159 t10323 t10103)
(.stop 159 t10323 t10102))))))
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t10324 t10197)
(.stop 159 t10324 t10199))
(.right false 66250000000000000000000000
(.stop 127 t10325 t10197)
(.stop 127 t10325 t10199)))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 127 t10326 t10197)
(.stop 127 t10326 t10199))
(.stop 159 t10327 t09976)))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10324 t10202)
(.stop 191 t10324 t10201))
(.right true 41250000000000000000000000
(.stop 159 t10326 t10202)
(.stop 159 t10326 t10201)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10324 t10103)
(.stop 191 t10324 t10102))
(.right true 41250000000000000000000000
(.stop 159 t10326 t10103)
(.stop 159 t10326 t10102))))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.stop 255 t10325 t09992)
(.right true 41250000000000000000000000
(.stop 159 t10325 t10103)
(.stop 191 t10325 t10102)))
(.right false 198750000000000000000000000
(.stop 159 t10327 t09992)
(.right true 41250000000000000000000000
(.stop 127 t10327 t10103)
(.stop 159 t10327 t10102)))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.right false 66250000000000000000000000
(.stop 159 t10328 t10197)
(.left true 446157226562500000000000000
(.stop 127 t10329 t10199)
(.stop 127 t10330 t10199)))
(.right false 66250000000000000000000000
(.stop 127 t10331 t10197)
(.stop 159 t10331 t10199)))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 159 t10332 t10202)
(.stop 159 t10332 t10201))
(.left false 937500000000000000000000000
(.stop 159 t10330 t09992)
(.stop 127 t10333 t09992)))
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t10329 t10103)
(.stop 159 t10330 t10103))
(.stop 191 t10331 t10103))
(.left true 446157226562500000000000000
(.stop 159 t10332 t10102)
(.left false 937500000000000000000000000
(.stop 159 t10330 t10102)
(.stop 127 t10333 t10102))))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.stop 159 t10334 t09976)
(.stop 127 t10335 t09976))
(.left true 639321289062500000000000000
(.stop 127 t10336 t09976)
(.stop 127 t10337 t09976)))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 159 t10334 t09992)
(.right true 41250000000000000000000000
(.stop 159 t10334 t10103)
(.stop 159 t10334 t10102)))
(.right false 198750000000000000000000000
(.stop 127 t10335 t09992)
(.stop 159 t10335 t09993)))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t10336 t09992)
(.stop 127 t10337 t09992))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t10336 t10103)
(.stop 127 t10336 t10102))
(.stop 159 t10337 t09993)))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 191 t10320 t09987)
(.stop 159 t10321 t09987))
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10322 t10235)
(.stop 255 t10322 t10234))
(.right true 24062500000000000000000000
(.stop 159 t10323 t10235)
(.stop 191 t10323 t10234))))
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t10320 t10152)
(.stop 159 t10320 t10153))
(.stop 191 t10321 t09986))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 255 t10322 t10152)
(.left true 490826416015625000000000000
(.stop 159 t10338 t10153)
(.stop 191 t10339 t10153)))
(.right false 331250000000000000000000000
(.stop 191 t10323 t10152)
(.stop 255 t10323 t10153)))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 191 t10320 t09989)
(.stop 159 t10321 t09989))
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10322 t10247)
(.stop 191 t10322 t10246))
(.stop 319 t10323 t09989)))
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 255 t10320 t09988)
(.stop 191 t10321 t09988))
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10338 t09988)
(.stop 255 t10339 t09988))
(.left true 490826416015625000000000000
(.stop 191 t10340 t09988)
(.stop 191 t10341 t09988))))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10324 t10235)
(.stop 191 t10324 t10234))
(.right false 331250000000000000000000000
(.stop 255 t10324 t10152)
(.left true 587408447265625000000000000
(.stop 191 t10342 t10153)
(.stop 191 t10343 t10153))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t10326 t10235)
(.stop 191 t10326 t10234))
(.right false 331250000000000000000000000
(.stop 191 t10326 t10152)
(.stop 255 t10326 t10153))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10344 t09987)
(.stop 127 t10345 t09987))
(.left true 693648681640625000000000000
(.stop 191 t10344 t09986)
(.stop 159 t10345 t09986)))
(.right true 41250000000000000000000000
(.stop 191 t10327 t09987)
(.left true 693648681640625000000000000
(.stop 191 t10346 t09986)
(.stop 127 t10347 t09986)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t10324 t10247)
(.stop 191 t10324 t10246))
(.stop 255 t10326 t09989))
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 191 t10348 t09988)
(.stop 191 t10349 t09988))
(.stop 255 t10343 t09988))
(.left true 587408447265625000000000000
(.stop 255 t10350 t09988)
(.stop 191 t10351 t09988))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.stop 255 t10325 t09989)
(.left true 693648681640625000000000000
(.stop 191 t10344 t09988)
(.stop 159 t10345 t09988)))
(.right true 41250000000000000000000000
(.stop 191 t10327 t09989)
(.left true 693648681640625000000000000
(.stop 191 t10346 t09988)
(.stop 159 t10347 t09988)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 159 t10329 t09987)
(.stop 127 t10352 t09987))
(.left false 937500000000000000000000000
(.stop 191 t10330 t09987)
(.stop 159 t10333 t09987)))
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 159 t10329 t09986)
(.stop 127 t10352 t09986))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t10330 t10152)
(.stop 159 t10330 t10153))
(.stop 191 t10333 t09986))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 319 t10332 t09989)
(.left false 937500000000000000000000000
(.stop 191 t10330 t09989)
(.stop 159 t10333 t09989)))
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 159 t10329 t09988)
(.stop 127 t10352 t09988))
(.left false 937500000000000000000000000
(.stop 255 t10330 t09988)
(.stop 191 t10333 t09988)))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t10334 t09987)
(.stop 159 t10336 t09987))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t10334 t10152)
(.stop 191 t10334 t10153))
(.stop 191 t10336 t09986)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10335 t09987)
(.stop 191 t10335 t09986))
(.right true 41250000000000000000000000
(.stop 159 t10337 t09987)
(.stop 159 t10337 t09986))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t10334 t09989)
(.stop 159 t10336 t09989))
(.left false 937500000000000000000000000
(.stop 255 t10334 t09988)
(.stop 191 t10336 t09988)))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t10335 t09989)
(.stop 191 t10335 t09988))
(.right true 41250000000000000000000000
(.stop 159 t10337 t09989)
(.stop 159 t10337 t09988))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t10353 t09976)
(.stop 95 t10353 t09977))
(.stop 63 t10354 t10050))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10355 t09976)
(.stop 63 t10356 t09976))
(.left true 871118164062500000000000000
(.stop 127 t10355 t09977)
(.stop 63 t10356 t09977))))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 127 t10353 t09984)
(.stop 127 t10353 t09985))
(.stop 95 t10354 t09982))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 127 t10355 t09984)
(.stop 159 t10355 t09985))
(.stop 95 t10356 t09982))))
(.right false 265000000000000000000000000
(.stop 95 t10357 t10050)
(.left false 812500000000000000000000000
(.stop 63 t10358 t09982)
(.stop 63 t10359 t09982))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10360 t09976)
(.stop 63 t10361 t09976))
(.left true 871118164062500000000000000
(.stop 127 t10360 t09977)
(.stop 63 t10361 t09977)))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10362 t09976)
(.stop 63 t10363 t09976))
(.left true 871118164062500000000000000
(.stop 127 t10362 t09977)
(.stop 63 t10363 t09977))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 159 t10360 t09984)
(.right true 41250000000000000000000000
(.stop 127 t10360 t09989)
(.stop 127 t10360 t09988)))
(.stop 95 t10361 t09982))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.stop 159 t10362 t09984)
(.stop 95 t10363 t09984))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.stop 127 t10362 t09989)
(.stop 127 t10362 t09988))
(.stop 95 t10363 t09985)))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t10364 t10050)
(.stop 63 t10365 t10050))
(.left false 937500000000000000000000000
(.stop 63 t10364 t09982)
(.stop 95 t10365 t09982)))))))
(.left true 2836562500000000000000000000
(.left false 875000000000000000000000000
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t10366 t10082)
(.stop 23 t10367 t10082))
(.stop 23 t10368 t10082))
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t10369 t10082)
(.stop 31 t10370 t10082))
(.left true 2392285156250000000000000000
(.stop 23 t10371 t10082)
(.stop 23 t10372 t10082))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t10373 t10082)
(.stop 15 t10374 t10082))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t10375 t10082)
(.stop 15 t10376 t10082))
(.left true 4401191406250000000000000000
(.stop 11 t10377 t10082)
(.stop 11 t10378 t10082))))))))

theorem tree01_ok : Route.test 92 359 63389574566711 tree01 x0 y1 = true := by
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
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10048 t10038)
(.stop 95 t10048 t10039))
(.right true 76250000000000000000000000
(.stop 95 t10048 t09998)
(.left false 62500000000000000000000000
(.stop 95 t10379 t09999)
(.stop 127 t10380 t09999))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10048 t10000)
(.left false 62500000000000000000000000
(.stop 159 t10379 t10001)
(.left true 74316406250000000000000000
(.stop 127 t10381 t10001)
(.stop 127 t10382 t10001))))
(.left false 62500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10379 t10004)
(.left true 74316406250000000000000000
(.stop 127 t10383 t10005)
(.stop 127 t10384 t10005)))
(.right true 76250000000000000000000000
(.stop 95 t10380 t10004)
(.left true 74316406250000000000000000
(.stop 127 t10381 t10005)
(.right true 102812500000000000000000000
(.stop 95 t10382 t10008)
(.stop 127 t10382 t10009)))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t10049 t09996)
(.left false 62500000000000000000000000
(.stop 95 t10385 t09997)
(.stop 127 t10386 t09997)))
(.left false 62500000000000000000000000
(.stop 95 t10051 t10387)
(.stop 95 t10052 t10387)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t10385 t10388)
(.right true 76250000000000000000000000
(.stop 95 t10386 t10000)
(.stop 127 t10386 t10001)))
(.left false 62500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10385 t10004)
(.stop 127 t10385 t10005))
(.left true 175727539062500000000000000
(.stop 255 t10389 t10390)
(.stop 127 t10391 t10390))))
(.left false 62500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10392 t10393)
(.stop 95 t10394 t10393))
(.left true 291625976562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t10395 t10388)
(.stop 95 t10395 t10390))
(.stop 95 t10396 t10393))))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10053 t10038)
(.left false 187500000000000000000000000
(.stop 95 t10054 t10039)
(.stop 127 t10055 t10039)))
(.right true 76250000000000000000000000
(.stop 95 t10053 t09998)
(.left false 187500000000000000000000000
(.stop 159 t10054 t09999)
(.right true 102812500000000000000000000
(.stop 95 t10055 t10040)
(.stop 95 t10055 t10041)))))
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10054 t10000)
(.right true 102812500000000000000000000
(.stop 95 t10054 t10002)
(.stop 127 t10054 t10003)))
(.right true 76250000000000000000000000
(.stop 95 t10055 t10000)
(.right true 102812500000000000000000000
(.stop 95 t10055 t10002)
(.stop 159 t10055 t10003))))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10054 t10004)
(.left true 74316406250000000000000000
(.stop 127 t10397 t10005)
(.right true 102812500000000000000000000
(.stop 95 t10398 t10008)
(.stop 127 t10398 t10009))))
(.right true 76250000000000000000000000
(.stop 95 t10055 t10004)
(.left true 74316406250000000000000000
(.stop 159 t10399 t10005)
(.right true 102812500000000000000000000
(.stop 95 t10400 t10008)
(.stop 159 t10400 t10009)))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t10057 t09996)
(.right true 76250000000000000000000000
(.stop 95 t10057 t09998)
(.stop 127 t10057 t09999)))
(.right false 66250000000000000000000000
(.stop 191 t10058 t09996)
(.right true 76250000000000000000000000
(.stop 95 t10058 t09998)
(.left true 175727539062500000000000000
(.stop 95 t10401 t09999)
(.stop 95 t10402 t09999)))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10403 t10387)
(.stop 95 t10404 t10387))
(.left true 291625976562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10061 t09996)
(.stop 95 t10061 t09997))
(.stop 95 t10062 t10387))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10057 t10000)
(.left true 175727539062500000000000000
(.stop 127 t10405 t10001)
(.stop 95 t10406 t10001)))
(.right true 76250000000000000000000000
(.stop 95 t10058 t10000)
(.left true 175727539062500000000000000
(.stop 127 t10401 t10001)
(.stop 127 t10402 t10001))))
(.left false 187500000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10405 t10004)
(.stop 159 t10405 t10005))
(.right true 76250000000000000000000000
(.stop 95 t10406 t10004)
(.stop 127 t10406 t10005)))
(.right true 76250000000000000000000000
(.stop 95 t10058 t10004)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t10401 t10008)
(.stop 127 t10401 t10009))
(.right true 102812500000000000000000000
(.stop 95 t10402 t10008)
(.stop 127 t10402 t10009))))))
(.left false 187500000000000000000000000
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10403 t10388)
(.stop 95 t10404 t10388))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10403 t10004)
(.stop 127 t10403 t10005))
(.stop 95 t10404 t10390)))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10061 t10000)
(.stop 127 t10061 t10001))
(.stop 127 t10062 t10388))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10061 t10004)
(.right true 102812500000000000000000000
(.stop 95 t10061 t10008)
(.stop 127 t10061 t10009)))
(.right true 76250000000000000000000000
(.stop 95 t10062 t10004)
(.stop 127 t10062 t10005)))))))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10379 t10010)
(.left true 74316406250000000000000000
(.stop 127 t10383 t10011)
(.stop 159 t10384 t10011)))
(.left true 74316406250000000000000000
(.stop 159 t10383 t10407)
(.right true 76250000000000000000000000
(.stop 95 t10384 t10012)
(.stop 159 t10384 t10013))))
(.right false 331250000000000000000000000
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10381 t10010)
(.stop 127 t10381 t10011))
(.right true 76250000000000000000000000
(.stop 95 t10382 t10010)
(.left true 98461914062500000000000000
(.stop 127 t10408 t10011)
(.stop 127 t10409 t10011))))
(.left true 74316406250000000000000000
(.stop 191 t10381 t10407)
(.right true 76250000000000000000000000
(.stop 95 t10382 t10012)
(.left true 98461914062500000000000000
(.stop 127 t10408 t10013)
(.stop 127 t10409 t10013))))))
(.left false 62500000000000000000000000
(.left true 74316406250000000000000000
(.stop 319 t10383 t10019)
(.right true 76250000000000000000000000
(.stop 95 t10384 t10021)
(.right false 463750000000000000000000000
(.stop 159 t10384 t10025)
(.stop 159 t10384 t10026))))
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10381 t10021)
(.stop 191 t10381 t10022))
(.right true 76250000000000000000000000
(.stop 95 t10382 t10021)
(.left true 98461914062500000000000000
(.stop 191 t10408 t10022)
(.right false 463750000000000000000000000
(.stop 127 t10409 t10025)
(.stop 127 t10409 t10026)))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t10410 t10411)
(.stop 127 t10412 t10411))
(.left true 175727539062500000000000000
(.stop 159 t10410 t10407)
(.right true 76250000000000000000000000
(.stop 95 t10412 t10012)
(.stop 127 t10412 t10013))))
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10389 t10010)
(.stop 127 t10389 t10011))
(.right true 76250000000000000000000000
(.stop 95 t10391 t10010)
(.stop 127 t10391 t10011)))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10389 t10012)
(.stop 159 t10389 t10013))
(.right true 76250000000000000000000000
(.stop 95 t10391 t10012)
(.right true 102812500000000000000000000
(.stop 95 t10391 t10029)
(.stop 127 t10391 t10030))))))
(.left false 62500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t10392 t10411)
(.stop 127 t10392 t10407))
(.right false 331250000000000000000000000
(.stop 95 t10394 t10411)
(.stop 95 t10394 t10407)))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 159 t10395 t10411)
(.right true 76250000000000000000000000
(.stop 95 t10395 t10012)
(.stop 127 t10395 t10013)))
(.right false 331250000000000000000000000
(.stop 95 t10396 t10411)
(.right true 76250000000000000000000000
(.stop 95 t10396 t10012)
(.stop 95 t10396 t10013))))))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10410 t10021)
(.right false 463750000000000000000000000
(.stop 127 t10410 t10025)
(.stop 127 t10410 t10026)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10412 t10413)
(.stop 127 t10412 t10025))
(.right true 76250000000000000000000000
(.stop 95 t10412 t10414)
(.right true 102812500000000000000000000
(.stop 95 t10412 t10035)
(.stop 127 t10412 t10036)))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10389 t10021)
(.right false 463750000000000000000000000
(.stop 159 t10389 t10025)
(.stop 159 t10389 t10026)))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10391 t10413)
(.left false 93750000000000000000000000
(.stop 127 t10415 t10025)
(.stop 255 t10416 t10025)))
(.right true 76250000000000000000000000
(.stop 95 t10391 t10414)
(.left false 93750000000000000000000000
(.stop 159 t10415 t10026)
(.right true 102812500000000000000000000
(.stop 95 t10416 t10035)
(.stop 127 t10416 t10036)))))))
(.left false 62500000000000000000000000
(.left true 291625976562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10392 t10413)
(.stop 127 t10392 t10025))
(.right true 76250000000000000000000000
(.stop 95 t10392 t10414)
(.left false 31250000000000000000000000
(.stop 95 t10417 t10026)
(.stop 127 t10418 t10026))))
(.right false 463750000000000000000000000
(.stop 127 t10394 t10419)
(.right true 76250000000000000000000000
(.stop 95 t10394 t10414)
(.left true 326636962890625000000000000
(.stop 95 t10420 t10026)
(.stop 95 t10421 t10026)))))
(.left true 291625976562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10395 t10413)
(.left false 93750000000000000000000000
(.stop 127 t10422 t10025)
(.right true 102812500000000000000000000
(.stop 95 t10423 t10033)
(.stop 127 t10423 t10034))))
(.right true 76250000000000000000000000
(.stop 95 t10395 t10414)
(.left false 93750000000000000000000000
(.left true 259029541015625000000000000
(.stop 127 t10424 t10026)
(.stop 127 t10425 t10026))
(.left true 259029541015625000000000000
(.stop 159 t10426 t10026)
(.right true 102812500000000000000000000
(.stop 95 t10427 t10035)
(.stop 127 t10427 t10036))))))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10396 t10413)
(.left false 93750000000000000000000000
(.stop 95 t10428 t10025)
(.stop 127 t10429 t10025)))
(.right true 76250000000000000000000000
(.stop 95 t10396 t10414)
(.left false 93750000000000000000000000
(.left true 326636962890625000000000000
(.stop 95 t10430 t10026)
(.stop 95 t10431 t10026))
(.left true 326636962890625000000000000
(.stop 127 t10432 t10026)
(.stop 95 t10433 t10026))))))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10397 t10010)
(.stop 159 t10397 t10011))
(.right true 76250000000000000000000000
(.stop 95 t10398 t10010)
(.left true 98461914062500000000000000
(.stop 159 t10434 t10011)
(.stop 159 t10435 t10011))))
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10397 t10012)
(.stop 159 t10397 t10013))
(.right true 76250000000000000000000000
(.stop 95 t10398 t10012)
(.left true 98461914062500000000000000
(.stop 159 t10434 t10013)
(.stop 159 t10435 t10013)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10055 t10010)
(.left true 74316406250000000000000000
(.stop 159 t10399 t10011)
(.right true 102812500000000000000000000
(.stop 127 t10400 t10014)
(.stop 191 t10400 t10015))))
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10399 t10012)
(.stop 191 t10399 t10013))
(.right true 76250000000000000000000000
(.stop 95 t10400 t10012)
(.left true 98461914062500000000000000
(.stop 191 t10436 t10013)
(.stop 191 t10437 t10013))))))
(.left false 187500000000000000000000000
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10397 t10021)
(.right false 463750000000000000000000000
(.stop 159 t10397 t10025)
(.stop 159 t10397 t10026)))
(.right true 76250000000000000000000000
(.stop 95 t10398 t10021)
(.left true 98461914062500000000000000
(.right false 463750000000000000000000000
(.stop 159 t10434 t10025)
(.stop 159 t10434 t10026))
(.right false 463750000000000000000000000
(.stop 159 t10435 t10025)
(.stop 159 t10435 t10026)))))
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10399 t10021)
(.right false 463750000000000000000000000
(.stop 159 t10399 t10025)
(.stop 159 t10399 t10026)))
(.right true 76250000000000000000000000
(.stop 127 t10400 t10021)
(.left true 98461914062500000000000000
(.right false 463750000000000000000000000
(.stop 159 t10436 t10025)
(.stop 159 t10436 t10026))
(.right false 463750000000000000000000000
(.stop 191 t10437 t10025)
(.stop 191 t10437 t10026)))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10405 t10010)
(.right true 102812500000000000000000000
(.stop 95 t10405 t10014)
(.stop 127 t10405 t10015)))
(.right true 76250000000000000000000000
(.stop 95 t10406 t10010)
(.left false 156250000000000000000000000
(.stop 127 t10438 t10011)
(.stop 159 t10439 t10011))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10405 t10012)
(.left false 156250000000000000000000000
(.stop 127 t10440 t10013)
(.stop 159 t10441 t10013)))
(.right true 76250000000000000000000000
(.stop 95 t10406 t10012)
(.left false 156250000000000000000000000
(.stop 159 t10438 t10013)
(.right true 102812500000000000000000000
(.stop 95 t10439 t10029)
(.stop 127 t10439 t10030))))))
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10401 t10010)
(.right true 102812500000000000000000000
(.stop 95 t10401 t10014)
(.stop 159 t10401 t10015)))
(.right true 76250000000000000000000000
(.stop 95 t10402 t10010)
(.right true 102812500000000000000000000
(.stop 95 t10402 t10014)
(.stop 191 t10402 t10015))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10401 t10012)
(.right true 102812500000000000000000000
(.stop 95 t10401 t10029)
(.stop 159 t10401 t10030)))
(.right true 76250000000000000000000000
(.stop 95 t10402 t10012)
(.left false 218750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10442 t10029)
(.stop 159 t10442 t10030))
(.right true 102812500000000000000000000
(.stop 95 t10443 t10029)
(.stop 159 t10443 t10030)))))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10403 t10010)
(.left false 156250000000000000000000000
(.stop 95 t10444 t10011)
(.stop 127 t10445 t10011)))
(.right true 76250000000000000000000000
(.stop 95 t10403 t10012)
(.left false 156250000000000000000000000
(.stop 127 t10444 t10013)
(.right true 102812500000000000000000000
(.stop 95 t10445 t10029)
(.stop 127 t10445 t10030)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10404 t10010)
(.stop 127 t10404 t10011))
(.right true 76250000000000000000000000
(.stop 95 t10404 t10012)
(.left false 156250000000000000000000000
(.stop 127 t10446 t10013)
(.left true 326636962890625000000000000
(.stop 127 t10447 t10013)
(.stop 95 t10448 t10013))))))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10061 t10010)
(.left false 218750000000000000000000000
(.stop 159 t10449 t10011)
(.right true 102812500000000000000000000
(.stop 95 t10450 t10014)
(.stop 127 t10450 t10015))))
(.right true 76250000000000000000000000
(.stop 95 t10061 t10012)
(.left false 218750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10449 t10029)
(.stop 255 t10449 t10030))
(.right true 102812500000000000000000000
(.stop 95 t10450 t10029)
(.left true 259029541015625000000000000
(.stop 127 t10451 t10030)
(.stop 127 t10452 t10030))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10062 t10010)
(.left false 218750000000000000000000000
(.stop 127 t10453 t10011)
(.stop 191 t10454 t10011)))
(.right true 76250000000000000000000000
(.stop 95 t10062 t10012)
(.left false 218750000000000000000000000
(.left true 326636962890625000000000000
(.stop 127 t10455 t10013)
(.stop 127 t10456 t10013))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10457 t10029)
(.stop 127 t10457 t10030))
(.stop 127 t10458 t10013))))))))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10405 t10021)
(.right false 463750000000000000000000000
(.left false 156250000000000000000000000
(.stop 159 t10440 t10025)
(.stop 159 t10441 t10025))
(.left false 156250000000000000000000000
(.stop 159 t10440 t10026)
(.stop 159 t10441 t10026))))
(.right true 76250000000000000000000000
(.stop 95 t10406 t10021)
(.right false 463750000000000000000000000
(.left false 156250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10438 t10033)
(.stop 127 t10438 t10034))
(.right true 102812500000000000000000000
(.stop 95 t10439 t10033)
(.stop 159 t10439 t10034)))
(.left false 156250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10438 t10035)
(.stop 159 t10438 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10439 t10035)
(.stop 159 t10439 t10036))))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10401 t10021)
(.right false 463750000000000000000000000
(.left false 218750000000000000000000000
(.stop 159 t10459 t10025)
(.stop 191 t10460 t10025))
(.left false 218750000000000000000000000
(.stop 159 t10459 t10026)
(.stop 159 t10460 t10026))))
(.right true 76250000000000000000000000
(.stop 95 t10402 t10021)
(.right false 463750000000000000000000000
(.left false 218750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10442 t10033)
(.stop 191 t10442 t10034))
(.right true 102812500000000000000000000
(.stop 95 t10443 t10033)
(.stop 191 t10443 t10034)))
(.left false 218750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10442 t10035)
(.stop 191 t10442 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10443 t10035)
(.stop 191 t10443 t10036)))))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10403 t10413)
(.left false 156250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10444 t10033)
(.stop 159 t10444 t10034))
(.right true 102812500000000000000000000
(.stop 95 t10445 t10033)
(.left true 259029541015625000000000000
(.stop 127 t10461 t10034)
(.stop 127 t10462 t10034)))))
(.left false 156250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10444 t10414)
(.left true 259029541015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10463 t10035)
(.stop 127 t10463 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10464 t10035)
(.stop 159 t10464 t10036))))
(.right true 76250000000000000000000000
(.stop 95 t10445 t10414)
(.left true 259029541015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10461 t10035)
(.stop 159 t10461 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10462 t10035)
(.right false 496875000000000000000000000
(.stop 127 t10462 t10465)
(.stop 255 t10462 t10466)))))))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10404 t10413)
(.left false 156250000000000000000000000
(.left true 326636962890625000000000000
(.stop 127 t10467 t10025)
(.stop 95 t10468 t10025))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10447 t10033)
(.stop 127 t10447 t10034))
(.stop 127 t10448 t10025))))
(.right true 76250000000000000000000000
(.stop 95 t10404 t10414)
(.left false 156250000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10467 t10035)
(.stop 127 t10467 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10468 t10035)
(.stop 127 t10468 t10036)))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10447 t10035)
(.right false 496875000000000000000000000
(.stop 127 t10447 t10465)
(.stop 159 t10447 t10466)))
(.right true 102812500000000000000000000
(.stop 95 t10448 t10035)
(.right false 496875000000000000000000000
(.stop 127 t10448 t10465)
(.stop 127 t10448 t10466))))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10061 t10021)
(.right false 463750000000000000000000000
(.left false 218750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10449 t10033)
(.left true 259029541015625000000000000
(.stop 159 t10469 t10034)
(.stop 191 t10470 t10034)))
(.right true 102812500000000000000000000
(.stop 95 t10450 t10033)
(.left true 259029541015625000000000000
(.stop 159 t10451 t10034)
(.right false 430625000000000000000000000
(.stop 159 t10452 t10471)
(.stop 159 t10452 t10472)))))
(.left false 218750000000000000000000000
(.left true 259029541015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10469 t10035)
(.stop 159 t10469 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10470 t10035)
(.right false 496875000000000000000000000
(.stop 191 t10470 t10465)
(.right true 120078125000000000000000000
(.stop 95 t10470 t10473)
(.stop 191 t10470 t10474)))))
(.left true 259029541015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10451 t10035)
(.stop 191 t10451 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10452 t10035)
(.right true 120078125000000000000000000
(.stop 127 t10452 t10475)
(.right false 496875000000000000000000000
(.stop 159 t10452 t10476)
(.stop 255 t10452 t10474))))))))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10062 t10413)
(.left false 218750000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10455 t10033)
(.stop 159 t10455 t10034))
(.right true 102812500000000000000000000
(.stop 95 t10456 t10033)
(.stop 127 t10456 t10034)))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10457 t10033)
(.right false 430625000000000000000000000
(.stop 127 t10457 t10471)
(.stop 159 t10457 t10472)))
(.right true 102812500000000000000000000
(.stop 95 t10458 t10033)
(.right false 430625000000000000000000000
(.stop 127 t10458 t10471)
(.stop 127 t10458 t10472))))))
(.left false 218750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10453 t10414)
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10455 t10035)
(.right false 496875000000000000000000000
(.stop 159 t10455 t10465)
(.right true 120078125000000000000000000
(.stop 95 t10455 t10473)
(.left true 308829650878906250000000000
(.stop 159 t10477 t10474)
(.stop 159 t10478 t10474)))))
(.right true 102812500000000000000000000
(.stop 95 t10456 t10035)
(.right false 496875000000000000000000000
(.stop 127 t10456 t10465)
(.left true 345047912597656250000000000
(.right true 120078125000000000000000000
(.stop 95 t10479 t10473)
(.stop 127 t10479 t10474))
(.stop 127 t10480 t10466))))))
(.right true 76250000000000000000000000
(.stop 95 t10454 t10414)
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10457 t10035)
(.right false 496875000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t10457 t10481)
(.stop 191 t10457 t10476))
(.right true 120078125000000000000000000
(.stop 95 t10457 t10473)
(.left true 308829650878906250000000000
(.stop 255 t10482 t10474)
(.left false 234375000000000000000000000
(.stop 159 t10483 t10474)
(.stop 159 t10484 t10474))))))
(.right true 102812500000000000000000000
(.stop 95 t10458 t10035)
(.right false 496875000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t10458 t10481)
(.stop 159 t10458 t10476))
(.left true 345047912597656250000000000
(.right true 120078125000000000000000000
(.stop 95 t10485 t10473)
(.left false 234375000000000000000000000
(.stop 127 t10486 t10474)
(.stop 159 t10487 t10474)))
(.right true 120078125000000000000000000
(.stop 95 t10488 t10473)
(.stop 159 t10488 t10474))))))))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t10064 t10387)
(.left false 62500000000000000000000000
(.stop 95 t10065 t10393)
(.stop 95 t10066 t10393)))
(.right false 132500000000000000000000000
(.stop 63 t10067 t10387)
(.stop 63 t10067 t10393)))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t10070 t10387)
(.stop 95 t10489 t10387))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t10073 t10393)
(.stop 63 t10074 t10393))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t10071 t10388)
(.stop 95 t10071 t10390))
(.stop 95 t10072 t10393))))
(.left false 187500000000000000000000000
(.stop 95 t10075 t10490)
(.right false 132500000000000000000000000
(.stop 63 t10076 t10387)
(.stop 95 t10076 t10393)))))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t10491 t10492)
(.stop 63 t10493 t10492))
(.left true 446157226562500000000000000
(.stop 95 t10494 t10492)
(.stop 63 t10495 t10492)))
(.left false 62500000000000000000000000
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.stop 95 t10491 t10419)
(.stop 95 t10491 t10496))
(.stop 63 t10493 t10019))
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.stop 95 t10494 t10419)
(.right true 76250000000000000000000000
(.stop 63 t10494 t10414)
(.stop 95 t10494 t10026)))
(.stop 95 t10495 t10019))))
(.right false 397500000000000000000000000
(.stop 95 t10067 t10492)
(.left false 62500000000000000000000000
(.stop 63 t10068 t10019)
(.stop 63 t10069 t10019))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t10073 t10411)
(.stop 127 t10073 t10407))
(.stop 95 t10074 t10492))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10071 t10010)
(.stop 95 t10071 t10011))
(.right true 76250000000000000000000000
(.stop 95 t10071 t10012)
(.left false 218750000000000000000000000
(.stop 95 t10497 t10013)
(.stop 127 t10498 t10013))))
(.stop 95 t10072 t10492)))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10073 t10413)
(.left false 156250000000000000000000000
(.stop 95 t10499 t10025)
(.stop 95 t10500 t10025)))
(.left false 156250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10499 t10414)
(.stop 127 t10499 t10026))
(.right true 76250000000000000000000000
(.stop 95 t10500 t10414)
(.left true 403902587890625000000000000
(.stop 127 t10501 t10026)
(.stop 95 t10502 t10026)))))
(.stop 95 t10074 t10019))
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.left false 218750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10497 t10413)
(.left true 403902587890625000000000000
(.stop 95 t10503 t10025)
(.stop 95 t10504 t10025)))
(.right true 76250000000000000000000000
(.stop 95 t10498 t10413)
(.left true 403902587890625000000000000
(.stop 127 t10505 t10025)
(.stop 95 t10506 t10025))))
(.left false 218750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10497 t10414)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10503 t10035)
(.stop 127 t10503 t10036))
(.stop 95 t10504 t10026)))
(.right true 76250000000000000000000000
(.stop 95 t10498 t10414)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10505 t10035)
(.right false 496875000000000000000000000
(.stop 127 t10505 t10465)
(.stop 159 t10505 t10466)))
(.stop 95 t10506 t10026)))))
(.right false 463750000000000000000000000
(.stop 95 t10072 t10419)
(.stop 95 t10072 t10496)))))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t10075 t10492)
(.left true 639321289062500000000000000
(.stop 63 t10079 t10492)
(.stop 63 t10080 t10492)))
(.left false 187500000000000000000000000
(.stop 95 t10075 t10019)
(.left true 639321289062500000000000000
(.stop 95 t10079 t10019)
(.stop 63 t10080 t10019)))))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t10081 t10490)
(.stop 47 t10083 t10490))
(.left true 1001503906250000000000000000
(.stop 63 t10081 t10507)
(.stop 47 t10083 t10507)))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t10084 t10490)
(.right false 397500000000000000000000000
(.stop 63 t10084 t10492)
(.stop 63 t10084 t10019)))
(.stop 47 t10085 t10508)))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10086 t10038)
(.stop 191 t10086 t10039))
(.right true 76250000000000000000000000
(.stop 95 t10086 t09998)
(.right true 102812500000000000000000000
(.stop 95 t10086 t10040)
(.stop 127 t10086 t10041))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10086 t10000)
(.right true 102812500000000000000000000
(.stop 127 t10086 t10002)
(.left false 312500000000000000000000000
(.stop 159 t10096 t10003)
(.stop 159 t10097 t10003))))
(.right true 76250000000000000000000000
(.stop 127 t10086 t10004)
(.left false 312500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10096 t10008)
(.left true 74316406250000000000000000
(.stop 127 t10509 t10009)
(.stop 159 t10510 t10009)))
(.right true 102812500000000000000000000
(.stop 127 t10097 t10008)
(.left true 74316406250000000000000000
(.stop 127 t10511 t10009)
(.stop 159 t10512 t10009)))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10088 t10038)
(.stop 127 t10088 t10039))
(.right true 76250000000000000000000000
(.stop 95 t10089 t10038)
(.stop 127 t10089 t10039)))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10088 t09998)
(.right true 102812500000000000000000000
(.stop 95 t10088 t10040)
(.stop 127 t10088 t10041)))
(.right true 76250000000000000000000000
(.stop 95 t10089 t09998)
(.right true 102812500000000000000000000
(.stop 95 t10089 t10040)
(.stop 127 t10089 t10041)))))
(.left false 312500000000000000000000000
(.right false 66250000000000000000000000
(.stop 159 t10090 t09996)
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10091 t09998)
(.stop 95 t10091 t09999))
(.stop 127 t10092 t09997)))
(.right false 66250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10094 t09996)
(.stop 95 t10095 t09996))
(.right true 76250000000000000000000000
(.stop 159 t10093 t09998)
(.left true 291625976562500000000000000
(.stop 127 t10094 t09999)
(.stop 127 t10095 t09999))))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10088 t10000)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t10098 t10002)
(.stop 127 t10098 t10003))
(.right true 102812500000000000000000000
(.stop 95 t10099 t10002)
(.stop 127 t10099 t10003))))
(.right true 76250000000000000000000000
(.stop 127 t10089 t10000)
(.right true 102812500000000000000000000
(.stop 127 t10089 t10002)
(.left true 175727539062500000000000000
(.stop 127 t10513 t10003)
(.stop 127 t10514 t10003)))))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10088 t10004)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t10098 t10008)
(.stop 127 t10098 t10009))
(.right true 102812500000000000000000000
(.stop 95 t10099 t10008)
(.stop 159 t10099 t10009))))
(.right true 76250000000000000000000000
(.stop 127 t10089 t10004)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t10513 t10008)
(.stop 159 t10513 t10009))
(.right true 102812500000000000000000000
(.stop 127 t10514 t10008)
(.stop 191 t10514 t10009))))))
(.left false 312500000000000000000000000
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10091 t10000)
(.right true 102812500000000000000000000
(.stop 95 t10091 t10002)
(.stop 127 t10091 t10003)))
(.right true 76250000000000000000000000
(.stop 95 t10092 t10000)
(.stop 127 t10092 t10001)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10091 t10004)
(.right true 102812500000000000000000000
(.stop 95 t10091 t10008)
(.stop 191 t10091 t10009)))
(.right true 76250000000000000000000000
(.stop 95 t10092 t10004)
(.right true 102812500000000000000000000
(.stop 95 t10092 t10008)
(.stop 127 t10092 t10009)))))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10094 t10000)
(.right true 102812500000000000000000000
(.stop 95 t10094 t10002)
(.stop 127 t10094 t10003)))
(.right true 76250000000000000000000000
(.stop 95 t10095 t10000)
(.right true 102812500000000000000000000
(.stop 95 t10095 t10002)
(.stop 127 t10095 t10003))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10094 t10004)
(.right true 102812500000000000000000000
(.stop 127 t10094 t10008)
(.right false 231875000000000000000000000
(.stop 127 t10094 t10515)
(.stop 159 t10094 t10516))))
(.right true 76250000000000000000000000
(.stop 127 t10095 t10004)
(.right true 102812500000000000000000000
(.stop 127 t10095 t10008)
(.stop 191 t10095 t10009)))))))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10100 t10038)
(.stop 127 t10100 t10039))
(.right true 76250000000000000000000000
(.stop 95 t10100 t09998)
(.right true 102812500000000000000000000
(.stop 95 t10100 t10040)
(.stop 127 t10100 t10041))))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10101 t10038)
(.left false 437500000000000000000000000
(.stop 159 t10517 t10039)
(.stop 159 t10518 t10039)))
(.right true 76250000000000000000000000
(.stop 127 t10101 t09998)
(.right true 102812500000000000000000000
(.stop 127 t10101 t10040)
(.left false 437500000000000000000000000
(.stop 127 t10517 t10041)
(.stop 159 t10518 t10041)))))
(.right false 66250000000000000000000000
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10519 t10038)
(.left true 291625976562500000000000000
(.stop 127 t10104 t10039)
(.stop 95 t10105 t10039)))
(.right true 76250000000000000000000000
(.stop 127 t10520 t10038)
(.left true 291625976562500000000000000
(.stop 127 t10106 t10039)
(.stop 127 t10107 t10039))))
(.right true 76250000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10104 t09998)
(.stop 95 t10105 t09998))
(.left true 291625976562500000000000000
(.stop 95 t10106 t09998)
(.stop 127 t10107 t09998)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t10104 t10040)
(.stop 127 t10104 t10041))
(.stop 127 t10105 t09999))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t10106 t10040)
(.stop 127 t10106 t10041))
(.right true 102812500000000000000000000
(.stop 127 t10107 t10040)
(.stop 127 t10107 t10041))))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10100 t10000)
(.right true 102812500000000000000000000
(.stop 127 t10100 t10002)
(.right false 165625000000000000000000000
(.stop 127 t10100 t10521)
(.stop 159 t10100 t10522))))
(.right true 76250000000000000000000000
(.stop 127 t10100 t10004)
(.right true 102812500000000000000000000
(.stop 127 t10100 t10008)
(.right false 231875000000000000000000000
(.stop 191 t10100 t10515)
(.left true 74316406250000000000000000
(.stop 127 t10523 t10516)
(.stop 159 t10524 t10516))))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10101 t10000)
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t10517 t10002)
(.stop 127 t10518 t10002))
(.left false 437500000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t10517 t10521)
(.stop 191 t10517 t10522))
(.right false 165625000000000000000000000
(.stop 159 t10518 t10521)
(.stop 159 t10518 t10522)))))
(.right true 76250000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t10517 t10004)
(.stop 127 t10518 t10004))
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t10517 t10008)
(.stop 159 t10518 t10008))
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.stop 159 t10525 t10009)
(.stop 191 t10526 t10009))
(.left true 175727539062500000000000000
(.stop 159 t10527 t10009)
(.stop 191 t10528 t10009))))))
(.right false 198750000000000000000000000
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t10104 t10000)
(.stop 127 t10105 t10000))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10104 t10002)
(.stop 159 t10104 t10003))
(.right true 102812500000000000000000000
(.stop 127 t10105 t10002)
(.stop 127 t10105 t10003))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10106 t10000)
(.stop 127 t10107 t10000))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10106 t10002)
(.right false 165625000000000000000000000
(.stop 127 t10106 t10521)
(.stop 127 t10106 t10522)))
(.right true 102812500000000000000000000
(.stop 127 t10107 t10002)
(.stop 159 t10107 t10003)))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10104 t10004)
(.right true 102812500000000000000000000
(.stop 127 t10104 t10008)
(.right false 231875000000000000000000000
(.stop 159 t10104 t10515)
(.stop 191 t10104 t10516))))
(.right true 76250000000000000000000000
(.stop 127 t10105 t10004)
(.right true 102812500000000000000000000
(.stop 127 t10105 t10008)
(.left true 326636962890625000000000000
(.stop 159 t10529 t10009)
(.stop 127 t10530 t10009)))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10106 t10004)
(.stop 127 t10107 t10004))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10106 t10008)
(.right false 231875000000000000000000000
(.stop 159 t10106 t10515)
(.stop 191 t10106 t10516)))
(.right true 102812500000000000000000000
(.stop 159 t10107 t10008)
(.right false 231875000000000000000000000
(.stop 159 t10107 t10515)
(.stop 159 t10107 t10516)))))))))))
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t10096 t10010)
(.stop 127 t10097 t10010))
(.left false 312500000000000000000000000
(.left true 74316406250000000000000000
(.stop 191 t10509 t10011)
(.right true 102812500000000000000000000
(.stop 127 t10510 t10014)
(.stop 191 t10510 t10015)))
(.right true 102812500000000000000000000
(.stop 127 t10097 t10014)
(.left true 74316406250000000000000000
(.stop 127 t10511 t10015)
(.stop 191 t10512 t10015)))))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10096 t10012)
(.left true 74316406250000000000000000
(.stop 191 t10509 t10013)
(.right true 102812500000000000000000000
(.stop 127 t10510 t10029)
(.stop 255 t10510 t10030))))
(.right true 76250000000000000000000000
(.stop 127 t10097 t10012)
(.left true 74316406250000000000000000
(.stop 255 t10511 t10013)
(.right true 102812500000000000000000000
(.stop 127 t10512 t10029)
(.stop 191 t10512 t10030))))))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10096 t10021)
(.left true 74316406250000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10509 t10025)
(.stop 159 t10509 t10026))
(.right false 463750000000000000000000000
(.left true 98461914062500000000000000
(.stop 191 t10531 t10025)
(.stop 191 t10532 t10025))
(.left true 98461914062500000000000000
(.stop 159 t10531 t10026)
(.stop 191 t10532 t10026)))))
(.right true 76250000000000000000000000
(.stop 127 t10097 t10021)
(.left true 74316406250000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10511 t10025)
(.stop 159 t10511 t10026))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10512 t10033)
(.stop 191 t10512 t10034))
(.left true 98461914062500000000000000
(.stop 159 t10533 t10026)
(.stop 191 t10534 t10026)))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10088 t10010)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t10098 t10014)
(.stop 159 t10098 t10015))
(.right true 102812500000000000000000000
(.stop 127 t10099 t10014)
(.left false 281250000000000000000000000
(.stop 159 t10535 t10015)
(.stop 159 t10536 t10015)))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10098 t10012)
(.right true 102812500000000000000000000
(.stop 127 t10098 t10029)
(.stop 159 t10098 t10030)))
(.right true 76250000000000000000000000
(.stop 95 t10099 t10012)
(.right true 102812500000000000000000000
(.stop 127 t10099 t10029)
(.left false 281250000000000000000000000
(.stop 191 t10535 t10030)
(.stop 191 t10536 t10030))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10089 t10010)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10513 t10014)
(.stop 159 t10513 t10015))
(.right true 102812500000000000000000000
(.stop 127 t10514 t10014)
(.left true 201080322265625000000000000
(.stop 159 t10537 t10015)
(.stop 159 t10538 t10015)))))
(.right true 76250000000000000000000000
(.stop 127 t10089 t10012)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10513 t10029)
(.stop 191 t10513 t10030))
(.right true 102812500000000000000000000
(.stop 127 t10514 t10029)
(.left true 201080322265625000000000000
(.stop 159 t10537 t10030)
(.stop 191 t10538 t10030)))))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10091 t10010)
(.right true 102812500000000000000000000
(.stop 127 t10091 t10014)
(.left false 281250000000000000000000000
(.stop 159 t10539 t10015)
(.stop 255 t10540 t10015))))
(.right true 76250000000000000000000000
(.stop 95 t10091 t10012)
(.right true 102812500000000000000000000
(.stop 127 t10091 t10029)
(.left false 281250000000000000000000000
(.left true 259029541015625000000000000
(.stop 159 t10541 t10030)
(.stop 159 t10542 t10030))
(.left true 259029541015625000000000000
(.stop 159 t10543 t10030)
(.stop 191 t10544 t10030))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10092 t10010)
(.left false 281250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10545 t10014)
(.stop 127 t10545 t10015))
(.right true 102812500000000000000000000
(.stop 95 t10546 t10014)
(.stop 159 t10546 t10015))))
(.right true 76250000000000000000000000
(.stop 127 t10092 t10012)
(.left false 281250000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10547 t10029)
(.stop 159 t10547 t10030))
(.right true 102812500000000000000000000
(.stop 95 t10548 t10029)
(.stop 127 t10548 t10030)))
(.right true 102812500000000000000000000
(.stop 127 t10546 t10029)
(.left true 326636962890625000000000000
(.stop 159 t10549 t10030)
(.stop 159 t10550 t10030)))))))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10094 t10010)
(.right true 102812500000000000000000000
(.stop 127 t10094 t10014)
(.left true 259029541015625000000000000
(.stop 191 t10551 t10015)
(.left false 343750000000000000000000000
(.stop 159 t10552 t10015)
(.stop 159 t10553 t10015)))))
(.right true 76250000000000000000000000
(.stop 127 t10094 t10012)
(.right true 102812500000000000000000000
(.stop 127 t10094 t10029)
(.left true 259029541015625000000000000
(.left false 343750000000000000000000000
(.stop 159 t10554 t10030)
(.stop 159 t10555 t10030))
(.left false 343750000000000000000000000
(.stop 191 t10552 t10030)
(.stop 191 t10553 t10030))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10095 t10010)
(.right true 102812500000000000000000000
(.stop 127 t10095 t10014)
(.left true 326636962890625000000000000
(.stop 255 t10556 t10015)
(.stop 159 t10557 t10015))))
(.right true 76250000000000000000000000
(.stop 127 t10095 t10012)
(.right true 102812500000000000000000000
(.stop 159 t10095 t10029)
(.left true 326636962890625000000000000
(.left false 343750000000000000000000000
(.stop 191 t10558 t10030)
(.stop 255 t10559 t10030))
(.left false 343750000000000000000000000
(.stop 159 t10560 t10030)
(.stop 191 t10561 t10030)))))))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t10098 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10098 t10033)
(.stop 191 t10098 t10034))
(.right true 102812500000000000000000000
(.stop 127 t10098 t10035)
(.stop 191 t10098 t10036))))
(.right true 76250000000000000000000000
(.stop 95 t10099 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10099 t10033)
(.left false 281250000000000000000000000
(.stop 191 t10535 t10034)
(.stop 191 t10536 t10034)))
(.left false 281250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10535 t10035)
(.stop 191 t10535 t10036))
(.right true 102812500000000000000000000
(.stop 127 t10536 t10035)
(.stop 191 t10536 t10036))))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10513 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10513 t10033)
(.stop 191 t10513 t10034))
(.stop 255 t10513 t10026)))
(.right true 76250000000000000000000000
(.stop 127 t10514 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10514 t10033)
(.left true 201080322265625000000000000
(.stop 159 t10537 t10034)
(.stop 191 t10538 t10034)))
(.right true 102812500000000000000000000
(.stop 127 t10514 t10035)
(.left true 201080322265625000000000000
(.stop 159 t10537 t10036)
(.stop 191 t10538 t10036)))))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10091 t10021)
(.right false 463750000000000000000000000
(.left false 281250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10539 t10033)
(.left true 259029541015625000000000000
(.stop 191 t10541 t10034)
(.right false 430625000000000000000000000
(.stop 159 t10542 t10471)
(.stop 191 t10542 t10472))))
(.right true 102812500000000000000000000
(.stop 127 t10540 t10033)
(.left true 259029541015625000000000000
(.stop 191 t10543 t10034)
(.right true 120078125000000000000000000
(.stop 127 t10544 t10562)
(.stop 255 t10544 t10563)))))
(.left false 281250000000000000000000000
(.left true 259029541015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10541 t10035)
(.stop 191 t10541 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10542 t10035)
(.right true 120078125000000000000000000
(.stop 127 t10542 t10475)
(.right false 496875000000000000000000000
(.stop 191 t10542 t10476)
(.stop 255 t10542 t10474)))))
(.left true 259029541015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10543 t10035)
(.stop 191 t10543 t10036))
(.right true 102812500000000000000000000
(.stop 95 t10544 t10035)
(.right true 120078125000000000000000000
(.stop 127 t10544 t10475)
(.right false 496875000000000000000000000
(.stop 191 t10544 t10476)
(.stop 255 t10544 t10474))))))))
(.right true 76250000000000000000000000
(.stop 127 t10092 t10021)
(.right false 463750000000000000000000000
(.left false 281250000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10547 t10033)
(.right false 430625000000000000000000000
(.stop 159 t10547 t10471)
(.stop 255 t10547 t10472)))
(.right true 102812500000000000000000000
(.stop 95 t10548 t10033)
(.right false 430625000000000000000000000
(.stop 127 t10548 t10471)
(.stop 191 t10548 t10472))))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10549 t10033)
(.right false 430625000000000000000000000
(.stop 191 t10549 t10471)
(.right true 120078125000000000000000000
(.stop 127 t10549 t10564)
(.stop 191 t10549 t10565))))
(.right true 102812500000000000000000000
(.stop 95 t10550 t10033)
(.right false 430625000000000000000000000
(.stop 159 t10550 t10471)
(.stop 255 t10550 t10472)))))
(.left false 281250000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10547 t10035)
(.right false 496875000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10547 t10481)
(.left true 308829650878906250000000000
(.stop 159 t10566 t10476)
(.stop 159 t10567 t10476)))
(.right true 120078125000000000000000000
(.stop 127 t10547 t10473)
(.left true 308829650878906250000000000
(.stop 319 t10566 t10474)
(.left false 265625000000000000000000000
(.stop 191 t10568 t10474)
(.stop 191 t10569 t10474))))))
(.right true 102812500000000000000000000
(.stop 95 t10548 t10035)
(.right false 496875000000000000000000000
(.right true 120078125000000000000000000
(.stop 95 t10548 t10481)
(.left true 345047912597656250000000000
(.stop 159 t10570 t10476)
(.stop 159 t10571 t10476)))
(.left true 345047912597656250000000000
(.right true 120078125000000000000000000
(.stop 127 t10570 t10473)
(.left false 265625000000000000000000000
(.stop 191 t10572 t10474)
(.stop 191 t10573 t10474)))
(.right true 120078125000000000000000000
(.stop 95 t10571 t10473)
(.left false 265625000000000000000000000
(.stop 159 t10574 t10474)
(.stop 159 t10575 t10474)))))))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 127 t10549 t10035)
(.right true 120078125000000000000000000
(.stop 127 t10549 t10475)
(.right false 496875000000000000000000000
(.left true 308829650878906250000000000
(.stop 191 t10576 t10476)
(.stop 191 t10577 t10476))
(.left true 308829650878906250000000000
(.stop 255 t10576 t10474)
(.left false 296875000000000000000000000
(.stop 255 t10578 t10474)
(.stop 191 t10579 t10474))))))
(.right true 102812500000000000000000000
(.stop 127 t10550 t10035)
(.right false 496875000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10550 t10481)
(.left true 345047912597656250000000000
(.stop 191 t10580 t10476)
(.stop 159 t10581 t10476)))
(.left true 345047912597656250000000000
(.right true 120078125000000000000000000
(.stop 127 t10580 t10473)
(.left false 296875000000000000000000000
(.stop 191 t10582 t10474)
(.stop 191 t10583 t10474)))
(.right true 120078125000000000000000000
(.stop 127 t10581 t10473)
(.left false 296875000000000000000000000
(.stop 191 t10584 t10474)
(.stop 191 t10585 t10474)))))))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10094 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10094 t10033)
(.left true 259029541015625000000000000
(.left false 343750000000000000000000000
(.stop 159 t10554 t10034)
(.stop 159 t10555 t10034))
(.left false 343750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10552 t10562)
(.stop 191 t10552 t10563))
(.stop 255 t10553 t10034))))
(.left true 259029541015625000000000000
(.right true 102812500000000000000000000
(.stop 127 t10551 t10035)
(.left false 343750000000000000000000000
(.stop 191 t10554 t10036)
(.stop 159 t10555 t10036)))
(.right true 102812500000000000000000000
(.stop 127 t10586 t10035)
(.left false 343750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10552 t10475)
(.stop 255 t10552 t10587))
(.stop 255 t10553 t10036))))))
(.right true 76250000000000000000000000
(.stop 159 t10095 t10021)
(.right false 463750000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 127 t10556 t10033)
(.left false 343750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10558 t10562)
(.right false 430625000000000000000000000
(.stop 159 t10558 t10588)
(.stop 191 t10558 t10565)))
(.right true 120078125000000000000000000
(.stop 127 t10559 t10562)
(.stop 255 t10559 t10563))))
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10560 t10033)
(.right false 430625000000000000000000000
(.stop 159 t10560 t10471)
(.stop 319 t10560 t10472)))
(.right true 102812500000000000000000000
(.stop 127 t10561 t10033)
(.right true 120078125000000000000000000
(.stop 127 t10561 t10562)
(.stop 255 t10561 t10563)))))
(.left true 326636962890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10558 t10035)
(.right true 120078125000000000000000000
(.stop 127 t10558 t10475)
(.right false 496875000000000000000000000
(.stop 359 t10558 t10476)
(.left true 308829650878906250000000000
(.stop 191 t10589 t10474)
(.stop 255 t10590 t10474)))))
(.right true 102812500000000000000000000
(.stop 127 t10559 t10035)
(.right true 120078125000000000000000000
(.stop 127 t10559 t10475)
(.right false 496875000000000000000000000
(.stop 255 t10559 t10476)
(.stop 255 t10559 t10474)))))
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10560 t10035)
(.right true 120078125000000000000000000
(.stop 127 t10560 t10475)
(.right false 496875000000000000000000000
(.stop 255 t10560 t10476)
(.left true 345047912597656250000000000
(.left false 328125000000000000000000000
(.stop 191 t10591 t10474)
(.stop 191 t10592 t10474))
(.stop 319 t10593 t10474)))))
(.right true 102812500000000000000000000
(.stop 127 t10561 t10035)
(.right true 120078125000000000000000000
(.stop 159 t10561 t10475)
(.right false 496875000000000000000000000
(.stop 255 t10561 t10476)
(.left true 345047912597656250000000000
(.stop 255 t10594 t10474)
(.stop 255 t10595 t10474))))))))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10100 t10010)
(.right true 102812500000000000000000000
(.stop 159 t10100 t10014)
(.left true 74316406250000000000000000
(.stop 159 t10523 t10015)
(.left false 437500000000000000000000000
(.stop 191 t10596 t10015)
(.stop 191 t10597 t10015)))))
(.right true 76250000000000000000000000
(.stop 127 t10100 t10012)
(.right true 102812500000000000000000000
(.stop 159 t10100 t10029)
(.left true 74316406250000000000000000
(.stop 159 t10523 t10030)
(.left false 437500000000000000000000000
(.stop 191 t10596 t10030)
(.stop 191 t10597 t10030))))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t10517 t10010)
(.stop 127 t10518 t10010))
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10525 t10014)
(.stop 159 t10525 t10015))
(.right true 102812500000000000000000000
(.stop 127 t10526 t10014)
(.stop 255 t10526 t10015)))
(.right true 102812500000000000000000000
(.stop 159 t10518 t10014)
(.left true 175727539062500000000000000
(.stop 159 t10527 t10015)
(.stop 191 t10528 t10015)))))
(.right true 76250000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t10108 t10012)
(.stop 127 t10109 t10012))
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10525 t10029)
(.stop 159 t10525 t10030))
(.right true 102812500000000000000000000
(.stop 127 t10526 t10029)
(.stop 255 t10526 t10030)))
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10527 t10029)
(.stop 159 t10527 t10030))
(.right true 102812500000000000000000000
(.stop 127 t10528 t10029)
(.stop 191 t10528 t10030))))))
(.left false 437500000000000000000000000
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10104 t10010)
(.right true 102812500000000000000000000
(.stop 127 t10104 t10014)
(.left true 259029541015625000000000000
(.stop 191 t10598 t10015)
(.right false 298125000000000000000000000
(.stop 159 t10599 t10600)
(.stop 191 t10599 t10601)))))
(.right true 76250000000000000000000000
(.stop 127 t10105 t10010)
(.right true 102812500000000000000000000
(.stop 159 t10105 t10014)
(.left true 326636962890625000000000000
(.left false 406250000000000000000000000
(.stop 159 t10602 t10015)
(.stop 159 t10603 t10015))
(.stop 319 t10530 t10015)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10104 t10012)
(.right true 102812500000000000000000000
(.stop 159 t10104 t10029)
(.left true 259029541015625000000000000
(.stop 191 t10598 t10030)
(.left false 406250000000000000000000000
(.stop 191 t10604 t10030)
(.stop 191 t10605 t10030)))))
(.right true 76250000000000000000000000
(.stop 159 t10105 t10012)
(.right true 102812500000000000000000000
(.stop 255 t10105 t10029)
(.left true 326636962890625000000000000
(.left false 406250000000000000000000000
(.stop 255 t10602 t10030)
(.stop 191 t10603 t10030))
(.left false 406250000000000000000000000
(.stop 191 t10606 t10030)
(.stop 191 t10607 t10030)))))))
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10106 t10010)
(.right true 102812500000000000000000000
(.stop 127 t10106 t10014)
(.left true 259029541015625000000000000
(.stop 191 t10608 t10015)
(.stop 191 t10609 t10015))))
(.right true 76250000000000000000000000
(.stop 159 t10107 t10010)
(.right true 102812500000000000000000000
(.stop 191 t10107 t10014)
(.left true 326636962890625000000000000
(.stop 255 t10610 t10015)
(.stop 255 t10611 t10015)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10106 t10012)
(.right true 102812500000000000000000000
(.stop 159 t10106 t10029)
(.left true 259029541015625000000000000
(.stop 191 t10608 t10030)
(.stop 255 t10609 t10030))))
(.right true 76250000000000000000000000
(.stop 159 t10107 t10012)
(.right true 102812500000000000000000000
(.stop 255 t10107 t10029)
(.left true 326636962890625000000000000
(.left false 468750000000000000000000000
(.stop 191 t10612 t10030)
(.stop 159 t10613 t10030))
(.left false 468750000000000000000000000
(.stop 191 t10614 t10030)
(.stop 159 t10615 t10030))))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10100 t10021)
(.left true 74316406250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10523 t10037)
(.right false 463750000000000000000000000
(.stop 159 t10523 t10034)
(.stop 159 t10523 t10036)))
(.right true 102812500000000000000000000
(.stop 159 t10524 t10037)
(.right false 463750000000000000000000000
(.left false 437500000000000000000000000
(.stop 191 t10596 t10034)
(.stop 191 t10597 t10034))
(.left false 437500000000000000000000000
(.stop 191 t10596 t10036)
(.stop 159 t10597 t10036))))))
(.left true 228847656250000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10108 t10021)
(.left false 437500000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t10525 t10025)
(.stop 255 t10525 t10026))
(.right false 463750000000000000000000000
(.stop 255 t10527 t10025)
(.stop 191 t10527 t10026))))
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10526 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10526 t10033)
(.stop 255 t10526 t10034))
(.right true 102812500000000000000000000
(.stop 127 t10526 t10035)
(.stop 255 t10526 t10036))))
(.right true 76250000000000000000000000
(.stop 127 t10528 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10528 t10033)
(.stop 191 t10528 t10034))
(.right true 102812500000000000000000000
(.stop 127 t10528 t10035)
(.stop 191 t10528 t10036))))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10104 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10104 t10033)
(.left true 259029541015625000000000000
(.stop 255 t10598 t10034)
(.left false 406250000000000000000000000
(.stop 191 t10604 t10034)
(.stop 191 t10605 t10034))))
(.right true 102812500000000000000000000
(.stop 159 t10104 t10035)
(.left true 259029541015625000000000000
(.stop 191 t10598 t10036)
(.left false 406250000000000000000000000
(.stop 191 t10604 t10036)
(.stop 191 t10605 t10036))))))
(.right true 76250000000000000000000000
(.stop 255 t10105 t10021)
(.right false 463750000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 127 t10529 t10033)
(.left false 406250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10602 t10562)
(.stop 255 t10602 t10563))
(.stop 255 t10603 t10034)))
(.right true 102812500000000000000000000
(.stop 159 t10530 t10033)
(.left false 406250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10606 t10562)
(.stop 255 t10606 t10563))
(.stop 255 t10607 t10034))))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 159 t10529 t10035)
(.left false 406250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t10602 t10475)
(.stop 255 t10602 t10587))
(.stop 255 t10603 t10036)))
(.right true 102812500000000000000000000
(.stop 159 t10530 t10035)
(.left false 406250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t10606 t10475)
(.right false 496875000000000000000000000
(.stop 191 t10606 t10476)
(.stop 255 t10606 t10474)))
(.right true 120078125000000000000000000
(.stop 159 t10607 t10475)
(.stop 255 t10607 t10587))))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10106 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10106 t10033)
(.left true 259029541015625000000000000
(.stop 191 t10608 t10034)
(.stop 255 t10609 t10034)))
(.right true 102812500000000000000000000
(.stop 159 t10106 t10035)
(.left true 259029541015625000000000000
(.stop 191 t10608 t10036)
(.stop 255 t10609 t10036)))))
(.right true 76250000000000000000000000
(.stop 319 t10107 t10021)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t10107 t10033)
(.left true 326636962890625000000000000
(.left false 468750000000000000000000000
(.stop 191 t10612 t10034)
(.stop 191 t10613 t10034))
(.left false 468750000000000000000000000
(.stop 255 t10614 t10034)
(.stop 191 t10615 t10034))))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 159 t10610 t10035)
(.left false 468750000000000000000000000
(.stop 191 t10612 t10036)
(.stop 191 t10613 t10036)))
(.right true 102812500000000000000000000
(.stop 159 t10611 t10035)
(.left false 468750000000000000000000000
(.stop 255 t10614 t10036)
(.stop 191 t10615 t10036)))))))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t10110 t10387)
(.stop 95 t10111 t10387))
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10112 t09996)
(.stop 127 t10112 t09997))
(.stop 127 t10113 t10387)))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t10110 t10388)
(.right true 76250000000000000000000000
(.stop 95 t10110 t10004)
(.stop 127 t10110 t10005)))
(.right false 198750000000000000000000000
(.stop 95 t10111 t10388)
(.stop 95 t10111 t10390)))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10112 t10000)
(.stop 127 t10112 t10001))
(.right true 76250000000000000000000000
(.stop 127 t10112 t10004)
(.right true 102812500000000000000000000
(.stop 95 t10112 t10008)
(.stop 127 t10112 t10009))))
(.right false 198750000000000000000000000
(.stop 127 t10113 t10388)
(.right true 76250000000000000000000000
(.stop 95 t10113 t10004)
(.stop 95 t10113 t10005))))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t10124 t10387)
(.stop 63 t10125 t10387))
(.left true 639321289062500000000000000
(.stop 95 t10124 t10393)
(.stop 63 t10125 t10393)))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t10126 t10387)
(.stop 63 t10127 t10387))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t10126 t10388)
(.stop 95 t10126 t10390))
(.stop 63 t10127 t10393)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10110 t10010)
(.left false 281250000000000000000000000
(.stop 95 t10114 t10011)
(.stop 127 t10115 t10011)))
(.right true 76250000000000000000000000
(.stop 95 t10110 t10012)
(.left false 281250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10616 t10013)
(.stop 95 t10617 t10013))
(.left true 403902587890625000000000000
(.stop 159 t10618 t10013)
(.stop 95 t10619 t10013)))))
(.right false 331250000000000000000000000
(.stop 95 t10111 t10411)
(.stop 95 t10111 t10407)))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10112 t10010)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10116 t10014)
(.stop 127 t10116 t10015))
(.stop 127 t10117 t10011)))
(.right true 76250000000000000000000000
(.stop 159 t10112 t10012)
(.left true 403902587890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10620 t10029)
(.stop 127 t10620 t10030))
(.right true 102812500000000000000000000
(.stop 127 t10621 t10029)
(.stop 127 t10621 t10030)))
(.stop 255 t10117 t10013))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10113 t10010)
(.stop 127 t10113 t10011))
(.right true 76250000000000000000000000
(.stop 127 t10113 t10012)
(.stop 127 t10113 t10013)))))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10110 t10413)
(.left false 281250000000000000000000000
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10616 t10033)
(.stop 127 t10616 t10034))
(.stop 95 t10617 t10025))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10618 t10033)
(.stop 159 t10618 t10034))
(.stop 127 t10619 t10025))))
(.left false 281250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10114 t10414)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10616 t10035)
(.right false 496875000000000000000000000
(.stop 159 t10616 t10465)
(.left true 383680725097656250000000000
(.stop 191 t10622 t10466)
(.stop 127 t10623 t10466))))
(.stop 127 t10617 t10026)))
(.right true 76250000000000000000000000
(.stop 127 t10115 t10414)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t10618 t10035)
(.left true 383680725097656250000000000
(.right false 496875000000000000000000000
(.stop 159 t10624 t10465)
(.right true 120078125000000000000000000
(.stop 127 t10624 t10473)
(.stop 159 t10624 t10474)))
(.stop 191 t10625 t10036)))
(.right true 102812500000000000000000000
(.stop 95 t10619 t10035)
(.stop 127 t10619 t10036))))))
(.right false 463750000000000000000000000
(.stop 159 t10111 t10419)
(.left false 281250000000000000000000000
(.stop 95 t10626 t10496)
(.stop 127 t10627 t10496))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10116 t10021)
(.stop 159 t10117 t10021))
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10620 t10033)
(.stop 255 t10620 t10034))
(.right true 102812500000000000000000000
(.stop 127 t10621 t10033)
(.stop 359 t10621 t10034)))
(.left false 343750000000000000000000000
(.stop 159 t10628 t10025)
(.stop 159 t10629 t10025)))
(.left true 403902587890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10620 t10035)
(.left true 383680725097656250000000000
(.right false 496875000000000000000000000
(.stop 191 t10630 t10465)
(.right true 120078125000000000000000000
(.stop 127 t10630 t10473)
(.stop 191 t10630 t10474)))
(.stop 255 t10631 t10036)))
(.right true 102812500000000000000000000
(.stop 127 t10621 t10035)
(.left true 383680725097656250000000000
(.right true 120078125000000000000000000
(.stop 127 t10632 t10475)
(.stop 319 t10632 t10587))
(.stop 255 t10633 t10036))))
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10628 t10035)
(.stop 159 t10628 t10036))
(.right true 102812500000000000000000000
(.stop 127 t10629 t10035)
(.stop 159 t10629 t10036))))))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10118 t10413)
(.stop 127 t10118 t10025))
(.right true 76250000000000000000000000
(.stop 95 t10119 t10413)
(.stop 95 t10119 t10025)))
(.left true 490826416015625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10118 t10414)
(.stop 159 t10118 t10026))
(.left false 343750000000000000000000000
(.stop 95 t10122 t10496)
(.stop 127 t10123 t10496)))))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t10124 t10492)
(.stop 63 t10125 t10492))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 159 t10126 t10411)
(.left true 587408447265625000000000000
(.stop 95 t10128 t10407)
(.stop 95 t10129 t10407)))
(.stop 95 t10127 t10492)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.right false 463750000000000000000000000
(.stop 95 t10124 t10419)
(.stop 95 t10124 t10496))
(.stop 63 t10125 t10019))
(.left true 639321289062500000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.stop 127 t10128 t10419)
(.stop 191 t10128 t10496))
(.stop 159 t10129 t10019))
(.stop 95 t10127 t10019))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 159 t10130 t09996)
(.right true 76250000000000000000000000
(.stop 127 t10130 t09998)
(.stop 95 t10130 t09999)))
(.right false 66250000000000000000000000
(.stop 127 t10131 t09996)
(.right true 76250000000000000000000000
(.stop 95 t10131 t09998)
(.stop 95 t10131 t09999))))
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10136 t10038)
(.stop 95 t10136 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10136 t09998)
(.stop 127 t10136 t09999)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10634 t10038)
(.stop 95 t10634 t10039))
(.right true 76250000000000000000000000
(.stop 159 t10634 t09998)
(.stop 95 t10634 t09999)))))
(.left false 437500000000000000000000000
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10130 t10000)
(.right true 102812500000000000000000000
(.stop 127 t10130 t10002)
(.stop 127 t10130 t10003)))
(.right true 76250000000000000000000000
(.stop 127 t10131 t10000)
(.stop 95 t10131 t10001)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10130 t10004)
(.right true 102812500000000000000000000
(.stop 127 t10130 t10008)
(.stop 159 t10130 t10009)))
(.right true 76250000000000000000000000
(.stop 191 t10131 t10004)
(.stop 127 t10131 t10005))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10136 t10000)
(.right true 102812500000000000000000000
(.stop 127 t10136 t10002)
(.stop 127 t10136 t10003)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t10137 t10000)
(.stop 127 t10138 t10000))
(.stop 159 t10634 t10001)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 255 t10136 t10004)
(.right true 102812500000000000000000000
(.stop 159 t10136 t10008)
(.stop 255 t10136 t10009)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10137 t10004)
(.stop 159 t10138 t10004))
(.right true 102812500000000000000000000
(.stop 127 t10634 t10008)
(.stop 95 t10634 t10009)))))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10139 t09996)
(.stop 191 t10139 t09997))
(.stop 95 t10142 t10387))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10635 t10038)
(.stop 95 t10635 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10635 t09998)
(.stop 95 t10635 t09999)))
(.stop 127 t10145 t10387)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10139 t10000)
(.stop 95 t10139 t10001))
(.right true 76250000000000000000000000
(.stop 127 t10139 t10004)
(.stop 95 t10139 t10005)))
(.stop 95 t10142 t10393))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t10143 t10000)
(.stop 95 t10144 t10000))
(.stop 95 t10635 t10001))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t10143 t10004)
(.stop 127 t10144 t10004))
(.stop 127 t10635 t10005)))
(.right false 198750000000000000000000000
(.stop 95 t10145 t10388)
(.stop 127 t10145 t10390))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10130 t10010)
(.right true 102812500000000000000000000
(.stop 159 t10130 t10014)
(.left true 403902587890625000000000000
(.stop 159 t10132 t10015)
(.stop 127 t10133 t10015))))
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10132 t10012)
(.stop 127 t10133 t10012))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 127 t10132 t10029)
(.left false 406250000000000000000000000
(.stop 159 t10636 t10030)
(.stop 159 t10637 t10030)))
(.right true 102812500000000000000000000
(.stop 127 t10133 t10029)
(.stop 159 t10133 t10030)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t10134 t10010)
(.stop 127 t10135 t10010))
(.left true 490826416015625000000000000
(.stop 127 t10134 t10011)
(.stop 127 t10135 t10011)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10134 t10012)
(.stop 159 t10135 t10012))
(.left true 490826416015625000000000000
(.stop 159 t10134 t10013)
(.stop 127 t10135 t10013)))))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10150 t10010)
(.stop 159 t10151 t10010))
(.right true 102812500000000000000000000
(.stop 255 t10136 t10014)
(.left true 403902587890625000000000000
(.stop 191 t10150 t10015)
(.stop 127 t10151 t10015))))
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10150 t10012)
(.stop 159 t10151 t10012))
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10150 t10029)
(.stop 159 t10151 t10029))
(.left true 403902587890625000000000000
(.stop 359 t10150 t10030)
(.stop 159 t10151 t10030)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10137 t10010)
(.stop 255 t10138 t10010))
(.left true 490826416015625000000000000
(.stop 191 t10137 t10011)
(.stop 159 t10138 t10011)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10137 t10012)
(.left false 468750000000000000000000000
(.stop 159 t10154 t10012)
(.stop 159 t10155 t10012)))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 159 t10137 t10029)
(.stop 127 t10137 t10030))
(.stop 191 t10138 t10013))))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 191 t10132 t10021)
(.left false 406250000000000000000000000
(.stop 159 t10638 t10021)
(.stop 159 t10639 t10021)))
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 159 t10132 t10033)
(.left false 406250000000000000000000000
(.stop 255 t10636 t10034)
(.stop 191 t10637 t10034)))
(.left false 406250000000000000000000000
(.stop 255 t10638 t10025)
(.stop 255 t10639 t10025)))
(.left true 403902587890625000000000000
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10636 t10035)
(.right true 120078125000000000000000000
(.stop 159 t10636 t10475)
(.stop 319 t10636 t10587)))
(.right true 102812500000000000000000000
(.stop 159 t10637 t10035)
(.stop 255 t10637 t10036)))
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10638 t10035)
(.stop 191 t10638 t10036))
(.right true 102812500000000000000000000
(.stop 127 t10639 t10035)
(.stop 191 t10639 t10036))))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.stop 159 t10146 t10021)
(.stop 191 t10147 t10021))
(.left false 406250000000000000000000000
(.stop 127 t10148 t10021)
(.stop 191 t10149 t10021)))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10134 t10025)
(.stop 159 t10135 t10025))
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.stop 127 t10146 t10026)
(.stop 159 t10147 t10026))
(.stop 255 t10135 t10026)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 255 t10150 t10021)
(.left false 468750000000000000000000000
(.stop 191 t10156 t10021)
(.stop 191 t10157 t10021)))
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 191 t10150 t10033)
(.left false 468750000000000000000000000
(.stop 191 t10640 t10034)
(.stop 159 t10641 t10034)))
(.right true 102812500000000000000000000
(.stop 191 t10151 t10033)
(.stop 255 t10151 t10034)))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 191 t10150 t10035)
(.left false 468750000000000000000000000
(.stop 191 t10640 t10036)
(.stop 191 t10641 t10036)))
(.right true 102812500000000000000000000
(.stop 191 t10151 t10035)
(.left false 468750000000000000000000000
(.stop 159 t10156 t10036)
(.stop 159 t10157 t10036))))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 319 t10158 t10021)
(.right false 463750000000000000000000000
(.stop 191 t10159 t10413)
(.stop 191 t10159 t10414)))
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t10154 t10413)
(.stop 159 t10154 t10414))
(.right false 463750000000000000000000000
(.stop 191 t10155 t10413)
(.stop 191 t10155 t10414))))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 159 t10158 t10025)
(.stop 191 t10159 t10025))
(.stop 255 t10138 t10025))
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 159 t10158 t10026)
(.stop 191 t10159 t10026))
(.left false 468750000000000000000000000
(.stop 159 t10154 t10026)
(.stop 159 t10155 t10026))))))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t10140 t10010)
(.stop 95 t10141 t10010))
(.stop 95 t10139 t10011))
(.left true 587408447265625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10140 t10012)
(.stop 95 t10140 t10013))
(.stop 127 t10141 t10407)))
(.right false 331250000000000000000000000
(.stop 95 t10142 t10411)
(.stop 95 t10142 t10407)))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t10143 t10010)
(.stop 127 t10144 t10010))
(.stop 255 t10635 t10011))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 468750000000000000000000000
(.stop 127 t10164 t10012)
(.stop 159 t10165 t10012))
(.stop 159 t10144 t10012))
(.left true 587408447265625000000000000
(.stop 127 t10143 t10013)
(.stop 95 t10144 t10013))))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.stop 95 t10168 t10411)
(.stop 95 t10169 t10411))
(.left true 693648681640625000000000000
(.stop 127 t10168 t10407)
(.stop 95 t10169 t10407)))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10140 t10413)
(.stop 127 t10140 t10025))
(.left false 406250000000000000000000000
(.stop 159 t10162 t10496)
(.right true 76250000000000000000000000
(.stop 127 t10163 t10414)
(.stop 95 t10163 t10026))))
(.right false 463750000000000000000000000
(.stop 191 t10141 t10419)
(.left false 406250000000000000000000000
(.stop 95 t10642 t10496)
(.stop 127 t10643 t10496))))
(.left true 693648681640625000000000000
(.stop 127 t10644 t10019)
(.stop 95 t10645 t10019)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 468750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t10164 t10413)
(.stop 159 t10164 t10414))
(.right false 463750000000000000000000000
(.stop 159 t10165 t10413)
(.stop 191 t10165 t10414)))
(.left false 468750000000000000000000000
(.stop 127 t10166 t10021)
(.stop 159 t10167 t10021)))
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.stop 159 t10143 t10025)
(.stop 191 t10143 t10026))
(.stop 159 t10144 t10022)))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 127 t10168 t10419)
(.stop 159 t10168 t10496))
(.stop 95 t10169 t10019))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t10170 t10490)
(.stop 63 t10171 t10490))
(.left false 312500000000000000000000000
(.stop 95 t10170 t10507)
(.right false 397500000000000000000000000
(.stop 63 t10171 t10492)
(.stop 63 t10171 t10019))))
(.stop 63 t10172 t10508))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10646 t10490)
(.stop 47 t10647 t10490))
(.left true 871118164062500000000000000
(.stop 95 t10175 t10490)
(.stop 47 t10176 t10490)))
(.stop 47 t10177 t10490))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t10173 t10492)
(.left true 871118164062500000000000000
(.stop 63 t10175 t10492)
(.stop 47 t10176 t10492)))
(.left false 437500000000000000000000000
(.stop 95 t10173 t10019)
(.left true 871118164062500000000000000
(.stop 63 t10175 t10019)
(.stop 47 t10176 t10019))))
(.stop 47 t10177 t10507)))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t10178 t10508)
(.stop 47 t10179 t10508))
(.stop 31 t10180 t10508))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t10181 t10508)
(.stop 47 t10182 t10508))
(.stop 31 t10183 t10508)))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t10184 t10508)
(.stop 15 t10185 t10508))
(.left true 3841015625000000000000000000
(.stop 23 t10186 t10508)
(.stop 15 t10187 t10508)))))
(.left false 750000000000000000000000000
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.left false 625000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10189 t10038)
(.stop 127 t10189 t10039))
(.right true 76250000000000000000000000
(.stop 95 t10190 t10038)
(.stop 127 t10190 t10039)))
(.right true 76250000000000000000000000
(.stop 127 t10188 t09998)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10189 t10040)
(.stop 127 t10189 t10041))
(.right true 102812500000000000000000000
(.stop 95 t10190 t10040)
(.stop 127 t10190 t10041)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10191 t10038)
(.right true 102812500000000000000000000
(.stop 127 t10191 t10648)
(.stop 127 t10191 t10649)))
(.right true 76250000000000000000000000
(.stop 127 t10191 t09998)
(.right true 102812500000000000000000000
(.stop 127 t10191 t10040)
(.right false 99375000000000000000000000
(.stop 127 t10191 t10650)
(.stop 159 t10191 t10651)))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10192 t10038)
(.stop 127 t10652 t10038))
(.left false 562500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10653 t10039)
(.stop 127 t10193 t10039))
(.left true 291625976562500000000000000
(.stop 127 t10654 t10039)
(.stop 127 t10194 t10039))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10192 t09998)
(.left false 562500000000000000000000000
(.stop 127 t10193 t09998)
(.stop 127 t10194 t09998)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10192 t10040)
(.left false 562500000000000000000000000
(.stop 127 t10653 t10041)
(.stop 127 t10654 t10041)))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10193 t10040)
(.stop 127 t10193 t10041))
(.right true 102812500000000000000000000
(.stop 127 t10194 t10040)
(.stop 127 t10194 t10041)))))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10195 t10038)
(.right true 102812500000000000000000000
(.stop 95 t10195 t10648)
(.stop 127 t10195 t10649)))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t10038)
(.stop 127 t10200 t10038))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10198 t10648)
(.stop 127 t10198 t10649))
(.left false 687500000000000000000000000
(.stop 127 t10205 t10039)
(.stop 127 t10206 t10039)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10195 t09998)
(.right true 102812500000000000000000000
(.stop 127 t10195 t10040)
(.stop 191 t10195 t10041)))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t09998)
(.stop 159 t10200 t09998))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t10040)
(.stop 159 t10200 t10040))
(.left false 687500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10655 t10041)
(.stop 127 t10205 t10041))
(.left true 291625976562500000000000000
(.stop 127 t10656 t10041)
(.stop 127 t10206 t10041)))))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10188 t10000)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10189 t10002)
(.stop 191 t10189 t10003))
(.right true 102812500000000000000000000
(.stop 127 t10190 t10002)
(.stop 159 t10190 t10003))))
(.right true 76250000000000000000000000
(.stop 159 t10188 t10004)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10189 t10008)
(.right false 231875000000000000000000000
(.stop 159 t10189 t10515)
(.stop 159 t10189 t10516)))
(.right true 102812500000000000000000000
(.stop 127 t10190 t10008)
(.stop 191 t10190 t10009)))))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10191 t10000)
(.right true 102812500000000000000000000
(.stop 159 t10191 t10002)
(.right false 165625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t10657 t10521)
(.stop 127 t10658 t10521))
(.left false 562500000000000000000000000
(.stop 159 t10657 t10522)
(.stop 159 t10658 t10522)))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10192 t10000)
(.left false 562500000000000000000000000
(.stop 127 t10193 t10000)
(.stop 127 t10194 t10000)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t10192 t10002)
(.left false 562500000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t10653 t10521)
(.stop 127 t10653 t10522))
(.stop 191 t10654 t10003)))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10193 t10002)
(.stop 191 t10193 t10003))
(.right true 102812500000000000000000000
(.stop 127 t10194 t10002)
(.stop 191 t10194 t10003))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10191 t10004)
(.right true 102812500000000000000000000
(.stop 191 t10191 t10008)
(.left true 175727539062500000000000000
(.stop 191 t10203 t10009)
(.left false 562500000000000000000000000
(.stop 191 t10659 t10009)
(.stop 159 t10660 t10009)))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t10192 t10004)
(.left false 562500000000000000000000000
(.stop 159 t10193 t10004)
(.stop 159 t10194 t10004)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 191 t10192 t10008)
(.left false 562500000000000000000000000
(.right false 231875000000000000000000000
(.stop 159 t10653 t10515)
(.stop 159 t10653 t10516))
(.stop 255 t10654 t10009)))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10193 t10008)
(.right false 231875000000000000000000000
(.stop 159 t10193 t10515)
(.stop 159 t10193 t10516)))
(.right true 102812500000000000000000000
(.stop 159 t10194 t10008)
(.stop 255 t10194 t10009)))))))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10195 t10000)
(.right true 102812500000000000000000000
(.stop 127 t10195 t10002)
(.right false 165625000000000000000000000
(.stop 159 t10195 t10521)
(.stop 159 t10195 t10522))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t10000)
(.stop 255 t10200 t10000))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t10002)
(.left false 687500000000000000000000000
(.stop 127 t10205 t10002)
(.stop 127 t10206 t10002)))
(.left true 291625976562500000000000000
(.right false 165625000000000000000000000
(.stop 159 t10198 t10521)
(.stop 159 t10198 t10522))
(.left false 687500000000000000000000000
(.stop 159 t10205 t10003)
(.stop 159 t10206 t10003))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10195 t10004)
(.right true 102812500000000000000000000
(.stop 159 t10195 t10008)
(.right false 231875000000000000000000000
(.stop 191 t10195 t10515)
(.stop 255 t10195 t10516))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t10004)
(.stop 255 t10200 t10004))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t10198 t10008)
(.left false 687500000000000000000000000
(.stop 159 t10205 t10008)
(.stop 127 t10206 t10008)))
(.left true 291625976562500000000000000
(.left false 687500000000000000000000000
(.stop 191 t10655 t10009)
(.stop 159 t10656 t10009))
(.left false 687500000000000000000000000
(.stop 191 t10205 t10009)
(.stop 159 t10206 t10009))))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10188 t10010)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10189 t10014)
(.left true 74316406250000000000000000
(.stop 159 t10661 t10015)
(.stop 255 t10662 t10015)))
(.right true 102812500000000000000000000
(.stop 127 t10190 t10014)
(.stop 255 t10190 t10015))))
(.right true 76250000000000000000000000
(.stop 191 t10188 t10012)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10189 t10029)
(.left true 74316406250000000000000000
(.stop 159 t10661 t10030)
(.stop 255 t10662 t10030)))
(.right true 102812500000000000000000000
(.stop 127 t10190 t10029)
(.stop 255 t10190 t10030)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10191 t10010)
(.right true 102812500000000000000000000
(.stop 255 t10191 t10014)
(.left true 175727539062500000000000000
(.stop 255 t10203 t10015)
(.left false 562500000000000000000000000
(.stop 191 t10659 t10015)
(.stop 191 t10660 t10015)))))
(.right true 76250000000000000000000000
(.stop 159 t10191 t10012)
(.right true 102812500000000000000000000
(.stop 255 t10191 t10029)
(.left true 175727539062500000000000000
(.stop 191 t10203 t10030)
(.left false 562500000000000000000000000
(.stop 191 t10659 t10030)
(.stop 159 t10660 t10030))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t10192 t10010)
(.left false 562500000000000000000000000
(.stop 159 t10193 t10010)
(.stop 159 t10194 t10010)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 255 t10192 t10014)
(.left false 562500000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t10653 t10600)
(.stop 191 t10653 t10601))
(.stop 255 t10654 t10015)))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10193 t10014)
(.left true 326636962890625000000000000
(.stop 191 t10663 t10015)
(.stop 191 t10664 t10015)))
(.right true 102812500000000000000000000
(.stop 159 t10194 t10014)
(.stop 255 t10194 t10015)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10192 t10012)
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10653 t10029)
(.stop 319 t10653 t10030))
(.right true 102812500000000000000000000
(.stop 127 t10654 t10029)
(.stop 191 t10654 t10030))))
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t10193 t10012)
(.stop 159 t10194 t10012))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10193 t10029)
(.left true 326636962890625000000000000
(.stop 191 t10663 t10030)
(.stop 191 t10664 t10030)))
(.right true 102812500000000000000000000
(.stop 159 t10194 t10029)
(.stop 255 t10194 t10030)))))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10195 t10010)
(.right true 102812500000000000000000000
(.stop 159 t10195 t10014)
(.left true 175727539062500000000000000
(.stop 191 t10665 t10015)
(.stop 255 t10666 t10015))))
(.right true 76250000000000000000000000
(.stop 127 t10195 t10012)
(.right true 102812500000000000000000000
(.stop 159 t10195 t10029)
(.left true 175727539062500000000000000
(.stop 159 t10665 t10030)
(.stop 191 t10666 t10030)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10198 t10010)
(.stop 255 t10200 t10010))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t10198 t10014)
(.left false 687500000000000000000000000
(.stop 191 t10655 t10015)
(.stop 159 t10656 t10015)))
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t10205 t10014)
(.stop 127 t10206 t10014))
(.left false 687500000000000000000000000
(.stop 191 t10205 t10015)
(.stop 159 t10206 t10015)))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t10198 t10012)
(.stop 255 t10200 t10012))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t10198 t10029)
(.left false 687500000000000000000000000
(.stop 159 t10655 t10030)
(.stop 159 t10656 t10030)))
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t10205 t10029)
(.stop 159 t10206 t10029))
(.left false 687500000000000000000000000
(.stop 191 t10205 t10030)
(.stop 159 t10206 t10030)))))))))
(.left true 132265625000000000000000000
(.left false 625000000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10189 t10021)
(.right true 102812500000000000000000000
(.stop 159 t10189 t10037)
(.right false 463750000000000000000000000
(.left true 74316406250000000000000000
(.stop 159 t10661 t10034)
(.stop 191 t10662 t10034))
(.stop 255 t10189 t10036))))
(.right true 76250000000000000000000000
(.stop 127 t10190 t10021)
(.right true 102812500000000000000000000
(.stop 159 t10190 t10037)
(.right false 463750000000000000000000000
(.stop 191 t10190 t10034)
(.stop 191 t10190 t10036)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t10203 t10021)
(.stop 159 t10204 t10021))
(.left true 175727539062500000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10203 t10033)
(.stop 191 t10203 t10034))
(.stop 319 t10203 t10026))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10204 t10033)
(.left false 562500000000000000000000000
(.stop 191 t10659 t10034)
(.stop 159 t10660 t10034)))
(.left false 562500000000000000000000000
(.stop 255 t10659 t10026)
(.stop 191 t10660 t10026)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t10653 t10021)
(.stop 127 t10654 t10021))
(.left false 562500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10653 t10033)
(.stop 255 t10653 t10034))
(.right true 102812500000000000000000000
(.stop 159 t10653 t10035)
(.stop 255 t10653 t10036)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10654 t10033)
(.stop 191 t10654 t10034))
(.stop 319 t10654 t10026))))
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t10193 t10021)
(.stop 255 t10194 t10021))
(.left false 562500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t10193 t10033)
(.left true 326636962890625000000000000
(.stop 191 t10663 t10034)
(.stop 255 t10664 t10034)))
(.right true 102812500000000000000000000
(.stop 255 t10193 t10035)
(.left true 326636962890625000000000000
(.stop 191 t10663 t10036)
(.stop 255 t10664 t10036))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10194 t10033)
(.stop 255 t10194 t10034))
(.right true 102812500000000000000000000
(.stop 191 t10194 t10035)
(.stop 255 t10194 t10036)))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10195 t10021)
(.right true 102812500000000000000000000
(.stop 191 t10195 t10037)
(.right false 463750000000000000000000000
(.left true 175727539062500000000000000
(.stop 159 t10665 t10034)
(.stop 191 t10666 t10034))
(.stop 255 t10195 t10036))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t10198 t10021)
(.left false 687500000000000000000000000
(.stop 191 t10205 t10021)
(.stop 159 t10206 t10021)))
(.left true 291625976562500000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10198 t10033)
(.stop 255 t10198 t10034))
(.right true 102812500000000000000000000
(.stop 159 t10198 t10035)
(.stop 255 t10198 t10036)))
(.right false 463750000000000000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10205 t10033)
(.stop 191 t10205 t10034))
(.stop 255 t10206 t10025))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10205 t10035)
(.stop 191 t10205 t10036))
(.stop 191 t10206 t10026))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10207 t10038)
(.stop 127 t10207 t10039))
(.right true 76250000000000000000000000
(.stop 159 t10208 t10038)
(.stop 95 t10208 t10039)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10211 t10038)
(.stop 127 t10211 t10039))
(.right true 76250000000000000000000000
(.stop 159 t10212 t10038)
(.stop 127 t10212 t10039))))
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10207 t09998)
(.right true 102812500000000000000000000
(.stop 127 t10207 t10040)
(.stop 95 t10207 t10041)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t10209 t09998)
(.stop 127 t10210 t09998))
(.stop 127 t10208 t09999)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10211 t09998)
(.right true 102812500000000000000000000
(.stop 127 t10211 t10040)
(.stop 127 t10211 t10041)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10213 t09998)
(.stop 159 t10214 t09998))
(.right true 102812500000000000000000000
(.stop 127 t10212 t10040)
(.stop 95 t10212 t10041))))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10232 t10000)
(.stop 127 t10233 t10000))
(.right false 165625000000000000000000000
(.stop 159 t10211 t10667)
(.stop 159 t10211 t10668)))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10207 t10002)
(.stop 127 t10207 t10003))
(.right true 102812500000000000000000000
(.stop 159 t10211 t10002)
(.stop 159 t10211 t10003))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10209 t10000)
(.stop 191 t10210 t10000))
(.right true 102812500000000000000000000
(.stop 127 t10208 t10002)
(.stop 95 t10208 t10003)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10213 t10000)
(.left false 593750000000000000000000000
(.stop 159 t10242 t10000)
(.stop 159 t10243 t10000)))
(.right true 102812500000000000000000000
(.stop 159 t10212 t10002)
(.stop 127 t10212 t10003)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t10232 t10004)
(.stop 159 t10233 t10004))
(.stop 319 t10211 t10004))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10207 t10008)
(.stop 191 t10207 t10009))
(.right true 102812500000000000000000000
(.stop 191 t10211 t10008)
(.stop 159 t10211 t10009))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10209 t10004)
(.stop 255 t10210 t10004))
(.right true 102812500000000000000000000
(.stop 159 t10208 t10008)
(.stop 127 t10208 t10009)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10213 t10004)
(.left false 593750000000000000000000000
(.stop 159 t10242 t10004)
(.stop 191 t10243 t10004)))
(.right true 102812500000000000000000000
(.stop 191 t10212 t10008)
(.stop 127 t10212 t10009)))))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10669 t10038)
(.stop 95 t10669 t10039))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t10215 t09998)
(.stop 95 t10216 t09998))
(.stop 95 t10669 t09999)))
(.right false 66250000000000000000000000
(.stop 127 t10219 t09996)
(.right true 76250000000000000000000000
(.stop 95 t10219 t09998)
(.stop 95 t10219 t09999))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10222 t10038)
(.stop 95 t10222 t10039))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t10223 t09998)
(.stop 127 t10224 t09998))
(.stop 127 t10222 t09999)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10225 t10038)
(.stop 95 t10225 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10225 t09998)
(.stop 95 t10225 t09999)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t10215 t10000)
(.stop 127 t10216 t10000))
(.stop 159 t10669 t10001))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t10215 t10004)
(.stop 159 t10216 t10004))
(.left true 587408447265625000000000000
(.stop 127 t10215 t10005)
(.stop 95 t10216 t10005))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10219 t10000)
(.stop 95 t10219 t10001))
(.right true 76250000000000000000000000
(.stop 127 t10219 t10004)
(.stop 95 t10219 t10005))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t10223 t10000)
(.stop 159 t10224 t10000))
(.right true 102812500000000000000000000
(.stop 127 t10222 t10002)
(.stop 95 t10222 t10003)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 319 t10223 t10004)
(.stop 191 t10224 t10004))
(.right true 102812500000000000000000000
(.stop 159 t10222 t10008)
(.stop 95 t10222 t10009))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10225 t10000)
(.stop 95 t10225 t10001))
(.right true 76250000000000000000000000
(.stop 159 t10225 t10004)
(.stop 95 t10225 t10005)))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t10254 t10038)
(.stop 127 t10255 t10038))
(.left false 687500000000000000000000000
(.stop 127 t10254 t10039)
(.stop 127 t10255 t10039)))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10256 t10038)
(.stop 127 t10256 t10039))
(.right true 76250000000000000000000000
(.stop 159 t10259 t10038)
(.stop 127 t10259 t10039))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 159 t10254 t09998)
(.stop 127 t10255 t09998))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t10257 t09998)
(.stop 159 t10258 t09998))
(.right false 99375000000000000000000000
(.stop 159 t10259 t10670)
(.stop 159 t10259 t10671))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10254 t10040)
(.stop 127 t10254 t10041))
(.right true 102812500000000000000000000
(.stop 127 t10255 t10040)
(.stop 127 t10255 t10041)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10256 t10040)
(.stop 95 t10256 t10041))
(.right true 102812500000000000000000000
(.stop 127 t10259 t10040)
(.stop 95 t10259 t10041))))))
(.left false 687500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10262 t10038)
(.stop 127 t10262 t10039))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t10263 t09998)
(.stop 127 t10264 t09998))
(.stop 159 t10262 t09999)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10672 t10038)
(.stop 95 t10672 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10672 t09998)
(.stop 95 t10672 t09999))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10267 t10038)
(.stop 127 t10267 t10039))
(.right true 76250000000000000000000000
(.stop 255 t10267 t09998)
(.stop 127 t10267 t09999)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10268 t10038)
(.stop 95 t10268 t10039))
(.right true 76250000000000000000000000
(.stop 159 t10268 t09998)
(.stop 95 t10268 t09999))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 191 t10254 t10000)
(.stop 159 t10255 t10000))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10257 t10000)
(.right false 165625000000000000000000000
(.stop 159 t10258 t10667)
(.stop 159 t10258 t10668)))
(.right false 165625000000000000000000000
(.stop 191 t10259 t10667)
(.stop 255 t10259 t10668))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10254 t10002)
(.stop 127 t10254 t10003))
(.right true 102812500000000000000000000
(.stop 127 t10255 t10002)
(.stop 127 t10255 t10003)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10256 t10002)
(.stop 127 t10256 t10003))
(.right true 102812500000000000000000000
(.stop 159 t10259 t10002)
(.stop 95 t10259 t10003)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 191 t10254 t10004)
(.stop 159 t10255 t10004))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10257 t10004)
(.stop 319 t10258 t10004))
(.left true 490826416015625000000000000
(.stop 159 t10260 t10004)
(.stop 191 t10261 t10004))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10254 t10008)
(.stop 159 t10254 t10009))
(.right true 102812500000000000000000000
(.stop 159 t10255 t10008)
(.stop 159 t10255 t10009)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10256 t10008)
(.stop 127 t10256 t10009))
(.right true 102812500000000000000000000
(.stop 159 t10259 t10008)
(.stop 127 t10259 t10009))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10263 t10000)
(.stop 191 t10264 t10000))
(.right true 102812500000000000000000000
(.stop 127 t10262 t10002)
(.stop 95 t10262 t10003)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t10269 t10000)
(.stop 159 t10270 t10000))
(.right true 102812500000000000000000000
(.stop 127 t10267 t10002)
(.stop 95 t10267 t10003))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10672 t10000)
(.stop 95 t10672 t10001))
(.right true 76250000000000000000000000
(.stop 191 t10268 t10000)
(.stop 95 t10268 t10001))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10263 t10004)
(.stop 191 t10264 t10004))
(.right true 102812500000000000000000000
(.stop 159 t10262 t10008)
(.stop 95 t10262 t10009)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10269 t10004)
(.stop 191 t10270 t10004))
(.right true 102812500000000000000000000
(.stop 127 t10267 t10008)
(.stop 95 t10267 t10009))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.stop 319 t10672 t10004)
(.stop 95 t10672 t10005))
(.right true 76250000000000000000000000
(.stop 255 t10268 t10004)
(.stop 127 t10268 t10005))))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10232 t10010)
(.stop 191 t10233 t10010))
(.right true 102812500000000000000000000
(.stop 319 t10207 t10014)
(.left true 403902587890625000000000000
(.stop 159 t10232 t10015)
(.stop 127 t10233 t10015))))
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10236 t10010)
(.stop 191 t10237 t10010))
(.right true 102812500000000000000000000
(.stop 255 t10211 t10014)
(.stop 191 t10211 t10015))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10232 t10012)
(.stop 191 t10233 t10012))
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10232 t10029)
(.stop 159 t10233 t10029))
(.left true 403902587890625000000000000
(.stop 191 t10232 t10030)
(.stop 159 t10233 t10030))))
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10236 t10012)
(.stop 191 t10237 t10012))
(.right true 102812500000000000000000000
(.stop 255 t10211 t10029)
(.stop 255 t10211 t10030)))))
(.left false 562500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10209 t10010)
(.left false 531250000000000000000000000
(.stop 159 t10240 t10010)
(.stop 191 t10241 t10010)))
(.right true 102812500000000000000000000
(.stop 191 t10208 t10014)
(.stop 159 t10208 t10015)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.left false 531250000000000000000000000
(.stop 191 t10238 t10012)
(.stop 191 t10239 t10012))
(.left false 531250000000000000000000000
(.stop 191 t10240 t10012)
(.stop 191 t10241 t10012)))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 191 t10209 t10029)
(.stop 127 t10209 t10030))
(.right true 102812500000000000000000000
(.stop 159 t10210 t10029)
(.stop 127 t10210 t10030)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10213 t10010)
(.left false 593750000000000000000000000
(.stop 191 t10242 t10010)
(.stop 191 t10243 t10010)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t10213 t10014)
(.stop 159 t10214 t10014))
(.stop 127 t10212 t10015)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 319 t10213 t10012)
(.left false 593750000000000000000000000
(.stop 255 t10242 t10012)
(.stop 255 t10243 t10012)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10213 t10029)
(.stop 159 t10214 t10029))
(.stop 159 t10212 t10030))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10215 t10010)
(.stop 191 t10216 t10010))
(.left true 587408447265625000000000000
(.stop 159 t10215 t10011)
(.stop 95 t10216 t10011)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t10217 t10012)
(.stop 191 t10218 t10012))
(.stop 191 t10216 t10012))
(.left true 587408447265625000000000000
(.stop 159 t10215 t10013)
(.stop 127 t10216 t10013))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10219 t10010)
(.stop 95 t10219 t10011))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 127 t10220 t10012)
(.stop 95 t10220 t10013))
(.stop 95 t10221 t10407))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 159 t10226 t10010)
(.stop 191 t10227 t10010))
(.stop 255 t10224 t10010))
(.left true 587408447265625000000000000
(.stop 191 t10223 t10011)
(.stop 127 t10224 t10011)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 191 t10226 t10012)
(.stop 191 t10227 t10012))
(.stop 359 t10224 t10012))
(.left true 587408447265625000000000000
(.stop 255 t10223 t10013)
(.stop 127 t10224 t10013))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t10225 t10010)
(.stop 95 t10225 t10011))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10230 t10012)
(.stop 95 t10231 t10012))
(.stop 95 t10225 t10013))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 255 t10232 t10021)
(.right false 463750000000000000000000000
(.stop 191 t10233 t10413)
(.stop 255 t10233 t10414)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 191 t10232 t10033)
(.stop 191 t10233 t10033))
(.left true 403902587890625000000000000
(.stop 255 t10232 t10034)
(.stop 191 t10233 t10034)))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 191 t10232 t10035)
(.stop 255 t10232 t10036))
(.right true 102812500000000000000000000
(.stop 191 t10233 t10035)
(.stop 191 t10233 t10036)))))
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 191 t10236 t10021)
(.stop 319 t10237 t10021))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 359 t10211 t10033)
(.stop 255 t10211 t10034))
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t10236 t10035)
(.stop 191 t10237 t10035))
(.stop 319 t10211 t10036)))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10238 t10413)
(.stop 191 t10238 t10414))
(.right false 463750000000000000000000000
(.stop 191 t10239 t10413)
(.stop 255 t10239 t10414)))
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10240 t10413)
(.stop 255 t10240 t10414))
(.right false 463750000000000000000000000
(.stop 255 t10241 t10413)
(.stop 255 t10241 t10414))))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 191 t10209 t10033)
(.stop 159 t10209 t10034))
(.right true 102812500000000000000000000
(.stop 191 t10210 t10033)
(.stop 127 t10210 t10034)))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 255 t10209 t10035)
(.stop 159 t10209 t10036))
(.left false 531250000000000000000000000
(.stop 191 t10240 t10026)
(.stop 191 t10241 t10026)))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.right false 463750000000000000000000000
(.stop 359 t10213 t10413)
(.left false 593750000000000000000000000
(.stop 255 t10248 t10414)
(.stop 191 t10249 t10414)))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t10242 t10413)
(.stop 255 t10242 t10414))
(.right false 463750000000000000000000000
(.stop 255 t10243 t10413)
(.stop 255 t10243 t10414))))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 191 t10213 t10033)
(.stop 159 t10213 t10034))
(.right true 102812500000000000000000000
(.stop 191 t10214 t10033)
(.stop 127 t10214 t10034)))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 255 t10213 t10035)
(.stop 159 t10213 t10036))
(.right true 102812500000000000000000000
(.stop 191 t10214 t10035)
(.stop 159 t10214 t10036)))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10217 t10413)
(.stop 191 t10217 t10414))
(.right false 463750000000000000000000000
(.stop 191 t10218 t10413)
(.stop 255 t10218 t10414)))
(.left false 531250000000000000000000000
(.stop 255 t10250 t10021)
(.stop 319 t10251 t10021)))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t10215 t10025)
(.stop 127 t10216 t10025))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t10217 t10026)
(.stop 159 t10218 t10026))
(.stop 127 t10216 t10026))))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 159 t10220 t10021)
(.stop 95 t10220 t10022))
(.stop 127 t10221 t10019)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10226 t10413)
(.stop 255 t10226 t10414))
(.right false 463750000000000000000000000
(.stop 191 t10227 t10413)
(.stop 255 t10227 t10414)))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t10228 t10413)
(.stop 191 t10228 t10414))
(.stop 359 t10229 t10021)))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10223 t10025)
(.stop 159 t10224 t10025))
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 159 t10226 t10026)
(.stop 159 t10227 t10026))
(.stop 159 t10224 t10026))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t10230 t10021)
(.stop 127 t10231 t10021))
(.stop 191 t10225 t10022))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t10254 t10010)
(.stop 191 t10255 t10010))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10254 t10014)
(.stop 159 t10254 t10015))
(.right true 102812500000000000000000000
(.stop 159 t10255 t10014)
(.stop 159 t10255 t10015))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10257 t10010)
(.stop 319 t10258 t10010))
(.right true 102812500000000000000000000
(.stop 255 t10256 t10014)
(.stop 127 t10256 t10015)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10260 t10010)
(.stop 255 t10261 t10010))
(.right true 102812500000000000000000000
(.stop 191 t10259 t10014)
(.stop 127 t10259 t10015)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t10254 t10012)
(.stop 191 t10255 t10012))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10254 t10029)
(.stop 159 t10254 t10030))
(.right true 102812500000000000000000000
(.stop 159 t10255 t10029)
(.stop 159 t10255 t10030))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10257 t10012)
(.left false 656250000000000000000000000
(.stop 191 t10273 t10012)
(.stop 191 t10274 t10012)))
(.right true 102812500000000000000000000
(.stop 359 t10256 t10029)
(.stop 127 t10256 t10030)))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10260 t10012)
(.stop 255 t10261 t10012))
(.right true 102812500000000000000000000
(.stop 255 t10259 t10029)
(.stop 127 t10259 t10030))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 319 t10263 t10010)
(.stop 255 t10264 t10010))
(.right true 102812500000000000000000000
(.stop 191 t10262 t10014)
(.stop 95 t10262 t10015)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 359 t10263 t10012)
(.stop 319 t10264 t10012))
(.left true 587408447265625000000000000
(.stop 255 t10263 t10013)
(.stop 159 t10264 t10013))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10269 t10010)
(.stop 191 t10270 t10010))
(.right true 102812500000000000000000000
(.stop 159 t10267 t10014)
(.stop 95 t10267 t10015)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10269 t10012)
(.stop 255 t10270 t10012))
(.right true 102812500000000000000000000
(.stop 159 t10267 t10029)
(.stop 127 t10267 t10030)))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10265 t10010)
(.stop 95 t10266 t10010))
(.stop 127 t10672 t10011))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10265 t10012)
(.stop 127 t10266 t10012))
(.stop 127 t10672 t10013)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10271 t10010)
(.stop 127 t10272 t10010))
(.stop 127 t10268 t10011))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t10271 t10012)
(.stop 127 t10272 t10012))
(.stop 127 t10268 t10013))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.left true 403902587890625000000000000
(.stop 191 t10275 t10021)
(.stop 255 t10276 t10021))
(.stop 319 t10255 t10021))
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t10254 t10033)
(.stop 191 t10254 t10034))
(.right true 102812500000000000000000000
(.stop 255 t10254 t10035)
(.stop 191 t10254 t10036)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10255 t10033)
(.stop 159 t10255 t10034))
(.stop 255 t10255 t10026))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.right false 463750000000000000000000000
(.stop 255 t10257 t10413)
(.stop 255 t10257 t10414))
(.right false 463750000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t10273 t10413)
(.stop 191 t10274 t10413))
(.left false 656250000000000000000000000
(.stop 255 t10273 t10414)
(.stop 255 t10274 t10414))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t10257 t10033)
(.stop 191 t10258 t10033))
(.stop 159 t10256 t10034))
(.left true 490826416015625000000000000
(.stop 255 t10257 t10026)
(.stop 319 t10258 t10026))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10260 t10021)
(.right false 463750000000000000000000000
(.stop 255 t10261 t10413)
(.stop 255 t10261 t10414)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t10259 t10033)
(.stop 159 t10259 t10034))
(.right true 102812500000000000000000000
(.stop 255 t10259 t10035)
(.stop 159 t10259 t10036))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10283 t10413)
(.stop 255 t10283 t10414))
(.stop 319 t10284 t10021))
(.left false 656250000000000000000000000
(.stop 319 t10285 t10021)
(.stop 255 t10286 t10021)))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10263 t10025)
(.stop 159 t10264 t10025))
(.left true 587408447265625000000000000
(.stop 255 t10263 t10026)
(.stop 159 t10264 t10026))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.stop 255 t10269 t10413)
(.stop 255 t10269 t10414))
(.left false 718750000000000000000000000
(.stop 255 t10289 t10021)
(.stop 191 t10290 t10021)))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t10269 t10025)
(.stop 159 t10270 t10025))
(.left true 587408447265625000000000000
(.stop 191 t10269 t10026)
(.stop 159 t10270 t10026)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 359 t10265 t10021)
(.stop 127 t10266 t10021))
(.left true 693648681640625000000000000
(.stop 159 t10265 t10022)
(.stop 95 t10266 t10022)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t10271 t10021)
(.stop 159 t10272 t10021))
(.right false 463750000000000000000000000
(.stop 159 t10268 t10025)
(.stop 159 t10268 t10026)))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 562500000000000000000000000
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t10291 t10387)
(.stop 47 t10292 t10387))
(.left true 871118164062500000000000000
(.stop 95 t10291 t10393)
(.stop 47 t10292 t10393)))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10293 t10387)
(.stop 47 t10294 t10387))
(.left true 871118164062500000000000000
(.stop 95 t10293 t10393)
(.stop 47 t10294 t10393))))
(.stop 47 t10295 t10490))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10291 t10492)
(.stop 47 t10292 t10492))
(.left true 871118164062500000000000000
(.stop 95 t10293 t10492)
(.stop 63 t10294 t10492)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10291 t10019)
(.stop 47 t10292 t10019))
(.left true 871118164062500000000000000
(.stop 95 t10293 t10019)
(.stop 63 t10294 t10019))))
(.stop 63 t10295 t10507)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10296 t10387)
(.stop 63 t10297 t10387))
(.left true 871118164062500000000000000
(.stop 127 t10298 t10387)
(.stop 63 t10299 t10387)))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t10296 t10388)
(.stop 95 t10296 t10390))
(.stop 63 t10297 t10393))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t10298 t10388)
(.stop 95 t10298 t10390))
(.stop 63 t10299 t10393))))
(.stop 63 t10300 t10490))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.stop 159 t10296 t10492)
(.stop 63 t10297 t10492))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t10298 t10411)
(.stop 127 t10298 t10407))
(.stop 63 t10299 t10492)))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t10296 t10019)
(.stop 63 t10297 t10019))
(.left true 871118164062500000000000000
(.stop 159 t10298 t10019)
(.stop 63 t10299 t10019))))
(.left false 687500000000000000000000000
(.stop 47 t10673 t10507)
(.stop 63 t10674 t10507)))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t10675 t10508)
(.stop 23 t10676 t10508))
(.left true 1619628906250000000000000000
(.stop 47 t10302 t10508)
(.stop 23 t10303 t10508)))
(.left false 625000000000000000000000000
(.stop 23 t10304 t10508)
(.stop 23 t10305 t10508)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t10306 t10508)
(.stop 15 t10307 t10508))
(.left false 625000000000000000000000000
(.stop 15 t10308 t10508)
(.stop 15 t10309 t10508)))))
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10310 t10038)
(.left false 875000000000000000000000000
(.stop 127 t10677 t10039)
(.stop 127 t10678 t10039)))
(.right true 76250000000000000000000000
(.stop 95 t10310 t09998)
(.left false 875000000000000000000000000
(.stop 255 t10677 t09999)
(.stop 159 t10678 t09999))))
(.left false 875000000000000000000000000
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10311 t10038)
(.stop 191 t10311 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10312 t10038)
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10679 t10648)
(.stop 127 t10679 t10649))
(.right true 102812500000000000000000000
(.stop 127 t10680 t10648)
(.stop 127 t10680 t10649)))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10311 t09998)
(.stop 255 t10312 t09998))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10311 t10040)
(.stop 127 t10311 t10041))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10315 t10040)
(.stop 127 t10316 t10040))
(.left false 812500000000000000000000000
(.stop 159 t10679 t10041)
(.stop 127 t10680 t10041))))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t10313 t10038)
(.stop 127 t10313 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10314 t10038)
(.left false 937500000000000000000000000
(.stop 159 t10681 t10039)
(.stop 127 t10682 t10039))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t10313 t09998)
(.stop 127 t10314 t09998))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t10313 t10040)
(.stop 127 t10313 t10041))
(.right true 102812500000000000000000000
(.stop 127 t10314 t10040)
(.left false 937500000000000000000000000
(.stop 127 t10681 t10041)
(.stop 127 t10682 t10041))))))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10310 t10000)
(.right true 102812500000000000000000000
(.stop 127 t10310 t10002)
(.left false 875000000000000000000000000
(.stop 127 t10677 t10003)
(.stop 127 t10678 t10003))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t10311 t10000)
(.left true 291625976562500000000000000
(.stop 127 t10315 t10000)
(.stop 159 t10316 t10000)))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10311 t10002)
(.right false 165625000000000000000000000
(.stop 127 t10311 t10521)
(.stop 127 t10311 t10522)))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t10312 t10683)
(.stop 191 t10312 t10684))
(.right false 165625000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t10679 t10521)
(.stop 127 t10680 t10521))
(.left true 291625976562500000000000000
(.stop 127 t10315 t10522)
(.stop 159 t10316 t10522))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t10313 t10000)
(.stop 159 t10314 t10000))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10313 t10002)
(.stop 159 t10313 t10003))
(.right true 102812500000000000000000000
(.stop 191 t10314 t10002)
(.right false 165625000000000000000000000
(.stop 159 t10314 t10521)
(.stop 159 t10314 t10522)))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10310 t10004)
(.right true 102812500000000000000000000
(.stop 159 t10310 t10008)
(.left false 875000000000000000000000000
(.stop 159 t10677 t10009)
(.stop 159 t10678 t10009))))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10311 t10004)
(.right true 102812500000000000000000000
(.stop 127 t10311 t10008)
(.right false 231875000000000000000000000
(.stop 159 t10311 t10515)
(.stop 159 t10311 t10516))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10315 t10004)
(.stop 159 t10316 t10004))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10315 t10008)
(.stop 159 t10316 t10008))
(.left true 291625976562500000000000000
(.stop 255 t10315 t10009)
(.left false 812500000000000000000000000
(.stop 159 t10685 t10009)
(.stop 127 t10686 t10009))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t10313 t10004)
(.stop 159 t10314 t10004))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10313 t10008)
(.stop 191 t10313 t10009))
(.right true 102812500000000000000000000
(.stop 191 t10314 t10008)
(.left false 937500000000000000000000000
(.stop 159 t10681 t10009)
(.stop 159 t10682 t10009)))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10310 t10010)
(.right true 102812500000000000000000000
(.stop 159 t10310 t10014)
(.left false 875000000000000000000000000
(.stop 191 t10677 t10015)
(.stop 159 t10678 t10015))))
(.right true 76250000000000000000000000
(.stop 127 t10310 t10012)
(.right true 102812500000000000000000000
(.stop 159 t10310 t10029)
(.left false 875000000000000000000000000
(.stop 191 t10677 t10030)
(.stop 159 t10678 t10030)))))
(.left false 875000000000000000000000000
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10311 t10010)
(.right true 102812500000000000000000000
(.stop 127 t10311 t10014)
(.left true 175727539062500000000000000
(.stop 159 t10687 t10015)
(.stop 159 t10688 t10015))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10315 t10010)
(.stop 159 t10316 t10010))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10315 t10014)
(.stop 159 t10316 t10014))
(.left true 291625976562500000000000000
(.stop 191 t10315 t10015)
(.stop 255 t10316 t10015)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10311 t10012)
(.right true 102812500000000000000000000
(.stop 127 t10311 t10029)
(.stop 255 t10311 t10030)))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10315 t10012)
(.stop 159 t10316 t10012))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10315 t10029)
(.stop 191 t10315 t10030))
(.right true 102812500000000000000000000
(.stop 159 t10316 t10029)
(.stop 191 t10316 t10030))))))
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10313 t10010)
(.right true 102812500000000000000000000
(.stop 127 t10313 t10014)
(.stop 191 t10313 t10015)))
(.right true 76250000000000000000000000
(.stop 159 t10314 t10010)
(.right true 102812500000000000000000000
(.stop 191 t10314 t10014)
(.left true 291625976562500000000000000
(.stop 159 t10317 t10015)
(.stop 159 t10318 t10015)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10313 t10012)
(.right true 102812500000000000000000000
(.stop 127 t10313 t10029)
(.stop 159 t10313 t10030)))
(.right true 76250000000000000000000000
(.stop 159 t10314 t10012)
(.right true 102812500000000000000000000
(.stop 159 t10314 t10029)
(.stop 255 t10314 t10030)))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10310 t10021)
(.right true 102812500000000000000000000
(.stop 191 t10310 t10037)
(.left false 875000000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10677 t10034)
(.stop 159 t10677 t10036))
(.right false 463750000000000000000000000
(.stop 159 t10678 t10034)
(.stop 159 t10678 t10036)))))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10311 t10021)
(.right true 102812500000000000000000000
(.stop 159 t10311 t10037)
(.right false 463750000000000000000000000
(.stop 191 t10311 t10034)
(.stop 191 t10311 t10036))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10315 t10021)
(.stop 191 t10316 t10021))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t10315 t10037)
(.right false 463750000000000000000000000
(.stop 159 t10315 t10034)
(.stop 159 t10315 t10036)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10316 t10033)
(.stop 191 t10316 t10034))
(.right true 102812500000000000000000000
(.stop 159 t10316 t10035)
(.stop 191 t10316 t10036))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10313 t10021)
(.right true 102812500000000000000000000
(.stop 159 t10313 t10037)
(.right false 463750000000000000000000000
(.stop 159 t10313 t10034)
(.stop 159 t10313 t10036))))
(.right true 76250000000000000000000000
(.stop 255 t10314 t10021)
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t10317 t10037)
(.stop 159 t10318 t10037))
(.left true 291625976562500000000000000
(.stop 191 t10317 t10689)
(.stop 191 t10318 t10689)))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t10319 t10038)
(.left false 812500000000000000000000000
(.stop 127 t10322 t10038)
(.stop 127 t10323 t10038)))
(.left false 812500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t10320 t10039)
(.stop 127 t10322 t10039))
(.left true 446157226562500000000000000
(.stop 127 t10321 t10039)
(.stop 127 t10323 t10039))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 127 t10320 t09998)
(.stop 127 t10321 t09998))
(.left false 812500000000000000000000000
(.stop 159 t10322 t09998)
(.stop 127 t10323 t09998)))
(.left false 812500000000000000000000000
(.left true 446157226562500000000000000
(.stop 191 t10320 t09999)
(.stop 159 t10322 t09999))
(.left true 446157226562500000000000000
(.stop 159 t10321 t09999)
(.stop 127 t10323 t09999)))))
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10324 t10038)
(.stop 127 t10324 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10325 t10038)
(.stop 95 t10325 t10039)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10324 t09998)
(.stop 127 t10324 t09999))
(.right true 76250000000000000000000000
(.stop 127 t10325 t09998)
(.stop 95 t10325 t09999))))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10326 t10038)
(.stop 95 t10326 t10039))
(.right true 76250000000000000000000000
(.stop 127 t10327 t10038)
(.stop 95 t10327 t10039)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10326 t09998)
(.stop 127 t10326 t09999))
(.right true 76250000000000000000000000
(.stop 127 t10327 t09998)
(.stop 95 t10327 t09999))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 159 t10320 t10000)
(.stop 127 t10321 t10000))
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t10322 t10667)
(.stop 159 t10322 t10668))
(.stop 159 t10323 t10000)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t10320 t10002)
(.stop 127 t10321 t10002))
(.left false 812500000000000000000000000
(.stop 127 t10320 t10003)
(.stop 127 t10321 t10003)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t10322 t10002)
(.stop 95 t10322 t10003))
(.stop 255 t10323 t10001))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 159 t10320 t10004)
(.stop 127 t10321 t10004))
(.left false 812500000000000000000000000
(.stop 255 t10322 t10004)
(.stop 191 t10323 t10004)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t10320 t10008)
(.stop 127 t10321 t10008))
(.left false 812500000000000000000000000
(.stop 127 t10320 t10009)
(.stop 127 t10321 t10009)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10322 t10008)
(.stop 127 t10322 t10009))
(.stop 191 t10323 t10005)))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t10324 t10000)
(.stop 159 t10326 t10000))
(.left false 812500000000000000000000000
(.stop 191 t10324 t10001)
(.stop 127 t10326 t10001)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10325 t10000)
(.stop 95 t10325 t10001))
(.right true 76250000000000000000000000
(.stop 127 t10327 t10000)
(.stop 95 t10327 t10001))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t10324 t10004)
(.stop 159 t10324 t10005))
(.right true 76250000000000000000000000
(.stop 191 t10326 t10004)
(.stop 127 t10326 t10005)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10325 t10004)
(.stop 127 t10325 t10005))
(.right true 76250000000000000000000000
(.stop 159 t10327 t10004)
(.stop 127 t10327 t10005)))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t10328 t10038)
(.stop 127 t10331 t10038))
(.left false 937500000000000000000000000
(.stop 191 t10328 t10039)
(.stop 127 t10331 t10039)))
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t10329 t09998)
(.stop 127 t10330 t09998))
(.stop 159 t10331 t09998))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t10329 t09999)
(.stop 127 t10330 t09999))
(.left true 446157226562500000000000000
(.stop 127 t10352 t09999)
(.stop 127 t10333 t09999)))))
(.left false 937500000000000000000000000
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10334 t10038)
(.stop 95 t10334 t10039))
(.stop 191 t10335 t09996))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10334 t09998)
(.stop 95 t10334 t09999))
(.right true 76250000000000000000000000
(.stop 127 t10335 t09998)
(.stop 95 t10335 t09999))))
(.right false 66250000000000000000000000
(.left true 639321289062500000000000000
(.stop 159 t10336 t09996)
(.stop 127 t10337 t09996))
(.right true 76250000000000000000000000
(.stop 159 t10690 t09998)
(.stop 159 t10690 t09999)))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t10332 t10000)
(.left false 937500000000000000000000000
(.stop 127 t10330 t10000)
(.stop 127 t10333 t10000)))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t10329 t10002)
(.stop 127 t10329 t10003))
(.stop 127 t10330 t10001))
(.right true 102812500000000000000000000
(.stop 127 t10331 t10002)
(.stop 127 t10331 t10003))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t10332 t10004)
(.left false 937500000000000000000000000
(.stop 159 t10330 t10004)
(.stop 127 t10333 t10004)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t10332 t10008)
(.stop 159 t10332 t10009))
(.left false 937500000000000000000000000
(.stop 127 t10330 t10005)
(.stop 127 t10333 t10005)))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t10334 t10000)
(.stop 127 t10335 t10000))
(.left true 639321289062500000000000000
(.stop 127 t10334 t10001)
(.stop 95 t10335 t10001)))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.stop 127 t10336 t10000)
(.stop 127 t10337 t10000))
(.left true 639321289062500000000000000
(.stop 95 t10336 t10001)
(.stop 95 t10337 t10001))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 159 t10334 t10004)
(.stop 127 t10334 t10005))
(.right true 76250000000000000000000000
(.stop 127 t10335 t10004)
(.stop 95 t10335 t10005)))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10336 t10004)
(.stop 127 t10336 t10005))
(.right true 76250000000000000000000000
(.stop 127 t10337 t10004)
(.stop 95 t10337 t10005))))))))
(.left false 875000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 159 t10320 t10010)
(.stop 127 t10321 t10010))
(.left false 812500000000000000000000000
(.stop 319 t10322 t10010)
(.stop 191 t10323 t10010)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 255 t10319 t10014)
(.stop 255 t10319 t10015))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10322 t10014)
(.stop 127 t10322 t10015))
(.stop 191 t10323 t10011))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t10320 t10012)
(.stop 159 t10321 t10012))
(.left false 812500000000000000000000000
(.stop 191 t10320 t10013)
(.stop 159 t10321 t10013)))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 319 t10322 t10012)
(.stop 255 t10323 t10012))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t10322 t10029)
(.stop 127 t10322 t10030))
(.stop 191 t10323 t10013)))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t10324 t10010)
(.stop 191 t10324 t10011))
(.right true 76250000000000000000000000
(.stop 191 t10326 t10010)
(.stop 127 t10326 t10011)))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.stop 319 t10324 t10012)
(.stop 191 t10324 t10013))
(.right true 76250000000000000000000000
(.stop 255 t10326 t10012)
(.stop 159 t10326 t10013))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10325 t10010)
(.stop 127 t10325 t10011))
(.right true 76250000000000000000000000
(.stop 255 t10325 t10012)
(.stop 127 t10325 t10013)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10327 t10010)
(.stop 127 t10327 t10011))
(.right true 76250000000000000000000000
(.stop 191 t10327 t10012)
(.stop 127 t10327 t10013))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t10320 t10021)
(.stop 159 t10321 t10021))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t10320 t10025)
(.stop 191 t10320 t10026))
(.right false 463750000000000000000000000
(.stop 159 t10321 t10025)
(.stop 159 t10321 t10026))))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t10338 t10021)
(.stop 255 t10339 t10021))
(.left true 490826416015625000000000000
(.stop 159 t10340 t10021)
(.stop 255 t10341 t10021)))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t10322 t10033)
(.stop 127 t10322 t10034))
(.right true 102812500000000000000000000
(.stop 191 t10322 t10035)
(.stop 127 t10322 t10036)))
(.right false 463750000000000000000000000
(.stop 191 t10323 t10025)
(.stop 191 t10323 t10026)))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 319 t10342 t10021)
(.stop 255 t10343 t10021))
(.right false 463750000000000000000000000
(.stop 191 t10324 t10025)
(.stop 191 t10324 t10026)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t10350 t10021)
(.stop 191 t10351 t10021))
(.right false 463750000000000000000000000
(.stop 159 t10326 t10025)
(.stop 159 t10326 t10026))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t10344 t10021)
(.stop 159 t10345 t10021))
(.right false 463750000000000000000000000
(.stop 127 t10325 t10025)
(.stop 159 t10325 t10026)))
(.right true 76250000000000000000000000
(.stop 255 t10327 t10021)
(.stop 191 t10327 t10022))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t10332 t10010)
(.left false 937500000000000000000000000
(.stop 159 t10330 t10010)
(.stop 127 t10333 t10010)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t10332 t10014)
(.stop 159 t10332 t10015))
(.left false 937500000000000000000000000
(.stop 127 t10330 t10011)
(.stop 127 t10333 t10011))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t10332 t10012)
(.left false 937500000000000000000000000
(.stop 159 t10330 t10012)
(.stop 127 t10333 t10012)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t10332 t10029)
(.stop 159 t10332 t10030))
(.left false 937500000000000000000000000
(.stop 159 t10330 t10013)
(.stop 127 t10333 t10013)))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10334 t10010)
(.stop 127 t10334 t10011))
(.right true 76250000000000000000000000
(.stop 127 t10336 t10010)
(.stop 127 t10336 t10011)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t10335 t10010)
(.stop 95 t10335 t10011))
(.right true 76250000000000000000000000
(.stop 127 t10337 t10010)
(.stop 95 t10337 t10011))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10334 t10012)
(.stop 127 t10334 t10013))
(.right true 76250000000000000000000000
(.stop 159 t10336 t10012)
(.stop 127 t10336 t10013)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t10335 t10012)
(.stop 127 t10335 t10013))
(.right true 76250000000000000000000000
(.stop 127 t10337 t10012)
(.stop 95 t10337 t10013))))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 255 t10332 t10021)
(.left false 937500000000000000000000000
(.stop 255 t10330 t10021)
(.stop 159 t10333 t10021)))
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.stop 255 t10332 t10025)
(.stop 191 t10332 t10026))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t10330 t10025)
(.stop 159 t10330 t10026))
(.stop 191 t10333 t10022))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 255 t10334 t10021)
(.right false 463750000000000000000000000
(.stop 127 t10334 t10025)
(.stop 159 t10334 t10026)))
(.right true 76250000000000000000000000
(.stop 191 t10336 t10021)
(.stop 159 t10336 t10022)))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t10335 t10021)
(.stop 159 t10335 t10022))
(.right true 76250000000000000000000000
(.stop 159 t10337 t10021)
(.stop 127 t10337 t10022))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.stop 159 t10353 t10387)
(.stop 63 t10354 t10387))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10355 t09996)
(.stop 95 t10355 t09997))
(.stop 63 t10356 t10387)))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 127 t10353 t10388)
(.stop 127 t10353 t10390))
(.stop 63 t10354 t10393))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 127 t10355 t10388)
(.stop 127 t10355 t10390))
(.stop 63 t10356 t10393))))
(.left false 812500000000000000000000000
(.stop 63 t10358 t10490)
(.stop 63 t10359 t10490)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t10353 t10411)
(.stop 127 t10353 t10407))
(.stop 63 t10354 t10492))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t10355 t10411)
(.stop 127 t10355 t10407))
(.stop 95 t10356 t10492)))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10353 t10021)
(.stop 95 t10353 t10022))
(.stop 63 t10354 t10019))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10355 t10021)
(.stop 95 t10355 t10022))
(.stop 95 t10356 t10019))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t10358 t10492)
(.stop 63 t10359 t10492))
(.stop 127 t10357 t10019))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10360 t09996)
(.stop 95 t10360 t09997))
(.stop 63 t10361 t10387))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t10362 t09996)
(.stop 95 t10362 t09997))
(.stop 63 t10363 t10387)))
(.left false 937500000000000000000000000
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t10360 t10388)
(.stop 63 t10361 t10388))
(.left true 871118164062500000000000000
(.stop 127 t10360 t10390)
(.stop 63 t10361 t10390)))
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t10362 t10388)
(.stop 63 t10363 t10388))
(.left true 871118164062500000000000000
(.stop 127 t10362 t10390)
(.stop 63 t10363 t10390)))))
(.left false 937500000000000000000000000
(.stop 63 t10364 t10490)
(.stop 95 t10365 t10490)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t10360 t10411)
(.stop 127 t10360 t10407))
(.stop 95 t10361 t10492))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 127 t10362 t10411)
(.stop 127 t10362 t10407))
(.stop 95 t10363 t10492)))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.stop 127 t10360 t10021)
(.stop 95 t10360 t10022))
(.stop 95 t10361 t10019))
(.left true 871118164062500000000000000
(.stop 191 t10362 t10019)
(.stop 95 t10363 t10019))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t10364 t10492)
(.stop 63 t10365 t10492))
(.left false 937500000000000000000000000
(.stop 63 t10364 t10019)
(.stop 63 t10365 t10019))))))))
(.left true 2836562500000000000000000000
(.left false 875000000000000000000000000
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t10366 t10508)
(.stop 31 t10367 t10508))
(.stop 31 t10368 t10508))
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t10369 t10490)
(.stop 47 t10369 t10507))
(.stop 31 t10370 t10508))
(.left true 2392285156250000000000000000
(.stop 23 t10371 t10508)
(.stop 23 t10372 t10508))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t10373 t10508)
(.stop 15 t10374 t10508))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t10375 t10508)
(.stop 15 t10376 t10508))
(.left true 4401191406250000000000000000
(.stop 15 t10377 t10508)
(.stop 11 t10378 t10508))))))))

theorem tree00_ok : Route.test 92 359 63389574566711 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R024
