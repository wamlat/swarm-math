import Subthree.CheckedTree
import Subthree.Sides.Part163
import Subthree.Sides.Part164
import Subthree.Sides.Part165
import Subthree.Sides.Part166
import Subthree.Sides.Part167
import Subthree.Sides.Part168
import Subthree.Sides.Part169
import Subthree.Sides.Part170
import Subthree.Sides.Part171
import Subthree.Sides.Part172
import Subthree.Sides.Part173
import Subthree.Sides.Part174
import Subthree.Sides.Part175
import Subthree.Sides.Part176
import Subthree.Sides.Part177

/-! All 5491 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R029
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b1,15,9,0,89225057,62786558739394⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨300,92,0,0⟩
def gy : Grid := ⟨180,92,0,0⟩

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

def t12956 : Card gx false := ⟨Group163.side12956,Group163.side12956_sound⟩
def t12957 : Card gy true := ⟨Group163.side12957,Group163.side12957_sound⟩
def t12958 : Card gx false := ⟨Group163.side12958,Group163.side12958_sound⟩
def t12959 : Card gy true := ⟨Group163.side12959,Group163.side12959_sound⟩
def t12960 : Card gy true := ⟨Group163.side12960,Group163.side12960_sound⟩
def t12961 : Card gx false := ⟨Group163.side12961,Group163.side12961_sound⟩
def t12962 : Card gy true := ⟨Group163.side12962,Group163.side12962_sound⟩
def t12963 : Card gx false := ⟨Group163.side12963,Group163.side12963_sound⟩
def t12964 : Card gy true := ⟨Group163.side12964,Group163.side12964_sound⟩
def t12965 : Card gy true := ⟨Group163.side12965,Group163.side12965_sound⟩
def t12966 : Card gx false := ⟨Group163.side12966,Group163.side12966_sound⟩
def t12967 : Card gx false := ⟨Group163.side12967,Group163.side12967_sound⟩
def t12968 : Card gx false := ⟨Group163.side12968,Group163.side12968_sound⟩
def t12969 : Card gx false := ⟨Group163.side12969,Group163.side12969_sound⟩
def t12970 : Card gx false := ⟨Group163.side12970,Group163.side12970_sound⟩
def t12971 : Card gy true := ⟨Group163.side12971,Group163.side12971_sound⟩
def t12972 : Card gy true := ⟨Group163.side12972,Group163.side12972_sound⟩
def t12973 : Card gy true := ⟨Group163.side12973,Group163.side12973_sound⟩
def t12974 : Card gy true := ⟨Group163.side12974,Group163.side12974_sound⟩
def t12975 : Card gy true := ⟨Group163.side12975,Group163.side12975_sound⟩
def t12976 : Card gy true := ⟨Group163.side12976,Group163.side12976_sound⟩
def t12977 : Card gy true := ⟨Group163.side12977,Group163.side12977_sound⟩
def t12978 : Card gy true := ⟨Group163.side12978,Group163.side12978_sound⟩
def t12979 : Card gy true := ⟨Group163.side12979,Group163.side12979_sound⟩
def t12980 : Card gy true := ⟨Group163.side12980,Group163.side12980_sound⟩
def t12981 : Card gy true := ⟨Group163.side12981,Group163.side12981_sound⟩
def t12982 : Card gy true := ⟨Group163.side12982,Group163.side12982_sound⟩
def t12983 : Card gy true := ⟨Group163.side12983,Group163.side12983_sound⟩
def t12984 : Card gx false := ⟨Group163.side12984,Group163.side12984_sound⟩
def t12985 : Card gy true := ⟨Group163.side12985,Group163.side12985_sound⟩
def t12986 : Card gx false := ⟨Group163.side12986,Group163.side12986_sound⟩
def t12987 : Card gy true := ⟨Group163.side12987,Group163.side12987_sound⟩
def t12988 : Card gy true := ⟨Group163.side12988,Group163.side12988_sound⟩
def t12989 : Card gy true := ⟨Group163.side12989,Group163.side12989_sound⟩
def t12990 : Card gy true := ⟨Group163.side12990,Group163.side12990_sound⟩
def t12991 : Card gy true := ⟨Group163.side12991,Group163.side12991_sound⟩
def t12992 : Card gy true := ⟨Group163.side12992,Group163.side12992_sound⟩
def t12993 : Card gy true := ⟨Group163.side12993,Group163.side12993_sound⟩
def t12994 : Card gy true := ⟨Group163.side12994,Group163.side12994_sound⟩
def t12995 : Card gy true := ⟨Group163.side12995,Group163.side12995_sound⟩
def t12996 : Card gy true := ⟨Group163.side12996,Group163.side12996_sound⟩
def t12997 : Card gy true := ⟨Group163.side12997,Group163.side12997_sound⟩
def t12998 : Card gy true := ⟨Group163.side12998,Group163.side12998_sound⟩
def t12999 : Card gy true := ⟨Group163.side12999,Group163.side12999_sound⟩
def t13000 : Card gx false := ⟨Group163.side13000,Group163.side13000_sound⟩
def t13001 : Card gx false := ⟨Group163.side13001,Group163.side13001_sound⟩
def t13002 : Card gx false := ⟨Group163.side13002,Group163.side13002_sound⟩
def t13003 : Card gx false := ⟨Group163.side13003,Group163.side13003_sound⟩
def t13004 : Card gx false := ⟨Group163.side13004,Group163.side13004_sound⟩
def t13005 : Card gx false := ⟨Group163.side13005,Group163.side13005_sound⟩
def t13006 : Card gy true := ⟨Group163.side13006,Group163.side13006_sound⟩
def t13007 : Card gy true := ⟨Group163.side13007,Group163.side13007_sound⟩
def t13008 : Card gy true := ⟨Group163.side13008,Group163.side13008_sound⟩
def t13009 : Card gy true := ⟨Group163.side13009,Group163.side13009_sound⟩
def t13010 : Card gx false := ⟨Group163.side13010,Group163.side13010_sound⟩
def t13011 : Card gy true := ⟨Group163.side13011,Group163.side13011_sound⟩
def t13012 : Card gy true := ⟨Group163.side13012,Group163.side13012_sound⟩
def t13013 : Card gx false := ⟨Group163.side13013,Group163.side13013_sound⟩
def t13014 : Card gy true := ⟨Group164.side13014,Group164.side13014_sound⟩
def t13015 : Card gy true := ⟨Group164.side13015,Group164.side13015_sound⟩
def t13016 : Card gx false := ⟨Group164.side13016,Group164.side13016_sound⟩
def t13017 : Card gx false := ⟨Group164.side13017,Group164.side13017_sound⟩
def t13018 : Card gy true := ⟨Group164.side13018,Group164.side13018_sound⟩
def t13019 : Card gy true := ⟨Group164.side13019,Group164.side13019_sound⟩
def t13020 : Card gx false := ⟨Group164.side13020,Group164.side13020_sound⟩
def t13021 : Card gx false := ⟨Group164.side13021,Group164.side13021_sound⟩
def t13022 : Card gx false := ⟨Group164.side13022,Group164.side13022_sound⟩
def t13023 : Card gx false := ⟨Group164.side13023,Group164.side13023_sound⟩
def t13024 : Card gx false := ⟨Group164.side13024,Group164.side13024_sound⟩
def t13025 : Card gx false := ⟨Group164.side13025,Group164.side13025_sound⟩
def t13026 : Card gx false := ⟨Group164.side13026,Group164.side13026_sound⟩
def t13027 : Card gx false := ⟨Group164.side13027,Group164.side13027_sound⟩
def t13028 : Card gx false := ⟨Group164.side13028,Group164.side13028_sound⟩
def t13029 : Card gx false := ⟨Group164.side13029,Group164.side13029_sound⟩
def t13030 : Card gx false := ⟨Group164.side13030,Group164.side13030_sound⟩
def t13031 : Card gx false := ⟨Group164.side13031,Group164.side13031_sound⟩
def t13032 : Card gx false := ⟨Group164.side13032,Group164.side13032_sound⟩
def t13033 : Card gx false := ⟨Group164.side13033,Group164.side13033_sound⟩
def t13034 : Card gx false := ⟨Group164.side13034,Group164.side13034_sound⟩
def t13035 : Card gx false := ⟨Group164.side13035,Group164.side13035_sound⟩
def t13036 : Card gx false := ⟨Group164.side13036,Group164.side13036_sound⟩
def t13037 : Card gx false := ⟨Group164.side13037,Group164.side13037_sound⟩
def t13038 : Card gx false := ⟨Group164.side13038,Group164.side13038_sound⟩
def t13039 : Card gx false := ⟨Group164.side13039,Group164.side13039_sound⟩
def t13040 : Card gx false := ⟨Group164.side13040,Group164.side13040_sound⟩
def t13041 : Card gx false := ⟨Group164.side13041,Group164.side13041_sound⟩
def t13042 : Card gx false := ⟨Group164.side13042,Group164.side13042_sound⟩
def t13043 : Card gy true := ⟨Group164.side13043,Group164.side13043_sound⟩
def t13044 : Card gx false := ⟨Group164.side13044,Group164.side13044_sound⟩
def t13045 : Card gx false := ⟨Group164.side13045,Group164.side13045_sound⟩
def t13046 : Card gx false := ⟨Group164.side13046,Group164.side13046_sound⟩
def t13047 : Card gx false := ⟨Group164.side13047,Group164.side13047_sound⟩
def t13048 : Card gy true := ⟨Group164.side13048,Group164.side13048_sound⟩
def t13049 : Card gy true := ⟨Group164.side13049,Group164.side13049_sound⟩
def t13050 : Card gx false := ⟨Group164.side13050,Group164.side13050_sound⟩
def t13051 : Card gx false := ⟨Group164.side13051,Group164.side13051_sound⟩
def t13052 : Card gx false := ⟨Group164.side13052,Group164.side13052_sound⟩
def t13053 : Card gx false := ⟨Group164.side13053,Group164.side13053_sound⟩
def t13054 : Card gx false := ⟨Group164.side13054,Group164.side13054_sound⟩
def t13055 : Card gx false := ⟨Group164.side13055,Group164.side13055_sound⟩
def t13056 : Card gx false := ⟨Group164.side13056,Group164.side13056_sound⟩
def t13057 : Card gx false := ⟨Group164.side13057,Group164.side13057_sound⟩
def t13058 : Card gx false := ⟨Group164.side13058,Group164.side13058_sound⟩
def t13059 : Card gx false := ⟨Group164.side13059,Group164.side13059_sound⟩
def t13060 : Card gx false := ⟨Group164.side13060,Group164.side13060_sound⟩
def t13061 : Card gx false := ⟨Group164.side13061,Group164.side13061_sound⟩
def t13062 : Card gx false := ⟨Group164.side13062,Group164.side13062_sound⟩
def t13063 : Card gx false := ⟨Group164.side13063,Group164.side13063_sound⟩
def t13064 : Card gx false := ⟨Group164.side13064,Group164.side13064_sound⟩
def t13065 : Card gx false := ⟨Group164.side13065,Group164.side13065_sound⟩
def t13066 : Card gx false := ⟨Group164.side13066,Group164.side13066_sound⟩
def t13067 : Card gx false := ⟨Group164.side13067,Group164.side13067_sound⟩
def t13068 : Card gx false := ⟨Group164.side13068,Group164.side13068_sound⟩
def t13069 : Card gx false := ⟨Group164.side13069,Group164.side13069_sound⟩
def t13070 : Card gx false := ⟨Group164.side13070,Group164.side13070_sound⟩
def t13071 : Card gx false := ⟨Group164.side13071,Group164.side13071_sound⟩
def t13072 : Card gx false := ⟨Group164.side13072,Group164.side13072_sound⟩
def t13073 : Card gx false := ⟨Group164.side13073,Group164.side13073_sound⟩
def t13074 : Card gx false := ⟨Group164.side13074,Group164.side13074_sound⟩
def t13075 : Card gx false := ⟨Group164.side13075,Group164.side13075_sound⟩
def t13076 : Card gx false := ⟨Group164.side13076,Group164.side13076_sound⟩
def t13077 : Card gx false := ⟨Group164.side13077,Group164.side13077_sound⟩
def t13078 : Card gx false := ⟨Group164.side13078,Group164.side13078_sound⟩
def t13079 : Card gx false := ⟨Group164.side13079,Group164.side13079_sound⟩
def t13080 : Card gx false := ⟨Group164.side13080,Group164.side13080_sound⟩
def t13081 : Card gx false := ⟨Group164.side13081,Group164.side13081_sound⟩
def t13082 : Card gx false := ⟨Group164.side13082,Group164.side13082_sound⟩
def t13083 : Card gx false := ⟨Group164.side13083,Group164.side13083_sound⟩
def t13084 : Card gx false := ⟨Group164.side13084,Group164.side13084_sound⟩
def t13085 : Card gx false := ⟨Group164.side13085,Group164.side13085_sound⟩
def t13086 : Card gx false := ⟨Group164.side13086,Group164.side13086_sound⟩
def t13087 : Card gx false := ⟨Group164.side13087,Group164.side13087_sound⟩
def t13088 : Card gx false := ⟨Group164.side13088,Group164.side13088_sound⟩
def t13089 : Card gx false := ⟨Group164.side13089,Group164.side13089_sound⟩
def t13090 : Card gx false := ⟨Group164.side13090,Group164.side13090_sound⟩
def t13091 : Card gx false := ⟨Group164.side13091,Group164.side13091_sound⟩
def t13092 : Card gx false := ⟨Group164.side13092,Group164.side13092_sound⟩
def t13093 : Card gx false := ⟨Group164.side13093,Group164.side13093_sound⟩
def t13094 : Card gx false := ⟨Group164.side13094,Group164.side13094_sound⟩
def t13095 : Card gx false := ⟨Group164.side13095,Group164.side13095_sound⟩
def t13096 : Card gx false := ⟨Group165.side13096,Group165.side13096_sound⟩
def t13097 : Card gx false := ⟨Group165.side13097,Group165.side13097_sound⟩
def t13098 : Card gx false := ⟨Group165.side13098,Group165.side13098_sound⟩
def t13099 : Card gx false := ⟨Group165.side13099,Group165.side13099_sound⟩
def t13100 : Card gx false := ⟨Group165.side13100,Group165.side13100_sound⟩
def t13101 : Card gx false := ⟨Group165.side13101,Group165.side13101_sound⟩
def t13102 : Card gx false := ⟨Group165.side13102,Group165.side13102_sound⟩
def t13103 : Card gx false := ⟨Group165.side13103,Group165.side13103_sound⟩
def t13104 : Card gx false := ⟨Group165.side13104,Group165.side13104_sound⟩
def t13105 : Card gx false := ⟨Group165.side13105,Group165.side13105_sound⟩
def t13106 : Card gx false := ⟨Group165.side13106,Group165.side13106_sound⟩
def t13107 : Card gx false := ⟨Group165.side13107,Group165.side13107_sound⟩
def t13108 : Card gx false := ⟨Group165.side13108,Group165.side13108_sound⟩
def t13109 : Card gx false := ⟨Group165.side13109,Group165.side13109_sound⟩
def t13110 : Card gx false := ⟨Group165.side13110,Group165.side13110_sound⟩
def t13111 : Card gx false := ⟨Group165.side13111,Group165.side13111_sound⟩
def t13112 : Card gx false := ⟨Group165.side13112,Group165.side13112_sound⟩
def t13113 : Card gx false := ⟨Group165.side13113,Group165.side13113_sound⟩
def t13114 : Card gx false := ⟨Group165.side13114,Group165.side13114_sound⟩
def t13115 : Card gx false := ⟨Group165.side13115,Group165.side13115_sound⟩
def t13116 : Card gx false := ⟨Group165.side13116,Group165.side13116_sound⟩
def t13117 : Card gx false := ⟨Group165.side13117,Group165.side13117_sound⟩
def t13118 : Card gx false := ⟨Group165.side13118,Group165.side13118_sound⟩
def t13119 : Card gx false := ⟨Group165.side13119,Group165.side13119_sound⟩
def t13120 : Card gx false := ⟨Group165.side13120,Group165.side13120_sound⟩
def t13121 : Card gx false := ⟨Group165.side13121,Group165.side13121_sound⟩
def t13122 : Card gx false := ⟨Group165.side13122,Group165.side13122_sound⟩
def t13123 : Card gx false := ⟨Group165.side13123,Group165.side13123_sound⟩
def t13124 : Card gx false := ⟨Group165.side13124,Group165.side13124_sound⟩
def t13125 : Card gx false := ⟨Group165.side13125,Group165.side13125_sound⟩
def t13126 : Card gy true := ⟨Group165.side13126,Group165.side13126_sound⟩
def t13127 : Card gy true := ⟨Group165.side13127,Group165.side13127_sound⟩
def t13128 : Card gx false := ⟨Group165.side13128,Group165.side13128_sound⟩
def t13129 : Card gx false := ⟨Group165.side13129,Group165.side13129_sound⟩
def t13130 : Card gy true := ⟨Group165.side13130,Group165.side13130_sound⟩
def t13131 : Card gy true := ⟨Group165.side13131,Group165.side13131_sound⟩
def t13132 : Card gx false := ⟨Group165.side13132,Group165.side13132_sound⟩
def t13133 : Card gx false := ⟨Group165.side13133,Group165.side13133_sound⟩
def t13134 : Card gx false := ⟨Group165.side13134,Group165.side13134_sound⟩
def t13135 : Card gx false := ⟨Group165.side13135,Group165.side13135_sound⟩
def t13136 : Card gx false := ⟨Group165.side13136,Group165.side13136_sound⟩
def t13137 : Card gx false := ⟨Group165.side13137,Group165.side13137_sound⟩
def t13138 : Card gx false := ⟨Group165.side13138,Group165.side13138_sound⟩
def t13139 : Card gx false := ⟨Group165.side13139,Group165.side13139_sound⟩
def t13140 : Card gx false := ⟨Group165.side13140,Group165.side13140_sound⟩
def t13141 : Card gx false := ⟨Group165.side13141,Group165.side13141_sound⟩
def t13142 : Card gx false := ⟨Group165.side13142,Group165.side13142_sound⟩
def t13143 : Card gx false := ⟨Group165.side13143,Group165.side13143_sound⟩
def t13144 : Card gy true := ⟨Group165.side13144,Group165.side13144_sound⟩
def t13145 : Card gy true := ⟨Group165.side13145,Group165.side13145_sound⟩
def t13146 : Card gx false := ⟨Group165.side13146,Group165.side13146_sound⟩
def t13147 : Card gx false := ⟨Group165.side13147,Group165.side13147_sound⟩
def t13148 : Card gx false := ⟨Group165.side13148,Group165.side13148_sound⟩
def t13149 : Card gx false := ⟨Group165.side13149,Group165.side13149_sound⟩
def t13150 : Card gx false := ⟨Group165.side13150,Group165.side13150_sound⟩
def t13151 : Card gx false := ⟨Group165.side13151,Group165.side13151_sound⟩
def t13152 : Card gx false := ⟨Group165.side13152,Group165.side13152_sound⟩
def t13153 : Card gx false := ⟨Group165.side13153,Group165.side13153_sound⟩
def t13154 : Card gx false := ⟨Group165.side13154,Group165.side13154_sound⟩
def t13155 : Card gx false := ⟨Group165.side13155,Group165.side13155_sound⟩
def t13156 : Card gx false := ⟨Group165.side13156,Group165.side13156_sound⟩
def t13157 : Card gx false := ⟨Group165.side13157,Group165.side13157_sound⟩
def t13158 : Card gx false := ⟨Group165.side13158,Group165.side13158_sound⟩
def t13159 : Card gx false := ⟨Group165.side13159,Group165.side13159_sound⟩
def t13160 : Card gx false := ⟨Group165.side13160,Group165.side13160_sound⟩
def t13161 : Card gx false := ⟨Group165.side13161,Group165.side13161_sound⟩
def t13162 : Card gx false := ⟨Group165.side13162,Group165.side13162_sound⟩
def t13163 : Card gx false := ⟨Group165.side13163,Group165.side13163_sound⟩
def t13164 : Card gy true := ⟨Group165.side13164,Group165.side13164_sound⟩
def t13165 : Card gy true := ⟨Group166.side13165,Group166.side13165_sound⟩
def t13166 : Card gx false := ⟨Group166.side13166,Group166.side13166_sound⟩
def t13167 : Card gx false := ⟨Group166.side13167,Group166.side13167_sound⟩
def t13168 : Card gy true := ⟨Group166.side13168,Group166.side13168_sound⟩
def t13169 : Card gy true := ⟨Group166.side13169,Group166.side13169_sound⟩
def t13170 : Card gx false := ⟨Group166.side13170,Group166.side13170_sound⟩
def t13171 : Card gx false := ⟨Group166.side13171,Group166.side13171_sound⟩
def t13172 : Card gx false := ⟨Group166.side13172,Group166.side13172_sound⟩
def t13173 : Card gx false := ⟨Group166.side13173,Group166.side13173_sound⟩
def t13174 : Card gy true := ⟨Group166.side13174,Group166.side13174_sound⟩
def t13175 : Card gy true := ⟨Group166.side13175,Group166.side13175_sound⟩
def t13176 : Card gy true := ⟨Group166.side13176,Group166.side13176_sound⟩
def t13177 : Card gy true := ⟨Group166.side13177,Group166.side13177_sound⟩
def t13178 : Card gx false := ⟨Group166.side13178,Group166.side13178_sound⟩
def t13179 : Card gx false := ⟨Group166.side13179,Group166.side13179_sound⟩
def t13180 : Card gx false := ⟨Group166.side13180,Group166.side13180_sound⟩
def t13181 : Card gx false := ⟨Group166.side13181,Group166.side13181_sound⟩
def t13182 : Card gx false := ⟨Group166.side13182,Group166.side13182_sound⟩
def t13183 : Card gx false := ⟨Group166.side13183,Group166.side13183_sound⟩
def t13184 : Card gx false := ⟨Group166.side13184,Group166.side13184_sound⟩
def t13185 : Card gx false := ⟨Group166.side13185,Group166.side13185_sound⟩
def t13186 : Card gx false := ⟨Group166.side13186,Group166.side13186_sound⟩
def t13187 : Card gx false := ⟨Group166.side13187,Group166.side13187_sound⟩
def t13188 : Card gx false := ⟨Group166.side13188,Group166.side13188_sound⟩
def t13189 : Card gx false := ⟨Group166.side13189,Group166.side13189_sound⟩
def t13190 : Card gx false := ⟨Group166.side13190,Group166.side13190_sound⟩
def t13191 : Card gx false := ⟨Group166.side13191,Group166.side13191_sound⟩
def t13192 : Card gx false := ⟨Group166.side13192,Group166.side13192_sound⟩
def t13193 : Card gx false := ⟨Group166.side13193,Group166.side13193_sound⟩
def t13194 : Card gx false := ⟨Group166.side13194,Group166.side13194_sound⟩
def t13195 : Card gy true := ⟨Group166.side13195,Group166.side13195_sound⟩
def t13196 : Card gy true := ⟨Group166.side13196,Group166.side13196_sound⟩
def t13197 : Card gx false := ⟨Group166.side13197,Group166.side13197_sound⟩
def t13198 : Card gx false := ⟨Group166.side13198,Group166.side13198_sound⟩
def t13199 : Card gx false := ⟨Group166.side13199,Group166.side13199_sound⟩
def t13200 : Card gx false := ⟨Group166.side13200,Group166.side13200_sound⟩
def t13201 : Card gx false := ⟨Group166.side13201,Group166.side13201_sound⟩
def t13202 : Card gx false := ⟨Group166.side13202,Group166.side13202_sound⟩
def t13203 : Card gx false := ⟨Group166.side13203,Group166.side13203_sound⟩
def t13204 : Card gx false := ⟨Group166.side13204,Group166.side13204_sound⟩
def t13205 : Card gx false := ⟨Group166.side13205,Group166.side13205_sound⟩
def t13206 : Card gx false := ⟨Group166.side13206,Group166.side13206_sound⟩
def t13207 : Card gx false := ⟨Group166.side13207,Group166.side13207_sound⟩
def t13208 : Card gx false := ⟨Group166.side13208,Group166.side13208_sound⟩
def t13209 : Card gy true := ⟨Group166.side13209,Group166.side13209_sound⟩
def t13210 : Card gy true := ⟨Group166.side13210,Group166.side13210_sound⟩
def t13211 : Card gx false := ⟨Group167.side13211,Group167.side13211_sound⟩
def t13212 : Card gx false := ⟨Group167.side13212,Group167.side13212_sound⟩
def t13213 : Card gx false := ⟨Group167.side13213,Group167.side13213_sound⟩
def t13214 : Card gx false := ⟨Group167.side13214,Group167.side13214_sound⟩
def t13215 : Card gx false := ⟨Group167.side13215,Group167.side13215_sound⟩
def t13216 : Card gx false := ⟨Group167.side13216,Group167.side13216_sound⟩
def t13217 : Card gx false := ⟨Group167.side13217,Group167.side13217_sound⟩
def t13218 : Card gx false := ⟨Group167.side13218,Group167.side13218_sound⟩
def t13219 : Card gx false := ⟨Group167.side13219,Group167.side13219_sound⟩
def t13220 : Card gx false := ⟨Group167.side13220,Group167.side13220_sound⟩
def t13221 : Card gy true := ⟨Group167.side13221,Group167.side13221_sound⟩
def t13222 : Card gy true := ⟨Group167.side13222,Group167.side13222_sound⟩
def t13223 : Card gy true := ⟨Group167.side13223,Group167.side13223_sound⟩
def t13224 : Card gy true := ⟨Group167.side13224,Group167.side13224_sound⟩
def t13225 : Card gy true := ⟨Group167.side13225,Group167.side13225_sound⟩
def t13226 : Card gy true := ⟨Group167.side13226,Group167.side13226_sound⟩
def t13227 : Card gx false := ⟨Group167.side13227,Group167.side13227_sound⟩
def t13228 : Card gx false := ⟨Group167.side13228,Group167.side13228_sound⟩
def t13229 : Card gy true := ⟨Group167.side13229,Group167.side13229_sound⟩
def t13230 : Card gy true := ⟨Group167.side13230,Group167.side13230_sound⟩
def t13231 : Card gx false := ⟨Group167.side13231,Group167.side13231_sound⟩
def t13232 : Card gx false := ⟨Group167.side13232,Group167.side13232_sound⟩
def t13233 : Card gx false := ⟨Group167.side13233,Group167.side13233_sound⟩
def t13234 : Card gx false := ⟨Group167.side13234,Group167.side13234_sound⟩
def t13235 : Card gx false := ⟨Group167.side13235,Group167.side13235_sound⟩
def t13236 : Card gx false := ⟨Group167.side13236,Group167.side13236_sound⟩
def t13237 : Card gx false := ⟨Group167.side13237,Group167.side13237_sound⟩
def t13238 : Card gx false := ⟨Group167.side13238,Group167.side13238_sound⟩
def t13239 : Card gy true := ⟨Group167.side13239,Group167.side13239_sound⟩
def t13240 : Card gy true := ⟨Group167.side13240,Group167.side13240_sound⟩
def t13241 : Card gx false := ⟨Group167.side13241,Group167.side13241_sound⟩
def t13242 : Card gx false := ⟨Group167.side13242,Group167.side13242_sound⟩
def t13243 : Card gx false := ⟨Group167.side13243,Group167.side13243_sound⟩
def t13244 : Card gx false := ⟨Group167.side13244,Group167.side13244_sound⟩
def t13245 : Card gx false := ⟨Group167.side13245,Group167.side13245_sound⟩
def t13246 : Card gx false := ⟨Group167.side13246,Group167.side13246_sound⟩
def t13247 : Card gy true := ⟨Group167.side13247,Group167.side13247_sound⟩
def t13248 : Card gy true := ⟨Group167.side13248,Group167.side13248_sound⟩
def t13249 : Card gx false := ⟨Group167.side13249,Group167.side13249_sound⟩
def t13250 : Card gx false := ⟨Group167.side13250,Group167.side13250_sound⟩
def t13251 : Card gx false := ⟨Group167.side13251,Group167.side13251_sound⟩
def t13252 : Card gx false := ⟨Group167.side13252,Group167.side13252_sound⟩
def t13253 : Card gy true := ⟨Group167.side13253,Group167.side13253_sound⟩
def t13254 : Card gy true := ⟨Group167.side13254,Group167.side13254_sound⟩
def t13255 : Card gx false := ⟨Group168.side13255,Group168.side13255_sound⟩
def t13256 : Card gx false := ⟨Group168.side13256,Group168.side13256_sound⟩
def t13257 : Card gx false := ⟨Group168.side13257,Group168.side13257_sound⟩
def t13258 : Card gx false := ⟨Group168.side13258,Group168.side13258_sound⟩
def t13259 : Card gy true := ⟨Group168.side13259,Group168.side13259_sound⟩
def t13260 : Card gy true := ⟨Group168.side13260,Group168.side13260_sound⟩
def t13261 : Card gx false := ⟨Group168.side13261,Group168.side13261_sound⟩
def t13262 : Card gx false := ⟨Group168.side13262,Group168.side13262_sound⟩
def t13263 : Card gx false := ⟨Group168.side13263,Group168.side13263_sound⟩
def t13264 : Card gx false := ⟨Group168.side13264,Group168.side13264_sound⟩
def t13265 : Card gy true := ⟨Group168.side13265,Group168.side13265_sound⟩
def t13266 : Card gy true := ⟨Group168.side13266,Group168.side13266_sound⟩
def t13267 : Card gy true := ⟨Group168.side13267,Group168.side13267_sound⟩
def t13268 : Card gy true := ⟨Group168.side13268,Group168.side13268_sound⟩
def t13269 : Card gy true := ⟨Group168.side13269,Group168.side13269_sound⟩
def t13270 : Card gy true := ⟨Group168.side13270,Group168.side13270_sound⟩
def t13271 : Card gx false := ⟨Group168.side13271,Group168.side13271_sound⟩
def t13272 : Card gx false := ⟨Group168.side13272,Group168.side13272_sound⟩
def t13273 : Card gx false := ⟨Group168.side13273,Group168.side13273_sound⟩
def t13274 : Card gx false := ⟨Group168.side13274,Group168.side13274_sound⟩
def t13275 : Card gx false := ⟨Group168.side13275,Group168.side13275_sound⟩
def t13276 : Card gx false := ⟨Group168.side13276,Group168.side13276_sound⟩
def t13277 : Card gx false := ⟨Group168.side13277,Group168.side13277_sound⟩
def t13278 : Card gx false := ⟨Group168.side13278,Group168.side13278_sound⟩
def t13279 : Card gx false := ⟨Group168.side13279,Group168.side13279_sound⟩
def t13280 : Card gx false := ⟨Group168.side13280,Group168.side13280_sound⟩
def t13281 : Card gx false := ⟨Group168.side13281,Group168.side13281_sound⟩
def t13282 : Card gx false := ⟨Group168.side13282,Group168.side13282_sound⟩
def t13283 : Card gx false := ⟨Group168.side13283,Group168.side13283_sound⟩
def t13284 : Card gx false := ⟨Group168.side13284,Group168.side13284_sound⟩
def t13285 : Card gx false := ⟨Group168.side13285,Group168.side13285_sound⟩
def t13286 : Card gx false := ⟨Group168.side13286,Group168.side13286_sound⟩
def t13287 : Card gx false := ⟨Group168.side13287,Group168.side13287_sound⟩
def t13288 : Card gx false := ⟨Group168.side13288,Group168.side13288_sound⟩
def t13289 : Card gx false := ⟨Group168.side13289,Group168.side13289_sound⟩
def t13290 : Card gx false := ⟨Group168.side13290,Group168.side13290_sound⟩
def t13291 : Card gx false := ⟨Group168.side13291,Group168.side13291_sound⟩
def t13292 : Card gx false := ⟨Group168.side13292,Group168.side13292_sound⟩
def t13293 : Card gx false := ⟨Group168.side13293,Group168.side13293_sound⟩
def t13294 : Card gx false := ⟨Group168.side13294,Group168.side13294_sound⟩
def t13295 : Card gx false := ⟨Group168.side13295,Group168.side13295_sound⟩
def t13296 : Card gx false := ⟨Group168.side13296,Group168.side13296_sound⟩
def t13297 : Card gx false := ⟨Group168.side13297,Group168.side13297_sound⟩
def t13298 : Card gx false := ⟨Group168.side13298,Group168.side13298_sound⟩
def t13299 : Card gx false := ⟨Group168.side13299,Group168.side13299_sound⟩
def t13300 : Card gx false := ⟨Group168.side13300,Group168.side13300_sound⟩
def t13301 : Card gx false := ⟨Group168.side13301,Group168.side13301_sound⟩
def t13302 : Card gx false := ⟨Group168.side13302,Group168.side13302_sound⟩
def t13303 : Card gx false := ⟨Group168.side13303,Group168.side13303_sound⟩
def t13304 : Card gx false := ⟨Group168.side13304,Group168.side13304_sound⟩
def t13305 : Card gx false := ⟨Group168.side13305,Group168.side13305_sound⟩
def t13306 : Card gx false := ⟨Group168.side13306,Group168.side13306_sound⟩
def t13307 : Card gx false := ⟨Group168.side13307,Group168.side13307_sound⟩
def t13308 : Card gx false := ⟨Group168.side13308,Group168.side13308_sound⟩
def t13309 : Card gx false := ⟨Group168.side13309,Group168.side13309_sound⟩
def t13310 : Card gx false := ⟨Group168.side13310,Group168.side13310_sound⟩
def t13311 : Card gx false := ⟨Group168.side13311,Group168.side13311_sound⟩
def t13312 : Card gx false := ⟨Group168.side13312,Group168.side13312_sound⟩
def t13313 : Card gx false := ⟨Group168.side13313,Group168.side13313_sound⟩
def t13314 : Card gx false := ⟨Group168.side13314,Group168.side13314_sound⟩
def t13315 : Card gx false := ⟨Group168.side13315,Group168.side13315_sound⟩
def t13316 : Card gx false := ⟨Group168.side13316,Group168.side13316_sound⟩
def t13317 : Card gx false := ⟨Group168.side13317,Group168.side13317_sound⟩
def t13318 : Card gx false := ⟨Group168.side13318,Group168.side13318_sound⟩
def t13319 : Card gx false := ⟨Group168.side13319,Group168.side13319_sound⟩
def t13320 : Card gx false := ⟨Group169.side13320,Group169.side13320_sound⟩
def t13321 : Card gx false := ⟨Group169.side13321,Group169.side13321_sound⟩
def t13322 : Card gx false := ⟨Group169.side13322,Group169.side13322_sound⟩
def t13323 : Card gx false := ⟨Group169.side13323,Group169.side13323_sound⟩
def t13324 : Card gx false := ⟨Group169.side13324,Group169.side13324_sound⟩
def t13325 : Card gx false := ⟨Group169.side13325,Group169.side13325_sound⟩
def t13326 : Card gx false := ⟨Group169.side13326,Group169.side13326_sound⟩
def t13327 : Card gx false := ⟨Group169.side13327,Group169.side13327_sound⟩
def t13328 : Card gx false := ⟨Group169.side13328,Group169.side13328_sound⟩
def t13329 : Card gy true := ⟨Group169.side13329,Group169.side13329_sound⟩
def t13330 : Card gy true := ⟨Group169.side13330,Group169.side13330_sound⟩
def t13331 : Card gx false := ⟨Group169.side13331,Group169.side13331_sound⟩
def t13332 : Card gx false := ⟨Group169.side13332,Group169.side13332_sound⟩
def t13333 : Card gx false := ⟨Group169.side13333,Group169.side13333_sound⟩
def t13334 : Card gx false := ⟨Group169.side13334,Group169.side13334_sound⟩
def t13335 : Card gx false := ⟨Group169.side13335,Group169.side13335_sound⟩
def t13336 : Card gx false := ⟨Group169.side13336,Group169.side13336_sound⟩
def t13337 : Card gx false := ⟨Group169.side13337,Group169.side13337_sound⟩
def t13338 : Card gx false := ⟨Group169.side13338,Group169.side13338_sound⟩
def t13339 : Card gx false := ⟨Group169.side13339,Group169.side13339_sound⟩
def t13340 : Card gx false := ⟨Group169.side13340,Group169.side13340_sound⟩
def t13341 : Card gx false := ⟨Group169.side13341,Group169.side13341_sound⟩
def t13342 : Card gx false := ⟨Group169.side13342,Group169.side13342_sound⟩
def t13343 : Card gx false := ⟨Group169.side13343,Group169.side13343_sound⟩
def t13344 : Card gx false := ⟨Group169.side13344,Group169.side13344_sound⟩
def t13345 : Card gx false := ⟨Group169.side13345,Group169.side13345_sound⟩
def t13346 : Card gx false := ⟨Group169.side13346,Group169.side13346_sound⟩
def t13347 : Card gx false := ⟨Group169.side13347,Group169.side13347_sound⟩
def t13348 : Card gx false := ⟨Group169.side13348,Group169.side13348_sound⟩
def t13349 : Card gx false := ⟨Group169.side13349,Group169.side13349_sound⟩
def t13350 : Card gx false := ⟨Group169.side13350,Group169.side13350_sound⟩
def t13351 : Card gx false := ⟨Group169.side13351,Group169.side13351_sound⟩
def t13352 : Card gx false := ⟨Group169.side13352,Group169.side13352_sound⟩
def t13353 : Card gx false := ⟨Group169.side13353,Group169.side13353_sound⟩
def t13354 : Card gx false := ⟨Group169.side13354,Group169.side13354_sound⟩
def t13355 : Card gx false := ⟨Group169.side13355,Group169.side13355_sound⟩
def t13356 : Card gx false := ⟨Group169.side13356,Group169.side13356_sound⟩
def t13357 : Card gx false := ⟨Group169.side13357,Group169.side13357_sound⟩
def t13358 : Card gx false := ⟨Group169.side13358,Group169.side13358_sound⟩
def t13359 : Card gx false := ⟨Group169.side13359,Group169.side13359_sound⟩
def t13360 : Card gx false := ⟨Group170.side13360,Group170.side13360_sound⟩
def t13361 : Card gx false := ⟨Group170.side13361,Group170.side13361_sound⟩
def t13362 : Card gx false := ⟨Group170.side13362,Group170.side13362_sound⟩
def t13363 : Card gx false := ⟨Group170.side13363,Group170.side13363_sound⟩
def t13364 : Card gx false := ⟨Group170.side13364,Group170.side13364_sound⟩
def t13365 : Card gx false := ⟨Group170.side13365,Group170.side13365_sound⟩
def t13366 : Card gx false := ⟨Group170.side13366,Group170.side13366_sound⟩
def t13367 : Card gx false := ⟨Group170.side13367,Group170.side13367_sound⟩
def t13368 : Card gx false := ⟨Group170.side13368,Group170.side13368_sound⟩
def t13369 : Card gx false := ⟨Group170.side13369,Group170.side13369_sound⟩
def t13370 : Card gx false := ⟨Group170.side13370,Group170.side13370_sound⟩
def t13371 : Card gx false := ⟨Group170.side13371,Group170.side13371_sound⟩
def t13372 : Card gx false := ⟨Group170.side13372,Group170.side13372_sound⟩
def t13373 : Card gx false := ⟨Group170.side13373,Group170.side13373_sound⟩
def t13374 : Card gx false := ⟨Group170.side13374,Group170.side13374_sound⟩
def t13375 : Card gx false := ⟨Group170.side13375,Group170.side13375_sound⟩
def t13376 : Card gx false := ⟨Group170.side13376,Group170.side13376_sound⟩
def t13377 : Card gx false := ⟨Group170.side13377,Group170.side13377_sound⟩
def t13378 : Card gx false := ⟨Group170.side13378,Group170.side13378_sound⟩
def t13379 : Card gx false := ⟨Group170.side13379,Group170.side13379_sound⟩
def t13380 : Card gx false := ⟨Group170.side13380,Group170.side13380_sound⟩
def t13381 : Card gx false := ⟨Group170.side13381,Group170.side13381_sound⟩
def t13382 : Card gx false := ⟨Group170.side13382,Group170.side13382_sound⟩
def t13383 : Card gx false := ⟨Group170.side13383,Group170.side13383_sound⟩
def t13384 : Card gx false := ⟨Group170.side13384,Group170.side13384_sound⟩
def t13385 : Card gx false := ⟨Group170.side13385,Group170.side13385_sound⟩
def t13386 : Card gx false := ⟨Group170.side13386,Group170.side13386_sound⟩
def t13387 : Card gx false := ⟨Group170.side13387,Group170.side13387_sound⟩
def t13388 : Card gx false := ⟨Group170.side13388,Group170.side13388_sound⟩
def t13389 : Card gx false := ⟨Group170.side13389,Group170.side13389_sound⟩
def t13390 : Card gx false := ⟨Group170.side13390,Group170.side13390_sound⟩
def t13391 : Card gx false := ⟨Group170.side13391,Group170.side13391_sound⟩
def t13392 : Card gx false := ⟨Group170.side13392,Group170.side13392_sound⟩
def t13393 : Card gx false := ⟨Group170.side13393,Group170.side13393_sound⟩
def t13394 : Card gx false := ⟨Group170.side13394,Group170.side13394_sound⟩
def t13395 : Card gx false := ⟨Group170.side13395,Group170.side13395_sound⟩
def t13396 : Card gx false := ⟨Group170.side13396,Group170.side13396_sound⟩
def t13397 : Card gx false := ⟨Group170.side13397,Group170.side13397_sound⟩
def t13398 : Card gx false := ⟨Group170.side13398,Group170.side13398_sound⟩
def t13399 : Card gx false := ⟨Group170.side13399,Group170.side13399_sound⟩
def t13400 : Card gx false := ⟨Group170.side13400,Group170.side13400_sound⟩
def t13401 : Card gx false := ⟨Group170.side13401,Group170.side13401_sound⟩
def t13402 : Card gx false := ⟨Group170.side13402,Group170.side13402_sound⟩
def t13403 : Card gx false := ⟨Group170.side13403,Group170.side13403_sound⟩
def t13404 : Card gx false := ⟨Group170.side13404,Group170.side13404_sound⟩
def t13405 : Card gx false := ⟨Group170.side13405,Group170.side13405_sound⟩
def t13406 : Card gx false := ⟨Group170.side13406,Group170.side13406_sound⟩
def t13407 : Card gx false := ⟨Group170.side13407,Group170.side13407_sound⟩
def t13408 : Card gx false := ⟨Group170.side13408,Group170.side13408_sound⟩
def t13409 : Card gx false := ⟨Group170.side13409,Group170.side13409_sound⟩
def t13410 : Card gx false := ⟨Group170.side13410,Group170.side13410_sound⟩
def t13411 : Card gx false := ⟨Group170.side13411,Group170.side13411_sound⟩
def t13412 : Card gx false := ⟨Group170.side13412,Group170.side13412_sound⟩
def t13413 : Card gx false := ⟨Group170.side13413,Group170.side13413_sound⟩
def t13414 : Card gx false := ⟨Group170.side13414,Group170.side13414_sound⟩
def t13415 : Card gx false := ⟨Group170.side13415,Group170.side13415_sound⟩
def t13416 : Card gx false := ⟨Group170.side13416,Group170.side13416_sound⟩
def t13417 : Card gx false := ⟨Group170.side13417,Group170.side13417_sound⟩
def t13418 : Card gx false := ⟨Group170.side13418,Group170.side13418_sound⟩
def t13419 : Card gx false := ⟨Group170.side13419,Group170.side13419_sound⟩
def t13420 : Card gx false := ⟨Group170.side13420,Group170.side13420_sound⟩
def t13421 : Card gx false := ⟨Group171.side13421,Group171.side13421_sound⟩
def t13422 : Card gx false := ⟨Group171.side13422,Group171.side13422_sound⟩
def t13423 : Card gx false := ⟨Group171.side13423,Group171.side13423_sound⟩
def t13424 : Card gx false := ⟨Group171.side13424,Group171.side13424_sound⟩
def t13425 : Card gx false := ⟨Group171.side13425,Group171.side13425_sound⟩
def t13426 : Card gx false := ⟨Group171.side13426,Group171.side13426_sound⟩
def t13427 : Card gx false := ⟨Group171.side13427,Group171.side13427_sound⟩
def t13428 : Card gx false := ⟨Group171.side13428,Group171.side13428_sound⟩
def t13429 : Card gx false := ⟨Group171.side13429,Group171.side13429_sound⟩
def t13430 : Card gx false := ⟨Group171.side13430,Group171.side13430_sound⟩
def t13431 : Card gx false := ⟨Group171.side13431,Group171.side13431_sound⟩
def t13432 : Card gx false := ⟨Group171.side13432,Group171.side13432_sound⟩
def t13433 : Card gx false := ⟨Group171.side13433,Group171.side13433_sound⟩
def t13434 : Card gx false := ⟨Group171.side13434,Group171.side13434_sound⟩
def t13435 : Card gx false := ⟨Group171.side13435,Group171.side13435_sound⟩
def t13436 : Card gx false := ⟨Group171.side13436,Group171.side13436_sound⟩
def t13437 : Card gy true := ⟨Group171.side13437,Group171.side13437_sound⟩
def t13438 : Card gx false := ⟨Group171.side13438,Group171.side13438_sound⟩
def t13439 : Card gx false := ⟨Group171.side13439,Group171.side13439_sound⟩
def t13440 : Card gx false := ⟨Group171.side13440,Group171.side13440_sound⟩
def t13441 : Card gy true := ⟨Group171.side13441,Group171.side13441_sound⟩
def t13442 : Card gx false := ⟨Group171.side13442,Group171.side13442_sound⟩
def t13443 : Card gx false := ⟨Group171.side13443,Group171.side13443_sound⟩
def t13444 : Card gx false := ⟨Group171.side13444,Group171.side13444_sound⟩
def t13445 : Card gx false := ⟨Group171.side13445,Group171.side13445_sound⟩
def t13446 : Card gx false := ⟨Group171.side13446,Group171.side13446_sound⟩
def t13447 : Card gx false := ⟨Group171.side13447,Group171.side13447_sound⟩
def t13448 : Card gx false := ⟨Group171.side13448,Group171.side13448_sound⟩
def t13449 : Card gx false := ⟨Group171.side13449,Group171.side13449_sound⟩
def t13450 : Card gx false := ⟨Group171.side13450,Group171.side13450_sound⟩
def t13451 : Card gx false := ⟨Group171.side13451,Group171.side13451_sound⟩
def t13452 : Card gx false := ⟨Group171.side13452,Group171.side13452_sound⟩
def t13453 : Card gx false := ⟨Group171.side13453,Group171.side13453_sound⟩
def t13454 : Card gx false := ⟨Group171.side13454,Group171.side13454_sound⟩
def t13455 : Card gx false := ⟨Group171.side13455,Group171.side13455_sound⟩
def t13456 : Card gx false := ⟨Group171.side13456,Group171.side13456_sound⟩
def t13457 : Card gx false := ⟨Group171.side13457,Group171.side13457_sound⟩
def t13458 : Card gx false := ⟨Group171.side13458,Group171.side13458_sound⟩
def t13459 : Card gx false := ⟨Group171.side13459,Group171.side13459_sound⟩
def t13460 : Card gx false := ⟨Group171.side13460,Group171.side13460_sound⟩
def t13461 : Card gy true := ⟨Group171.side13461,Group171.side13461_sound⟩
def t13462 : Card gx false := ⟨Group171.side13462,Group171.side13462_sound⟩
def t13463 : Card gy true := ⟨Group171.side13463,Group171.side13463_sound⟩
def t13464 : Card gy true := ⟨Group171.side13464,Group171.side13464_sound⟩
def t13465 : Card gx false := ⟨Group171.side13465,Group171.side13465_sound⟩
def t13466 : Card gx false := ⟨Group171.side13466,Group171.side13466_sound⟩
def t13467 : Card gx false := ⟨Group171.side13467,Group171.side13467_sound⟩
def t13468 : Card gx false := ⟨Group171.side13468,Group171.side13468_sound⟩
def t13469 : Card gx false := ⟨Group171.side13469,Group171.side13469_sound⟩
def t13470 : Card gx false := ⟨Group171.side13470,Group171.side13470_sound⟩
def t13471 : Card gx false := ⟨Group171.side13471,Group171.side13471_sound⟩
def t13472 : Card gx false := ⟨Group171.side13472,Group171.side13472_sound⟩
def t13473 : Card gx false := ⟨Group171.side13473,Group171.side13473_sound⟩
def t13474 : Card gx false := ⟨Group171.side13474,Group171.side13474_sound⟩
def t13475 : Card gy true := ⟨Group171.side13475,Group171.side13475_sound⟩
def t13476 : Card gy true := ⟨Group171.side13476,Group171.side13476_sound⟩
def t13477 : Card gy true := ⟨Group171.side13477,Group171.side13477_sound⟩
def t13478 : Card gy true := ⟨Group171.side13478,Group171.side13478_sound⟩
def t13479 : Card gx false := ⟨Group171.side13479,Group171.side13479_sound⟩
def t13480 : Card gx false := ⟨Group171.side13480,Group171.side13480_sound⟩
def t13481 : Card gx false := ⟨Group171.side13481,Group171.side13481_sound⟩
def t13482 : Card gx false := ⟨Group171.side13482,Group171.side13482_sound⟩
def t13483 : Card gy true := ⟨Group171.side13483,Group171.side13483_sound⟩
def t13484 : Card gx false := ⟨Group171.side13484,Group171.side13484_sound⟩
def t13485 : Card gx false := ⟨Group171.side13485,Group171.side13485_sound⟩
def t13486 : Card gx false := ⟨Group171.side13486,Group171.side13486_sound⟩
def t13487 : Card gx false := ⟨Group171.side13487,Group171.side13487_sound⟩
def t13488 : Card gx false := ⟨Group171.side13488,Group171.side13488_sound⟩
def t13489 : Card gx false := ⟨Group171.side13489,Group171.side13489_sound⟩
def t13490 : Card gx false := ⟨Group171.side13490,Group171.side13490_sound⟩
def t13491 : Card gx false := ⟨Group171.side13491,Group171.side13491_sound⟩
def t13492 : Card gx false := ⟨Group171.side13492,Group171.side13492_sound⟩
def t13493 : Card gx false := ⟨Group171.side13493,Group171.side13493_sound⟩
def t13494 : Card gy true := ⟨Group171.side13494,Group171.side13494_sound⟩
def t13495 : Card gy true := ⟨Group171.side13495,Group171.side13495_sound⟩
def t13496 : Card gy true := ⟨Group171.side13496,Group171.side13496_sound⟩
def t13497 : Card gx false := ⟨Group171.side13497,Group171.side13497_sound⟩
def t13498 : Card gx false := ⟨Group171.side13498,Group171.side13498_sound⟩
def t13499 : Card gx false := ⟨Group171.side13499,Group171.side13499_sound⟩
def t13500 : Card gx false := ⟨Group171.side13500,Group171.side13500_sound⟩
def t13501 : Card gx false := ⟨Group171.side13501,Group171.side13501_sound⟩
def t13502 : Card gx false := ⟨Group171.side13502,Group171.side13502_sound⟩
def t13503 : Card gy true := ⟨Group171.side13503,Group171.side13503_sound⟩
def t13504 : Card gy true := ⟨Group171.side13504,Group171.side13504_sound⟩
def t13505 : Card gx false := ⟨Group171.side13505,Group171.side13505_sound⟩
def t13506 : Card gx false := ⟨Group171.side13506,Group171.side13506_sound⟩
def t13507 : Card gx false := ⟨Group171.side13507,Group171.side13507_sound⟩
def t13508 : Card gy true := ⟨Group171.side13508,Group171.side13508_sound⟩
def t13509 : Card gy true := ⟨Group172.side13509,Group172.side13509_sound⟩
def t13510 : Card gx false := ⟨Group172.side13510,Group172.side13510_sound⟩
def t13511 : Card gy true := ⟨Group172.side13511,Group172.side13511_sound⟩
def t13512 : Card gy true := ⟨Group172.side13512,Group172.side13512_sound⟩
def t13513 : Card gy true := ⟨Group172.side13513,Group172.side13513_sound⟩
def t13514 : Card gy true := ⟨Group172.side13514,Group172.side13514_sound⟩
def t13515 : Card gx false := ⟨Group172.side13515,Group172.side13515_sound⟩
def t13516 : Card gx false := ⟨Group172.side13516,Group172.side13516_sound⟩
def t13517 : Card gx false := ⟨Group172.side13517,Group172.side13517_sound⟩
def t13518 : Card gx false := ⟨Group172.side13518,Group172.side13518_sound⟩
def t13519 : Card gx false := ⟨Group172.side13519,Group172.side13519_sound⟩
def t13520 : Card gx false := ⟨Group172.side13520,Group172.side13520_sound⟩
def t13521 : Card gx false := ⟨Group172.side13521,Group172.side13521_sound⟩
def t13522 : Card gx false := ⟨Group172.side13522,Group172.side13522_sound⟩
def t13523 : Card gx false := ⟨Group172.side13523,Group172.side13523_sound⟩
def t13524 : Card gx false := ⟨Group172.side13524,Group172.side13524_sound⟩
def t13525 : Card gx false := ⟨Group172.side13525,Group172.side13525_sound⟩
def t13526 : Card gx false := ⟨Group172.side13526,Group172.side13526_sound⟩
def t13527 : Card gx false := ⟨Group172.side13527,Group172.side13527_sound⟩
def t13528 : Card gx false := ⟨Group172.side13528,Group172.side13528_sound⟩
def t13529 : Card gx false := ⟨Group172.side13529,Group172.side13529_sound⟩
def t13530 : Card gx false := ⟨Group172.side13530,Group172.side13530_sound⟩
def t13531 : Card gx false := ⟨Group172.side13531,Group172.side13531_sound⟩
def t13532 : Card gx false := ⟨Group172.side13532,Group172.side13532_sound⟩
def t13533 : Card gx false := ⟨Group172.side13533,Group172.side13533_sound⟩
def t13534 : Card gx false := ⟨Group172.side13534,Group172.side13534_sound⟩
def t13535 : Card gx false := ⟨Group172.side13535,Group172.side13535_sound⟩
def t13536 : Card gx false := ⟨Group172.side13536,Group172.side13536_sound⟩
def t13537 : Card gx false := ⟨Group172.side13537,Group172.side13537_sound⟩
def t13538 : Card gx false := ⟨Group172.side13538,Group172.side13538_sound⟩
def t13539 : Card gy true := ⟨Group172.side13539,Group172.side13539_sound⟩
def t13540 : Card gy true := ⟨Group172.side13540,Group172.side13540_sound⟩
def t13541 : Card gx false := ⟨Group172.side13541,Group172.side13541_sound⟩
def t13542 : Card gx false := ⟨Group172.side13542,Group172.side13542_sound⟩
def t13543 : Card gx false := ⟨Group172.side13543,Group172.side13543_sound⟩
def t13544 : Card gx false := ⟨Group172.side13544,Group172.side13544_sound⟩
def t13545 : Card gx false := ⟨Group172.side13545,Group172.side13545_sound⟩
def t13546 : Card gx false := ⟨Group172.side13546,Group172.side13546_sound⟩
def t13547 : Card gy true := ⟨Group172.side13547,Group172.side13547_sound⟩
def t13548 : Card gy true := ⟨Group172.side13548,Group172.side13548_sound⟩
def t13549 : Card gy true := ⟨Group172.side13549,Group172.side13549_sound⟩
def t13550 : Card gy true := ⟨Group172.side13550,Group172.side13550_sound⟩
def t13551 : Card gx false := ⟨Group172.side13551,Group172.side13551_sound⟩
def t13552 : Card gx false := ⟨Group172.side13552,Group172.side13552_sound⟩
def t13553 : Card gx false := ⟨Group172.side13553,Group172.side13553_sound⟩
def t13554 : Card gx false := ⟨Group172.side13554,Group172.side13554_sound⟩
def t13555 : Card gx false := ⟨Group172.side13555,Group172.side13555_sound⟩
def t13556 : Card gx false := ⟨Group172.side13556,Group172.side13556_sound⟩
def t13557 : Card gx false := ⟨Group172.side13557,Group172.side13557_sound⟩
def t13558 : Card gx false := ⟨Group172.side13558,Group172.side13558_sound⟩
def t13559 : Card gy true := ⟨Group172.side13559,Group172.side13559_sound⟩
def t13560 : Card gy true := ⟨Group172.side13560,Group172.side13560_sound⟩
def t13561 : Card gx false := ⟨Group172.side13561,Group172.side13561_sound⟩
def t13562 : Card gx false := ⟨Group172.side13562,Group172.side13562_sound⟩
def t13563 : Card gy true := ⟨Group172.side13563,Group172.side13563_sound⟩
def t13564 : Card gy true := ⟨Group173.side13564,Group173.side13564_sound⟩
def t13565 : Card gx false := ⟨Group173.side13565,Group173.side13565_sound⟩
def t13566 : Card gx false := ⟨Group173.side13566,Group173.side13566_sound⟩
def t13567 : Card gx false := ⟨Group173.side13567,Group173.side13567_sound⟩
def t13568 : Card gx false := ⟨Group173.side13568,Group173.side13568_sound⟩
def t13569 : Card gy true := ⟨Group173.side13569,Group173.side13569_sound⟩
def t13570 : Card gy true := ⟨Group173.side13570,Group173.side13570_sound⟩
def t13571 : Card gy true := ⟨Group173.side13571,Group173.side13571_sound⟩
def t13572 : Card gy true := ⟨Group173.side13572,Group173.side13572_sound⟩
def t13573 : Card gy true := ⟨Group173.side13573,Group173.side13573_sound⟩
def t13574 : Card gy true := ⟨Group173.side13574,Group173.side13574_sound⟩
def t13575 : Card gx false := ⟨Group173.side13575,Group173.side13575_sound⟩
def t13576 : Card gx false := ⟨Group173.side13576,Group173.side13576_sound⟩
def t13577 : Card gx false := ⟨Group173.side13577,Group173.side13577_sound⟩
def t13578 : Card gx false := ⟨Group173.side13578,Group173.side13578_sound⟩
def t13579 : Card gx false := ⟨Group173.side13579,Group173.side13579_sound⟩
def t13580 : Card gx false := ⟨Group173.side13580,Group173.side13580_sound⟩
def t13581 : Card gx false := ⟨Group173.side13581,Group173.side13581_sound⟩
def t13582 : Card gx false := ⟨Group173.side13582,Group173.side13582_sound⟩
def t13583 : Card gx false := ⟨Group173.side13583,Group173.side13583_sound⟩
def t13584 : Card gx false := ⟨Group173.side13584,Group173.side13584_sound⟩
def t13585 : Card gx false := ⟨Group173.side13585,Group173.side13585_sound⟩
def t13586 : Card gx false := ⟨Group173.side13586,Group173.side13586_sound⟩
def t13587 : Card gx false := ⟨Group173.side13587,Group173.side13587_sound⟩
def t13588 : Card gx false := ⟨Group173.side13588,Group173.side13588_sound⟩
def t13589 : Card gx false := ⟨Group173.side13589,Group173.side13589_sound⟩
def t13590 : Card gx false := ⟨Group173.side13590,Group173.side13590_sound⟩
def t13591 : Card gx false := ⟨Group173.side13591,Group173.side13591_sound⟩
def t13592 : Card gx false := ⟨Group173.side13592,Group173.side13592_sound⟩
def t13593 : Card gx false := ⟨Group173.side13593,Group173.side13593_sound⟩
def t13594 : Card gy true := ⟨Group173.side13594,Group173.side13594_sound⟩
def t13595 : Card gy true := ⟨Group173.side13595,Group173.side13595_sound⟩
def t13596 : Card gx false := ⟨Group173.side13596,Group173.side13596_sound⟩
def t13597 : Card gx false := ⟨Group173.side13597,Group173.side13597_sound⟩
def t13598 : Card gx false := ⟨Group173.side13598,Group173.side13598_sound⟩
def t13599 : Card gx false := ⟨Group173.side13599,Group173.side13599_sound⟩
def t13600 : Card gx false := ⟨Group173.side13600,Group173.side13600_sound⟩
def t13601 : Card gx false := ⟨Group173.side13601,Group173.side13601_sound⟩
def t13602 : Card gx false := ⟨Group173.side13602,Group173.side13602_sound⟩
def t13603 : Card gx false := ⟨Group173.side13603,Group173.side13603_sound⟩
def t13604 : Card gy true := ⟨Group173.side13604,Group173.side13604_sound⟩
def t13605 : Card gy true := ⟨Group173.side13605,Group173.side13605_sound⟩
def t13606 : Card gx false := ⟨Group173.side13606,Group173.side13606_sound⟩
def t13607 : Card gx false := ⟨Group173.side13607,Group173.side13607_sound⟩
def t13608 : Card gx false := ⟨Group173.side13608,Group173.side13608_sound⟩
def t13609 : Card gx false := ⟨Group173.side13609,Group173.side13609_sound⟩
def t13610 : Card gx false := ⟨Group173.side13610,Group173.side13610_sound⟩
def t13611 : Card gx false := ⟨Group173.side13611,Group173.side13611_sound⟩
def t13612 : Card gx false := ⟨Group173.side13612,Group173.side13612_sound⟩
def t13613 : Card gx false := ⟨Group173.side13613,Group173.side13613_sound⟩
def t13614 : Card gx false := ⟨Group173.side13614,Group173.side13614_sound⟩
def t13615 : Card gx false := ⟨Group173.side13615,Group173.side13615_sound⟩
def t13616 : Card gx false := ⟨Group173.side13616,Group173.side13616_sound⟩
def t13617 : Card gx false := ⟨Group173.side13617,Group173.side13617_sound⟩
def t13618 : Card gx false := ⟨Group173.side13618,Group173.side13618_sound⟩
def t13619 : Card gx false := ⟨Group173.side13619,Group173.side13619_sound⟩
def t13620 : Card gx false := ⟨Group173.side13620,Group173.side13620_sound⟩
def t13621 : Card gx false := ⟨Group174.side13621,Group174.side13621_sound⟩
def t13622 : Card gy true := ⟨Group174.side13622,Group174.side13622_sound⟩
def t13623 : Card gy true := ⟨Group174.side13623,Group174.side13623_sound⟩
def t13624 : Card gx false := ⟨Group174.side13624,Group174.side13624_sound⟩
def t13625 : Card gx false := ⟨Group174.side13625,Group174.side13625_sound⟩
def t13626 : Card gy true := ⟨Group174.side13626,Group174.side13626_sound⟩
def t13627 : Card gx false := ⟨Group174.side13627,Group174.side13627_sound⟩
def t13628 : Card gx false := ⟨Group174.side13628,Group174.side13628_sound⟩
def t13629 : Card gx false := ⟨Group174.side13629,Group174.side13629_sound⟩
def t13630 : Card gx false := ⟨Group174.side13630,Group174.side13630_sound⟩
def t13631 : Card gx false := ⟨Group174.side13631,Group174.side13631_sound⟩
def t13632 : Card gx false := ⟨Group174.side13632,Group174.side13632_sound⟩
def t13633 : Card gx false := ⟨Group174.side13633,Group174.side13633_sound⟩
def t13634 : Card gx false := ⟨Group174.side13634,Group174.side13634_sound⟩
def t13635 : Card gx false := ⟨Group174.side13635,Group174.side13635_sound⟩
def t13636 : Card gx false := ⟨Group174.side13636,Group174.side13636_sound⟩
def t13637 : Card gx false := ⟨Group174.side13637,Group174.side13637_sound⟩
def t13638 : Card gx false := ⟨Group174.side13638,Group174.side13638_sound⟩
def t13639 : Card gx false := ⟨Group174.side13639,Group174.side13639_sound⟩
def t13640 : Card gx false := ⟨Group174.side13640,Group174.side13640_sound⟩
def t13641 : Card gx false := ⟨Group174.side13641,Group174.side13641_sound⟩
def t13642 : Card gx false := ⟨Group174.side13642,Group174.side13642_sound⟩
def t13643 : Card gx false := ⟨Group174.side13643,Group174.side13643_sound⟩
def t13644 : Card gx false := ⟨Group174.side13644,Group174.side13644_sound⟩
def t13645 : Card gx false := ⟨Group174.side13645,Group174.side13645_sound⟩
def t13646 : Card gx false := ⟨Group174.side13646,Group174.side13646_sound⟩
def t13647 : Card gx false := ⟨Group174.side13647,Group174.side13647_sound⟩
def t13648 : Card gx false := ⟨Group174.side13648,Group174.side13648_sound⟩
def t13649 : Card gx false := ⟨Group174.side13649,Group174.side13649_sound⟩
def t13650 : Card gx false := ⟨Group174.side13650,Group174.side13650_sound⟩
def t13651 : Card gx false := ⟨Group174.side13651,Group174.side13651_sound⟩
def t13652 : Card gx false := ⟨Group174.side13652,Group174.side13652_sound⟩
def t13653 : Card gx false := ⟨Group174.side13653,Group174.side13653_sound⟩
def t13654 : Card gx false := ⟨Group174.side13654,Group174.side13654_sound⟩
def t13655 : Card gx false := ⟨Group174.side13655,Group174.side13655_sound⟩
def t13656 : Card gx false := ⟨Group174.side13656,Group174.side13656_sound⟩
def t13657 : Card gx false := ⟨Group174.side13657,Group174.side13657_sound⟩
def t13658 : Card gx false := ⟨Group174.side13658,Group174.side13658_sound⟩
def t13659 : Card gx false := ⟨Group174.side13659,Group174.side13659_sound⟩
def t13660 : Card gx false := ⟨Group174.side13660,Group174.side13660_sound⟩
def t13661 : Card gx false := ⟨Group174.side13661,Group174.side13661_sound⟩
def t13662 : Card gx false := ⟨Group174.side13662,Group174.side13662_sound⟩
def t13663 : Card gx false := ⟨Group174.side13663,Group174.side13663_sound⟩
def t13664 : Card gx false := ⟨Group174.side13664,Group174.side13664_sound⟩
def t13665 : Card gx false := ⟨Group174.side13665,Group174.side13665_sound⟩
def t13666 : Card gx false := ⟨Group174.side13666,Group174.side13666_sound⟩
def t13667 : Card gx false := ⟨Group174.side13667,Group174.side13667_sound⟩
def t13668 : Card gx false := ⟨Group174.side13668,Group174.side13668_sound⟩
def t13669 : Card gx false := ⟨Group175.side13669,Group175.side13669_sound⟩
def t13670 : Card gx false := ⟨Group175.side13670,Group175.side13670_sound⟩
def t13671 : Card gx false := ⟨Group175.side13671,Group175.side13671_sound⟩
def t13672 : Card gx false := ⟨Group175.side13672,Group175.side13672_sound⟩
def t13673 : Card gx false := ⟨Group175.side13673,Group175.side13673_sound⟩
def t13674 : Card gx false := ⟨Group175.side13674,Group175.side13674_sound⟩
def t13675 : Card gy true := ⟨Group175.side13675,Group175.side13675_sound⟩
def t13676 : Card gx false := ⟨Group175.side13676,Group175.side13676_sound⟩
def t13677 : Card gx false := ⟨Group175.side13677,Group175.side13677_sound⟩
def t13678 : Card gx false := ⟨Group175.side13678,Group175.side13678_sound⟩
def t13679 : Card gx false := ⟨Group175.side13679,Group175.side13679_sound⟩
def t13680 : Card gy true := ⟨Group175.side13680,Group175.side13680_sound⟩
def t13681 : Card gy true := ⟨Group175.side13681,Group175.side13681_sound⟩
def t13682 : Card gx false := ⟨Group175.side13682,Group175.side13682_sound⟩
def t13683 : Card gx false := ⟨Group175.side13683,Group175.side13683_sound⟩
def t13684 : Card gx false := ⟨Group175.side13684,Group175.side13684_sound⟩
def t13685 : Card gx false := ⟨Group175.side13685,Group175.side13685_sound⟩
def t13686 : Card gx false := ⟨Group175.side13686,Group175.side13686_sound⟩
def t13687 : Card gx false := ⟨Group175.side13687,Group175.side13687_sound⟩
def t13688 : Card gx false := ⟨Group175.side13688,Group175.side13688_sound⟩
def t13689 : Card gx false := ⟨Group175.side13689,Group175.side13689_sound⟩
def t13690 : Card gx false := ⟨Group175.side13690,Group175.side13690_sound⟩
def t13691 : Card gx false := ⟨Group175.side13691,Group175.side13691_sound⟩
def t13692 : Card gy true := ⟨Group175.side13692,Group175.side13692_sound⟩
def t13693 : Card gy true := ⟨Group175.side13693,Group175.side13693_sound⟩
def t13694 : Card gx false := ⟨Group175.side13694,Group175.side13694_sound⟩
def t13695 : Card gx false := ⟨Group175.side13695,Group175.side13695_sound⟩
def t13696 : Card gx false := ⟨Group175.side13696,Group175.side13696_sound⟩
def t13697 : Card gx false := ⟨Group175.side13697,Group175.side13697_sound⟩
def t13698 : Card gx false := ⟨Group175.side13698,Group175.side13698_sound⟩
def t13699 : Card gx false := ⟨Group175.side13699,Group175.side13699_sound⟩
def t13700 : Card gy true := ⟨Group175.side13700,Group175.side13700_sound⟩
def t13701 : Card gy true := ⟨Group175.side13701,Group175.side13701_sound⟩
def t13702 : Card gy true := ⟨Group175.side13702,Group175.side13702_sound⟩
def t13703 : Card gy true := ⟨Group175.side13703,Group175.side13703_sound⟩
def t13704 : Card gy true := ⟨Group175.side13704,Group175.side13704_sound⟩
def t13705 : Card gy true := ⟨Group175.side13705,Group175.side13705_sound⟩
def t13706 : Card gy true := ⟨Group175.side13706,Group175.side13706_sound⟩
def t13707 : Card gy true := ⟨Group175.side13707,Group175.side13707_sound⟩
def t13708 : Card gx false := ⟨Group175.side13708,Group175.side13708_sound⟩
def t13709 : Card gx false := ⟨Group175.side13709,Group175.side13709_sound⟩
def t13710 : Card gx false := ⟨Group175.side13710,Group175.side13710_sound⟩
def t13711 : Card gx false := ⟨Group175.side13711,Group175.side13711_sound⟩
def t13712 : Card gx false := ⟨Group175.side13712,Group175.side13712_sound⟩
def t13713 : Card gx false := ⟨Group175.side13713,Group175.side13713_sound⟩
def t13714 : Card gx false := ⟨Group175.side13714,Group175.side13714_sound⟩
def t13715 : Card gx false := ⟨Group175.side13715,Group175.side13715_sound⟩
def t13716 : Card gy true := ⟨Group175.side13716,Group175.side13716_sound⟩
def t13717 : Card gy true := ⟨Group175.side13717,Group175.side13717_sound⟩
def t13718 : Card gx false := ⟨Group175.side13718,Group175.side13718_sound⟩
def t13719 : Card gx false := ⟨Group175.side13719,Group175.side13719_sound⟩
def t13720 : Card gx false := ⟨Group175.side13720,Group175.side13720_sound⟩
def t13721 : Card gx false := ⟨Group175.side13721,Group175.side13721_sound⟩
def t13722 : Card gx false := ⟨Group175.side13722,Group175.side13722_sound⟩
def t13723 : Card gx false := ⟨Group175.side13723,Group175.side13723_sound⟩
def t13724 : Card gx false := ⟨Group175.side13724,Group175.side13724_sound⟩
def t13725 : Card gx false := ⟨Group175.side13725,Group175.side13725_sound⟩
def t13726 : Card gx false := ⟨Group175.side13726,Group175.side13726_sound⟩
def t13727 : Card gx false := ⟨Group176.side13727,Group176.side13727_sound⟩
def t13728 : Card gx false := ⟨Group176.side13728,Group176.side13728_sound⟩
def t13729 : Card gx false := ⟨Group176.side13729,Group176.side13729_sound⟩
def t13730 : Card gx false := ⟨Group176.side13730,Group176.side13730_sound⟩
def t13731 : Card gx false := ⟨Group176.side13731,Group176.side13731_sound⟩
def t13732 : Card gx false := ⟨Group176.side13732,Group176.side13732_sound⟩
def t13733 : Card gy true := ⟨Group176.side13733,Group176.side13733_sound⟩
def t13734 : Card gy true := ⟨Group176.side13734,Group176.side13734_sound⟩
def t13735 : Card gy true := ⟨Group176.side13735,Group176.side13735_sound⟩
def t13736 : Card gy true := ⟨Group176.side13736,Group176.side13736_sound⟩
def t13737 : Card gx false := ⟨Group176.side13737,Group176.side13737_sound⟩
def t13738 : Card gx false := ⟨Group176.side13738,Group176.side13738_sound⟩
def t13739 : Card gx false := ⟨Group176.side13739,Group176.side13739_sound⟩
def t13740 : Card gx false := ⟨Group176.side13740,Group176.side13740_sound⟩
def t13741 : Card gx false := ⟨Group176.side13741,Group176.side13741_sound⟩
def t13742 : Card gy true := ⟨Group176.side13742,Group176.side13742_sound⟩
def t13743 : Card gy true := ⟨Group176.side13743,Group176.side13743_sound⟩
def t13744 : Card gx false := ⟨Group176.side13744,Group176.side13744_sound⟩
def t13745 : Card gx false := ⟨Group176.side13745,Group176.side13745_sound⟩
def t13746 : Card gx false := ⟨Group176.side13746,Group176.side13746_sound⟩
def t13747 : Card gx false := ⟨Group176.side13747,Group176.side13747_sound⟩
def t13748 : Card gy true := ⟨Group176.side13748,Group176.side13748_sound⟩
def t13749 : Card gy true := ⟨Group176.side13749,Group176.side13749_sound⟩
def t13750 : Card gx false := ⟨Group176.side13750,Group176.side13750_sound⟩
def t13751 : Card gy true := ⟨Group176.side13751,Group176.side13751_sound⟩
def t13752 : Card gy true := ⟨Group176.side13752,Group176.side13752_sound⟩
def t13753 : Card gy true := ⟨Group176.side13753,Group176.side13753_sound⟩
def t13754 : Card gy true := ⟨Group176.side13754,Group176.side13754_sound⟩
def t13755 : Card gx false := ⟨Group176.side13755,Group176.side13755_sound⟩
def t13756 : Card gx false := ⟨Group176.side13756,Group176.side13756_sound⟩
def t13757 : Card gx false := ⟨Group176.side13757,Group176.side13757_sound⟩
def t13758 : Card gx false := ⟨Group176.side13758,Group176.side13758_sound⟩
def t13759 : Card gx false := ⟨Group176.side13759,Group176.side13759_sound⟩
def t13760 : Card gx false := ⟨Group176.side13760,Group176.side13760_sound⟩
def t13761 : Card gx false := ⟨Group176.side13761,Group176.side13761_sound⟩
def t13762 : Card gx false := ⟨Group176.side13762,Group176.side13762_sound⟩
def t13763 : Card gx false := ⟨Group176.side13763,Group176.side13763_sound⟩
def t13764 : Card gx false := ⟨Group176.side13764,Group176.side13764_sound⟩
def t13765 : Card gx false := ⟨Group176.side13765,Group176.side13765_sound⟩
def t13766 : Card gx false := ⟨Group176.side13766,Group176.side13766_sound⟩
def t13767 : Card gx false := ⟨Group176.side13767,Group176.side13767_sound⟩
def t13768 : Card gx false := ⟨Group176.side13768,Group176.side13768_sound⟩
def t13769 : Card gx false := ⟨Group176.side13769,Group176.side13769_sound⟩
def t13770 : Card gx false := ⟨Group176.side13770,Group176.side13770_sound⟩
def t13771 : Card gy true := ⟨Group176.side13771,Group176.side13771_sound⟩
def t13772 : Card gy true := ⟨Group176.side13772,Group176.side13772_sound⟩
def t13773 : Card gx false := ⟨Group176.side13773,Group176.side13773_sound⟩
def t13774 : Card gx false := ⟨Group176.side13774,Group176.side13774_sound⟩
def t13775 : Card gy true := ⟨Group176.side13775,Group176.side13775_sound⟩
def t13776 : Card gy true := ⟨Group176.side13776,Group176.side13776_sound⟩
def t13777 : Card gx false := ⟨Group177.side13777,Group177.side13777_sound⟩
def t13778 : Card gx false := ⟨Group177.side13778,Group177.side13778_sound⟩
def t13779 : Card gy true := ⟨Group177.side13779,Group177.side13779_sound⟩
def t13780 : Card gy true := ⟨Group177.side13780,Group177.side13780_sound⟩
def t13781 : Card gx false := ⟨Group177.side13781,Group177.side13781_sound⟩
def t13782 : Card gx false := ⟨Group177.side13782,Group177.side13782_sound⟩
def t13783 : Card gx false := ⟨Group177.side13783,Group177.side13783_sound⟩
def t13784 : Card gx false := ⟨Group177.side13784,Group177.side13784_sound⟩
def t13785 : Card gx false := ⟨Group177.side13785,Group177.side13785_sound⟩
def t13786 : Card gx false := ⟨Group177.side13786,Group177.side13786_sound⟩
def t13787 : Card gx false := ⟨Group177.side13787,Group177.side13787_sound⟩
def t13788 : Card gx false := ⟨Group177.side13788,Group177.side13788_sound⟩
def t13789 : Card gx false := ⟨Group177.side13789,Group177.side13789_sound⟩
def t13790 : Card gx false := ⟨Group177.side13790,Group177.side13790_sound⟩
def t13791 : Card gx false := ⟨Group177.side13791,Group177.side13791_sound⟩
def t13792 : Card gx false := ⟨Group177.side13792,Group177.side13792_sound⟩
def t13793 : Card gx false := ⟨Group177.side13793,Group177.side13793_sound⟩
def t13794 : Card gx false := ⟨Group177.side13794,Group177.side13794_sound⟩
def t13795 : Card gx false := ⟨Group177.side13795,Group177.side13795_sound⟩
def t13796 : Card gx false := ⟨Group177.side13796,Group177.side13796_sound⟩
def t13797 : Card gx false := ⟨Group177.side13797,Group177.side13797_sound⟩
def t13798 : Card gx false := ⟨Group177.side13798,Group177.side13798_sound⟩
def t13799 : Card gx false := ⟨Group177.side13799,Group177.side13799_sound⟩
def t13800 : Card gx false := ⟨Group177.side13800,Group177.side13800_sound⟩
def t13801 : Card gx false := ⟨Group177.side13801,Group177.side13801_sound⟩
def t13802 : Card gx false := ⟨Group177.side13802,Group177.side13802_sound⟩
def t13803 : Card gx false := ⟨Group177.side13803,Group177.side13803_sound⟩
def t13804 : Card gx false := ⟨Group177.side13804,Group177.side13804_sound⟩
def t13805 : Card gx false := ⟨Group177.side13805,Group177.side13805_sound⟩
def t13806 : Card gx false := ⟨Group177.side13806,Group177.side13806_sound⟩
def t13807 : Card gx false := ⟨Group177.side13807,Group177.side13807_sound⟩
def t13808 : Card gx false := ⟨Group177.side13808,Group177.side13808_sound⟩
def t13809 : Card gx false := ⟨Group177.side13809,Group177.side13809_sound⟩
def t13810 : Card gx false := ⟨Group177.side13810,Group177.side13810_sound⟩
def t13811 : Card gx false := ⟨Group177.side13811,Group177.side13811_sound⟩
def t13812 : Card gx false := ⟨Group177.side13812,Group177.side13812_sound⟩
def t13813 : Card gx false := ⟨Group177.side13813,Group177.side13813_sound⟩
def t13814 : Card gx false := ⟨Group177.side13814,Group177.side13814_sound⟩
def t13815 : Card gx false := ⟨Group177.side13815,Group177.side13815_sound⟩
def t13816 : Card gx false := ⟨Group177.side13816,Group177.side13816_sound⟩
def t13817 : Card gx false := ⟨Group177.side13817,Group177.side13817_sound⟩
def t13818 : Card gx false := ⟨Group177.side13818,Group177.side13818_sound⟩
def t13819 : Card gx false := ⟨Group177.side13819,Group177.side13819_sound⟩
def t13820 : Card gx false := ⟨Group177.side13820,Group177.side13820_sound⟩
def t13821 : Card gx false := ⟨Group177.side13821,Group177.side13821_sound⟩
def t13822 : Card gx false := ⟨Group177.side13822,Group177.side13822_sound⟩
def t13823 : Card gx false := ⟨Group177.side13823,Group177.side13823_sound⟩
def t13824 : Card gx false := ⟨Group177.side13824,Group177.side13824_sound⟩
def t13825 : Card gx false := ⟨Group177.side13825,Group177.side13825_sound⟩
def t13826 : Card gx false := ⟨Group177.side13826,Group177.side13826_sound⟩
def t13827 : Card gx false := ⟨Group177.side13827,Group177.side13827_sound⟩
def t13828 : Card gx false := ⟨Group177.side13828,Group177.side13828_sound⟩
def t13829 : Card gx false := ⟨Group177.side13829,Group177.side13829_sound⟩
def t13830 : Card gx false := ⟨Group177.side13830,Group177.side13830_sound⟩
def t13831 : Card gx false := ⟨Group177.side13831,Group177.side13831_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.stop 95 t12956 t12957)
(.right false 132500000000000000000000000
(.stop 95 t12958 t12959)
(.stop 95 t12958 t12960)))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t12961 t12962)
(.right false 397500000000000000000000000
(.stop 95 t12963 t12964)
(.stop 95 t12963 t12965)))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t12966 t12964)
(.stop 95 t12967 t12964))
(.left false 375000000000000000000000000
(.stop 95 t12966 t12965)
(.stop 95 t12967 t12965)))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t12968 t12959)
(.left false 750000000000000000000000000
(.stop 95 t12969 t12960)
(.stop 95 t12970 t12960)))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12969 t12972)
(.stop 95 t12969 t12971))
(.right true 41250000000000000000000000
(.stop 95 t12970 t12972)
(.stop 95 t12970 t12971)))
(.left false 750000000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t12969 t12974)
(.stop 95 t12969 t12973))
(.right true 41250000000000000000000000
(.stop 95 t12970 t12974)
(.stop 95 t12970 t12973))))))

theorem tree11_ok : Route.test 92 359 62786558739394 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 265000000000000000000000000
(.left false 250000000000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.stop 159 t12956 t12975)
(.left false 125000000000000000000000000
(.stop 95 t12961 t12976)
(.right true 76250000000000000000000000
(.stop 95 t12963 t12977)
(.stop 95 t12963 t12978))))
(.right false 198750000000000000000000000
(.left false 125000000000000000000000000
(.stop 127 t12961 t12979)
(.right true 76250000000000000000000000
(.stop 95 t12963 t12980)
(.stop 127 t12963 t12981)))
(.left false 125000000000000000000000000
(.stop 127 t12961 t12982)
(.right true 76250000000000000000000000
(.stop 95 t12963 t12983)
(.left false 187500000000000000000000000
(.stop 95 t12984 t12985)
(.stop 127 t12986 t12985))))))
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 375000000000000000000000000
(.stop 127 t12966 t12975)
(.stop 127 t12967 t12975))
(.right true 76250000000000000000000000
(.stop 95 t12958 t12977)
(.left false 375000000000000000000000000
(.stop 95 t12966 t12978)
(.stop 95 t12967 t12978))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12958 t12980)
(.left false 375000000000000000000000000
(.stop 127 t12966 t12981)
(.right true 102812500000000000000000000
(.stop 95 t12967 t12987)
(.stop 95 t12967 t12988))))
(.left false 375000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12966 t12983)
(.right true 102812500000000000000000000
(.stop 95 t12966 t12989)
(.stop 95 t12966 t12990)))
(.right true 76250000000000000000000000
(.stop 95 t12967 t12983)
(.right true 102812500000000000000000000
(.stop 95 t12967 t12989)
(.stop 127 t12967 t12990)))))))
(.left false 250000000000000000000000000
(.right false 397500000000000000000000000
(.left false 125000000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t12961 t12991)
(.stop 127 t12961 t12992))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12963 t12993)
(.left false 187500000000000000000000000
(.stop 127 t12984 t12994)
(.stop 127 t12986 t12994)))
(.left false 187500000000000000000000000
(.stop 127 t12984 t12992)
(.right true 76250000000000000000000000
(.stop 95 t12986 t12995)
(.stop 127 t12986 t12996)))))
(.left false 125000000000000000000000000
(.stop 159 t12961 t12997)
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12984 t12998)
(.stop 127 t12984 t12999))
(.right true 76250000000000000000000000
(.stop 95 t12986 t12998)
(.left true 41250000000000000000000000
(.stop 127 t13001 t12999)
(.stop 127 t13000 t12999))))))
(.right false 397500000000000000000000000
(.left false 375000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12966 t12993)
(.left true 41250000000000000000000000
(.stop 127 t13003 t12994)
(.stop 159 t13002 t12994)))
(.right true 76250000000000000000000000
(.stop 95 t12966 t12995)
(.left true 41250000000000000000000000
(.stop 127 t13003 t12996)
(.stop 159 t13002 t12996))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12967 t12993)
(.left true 41250000000000000000000000
(.stop 127 t13005 t12994)
(.stop 159 t13004 t12994)))
(.right true 76250000000000000000000000
(.stop 95 t12967 t12995)
(.left true 41250000000000000000000000
(.stop 127 t13005 t12996)
(.stop 159 t13004 t12996)))))
(.left false 375000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13003 t12998)
(.stop 159 t13003 t12999))
(.right true 76250000000000000000000000
(.stop 95 t13002 t12998)
(.right true 102812500000000000000000000
(.stop 95 t13002 t13006)
(.stop 159 t13002 t13007))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13005 t12998)
(.stop 191 t13005 t12999))
(.right true 76250000000000000000000000
(.stop 95 t13004 t12998)
(.right true 102812500000000000000000000
(.stop 95 t13004 t13006)
(.stop 159 t13004 t13007))))))))
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 750000000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12969 t13008)
(.stop 95 t12969 t13009))
(.right true 76250000000000000000000000
(.stop 95 t12969 t12977)
(.stop 127 t12969 t12978)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12970 t13008)
(.stop 95 t12970 t13009))
(.right true 76250000000000000000000000
(.stop 95 t12970 t12977)
(.stop 127 t12970 t12978))))
(.right false 198750000000000000000000000
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12969 t12980)
(.right true 102812500000000000000000000
(.stop 95 t12969 t12987)
(.stop 127 t12969 t12988)))
(.right true 76250000000000000000000000
(.stop 95 t12970 t12980)
(.right true 102812500000000000000000000
(.stop 95 t12970 t12987)
(.stop 127 t12970 t12988))))
(.left false 750000000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12969 t12983)
(.right true 102812500000000000000000000
(.stop 95 t12969 t12989)
(.stop 127 t12969 t12990)))
(.right true 76250000000000000000000000
(.stop 95 t12970 t12983)
(.right true 102812500000000000000000000
(.stop 95 t12970 t12989)
(.stop 127 t12970 t12990))))))
(.right false 397500000000000000000000000
(.left false 750000000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12969 t12993)
(.left true 41250000000000000000000000
(.stop 159 t13013 t12994)
(.right true 102812500000000000000000000
(.stop 95 t13010 t13011)
(.stop 127 t13010 t13012))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13013 t12995)
(.stop 191 t13013 t12996))
(.right true 76250000000000000000000000
(.stop 95 t13010 t12995)
(.right true 102812500000000000000000000
(.stop 95 t13010 t13014)
(.stop 159 t13010 t13015)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t12970 t12993)
(.left true 41250000000000000000000000
(.stop 159 t13017 t12994)
(.right true 102812500000000000000000000
(.stop 95 t13016 t13011)
(.stop 127 t13016 t13012))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13017 t12995)
(.stop 159 t13017 t12996))
(.right true 76250000000000000000000000
(.stop 95 t13016 t12995)
(.right true 102812500000000000000000000
(.stop 95 t13016 t13014)
(.stop 127 t13016 t13015))))))
(.left false 750000000000000000000000000
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13013 t12998)
(.left true 24062500000000000000000000
(.stop 127 t13021 t12999)
(.stop 191 t13020 t12999)))
(.right true 76250000000000000000000000
(.stop 95 t13010 t12998)
(.right true 102812500000000000000000000
(.stop 127 t13010 t13006)
(.right false 463750000000000000000000000
(.stop 159 t13010 t13018)
(.stop 127 t13010 t13019)))))
(.left true 41250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13017 t12998)
(.left true 24062500000000000000000000
(.stop 127 t13023 t12999)
(.stop 191 t13022 t12999)))
(.right true 76250000000000000000000000
(.stop 95 t13016 t12998)
(.right true 102812500000000000000000000
(.stop 127 t13016 t13006)
(.right false 463750000000000000000000000
(.stop 127 t13016 t13018)
(.stop 127 t13016 t13019)))))))))

theorem tree10_ok : Route.test 92 359 62786558739394 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1291250000000000000000000000
(.left false 250000000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t13024 t12957)
(.left true 228847656250000000000000000
(.stop 95 t13025 t12957)
(.stop 95 t13026 t12957)))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13027 t12959)
(.left false 187500000000000000000000000
(.stop 95 t13028 t12960)
(.stop 95 t13029 t12960)))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13030 t12959)
(.stop 95 t13030 t12960))
(.left false 187500000000000000000000000
(.stop 95 t13031 t12957)
(.stop 95 t13032 t12957)))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.stop 95 t13024 t12964)
(.stop 95 t13024 t12965))
(.left true 228847656250000000000000000
(.stop 95 t13025 t12962)
(.stop 95 t13026 t12962)))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t13028 t12964)
(.stop 95 t13029 t12964))
(.left false 187500000000000000000000000
(.stop 95 t13028 t12965)
(.stop 95 t13029 t12965)))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.stop 95 t13033 t12962)
(.right false 397500000000000000000000000
(.stop 95 t13034 t12964)
(.stop 95 t13034 t12965)))
(.left false 187500000000000000000000000
(.stop 95 t13031 t12962)
(.right false 397500000000000000000000000
(.stop 95 t13032 t12964)
(.stop 95 t13032 t12965)))))))
(.left true 750390625000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.stop 63 t13035 t12957)
(.stop 95 t13035 t12962))
(.right false 265000000000000000000000000
(.stop 63 t13036 t12957)
(.stop 63 t13036 t12962)))
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t13037 t12957)
(.stop 95 t13038 t12957))
(.left false 187500000000000000000000000
(.stop 95 t13037 t12962)
(.right false 397500000000000000000000000
(.stop 95 t13038 t12964)
(.stop 95 t13038 t12965))))
(.right false 265000000000000000000000000
(.stop 95 t13039 t12957)
(.left false 187500000000000000000000000
(.stop 63 t13040 t12962)
(.stop 95 t13041 t12962)))))
(.left false 125000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t13042 t13043)
(.stop 47 t13044 t13043))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t13045 t12957)
(.stop 47 t13045 t12962))
(.stop 47 t13046 t13043)))))
(.left true 364062500000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13047 t12959)
(.right false 198750000000000000000000000
(.stop 95 t13047 t13048)
(.stop 95 t13047 t13049)))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13050 t12959)
(.left false 312500000000000000000000000
(.stop 95 t13051 t12960)
(.stop 95 t13052 t12960)))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13053 t12959)
(.stop 95 t13053 t12960))
(.right false 132500000000000000000000000
(.stop 95 t13054 t12959)
(.left true 291625976562500000000000000
(.stop 95 t13055 t12960)
(.stop 95 t13056 t12960))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13047 t12972)
(.stop 95 t13047 t12971))
(.right true 41250000000000000000000000
(.stop 95 t13047 t12974)
(.left false 312500000000000000000000000
(.stop 95 t13057 t12973)
(.stop 95 t13058 t12973))))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t13051 t12964)
(.stop 95 t13052 t12964))
(.left false 312500000000000000000000000
(.stop 95 t13051 t12965)
(.stop 95 t13052 t12965)))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.stop 127 t13053 t12964)
(.stop 127 t13053 t12965))
(.right false 397500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13055 t12964)
(.stop 95 t13056 t12964))
(.left true 291625976562500000000000000
(.stop 95 t13055 t12965)
(.stop 95 t13056 t12965)))))))
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13059 t12959)
(.right false 198750000000000000000000000
(.stop 95 t13059 t13048)
(.stop 95 t13059 t13049)))
(.left true 228847656250000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13060 t12959)
(.right false 198750000000000000000000000
(.stop 95 t13060 t13048)
(.stop 95 t13060 t13049)))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t13061 t12959)
(.stop 127 t13062 t12959))
(.left false 437500000000000000000000000
(.right false 198750000000000000000000000
(.stop 127 t13061 t13048)
(.stop 127 t13061 t13049))
(.right false 198750000000000000000000000
(.stop 127 t13062 t13048)
(.left true 291625976562500000000000000
(.stop 95 t13063 t13049)
(.stop 95 t13064 t13049)))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13059 t12972)
(.stop 95 t13059 t12971))
(.right true 41250000000000000000000000
(.stop 95 t13059 t12974)
(.stop 95 t13059 t12973)))
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13060 t12972)
(.left true 175727539062500000000000000
(.stop 95 t13065 t12971)
(.stop 95 t13066 t12971)))
(.right true 41250000000000000000000000
(.stop 127 t13060 t12974)
(.left true 175727539062500000000000000
(.stop 95 t13065 t12973)
(.stop 95 t13066 t12973))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13067 t12964)
(.stop 95 t13068 t12964))
(.left true 291625976562500000000000000
(.stop 95 t13063 t12964)
(.stop 127 t13064 t12964)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13067 t12965)
(.stop 95 t13068 t12965))
(.left true 291625976562500000000000000
(.stop 127 t13063 t12965)
(.stop 127 t13064 t12965))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.left true 537910156250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13069 t12957)
(.stop 63 t13070 t12957))
(.right false 132500000000000000000000000
(.stop 95 t13071 t12959)
(.left true 446157226562500000000000000
(.stop 95 t13072 t12960)
(.stop 95 t13073 t12960))))
(.left false 312500000000000000000000000
(.right false 397500000000000000000000000
(.stop 127 t13074 t12964)
(.left true 446157226562500000000000000
(.stop 95 t13069 t12965)
(.stop 95 t13070 t12965)))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13072 t12964)
(.stop 95 t13073 t12964))
(.left true 446157226562500000000000000
(.stop 95 t13072 t12965)
(.stop 95 t13073 t12965)))))
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t13075 t12957)
(.left true 639321289062500000000000000
(.stop 95 t13076 t12957)
(.stop 63 t13077 t12957)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13078 t12962)
(.stop 63 t13079 t12962))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t13076 t12964)
(.stop 95 t13076 t12965))
(.stop 95 t13077 t12962)))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13080 t12959)
(.stop 95 t13081 t12959))
(.left true 446157226562500000000000000
(.stop 95 t13082 t12959)
(.stop 127 t13083 t12959)))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13080 t12960)
(.stop 127 t13081 t12960))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t13082 t13048)
(.stop 127 t13082 t13049))
(.right false 198750000000000000000000000
(.stop 127 t13083 t13048)
(.stop 159 t13083 t13049)))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t13084 t12959)
(.stop 95 t13084 t12960))
(.stop 95 t13085 t12957))
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t13086 t12959)
(.right false 198750000000000000000000000
(.stop 95 t13086 t13048)
(.stop 127 t13086 t13049)))
(.right false 132500000000000000000000000
(.stop 95 t13087 t12959)
(.stop 95 t13087 t12960)))))
(.left true 537910156250000000000000000
(.left false 437500000000000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13080 t12964)
(.stop 159 t13081 t12964))
(.left true 446157226562500000000000000
(.stop 159 t13080 t12965)
(.left true 490826416015625000000000000
(.stop 127 t13088 t12965)
(.stop 127 t13089 t12965))))
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 127 t13082 t12972)
(.stop 159 t13082 t12971))
(.right true 41250000000000000000000000
(.stop 191 t13083 t12972)
(.left true 490826416015625000000000000
(.stop 127 t13090 t12971)
(.stop 159 t13091 t12971))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 127 t13082 t12974)
(.stop 159 t13082 t12973))
(.right true 41250000000000000000000000
(.stop 255 t13083 t12974)
(.left true 490826416015625000000000000
(.stop 159 t13090 t12973)
(.stop 159 t13091 t12973))))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t13084 t12964)
(.stop 127 t13084 t12965))
(.right false 397500000000000000000000000
(.stop 95 t13085 t12964)
(.stop 95 t13085 t12965)))
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.stop 127 t13092 t12972)
(.stop 127 t13092 t12971))
(.stop 159 t13093 t12964))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.stop 127 t13092 t12974)
(.stop 159 t13092 t12973))
(.left false 468750000000000000000000000
(.stop 95 t13094 t12965)
(.stop 127 t13095 t12965))))
(.right false 397500000000000000000000000
(.stop 159 t13087 t12964)
(.left true 693648681640625000000000000
(.stop 127 t13096 t12965)
(.stop 95 t13097 t12965))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.stop 95 t13098 t12957)
(.left false 312500000000000000000000000
(.stop 47 t13099 t12962)
(.stop 63 t13100 t12962)))
(.stop 47 t13101 t13043))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t13102 t12957)
(.left true 871118164062500000000000000
(.stop 63 t13103 t12957)
(.stop 47 t13104 t12957)))
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t13105 t12962)
(.stop 47 t13106 t12962))
(.left true 871118164062500000000000000
(.stop 95 t13103 t12962)
(.stop 47 t13104 t12962))))
(.stop 63 t13107 t13043))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t13108 t13043)
(.stop 31 t13109 t13043))
(.stop 23 t13110 t13043))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t13111 t13043)
(.stop 47 t13112 t13043))
(.stop 31 t13113 t13043)))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t13114 t13043)
(.stop 15 t13115 t13043))
(.left true 3841015625000000000000000000
(.stop 23 t13116 t13043)
(.stop 15 t13117 t13043)))))
(.left false 750000000000000000000000000
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.stop 95 t13118 t12959)
(.right false 198750000000000000000000000
(.stop 95 t13118 t13048)
(.stop 127 t13118 t13049)))
(.left false 625000000000000000000000000
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13119 t12959)
(.left true 291625976562500000000000000
(.stop 95 t13120 t12959)
(.stop 127 t13121 t12959)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t13119 t13048)
(.stop 127 t13119 t13049))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13120 t13048)
(.stop 127 t13121 t13048))
(.left true 291625976562500000000000000
(.stop 127 t13120 t13049)
(.left false 562500000000000000000000000
(.stop 95 t13122 t13049)
(.stop 127 t13123 t13049))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13124 t12959)
(.right false 66250000000000000000000000
(.stop 127 t13125 t13126)
(.stop 255 t13125 t13127)))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.stop 95 t13124 t13048)
(.stop 127 t13124 t13049))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13128 t13048)
(.stop 159 t13129 t13048))
(.right true 41250000000000000000000000
(.stop 255 t13125 t13131)
(.left true 291625976562500000000000000
(.stop 95 t13128 t13130)
(.stop 127 t13129 t13130))))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13118 t12972)
(.left false 625000000000000000000000000
(.stop 95 t13132 t12971)
(.stop 95 t13133 t12971)))
(.right true 41250000000000000000000000
(.stop 127 t13118 t12974)
(.left false 625000000000000000000000000
(.stop 95 t13132 t12973)
(.stop 95 t13133 t12973))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13119 t12972)
(.stop 127 t13119 t12971))
(.right true 41250000000000000000000000
(.stop 127 t13119 t12974)
(.stop 127 t13119 t12973)))
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13120 t12972)
(.stop 159 t13121 t12972))
(.left true 291625976562500000000000000
(.stop 127 t13120 t12971)
(.left false 562500000000000000000000000
(.stop 127 t13122 t12971)
(.stop 127 t13123 t12971))))
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13120 t12974)
(.stop 159 t13121 t12974))
(.left true 291625976562500000000000000
(.stop 127 t13120 t12973)
(.left false 562500000000000000000000000
(.stop 127 t13122 t12973)
(.stop 127 t13123 t12973))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13124 t12972)
(.stop 127 t13124 t12971))
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12972)
(.stop 159 t13129 t12972))
(.left true 291625976562500000000000000
(.stop 127 t13128 t12971)
(.left false 687500000000000000000000000
(.stop 159 t13134 t12971)
(.stop 159 t13135 t12971)))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13124 t12974)
(.stop 127 t13124 t12973))
(.right true 41250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12974)
(.stop 159 t13129 t12974))
(.left true 291625976562500000000000000
(.stop 127 t13128 t12973)
(.left false 687500000000000000000000000
(.stop 159 t13134 t12973)
(.stop 159 t13135 t12973)))))))))
(.left true 750390625000000000000000000
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.stop 127 t13136 t12959)
(.stop 127 t13137 t12959))
(.left false 562500000000000000000000000
(.right false 66250000000000000000000000
(.stop 127 t13138 t13126)
(.stop 159 t13138 t13127))
(.right false 66250000000000000000000000
(.stop 159 t13139 t13126)
(.left true 490826416015625000000000000
(.stop 127 t13140 t13127)
(.stop 159 t13141 t13127)))))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t13136 t13048)
(.stop 159 t13137 t13048))
(.left false 562500000000000000000000000
(.stop 159 t13136 t13049)
(.right true 41250000000000000000000000
(.stop 127 t13137 t13131)
(.stop 159 t13137 t13130))))
(.left false 562500000000000000000000000
(.right false 198750000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13142 t13048)
(.stop 127 t13143 t13048))
(.right true 41250000000000000000000000
(.stop 191 t13138 t13131)
(.left true 490826416015625000000000000
(.stop 127 t13142 t13130)
(.stop 159 t13143 t13130))))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13140 t13145)
(.stop 159 t13141 t13145))
(.left true 490826416015625000000000000
(.stop 127 t13140 t13144)
(.stop 159 t13141 t13144)))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13140 t13131)
(.stop 159 t13141 t13131))
(.left true 490826416015625000000000000
(.stop 159 t13140 t13130)
(.stop 191 t13141 t13130)))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 132500000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13146 t12959)
(.stop 127 t13147 t12959))
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13146 t13048)
(.stop 127 t13147 t13048))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 127 t13148 t13049)
(.stop 127 t13149 t13049))
(.stop 159 t13147 t13049))))
(.right false 132500000000000000000000000
(.stop 127 t13150 t12959)
(.left true 693648681640625000000000000
(.right false 198750000000000000000000000
(.stop 95 t13151 t13048)
(.stop 127 t13151 t13049))
(.stop 95 t13152 t12960))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 159 t13153 t13126)
(.left true 587408447265625000000000000
(.stop 191 t13154 t13127)
(.stop 159 t13155 t13127)))
(.left true 693648681640625000000000000
(.right false 66250000000000000000000000
(.stop 127 t13156 t13126)
(.stop 127 t13156 t13127))
(.stop 95 t13157 t12959)))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.stop 159 t13154 t13145)
(.left false 593750000000000000000000000
(.stop 127 t13158 t13144)
(.stop 159 t13159 t13144)))
(.left false 593750000000000000000000000
(.stop 127 t13160 t13048)
(.stop 159 t13161 t13048)))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t13158 t13131)
(.stop 159 t13159 t13131))
(.left false 593750000000000000000000000
(.stop 159 t13158 t13130)
(.stop 191 t13159 t13130)))
(.right true 41250000000000000000000000
(.stop 191 t13155 t13131)
(.left false 593750000000000000000000000
(.stop 127 t13160 t13130)
(.stop 159 t13161 t13130)))))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 127 t13162 t13048)
(.stop 127 t13163 t13048))
(.stop 127 t13157 t13048))
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 127 t13162 t13049)
(.stop 191 t13163 t13049))
(.stop 127 t13157 t13049)))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t13136 t12972)
(.right false 331250000000000000000000000
(.stop 159 t13136 t13164)
(.stop 159 t13136 t13165)))
(.right true 41250000000000000000000000
(.stop 191 t13137 t12972)
(.right false 331250000000000000000000000
(.stop 159 t13137 t13164)
(.stop 191 t13137 t13165))))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13142 t12972)
(.stop 191 t13143 t12972))
(.left true 490826416015625000000000000
(.stop 191 t13142 t12971)
(.right false 331250000000000000000000000
(.stop 159 t13143 t13164)
(.stop 191 t13143 t13165))))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13140 t12972)
(.right true 24062500000000000000000000
(.stop 159 t13141 t13169)
(.stop 255 t13141 t13168)))
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13140 t13164)
(.stop 255 t13141 t13164))
(.left true 490826416015625000000000000
(.stop 191 t13140 t13165)
(.left false 593750000000000000000000000
(.stop 159 t13166 t13165)
(.stop 191 t13167 t13165)))))))
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t13136 t12974)
(.stop 191 t13136 t12973))
(.right true 41250000000000000000000000
(.stop 159 t13137 t12974)
(.left true 403902587890625000000000000
(.stop 127 t13170 t12973)
(.stop 159 t13171 t12973))))
(.left false 562500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13142 t12974)
(.stop 191 t13143 t12974))
(.left true 490826416015625000000000000
(.stop 191 t13142 t12973)
(.left false 531250000000000000000000000
(.stop 159 t13172 t12973)
(.stop 191 t13173 t12973))))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13140 t12974)
(.right true 24062500000000000000000000
(.stop 159 t13141 t13177)
(.stop 191 t13141 t13176)))
(.left true 490826416015625000000000000
(.stop 255 t13140 t12973)
(.left false 593750000000000000000000000
(.stop 319 t13166 t12973)
(.right false 463750000000000000000000000
(.stop 191 t13167 t13174)
(.stop 255 t13167 t13175))))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 127 t13148 t12972)
(.stop 159 t13149 t12972))
(.stop 191 t13147 t12972))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.stop 191 t13146 t13164)
(.stop 255 t13146 t13165))
(.left false 531250000000000000000000000
(.stop 127 t13178 t12971)
(.stop 191 t13179 t12971))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 127 t13148 t12974)
(.stop 159 t13149 t12974))
(.left false 531250000000000000000000000
(.stop 127 t13178 t12974)
(.stop 127 t13179 t12974)))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t13148 t12973)
(.stop 255 t13149 t12973))
(.left false 531250000000000000000000000
(.stop 159 t13178 t12973)
(.stop 191 t13179 t12973)))))
(.right false 397500000000000000000000000
(.left true 693648681640625000000000000
(.left false 531250000000000000000000000
(.stop 127 t13180 t12964)
(.stop 255 t13181 t12964))
(.stop 127 t13152 t12964))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.stop 159 t13151 t12974)
(.left false 531250000000000000000000000
(.stop 127 t13180 t12973)
(.stop 159 t13181 t12973)))
(.stop 159 t13152 t12965))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 255 t13158 t12972)
(.right true 24062500000000000000000000
(.stop 127 t13159 t13169)
(.stop 191 t13159 t13168)))
(.left false 593750000000000000000000000
(.stop 159 t13160 t12972)
(.right true 24062500000000000000000000
(.stop 127 t13161 t13169)
(.stop 191 t13161 t13168))))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t13158 t13164)
(.stop 191 t13159 t13164))
(.left false 593750000000000000000000000
(.stop 191 t13158 t13165)
(.stop 255 t13159 t13165)))
(.right false 331250000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t13160 t13164)
(.stop 191 t13161 t13164))
(.left false 593750000000000000000000000
(.stop 159 t13160 t13165)
(.stop 191 t13161 t13165)))))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t13162 t12972)
(.stop 191 t13163 t12972))
(.left false 593750000000000000000000000
(.stop 191 t13162 t12971)
(.right false 331250000000000000000000000
(.stop 159 t13163 t13164)
(.stop 191 t13163 t13165))))
(.right true 41250000000000000000000000
(.stop 159 t13157 t12972)
(.left false 593750000000000000000000000
(.stop 127 t13182 t12971)
(.stop 159 t13183 t12971)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 159 t13154 t13177)
(.left false 593750000000000000000000000
(.stop 159 t13158 t13176)
(.stop 191 t13159 t13176)))
(.left false 593750000000000000000000000
(.stop 191 t13160 t12974)
(.right true 24062500000000000000000000
(.stop 127 t13161 t13177)
(.stop 191 t13161 t13176))))
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13158 t13174)
(.stop 255 t13158 t13175))
(.right false 463750000000000000000000000
(.left true 562357482910156250000000000
(.stop 191 t13184 t13174)
(.stop 255 t13185 t13174))
(.left true 562357482910156250000000000
(.stop 191 t13184 t13175)
(.stop 255 t13185 t13175))))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t13160 t13174)
(.stop 191 t13160 t13175))
(.right false 463750000000000000000000000
(.stop 255 t13161 t13174)
(.left true 613063049316406250000000000
(.stop 255 t13186 t13175)
(.stop 255 t13187 t13175))))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 159 t13162 t12974)
(.stop 255 t13163 t12974))
(.stop 159 t13157 t12974))
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 255 t13162 t12973)
(.right false 463750000000000000000000000
(.stop 191 t13163 t13174)
(.stop 255 t13163 t13175)))
(.left false 593750000000000000000000000
(.stop 127 t13182 t12973)
(.stop 159 t13183 t12973)))))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 191 t13188 t12959)
(.stop 255 t13189 t12959))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.stop 191 t13190 t13126)
(.left true 490826416015625000000000000
(.stop 127 t13191 t13127)
(.stop 191 t13192 t13127)))
(.right false 66250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13193 t13126)
(.stop 127 t13194 t13126))
(.left true 490826416015625000000000000
(.stop 127 t13193 t13127)
(.right true 41250000000000000000000000
(.stop 159 t13194 t13196)
(.stop 159 t13194 t13195))))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 191 t13188 t13048)
(.right true 41250000000000000000000000
(.stop 127 t13189 t13145)
(.stop 159 t13189 t13144)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13191 t13145)
(.stop 159 t13192 t13145))
(.left true 490826416015625000000000000
(.stop 159 t13191 t13144)
(.stop 191 t13192 t13144)))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13193 t13145)
(.stop 191 t13194 t13145))
(.left true 490826416015625000000000000
(.stop 159 t13193 t13144)
(.stop 359 t13194 t13144)))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t13188 t13131)
(.stop 159 t13189 t13131))
(.left false 687500000000000000000000000
(.stop 159 t13188 t13130)
(.stop 159 t13189 t13130)))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13191 t13131)
(.stop 191 t13192 t13131))
(.left true 490826416015625000000000000
(.stop 159 t13191 t13130)
(.stop 255 t13192 t13130)))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13193 t13131)
(.stop 255 t13194 t13131))
(.left true 490826416015625000000000000
(.stop 159 t13193 t13130)
(.left false 718750000000000000000000000
(.stop 191 t13197 t13130)
(.stop 191 t13198 t13130))))))))
(.right false 132500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13199 t13126)
(.stop 159 t13200 t13126))
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 159 t13201 t13127)
(.stop 255 t13202 t13127))
(.left false 656250000000000000000000000
(.stop 159 t13203 t13127)
(.stop 191 t13204 t13127))))
(.right false 66250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t13205 t13126)
(.left false 718750000000000000000000000
(.stop 127 t13206 t13126)
(.stop 159 t13207 t13126)))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13208 t13209)
(.stop 159 t13208 t13210))
(.right true 41250000000000000000000000
(.stop 159 t13211 t13196)
(.stop 191 t13211 t13195)))
(.left false 718750000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13206 t13209)
(.stop 159 t13206 t13210))
(.right false 99375000000000000000000000
(.stop 159 t13207 t13209)
(.stop 191 t13207 t13210))))))
(.left false 687500000000000000000000000
(.left true 693648681640625000000000000
(.right false 66250000000000000000000000
(.stop 159 t13212 t13126)
(.left false 656250000000000000000000000
(.stop 127 t13213 t13127)
(.stop 159 t13214 t13127)))
(.right false 66250000000000000000000000
(.stop 127 t13215 t13126)
(.stop 159 t13215 t13127)))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 127 t13216 t13126)
(.stop 127 t13217 t13126))
(.stop 159 t13218 t13126))
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 255 t13216 t13127)
(.right false 99375000000000000000000000
(.stop 159 t13217 t13209)
(.stop 159 t13217 t13210)))
(.left false 718750000000000000000000000
(.stop 127 t13219 t13127)
(.stop 159 t13220 t13127))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13201 t13145)
(.stop 191 t13202 t13145))
(.left false 656250000000000000000000000
(.stop 191 t13201 t13144)
(.stop 255 t13202 t13144)))
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13203 t13145)
(.stop 159 t13204 t13145))
(.left false 656250000000000000000000000
(.stop 159 t13203 t13144)
(.stop 255 t13204 t13144))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 191 t13201 t13131)
(.stop 255 t13202 t13131))
(.left false 656250000000000000000000000
(.stop 159 t13203 t13131)
(.stop 191 t13204 t13131)))
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 255 t13201 t13130)
(.stop 255 t13202 t13130))
(.left false 656250000000000000000000000
(.stop 191 t13203 t13130)
(.stop 319 t13204 t13130)))))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 191 t13208 t13145)
(.stop 255 t13211 t13145))
(.left false 718750000000000000000000000
(.stop 255 t13206 t13145)
(.right true 24062500000000000000000000
(.stop 159 t13207 t13224)
(.stop 191 t13207 t13223))))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13208 t13221)
(.stop 191 t13208 t13222))
(.right false 165625000000000000000000000
(.stop 159 t13211 t13221)
(.stop 191 t13211 t13222)))
(.left false 718750000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13206 t13221)
(.stop 191 t13206 t13222))
(.right false 165625000000000000000000000
(.stop 191 t13207 t13221)
(.stop 191 t13207 t13222)))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 255 t13208 t13131)
(.right true 24062500000000000000000000
(.stop 159 t13211 t13230)
(.stop 191 t13211 t13229)))
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13206 t13230)
(.stop 191 t13206 t13229))
(.right true 24062500000000000000000000
(.stop 159 t13207 t13230)
(.stop 191 t13207 t13229))))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t13208 t13225)
(.stop 255 t13208 t13226))
(.right false 231875000000000000000000000
(.stop 255 t13211 t13225)
(.stop 255 t13211 t13226)))
(.left false 718750000000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13227 t13130)
(.stop 255 t13228 t13130))
(.right false 231875000000000000000000000
(.stop 255 t13207 t13225)
(.stop 319 t13207 t13226)))))))
(.left false 687500000000000000000000000
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 191 t13213 t13048)
(.right true 41250000000000000000000000
(.stop 159 t13214 t13145)
(.stop 191 t13214 t13144)))
(.left false 656250000000000000000000000
(.stop 127 t13231 t13048)
(.stop 127 t13232 t13048)))
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13213 t13131)
(.stop 191 t13214 t13131))
(.left false 656250000000000000000000000
(.stop 191 t13213 t13130)
(.stop 255 t13214 t13130)))
(.left false 656250000000000000000000000
(.stop 127 t13231 t13049)
(.stop 191 t13232 t13049))))
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t13216 t13145)
(.stop 255 t13217 t13145))
(.left false 718750000000000000000000000
(.stop 255 t13216 t13144)
(.right false 165625000000000000000000000
(.stop 159 t13217 t13221)
(.stop 191 t13217 t13222))))
(.left false 718750000000000000000000000
(.stop 191 t13219 t13048)
(.right true 41250000000000000000000000
(.stop 159 t13220 t13145)
(.stop 159 t13220 t13144))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 255 t13216 t13131)
(.right true 24062500000000000000000000
(.stop 159 t13217 t13230)
(.stop 191 t13217 t13229)))
(.left false 718750000000000000000000000
(.stop 159 t13219 t13131)
(.stop 159 t13220 t13131)))
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.left true 666183166503906250000000000
(.stop 191 t13233 t13130)
(.stop 191 t13234 t13130))
(.left true 666183166503906250000000000
(.stop 255 t13235 t13130)
(.stop 191 t13236 t13130)))
(.left false 718750000000000000000000000
(.stop 159 t13219 t13130)
(.stop 191 t13220 t13130)))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t13188 t12972)
(.stop 319 t13189 t12972))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t13188 t13164)
(.stop 191 t13188 t13165))
(.right false 331250000000000000000000000
(.stop 191 t13189 t13164)
(.stop 191 t13189 t13165))))
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.right true 24062500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13191 t13169)
(.stop 159 t13192 t13169))
(.left true 490826416015625000000000000
(.stop 159 t13191 t13168)
(.right false 331250000000000000000000000
(.stop 159 t13192 t13239)
(.stop 191 t13192 t13240))))
(.right true 24062500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13193 t13169)
(.stop 159 t13194 t13169))
(.left true 490826416015625000000000000
(.stop 159 t13193 t13168)
(.right false 331250000000000000000000000
(.stop 191 t13194 t13239)
(.stop 191 t13194 t13240)))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13191 t13164)
(.left false 656250000000000000000000000
(.stop 191 t13237 t13164)
(.stop 191 t13238 t13164)))
(.left true 490826416015625000000000000
(.stop 191 t13191 t13165)
(.left false 656250000000000000000000000
(.stop 191 t13237 t13165)
(.stop 255 t13238 t13165))))
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13193 t13164)
(.left false 718750000000000000000000000
(.stop 255 t13197 t13164)
(.stop 255 t13198 t13164)))
(.left true 490826416015625000000000000
(.stop 191 t13193 t13165)
(.left false 718750000000000000000000000
(.stop 255 t13197 t13165)
(.stop 255 t13198 t13165)))))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t13188 t12974)
(.stop 255 t13189 t12974))
(.left false 687500000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13241 t12973)
(.stop 191 t13242 t12973))
(.left true 403902587890625000000000000
(.stop 159 t13243 t12973)
(.stop 191 t13244 t12973))))
(.right true 41250000000000000000000000
(.left false 687500000000000000000000000
(.right true 24062500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13191 t13177)
(.stop 159 t13192 t13177))
(.left true 490826416015625000000000000
(.stop 159 t13191 t13176)
(.stop 255 t13192 t13176)))
(.right true 24062500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13193 t13177)
(.stop 159 t13194 t13177))
(.left true 490826416015625000000000000
(.stop 159 t13193 t13176)
(.stop 255 t13194 t13176))))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 191 t13245 t12973)
(.stop 255 t13246 t12973))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13237 t13174)
(.stop 255 t13237 t13175))
(.right false 463750000000000000000000000
(.stop 255 t13238 t13174)
(.stop 255 t13238 t13175))))
(.left true 490826416015625000000000000
(.right true 51562500000000000000000000
(.stop 255 t13193 t13248)
(.stop 255 t13193 t13247))
(.right true 51562500000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t13197 t13248)
(.stop 255 t13198 t13248))
(.left false 718750000000000000000000000
(.stop 319 t13197 t13247)
(.stop 319 t13198 t13247))))))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13201 t13169)
(.stop 159 t13202 t13169))
(.left false 656250000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t13201 t13239)
(.stop 159 t13201 t13240))
(.right false 331250000000000000000000000
(.stop 191 t13202 t13239)
(.stop 191 t13202 t13240))))
(.left false 656250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13203 t13169)
(.stop 319 t13203 t13168))
(.right true 24062500000000000000000000
(.stop 159 t13204 t13169)
(.right false 331250000000000000000000000
(.stop 191 t13204 t13239)
(.stop 191 t13204 t13240)))))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.left false 656250000000000000000000000
(.stop 319 t13201 t13164)
(.left true 562357482910156250000000000
(.stop 191 t13249 t13164)
(.stop 255 t13250 t13164)))
(.left false 656250000000000000000000000
(.left true 562357482910156250000000000
(.stop 191 t13251 t13165)
(.stop 255 t13252 t13165))
(.right true 51562500000000000000000000
(.stop 255 t13202 t13254)
(.stop 319 t13202 t13253))))
(.right false 331250000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t13203 t13164)
(.left true 613063049316406250000000000
(.stop 255 t13255 t13164)
(.stop 255 t13256 t13164)))
(.left false 656250000000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13257 t13165)
(.stop 255 t13258 t13165))
(.left true 613063049316406250000000000
(.stop 319 t13255 t13165)
(.stop 319 t13256 t13165))))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t13208 t13169)
(.stop 191 t13211 t13169))
(.right false 331250000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t13208 t13239)
(.stop 191 t13211 t13239))
(.left false 718750000000000000000000000
(.stop 191 t13208 t13240)
(.stop 191 t13211 t13240))))
(.right true 24062500000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t13206 t13169)
(.stop 191 t13207 t13169))
(.left false 718750000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t13206 t13239)
(.stop 191 t13206 t13240))
(.right false 331250000000000000000000000
(.stop 191 t13207 t13239)
(.stop 255 t13207 t13240)))))
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13208 t13260)
(.stop 319 t13208 t13259))
(.right true 51562500000000000000000000
(.stop 255 t13211 t13260)
(.stop 319 t13211 t13259)))
(.left false 718750000000000000000000000
(.left true 613063049316406250000000000
(.stop 319 t13227 t13164)
(.stop 255 t13228 t13164))
(.left true 613063049316406250000000000
(.right true 51562500000000000000000000
(.stop 255 t13261 t13260)
(.stop 255 t13261 t13259))
(.right true 51562500000000000000000000
(.stop 255 t13262 t13260)
(.stop 255 t13262 t13259)))))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13208 t13254)
(.stop 359 t13208 t13253))
(.right true 51562500000000000000000000
(.stop 255 t13211 t13254)
(.stop 319 t13211 t13253)))
(.left false 718750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13206 t13254)
(.left true 613063049316406250000000000
(.stop 319 t13227 t13253)
(.stop 255 t13228 t13253)))
(.right true 51562500000000000000000000
(.stop 359 t13207 t13254)
(.left true 613063049316406250000000000
(.stop 319 t13261 t13253)
(.stop 319 t13262 t13253))))))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t13213 t13169)
(.stop 191 t13213 t13168))
(.right true 24062500000000000000000000
(.stop 159 t13214 t13169)
(.right false 331250000000000000000000000
(.stop 159 t13214 t13239)
(.stop 159 t13214 t13240))))
(.left false 656250000000000000000000000
(.stop 159 t13231 t12972)
(.stop 191 t13232 t12972)))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t13213 t13164)
(.stop 319 t13214 t13164))
(.left false 656250000000000000000000000
(.stop 255 t13213 t13165)
(.left true 666183166503906250000000000
(.stop 255 t13263 t13165)
(.stop 191 t13264 t13165))))
(.left false 656250000000000000000000000
(.stop 191 t13231 t12971)
(.right false 331250000000000000000000000
(.stop 159 t13232 t13164)
(.stop 159 t13232 t13165)))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13216 t13169)
(.right false 331250000000000000000000000
(.stop 191 t13216 t13239)
(.stop 191 t13216 t13240)))
(.right true 24062500000000000000000000
(.stop 191 t13217 t13169)
(.right false 331250000000000000000000000
(.stop 191 t13217 t13239)
(.stop 191 t13217 t13240))))
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t13219 t13169)
(.stop 191 t13219 t13168))
(.right true 24062500000000000000000000
(.stop 159 t13220 t13169)
(.stop 191 t13220 t13168))))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.left false 718750000000000000000000000
(.left true 666183166503906250000000000
(.stop 255 t13233 t13164)
(.stop 191 t13234 t13164))
(.left true 666183166503906250000000000
(.stop 319 t13235 t13164)
(.stop 255 t13236 t13164)))
(.left false 718750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13233 t13165)
(.stop 255 t13234 t13165))
(.left true 666183166503906250000000000
(.right true 51562500000000000000000000
(.stop 255 t13235 t13254)
(.stop 255 t13235 t13253))
(.stop 255 t13236 t13165))))
(.right false 331250000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t13219 t13164)
(.stop 191 t13220 t13164))
(.left false 718750000000000000000000000
(.stop 191 t13219 t13165)
(.stop 255 t13220 t13165)))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13201 t13177)
(.stop 159 t13202 t13177))
(.left false 656250000000000000000000000
(.stop 255 t13201 t13176)
(.stop 255 t13202 t13176)))
(.right true 24062500000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13203 t13177)
(.stop 159 t13204 t13177))
(.left false 656250000000000000000000000
(.stop 255 t13203 t13176)
(.right false 463750000000000000000000000
(.stop 191 t13204 t13269)
(.stop 191 t13204 t13270)))))
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13201 t13266)
(.stop 319 t13201 t13265))
(.right true 51562500000000000000000000
(.stop 255 t13201 t13268)
(.stop 359 t13201 t13267)))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13202 t13266)
(.stop 359 t13202 t13265))
(.right true 51562500000000000000000000
(.stop 319 t13202 t13268)
(.left true 562357482910156250000000000
(.stop 255 t13249 t13267)
(.stop 319 t13250 t13267)))))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.left true 613063049316406250000000000
(.stop 319 t13257 t13174)
(.stop 255 t13258 t13174))
(.left true 613063049316406250000000000
(.right true 51562500000000000000000000
(.stop 255 t13257 t13268)
(.stop 255 t13257 t13267))
(.stop 319 t13258 t13175)))
(.right false 463750000000000000000000000
(.left true 613063049316406250000000000
(.right true 51562500000000000000000000
(.stop 255 t13255 t13266)
(.stop 319 t13255 t13265))
(.right true 51562500000000000000000000
(.stop 255 t13256 t13266)
(.stop 255 t13256 t13265)))
(.right true 51562500000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13255 t13268)
(.stop 255 t13256 t13268))
(.left true 613063049316406250000000000
(.stop 319 t13255 t13267)
(.stop 319 t13256 t13267)))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 159 t13208 t13177)
(.stop 159 t13211 t13177))
(.left false 718750000000000000000000000
(.stop 159 t13206 t13177)
(.stop 191 t13207 t13177)))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 319 t13208 t13176)
(.stop 255 t13211 t13176))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t13206 t13269)
(.stop 255 t13206 t13270))
(.right false 463750000000000000000000000
(.stop 255 t13207 t13269)
(.stop 255 t13207 t13270)))))
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13208 t13266)
(.left true 562357482910156250000000000
(.stop 255 t13271 t13265)
(.stop 255 t13272 t13265)))
(.right true 51562500000000000000000000
(.stop 319 t13208 t13268)
(.left true 562357482910156250000000000
(.stop 255 t13271 t13267)
(.stop 319 t13272 t13267))))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13211 t13266)
(.stop 359 t13211 t13265))
(.right true 51562500000000000000000000
(.stop 319 t13211 t13268)
(.stop 359 t13211 t13267))))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13227 t13266)
(.stop 255 t13228 t13266))
(.left true 613063049316406250000000000
(.stop 319 t13227 t13265)
(.stop 319 t13228 t13265)))
(.right true 51562500000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13227 t13268)
(.stop 255 t13228 t13268))
(.left true 613063049316406250000000000
(.stop 319 t13227 t13267)
(.stop 319 t13228 t13267))))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13261 t13266)
(.stop 255 t13262 t13266))
(.left true 613063049316406250000000000
(.stop 319 t13261 t13265)
(.stop 319 t13262 t13265)))
(.right true 51562500000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13261 t13268)
(.stop 255 t13262 t13268))
(.left true 613063049316406250000000000
(.stop 319 t13261 t13267)
(.stop 319 t13262 t13267))))))))
(.left false 687500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t13213 t13177)
(.stop 191 t13213 t13176))
(.right true 24062500000000000000000000
(.stop 159 t13214 t13177)
(.stop 319 t13214 t13176)))
(.left false 656250000000000000000000000
(.stop 159 t13231 t12974)
(.stop 191 t13232 t12974)))
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 255 t13273 t13174)
(.stop 191 t13274 t13174))
(.left true 666183166503906250000000000
(.stop 255 t13273 t13175)
(.stop 191 t13274 t13175)))
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13263 t13174)
(.stop 255 t13264 t13174))
(.left true 666183166503906250000000000
(.right true 51562500000000000000000000
(.stop 255 t13263 t13268)
(.stop 255 t13263 t13267))
(.stop 255 t13264 t13175))))
(.left false 656250000000000000000000000
(.stop 255 t13231 t12973)
(.right false 463750000000000000000000000
(.stop 191 t13232 t13174)
(.stop 191 t13232 t13175)))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t13216 t13177)
(.stop 159 t13217 t13177))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t13216 t13269)
(.stop 191 t13216 t13270))
(.right false 463750000000000000000000000
(.stop 191 t13217 t13269)
(.stop 255 t13217 t13270))))
(.left false 718750000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t13219 t13177)
(.stop 159 t13219 t13176))
(.right true 24062500000000000000000000
(.stop 159 t13220 t13177)
(.stop 191 t13220 t13176))))
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.right true 51562500000000000000000000
(.stop 255 t13233 t13266)
(.stop 319 t13233 t13265))
(.stop 255 t13234 t13174))
(.left true 666183166503906250000000000
(.right true 51562500000000000000000000
(.stop 255 t13233 t13268)
(.stop 319 t13233 t13267))
(.stop 319 t13234 t13175)))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13217 t13266)
(.left true 666183166503906250000000000
(.stop 319 t13235 t13265)
(.stop 255 t13236 t13265)))
(.right true 51562500000000000000000000
(.left true 666183166503906250000000000
(.stop 255 t13235 t13268)
(.stop 255 t13236 t13268))
(.left true 666183166503906250000000000
(.stop 319 t13235 t13267)
(.stop 319 t13236 t13267)))))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13219 t13174)
(.stop 255 t13219 t13175))
(.right false 463750000000000000000000000
(.stop 319 t13220 t13174)
(.left true 721717834472656250000000000
(.stop 255 t13275 t13175)
(.stop 159 t13276 t13175))))))))))))
(.left false 625000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t13277 t12957)
(.stop 47 t13278 t12957))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 95 t13279 t12959)
(.stop 127 t13279 t12960))
(.stop 63 t13280 t12957)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.stop 95 t13277 t12964)
(.stop 95 t13277 t12965))
(.stop 63 t13278 t12962))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13281 t12964)
(.stop 95 t13282 t12964))
(.left true 809547119140625000000000000
(.stop 127 t13281 t12965)
(.stop 95 t13282 t12965)))
(.stop 63 t13280 t12962))))
(.right false 265000000000000000000000000
(.stop 63 t13283 t12957)
(.stop 95 t13283 t12962)))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 127 t13284 t12959)
(.right false 198750000000000000000000000
(.stop 159 t13284 t13048)
(.left true 809547119140625000000000000
(.stop 127 t13285 t13049)
(.stop 95 t13286 t13049))))
(.stop 63 t13287 t12957))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13288 t12959)
(.stop 95 t13289 t12959))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13288 t13048)
(.stop 95 t13289 t13048))
(.left true 809547119140625000000000000
(.stop 191 t13288 t13049)
(.stop 95 t13289 t13049))))
(.stop 95 t13290 t12957)))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 127 t13285 t12972)
(.stop 159 t13285 t12971))
(.stop 95 t13286 t12964))
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 127 t13285 t12974)
(.stop 159 t13285 t12973))
(.stop 95 t13286 t12965)))
(.stop 127 t13287 t12962))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t13288 t12972)
(.stop 95 t13289 t12972))
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 159 t13291 t12971)
(.stop 159 t13292 t12971))
(.stop 127 t13289 t12971)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t13288 t12974)
(.stop 95 t13289 t12974))
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 159 t13291 t12973)
(.stop 159 t13292 t12973))
(.stop 127 t13289 t12973))))
(.right false 397500000000000000000000000
(.stop 95 t13290 t12964)
(.stop 95 t13290 t12965)))))
(.right false 265000000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t13293 t12957)
(.stop 63 t13294 t12957))
(.left false 687500000000000000000000000
(.stop 63 t13293 t12962)
(.stop 63 t13294 t12962)))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 31 t13295 t13043)
(.stop 23 t13296 t13043))
(.left true 1619628906250000000000000000
(.stop 47 t13297 t13043)
(.stop 23 t13298 t13043)))
(.left false 625000000000000000000000000
(.stop 23 t13299 t13043)
(.stop 23 t13300 t13043)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t13301 t13043)
(.stop 15 t13302 t13043))
(.left false 625000000000000000000000000
(.stop 15 t13303 t13043)
(.stop 15 t13304 t13043)))))
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.stop 95 t13305 t12959)
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13306 t12959)
(.right false 66250000000000000000000000
(.stop 127 t13307 t13126)
(.stop 127 t13307 t13127)))
(.left true 228847656250000000000000000
(.stop 95 t13308 t12959)
(.stop 159 t13309 t12959))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.stop 95 t13305 t13048)
(.stop 95 t13305 t13049))
(.left false 875000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13306 t13048)
(.right true 41250000000000000000000000
(.stop 159 t13307 t13145)
(.stop 159 t13307 t13144)))
(.left true 228847656250000000000000000
(.stop 95 t13306 t13049)
(.right true 41250000000000000000000000
(.stop 159 t13307 t13131)
(.stop 191 t13307 t13130))))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13308 t13048)
(.right true 41250000000000000000000000
(.stop 127 t13309 t13145)
(.stop 127 t13309 t13144)))
(.left true 228847656250000000000000000
(.stop 95 t13308 t13049)
(.right true 41250000000000000000000000
(.stop 127 t13309 t13131)
(.stop 159 t13309 t13130)))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.stop 95 t13305 t12972)
(.stop 95 t13305 t12971))
(.right true 41250000000000000000000000
(.stop 95 t13305 t12974)
(.stop 95 t13305 t12973)))
(.right false 397500000000000000000000000
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 127 t13306 t12972)
(.stop 127 t13306 t12971))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t13307 t13169)
(.stop 191 t13307 t13168))
(.left true 291625976562500000000000000
(.stop 127 t13310 t12971)
(.right false 331250000000000000000000000
(.stop 127 t13311 t13164)
(.stop 159 t13311 t13165)))))
(.right true 41250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13308 t12972)
(.stop 255 t13309 t12972))
(.left true 228847656250000000000000000
(.stop 127 t13308 t12971)
(.left true 291625976562500000000000000
(.stop 127 t13312 t12971)
(.stop 159 t13313 t12971)))))
(.left true 228847656250000000000000000
(.right true 41250000000000000000000000
(.stop 191 t13314 t12974)
(.left false 875000000000000000000000000
(.stop 127 t13306 t12973)
(.stop 127 t13308 t12973)))
(.left false 875000000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 127 t13307 t13177)
(.stop 159 t13307 t13176))
(.left true 291625976562500000000000000
(.stop 127 t13310 t12973)
(.stop 191 t13311 t12973)))
(.right true 41250000000000000000000000
(.stop 255 t13309 t12974)
(.left true 291625976562500000000000000
(.stop 127 t13312 t12973)
(.stop 159 t13313 t12973))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 159 t13315 t13126)
(.left false 812500000000000000000000000
(.stop 127 t13316 t13127)
(.stop 127 t13317 t13127)))
(.left false 812500000000000000000000000
(.right false 66250000000000000000000000
(.stop 191 t13318 t13126)
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13319 t13196)
(.stop 159 t13320 t13196))
(.left true 490826416015625000000000000
(.stop 127 t13319 t13195)
(.stop 159 t13320 t13195))))
(.right false 66250000000000000000000000
(.stop 159 t13321 t13126)
(.right true 41250000000000000000000000
(.stop 191 t13321 t13196)
(.stop 319 t13321 t13195)))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t13316 t13145)
(.stop 127 t13317 t13145))
(.left false 812500000000000000000000000
(.stop 127 t13316 t13144)
(.stop 127 t13317 t13144)))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13319 t13145)
(.stop 191 t13320 t13145))
(.right false 165625000000000000000000000
(.stop 255 t13318 t13221)
(.left true 490826416015625000000000000
(.stop 127 t13319 t13222)
(.stop 191 t13320 t13222))))
(.right true 41250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13322 t13145)
(.stop 191 t13323 t13145))
(.right false 165625000000000000000000000
(.stop 191 t13321 t13221)
(.stop 191 t13321 t13222)))))
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t13316 t13131)
(.stop 127 t13317 t13131))
(.left false 812500000000000000000000000
(.stop 159 t13316 t13130)
(.stop 159 t13317 t13130)))
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t13318 t13230)
(.stop 255 t13318 t13229))
(.right true 24062500000000000000000000
(.stop 159 t13321 t13230)
(.stop 191 t13321 t13229)))
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13319 t13130)
(.stop 255 t13320 t13130))
(.left true 490826416015625000000000000
(.stop 159 t13322 t13130)
(.stop 255 t13323 t13130)))))))
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 159 t13324 t13126)
(.stop 159 t13325 t13126))
(.left false 781250000000000000000000000
(.stop 159 t13326 t13126)
(.stop 159 t13327 t13126)))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t13324 t13196)
(.stop 159 t13325 t13196))
(.right false 99375000000000000000000000
(.stop 191 t13328 t13329)
(.stop 255 t13328 t13330)))
(.left false 781250000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t13326 t13196)
(.stop 255 t13326 t13195))
(.right true 41250000000000000000000000
(.stop 191 t13327 t13196)
(.stop 255 t13327 t13195)))))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 159 t13331 t13126)
(.stop 159 t13332 t13126))
(.stop 191 t13333 t13126))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13331 t13209)
(.stop 191 t13331 t13210))
(.right true 41250000000000000000000000
(.stop 159 t13332 t13196)
(.stop 191 t13332 t13195)))
(.left false 781250000000000000000000000
(.stop 159 t13334 t13127)
(.stop 191 t13335 t13127)))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13336 t13126)
(.left false 843750000000000000000000000
(.stop 159 t13337 t13126)
(.stop 159 t13338 t13126)))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t13339 t13196)
(.stop 159 t13340 t13196))
(.right false 99375000000000000000000000
(.stop 159 t13336 t13329)
(.stop 191 t13336 t13330)))
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t13337 t13196)
(.stop 255 t13337 t13195))
(.right true 41250000000000000000000000
(.stop 159 t13338 t13196)
(.stop 191 t13338 t13195)))))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13341 t13126)
(.stop 159 t13342 t13126))
(.left false 843750000000000000000000000
(.stop 127 t13343 t13126)
(.stop 127 t13344 t13126)))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right true 41250000000000000000000000
(.stop 159 t13341 t13196)
(.stop 191 t13341 t13195))
(.right true 41250000000000000000000000
(.stop 159 t13342 t13196)
(.stop 159 t13342 t13195)))
(.left false 843750000000000000000000000
(.stop 191 t13343 t13127)
(.stop 191 t13344 t13127))))))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 255 t13324 t13145)
(.stop 255 t13325 t13145))
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13326 t13224)
(.stop 191 t13326 t13223))
(.right true 24062500000000000000000000
(.stop 159 t13327 t13224)
(.stop 191 t13327 t13223))))
(.left true 587408447265625000000000000
(.right false 165625000000000000000000000
(.stop 255 t13328 t13221)
(.left false 781250000000000000000000000
(.stop 191 t13324 t13222)
(.stop 191 t13325 t13222)))
(.left false 781250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t13326 t13221)
(.stop 255 t13326 t13222))
(.right false 165625000000000000000000000
(.stop 191 t13327 t13221)
(.stop 191 t13327 t13222)))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 159 t13336 t13224)
(.stop 255 t13336 t13223))
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13337 t13224)
(.stop 191 t13337 t13223))
(.stop 255 t13338 t13145)))
(.left true 587408447265625000000000000
(.right false 165625000000000000000000000
(.stop 191 t13336 t13221)
(.stop 255 t13336 t13222))
(.right false 165625000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t13337 t13221)
(.stop 159 t13338 t13221))
(.left false 843750000000000000000000000
(.stop 191 t13337 t13222)
(.stop 191 t13338 t13222))))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 191 t13328 t13230)
(.left false 781250000000000000000000000
(.stop 191 t13324 t13229)
(.stop 191 t13325 t13229)))
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13326 t13230)
(.stop 191 t13326 t13229))
(.right true 24062500000000000000000000
(.stop 159 t13327 t13230)
(.stop 191 t13327 t13229))))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13324 t13225)
(.stop 255 t13324 t13226))
(.stop 319 t13325 t13130))
(.left false 781250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13326 t13225)
(.stop 319 t13326 t13226))
(.right false 231875000000000000000000000
(.stop 255 t13327 t13225)
(.stop 255 t13327 t13226)))))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.right true 24062500000000000000000000
(.stop 159 t13336 t13230)
(.stop 255 t13336 t13229))
(.right true 24062500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t13337 t13230)
(.stop 159 t13338 t13230))
(.left false 843750000000000000000000000
(.stop 191 t13337 t13229)
(.stop 191 t13338 t13229))))
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 255 t13339 t13130)
(.stop 255 t13340 t13130))
(.left false 843750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13337 t13225)
(.stop 255 t13337 t13226))
(.stop 319 t13338 t13130))))))
(.left false 812500000000000000000000000
(.right false 198750000000000000000000000
(.left true 693648681640625000000000000
(.right true 41250000000000000000000000
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13331 t13224)
(.stop 191 t13331 t13223))
(.stop 319 t13332 t13145))
(.left false 781250000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t13331 t13221)
(.stop 191 t13331 t13222))
(.right false 165625000000000000000000000
(.stop 191 t13332 t13221)
(.stop 191 t13332 t13222))))
(.right true 41250000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t13334 t13145)
(.stop 159 t13335 t13145))
(.left false 781250000000000000000000000
(.stop 191 t13334 t13144)
(.stop 191 t13335 t13144))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13331 t13230)
(.stop 191 t13331 t13229))
(.right true 24062500000000000000000000
(.stop 159 t13332 t13230)
(.stop 191 t13332 t13229)))
(.left false 781250000000000000000000000
(.stop 159 t13334 t13131)
(.stop 191 t13335 t13131)))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.left true 666183166503906250000000000
(.stop 255 t13345 t13130)
(.stop 255 t13346 t13130))
(.right false 231875000000000000000000000
(.stop 255 t13332 t13225)
(.stop 255 t13332 t13226)))
(.left false 781250000000000000000000000
(.stop 191 t13334 t13130)
(.stop 191 t13335 t13130)))))
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 255 t13341 t13145)
(.stop 191 t13342 t13145))
(.left false 843750000000000000000000000
(.stop 159 t13343 t13145)
(.stop 159 t13344 t13145)))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13341 t13221)
(.stop 191 t13341 t13222))
(.stop 255 t13342 t13144))
(.left false 843750000000000000000000000
(.stop 191 t13343 t13144)
(.stop 191 t13344 t13144))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13341 t13230)
(.stop 191 t13341 t13229))
(.stop 255 t13342 t13131))
(.left false 843750000000000000000000000
(.stop 191 t13343 t13131)
(.stop 191 t13344 t13131)))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 319 t13341 t13130)
(.stop 255 t13342 t13130))
(.left false 843750000000000000000000000
(.stop 255 t13343 t13130)
(.stop 191 t13344 t13130)))))))))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13347 t13126)
(.stop 127 t13348 t13126))
(.left true 446157226562500000000000000
(.stop 95 t13349 t13126)
(.stop 127 t13350 t13126)))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13347 t13127)
(.right true 41250000000000000000000000
(.stop 159 t13348 t13196)
(.stop 159 t13348 t13195)))
(.left true 446157226562500000000000000
(.stop 127 t13349 t13127)
(.stop 159 t13350 t13127))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 41250000000000000000000000
(.stop 159 t13351 t13145)
(.stop 159 t13351 t13144))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.stop 191 t13348 t13145)
(.stop 255 t13348 t13144))
(.right true 41250000000000000000000000
(.stop 159 t13350 t13145)
(.stop 159 t13350 t13144))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.stop 191 t13351 t13131)
(.left false 937500000000000000000000000
(.stop 319 t13348 t13131)
(.stop 191 t13350 t13131)))
(.left true 446157226562500000000000000
(.stop 191 t13351 t13130)
(.left false 937500000000000000000000000
(.stop 255 t13348 t13130)
(.stop 191 t13350 t13130))))))
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13352 t13126)
(.stop 191 t13353 t13126))
(.left true 587408447265625000000000000
(.right true 41250000000000000000000000
(.stop 159 t13352 t13196)
(.stop 159 t13352 t13195))
(.right true 41250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t13354 t13196)
(.stop 159 t13355 t13196))
(.right false 99375000000000000000000000
(.stop 159 t13353 t13329)
(.stop 191 t13353 t13330)))))
(.right false 66250000000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t13356 t13126)
(.stop 191 t13357 t13126))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t13127)
(.stop 191 t13359 t13127))
(.left false 906250000000000000000000000
(.stop 159 t13360 t13127)
(.stop 159 t13361 t13127)))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13362 t13126)
(.stop 159 t13363 t13126))
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13362 t13196)
(.stop 159 t13363 t13196))
(.right false 99375000000000000000000000
(.stop 159 t13364 t13329)
(.stop 191 t13364 t13330))))
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t13365 t13126)
(.stop 127 t13366 t13126))
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 159 t13367 t13127)
(.stop 159 t13368 t13127))
(.left false 968750000000000000000000000
(.stop 159 t13369 t13127)
(.stop 127 t13370 t13127))))))
(.right false 198750000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13352 t13145)
(.left false 906250000000000000000000000
(.stop 191 t13354 t13145)
(.stop 159 t13355 t13145)))
(.left true 587408447265625000000000000
(.stop 255 t13352 t13144)
(.right false 165625000000000000000000000
(.stop 191 t13353 t13221)
(.stop 255 t13353 t13222))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 191 t13358 t13145)
(.stop 159 t13359 t13145))
(.left false 906250000000000000000000000
(.stop 159 t13360 t13145)
(.stop 159 t13361 t13145)))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 191 t13358 t13144)
(.stop 191 t13359 t13144))
(.left false 906250000000000000000000000
(.stop 191 t13360 t13144)
(.stop 159 t13361 t13144)))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13362 t13145)
(.stop 255 t13363 t13145))
(.right false 165625000000000000000000000
(.stop 255 t13364 t13221)
(.stop 255 t13364 t13222)))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 159 t13367 t13145)
(.stop 159 t13368 t13145))
(.stop 319 t13371 t13145))
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 159 t13367 t13144)
(.stop 159 t13368 t13144))
(.stop 255 t13371 t13144)))))
(.left true 639321289062500000000000000
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13352 t13230)
(.stop 191 t13353 t13230))
(.left true 587408447265625000000000000
(.stop 191 t13352 t13229)
(.stop 255 t13353 t13229)))
(.left true 587408447265625000000000000
(.stop 255 t13352 t13130)
(.left false 906250000000000000000000000
(.stop 255 t13354 t13130)
(.stop 191 t13355 t13130))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.stop 191 t13364 t13230)
(.stop 255 t13364 t13229))
(.left true 587408447265625000000000000
(.stop 191 t13362 t13130)
(.stop 255 t13363 t13130))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 191 t13358 t13131)
(.stop 191 t13359 t13131))
(.left false 906250000000000000000000000
(.stop 191 t13360 t13131)
(.stop 159 t13361 t13131)))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t13130)
(.stop 191 t13359 t13130))
(.left false 906250000000000000000000000
(.stop 191 t13360 t13130)
(.stop 191 t13361 t13130))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 159 t13367 t13131)
(.stop 159 t13368 t13131))
(.left false 968750000000000000000000000
(.stop 159 t13369 t13131)
(.stop 159 t13370 t13131)))
(.left true 693648681640625000000000000
(.stop 319 t13372 t13130)
(.stop 255 t13371 t13130)))))))))
(.left false 875000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 255 t13316 t12972)
(.stop 191 t13317 t12972))
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13319 t13169)
(.stop 159 t13320 t13169))
(.left true 490826416015625000000000000
(.stop 159 t13319 t13168)
(.stop 319 t13320 t13168)))
(.right true 24062500000000000000000000
(.stop 255 t13321 t13169)
(.right false 331250000000000000000000000
(.stop 191 t13321 t13239)
(.stop 191 t13321 t13240)))))
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.stop 159 t13316 t13164)
(.stop 191 t13316 t13165))
(.right false 331250000000000000000000000
(.stop 159 t13317 t13164)
(.stop 159 t13317 t13165)))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t13164)
(.left false 781250000000000000000000000
(.stop 191 t13373 t13164)
(.stop 191 t13374 t13164)))
(.left true 490826416015625000000000000
(.stop 191 t13319 t13165)
(.right true 51562500000000000000000000
(.stop 255 t13320 t13254)
(.stop 255 t13320 t13253))))
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13322 t13164)
(.stop 255 t13323 t13164))
(.left true 490826416015625000000000000
(.stop 191 t13322 t13165)
(.stop 255 t13323 t13165))))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 255 t13316 t12974)
(.stop 191 t13317 t12974))
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13319 t13177)
(.stop 159 t13320 t13177))
(.left true 490826416015625000000000000
(.stop 159 t13319 t13176)
(.stop 255 t13320 t13176)))
(.right true 24062500000000000000000000
(.stop 191 t13321 t13177)
(.stop 255 t13321 t13176))))
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.right true 51562500000000000000000000
(.stop 191 t13316 t13248)
(.stop 255 t13316 t13247))
(.stop 255 t13317 t12973))
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.right true 51562500000000000000000000
(.stop 191 t13319 t13248)
(.stop 255 t13319 t13247))
(.right true 51562500000000000000000000
(.stop 359 t13320 t13248)
(.right false 463750000000000000000000000
(.stop 319 t13320 t13265)
(.stop 319 t13320 t13267))))
(.left true 490826416015625000000000000
(.stop 255 t13322 t12973)
(.right true 51562500000000000000000000
(.stop 255 t13323 t13248)
(.stop 319 t13323 t13247)))))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 191 t13324 t13169)
(.stop 191 t13325 t13169))
(.left false 781250000000000000000000000
(.stop 191 t13326 t13169)
(.stop 191 t13327 t13169)))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.stop 359 t13328 t13239)
(.left false 781250000000000000000000000
(.stop 191 t13324 t13240)
(.stop 191 t13325 t13240)))
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t13326 t13239)
(.stop 191 t13327 t13239))
(.left false 781250000000000000000000000
(.stop 255 t13326 t13240)
(.stop 191 t13327 t13240)))))
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13339 t13169)
(.stop 159 t13340 t13169))
(.left false 843750000000000000000000000
(.stop 191 t13337 t13169)
(.stop 191 t13338 t13169)))
(.left true 587408447265625000000000000
(.right false 331250000000000000000000000
(.stop 255 t13336 t13239)
(.stop 255 t13336 t13240))
(.right false 331250000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t13337 t13239)
(.stop 191 t13338 t13239))
(.left false 843750000000000000000000000
(.stop 191 t13337 t13240)
(.stop 191 t13338 t13240))))))
(.left false 812500000000000000000000000
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13324 t13260)
(.stop 255 t13324 t13259))
(.right true 51562500000000000000000000
(.stop 255 t13325 t13260)
(.stop 255 t13325 t13259)))
(.left false 781250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13326 t13260)
(.left true 613063049316406250000000000
(.stop 255 t13375 t13259)
(.stop 255 t13376 t13259)))
(.right true 51562500000000000000000000
(.stop 255 t13327 t13260)
(.stop 359 t13327 t13259))))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13324 t13254)
(.stop 319 t13324 t13253))
(.right true 51562500000000000000000000
(.stop 255 t13325 t13254)
(.stop 255 t13325 t13253)))
(.left false 781250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13326 t13254)
(.left true 613063049316406250000000000
(.stop 255 t13375 t13253)
(.stop 319 t13376 t13253)))
(.right true 51562500000000000000000000
(.stop 319 t13327 t13254)
(.stop 359 t13327 t13253)))))
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 255 t13339 t13164)
(.stop 255 t13340 t13164))
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13337 t13260)
(.stop 319 t13337 t13259))
(.right true 51562500000000000000000000
(.stop 255 t13338 t13260)
(.stop 255 t13338 t13259))))
(.left true 587408447265625000000000000
(.right true 51562500000000000000000000
(.stop 319 t13336 t13254)
(.left false 843750000000000000000000000
(.stop 255 t13339 t13253)
(.stop 255 t13340 t13253)))
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13337 t13254)
(.stop 319 t13337 t13253))
(.right true 51562500000000000000000000
(.stop 255 t13338 t13254)
(.stop 255 t13338 t13253)))))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t13331 t13169)
(.stop 191 t13332 t13169))
(.left false 781250000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t13331 t13239)
(.stop 191 t13331 t13240))
(.right false 331250000000000000000000000
(.stop 191 t13332 t13239)
(.stop 191 t13332 t13240))))
(.left false 781250000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13334 t13169)
(.stop 255 t13334 t13168))
(.right true 24062500000000000000000000
(.stop 159 t13335 t13169)
(.stop 255 t13335 t13168))))
(.left true 693648681640625000000000000
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13345 t13164)
(.stop 255 t13346 t13164))
(.right true 51562500000000000000000000
(.stop 255 t13332 t13260)
(.stop 319 t13332 t13259)))
(.left false 781250000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13331 t13254)
(.stop 359 t13331 t13253))
(.right true 51562500000000000000000000
(.stop 255 t13332 t13254)
(.stop 319 t13332 t13253))))
(.right false 331250000000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t13334 t13164)
(.stop 255 t13335 t13164))
(.left false 781250000000000000000000000
(.stop 319 t13334 t13165)
(.stop 319 t13335 t13165)))))
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t13341 t13169)
(.stop 159 t13342 t13169))
(.left false 843750000000000000000000000
(.right false 331250000000000000000000000
(.stop 191 t13341 t13239)
(.stop 191 t13341 t13240))
(.stop 319 t13342 t13168)))
(.right true 24062500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t13343 t13169)
(.stop 159 t13344 t13169))
(.left false 843750000000000000000000000
(.stop 255 t13343 t13168)
(.stop 255 t13344 t13168))))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13341 t13260)
(.stop 255 t13341 t13259))
(.stop 255 t13342 t13164))
(.left false 843750000000000000000000000
(.stop 255 t13343 t13164)
(.stop 255 t13344 t13164)))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13341 t13254)
(.stop 255 t13341 t13253))
(.right true 51562500000000000000000000
(.stop 255 t13342 t13254)
(.stop 255 t13342 t13253)))
(.left false 843750000000000000000000000
(.stop 255 t13343 t13165)
(.stop 255 t13344 t13165)))))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 812500000000000000000000000
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 159 t13324 t13177)
(.stop 159 t13325 t13177))
(.left false 781250000000000000000000000
(.stop 191 t13326 t13177)
(.stop 191 t13327 t13177)))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 255 t13324 t13176)
(.stop 255 t13325 t13176))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13326 t13269)
(.stop 255 t13326 t13270))
(.right false 463750000000000000000000000
(.stop 255 t13327 t13269)
(.stop 255 t13327 t13270)))))
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13336 t13177)
(.left false 843750000000000000000000000
(.stop 191 t13337 t13177)
(.stop 159 t13338 t13177)))
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 191 t13339 t13176)
(.stop 191 t13340 t13176))
(.left false 843750000000000000000000000
(.stop 255 t13337 t13176)
(.stop 255 t13338 t13176)))))
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.right true 51562500000000000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13324 t13266)
(.stop 255 t13324 t13268))
(.right false 463750000000000000000000000
(.stop 255 t13325 t13266)
(.stop 255 t13325 t13268)))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t13324 t13265)
(.stop 319 t13324 t13267))
(.right false 463750000000000000000000000
(.stop 255 t13325 t13265)
(.stop 319 t13325 t13267))))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 359 t13326 t13266)
(.left true 613063049316406250000000000
(.stop 319 t13375 t13265)
(.stop 319 t13376 t13265)))
(.right true 51562500000000000000000000
(.stop 359 t13326 t13268)
(.left true 613063049316406250000000000
(.stop 319 t13375 t13267)
(.stop 319 t13376 t13267))))
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t13327 t13266)
(.stop 319 t13327 t13268))
(.right false 463750000000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13377 t13265)
(.stop 319 t13378 t13265))
(.left true 613063049316406250000000000
(.stop 255 t13377 t13267)
(.stop 319 t13378 t13267))))))
(.left true 587408447265625000000000000
(.right true 51562500000000000000000000
(.left false 843750000000000000000000000
(.stop 319 t13339 t13248)
(.stop 255 t13340 t13248))
(.right false 463750000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t13339 t13265)
(.stop 255 t13340 t13265))
(.left false 843750000000000000000000000
(.stop 255 t13339 t13267)
(.stop 255 t13340 t13267))))
(.right true 51562500000000000000000000
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13337 t13266)
(.stop 255 t13337 t13268))
(.stop 359 t13338 t13248))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t13337 t13265)
(.stop 319 t13337 t13267))
(.right false 463750000000000000000000000
(.stop 255 t13338 t13265)
(.stop 319 t13338 t13267)))))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 693648681640625000000000000
(.right true 24062500000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t13331 t13177)
(.stop 191 t13332 t13177))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t13331 t13269)
(.stop 191 t13331 t13270))
(.stop 255 t13332 t13176)))
(.right true 24062500000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t13334 t13177)
(.stop 159 t13335 t13177))
(.left false 781250000000000000000000000
(.stop 191 t13334 t13176)
(.stop 191 t13335 t13176))))
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13331 t13266)
(.left true 666183166503906250000000000
(.stop 319 t13345 t13265)
(.stop 255 t13346 t13265)))
(.right true 51562500000000000000000000
(.stop 319 t13331 t13268)
(.left true 666183166503906250000000000
(.stop 319 t13345 t13267)
(.stop 319 t13346 t13267))))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13332 t13266)
(.stop 319 t13332 t13265))
(.right true 51562500000000000000000000
(.stop 255 t13332 t13268)
(.stop 319 t13332 t13267))))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.left true 721717834472656250000000000
(.stop 255 t13379 t13174)
(.stop 191 t13380 t13174))
(.right true 51562500000000000000000000
(.stop 255 t13334 t13268)
(.stop 319 t13334 t13267)))
(.right false 463750000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13335 t13266)
(.stop 255 t13335 t13265))
(.right true 51562500000000000000000000
(.stop 255 t13335 t13268)
(.stop 255 t13335 t13267))))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13341 t13177)
(.stop 159 t13342 t13177))
(.left false 843750000000000000000000000
(.stop 159 t13343 t13177)
(.stop 159 t13344 t13177)))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 255 t13341 t13176)
(.stop 191 t13342 t13176))
(.left false 843750000000000000000000000
(.stop 191 t13343 t13176)
(.stop 191 t13344 t13176))))
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right true 51562500000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13341 t13266)
(.stop 255 t13341 t13268))
(.right false 463750000000000000000000000
(.stop 319 t13341 t13265)
(.stop 319 t13341 t13267)))
(.right true 51562500000000000000000000
(.stop 319 t13342 t13248)
(.right false 463750000000000000000000000
(.stop 255 t13342 t13265)
(.stop 255 t13342 t13267))))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t13343 t13174)
(.right true 51562500000000000000000000
(.stop 255 t13343 t13268)
(.stop 255 t13343 t13267)))
(.right true 51562500000000000000000000
(.stop 255 t13344 t13248)
(.stop 359 t13344 t13247)))))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 159 t13347 t12972)
(.stop 159 t13349 t12972))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13348 t13169)
(.stop 255 t13348 t13168))
(.right true 24062500000000000000000000
(.stop 159 t13350 t13169)
(.stop 191 t13350 t13168))))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 255 t13351 t13164)
(.left false 937500000000000000000000000
(.stop 159 t13347 t13165)
(.stop 127 t13349 t13165)))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13381 t13164)
(.stop 191 t13382 t13164))
(.left true 490826416015625000000000000
(.stop 159 t13381 t13165)
(.stop 255 t13382 t13165)))
(.right false 331250000000000000000000000
(.stop 255 t13350 t13164)
(.stop 255 t13350 t13165)))))
(.right true 41250000000000000000000000
(.left true 446157226562500000000000000
(.right true 24062500000000000000000000
(.stop 159 t13351 t13177)
(.stop 191 t13351 t13176))
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.stop 159 t13348 t13177)
(.stop 191 t13348 t13176))
(.right true 24062500000000000000000000
(.stop 159 t13350 t13177)
(.stop 159 t13350 t13176))))
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 191 t13347 t12973)
(.stop 159 t13349 t12973))
(.left false 937500000000000000000000000
(.right true 51562500000000000000000000
(.stop 319 t13348 t13248)
(.left true 490826416015625000000000000
(.stop 191 t13381 t13247)
(.stop 255 t13382 t13247)))
(.right true 51562500000000000000000000
(.stop 255 t13350 t13248)
(.stop 319 t13350 t13247))))))
(.right false 397500000000000000000000000
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t13352 t13169)
(.left false 906250000000000000000000000
(.stop 159 t13354 t13169)
(.stop 159 t13355 t13169)))
(.left true 587408447265625000000000000
(.stop 255 t13352 t13168)
(.right false 331250000000000000000000000
(.stop 255 t13353 t13239)
(.stop 255 t13353 t13240))))
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13362 t13169)
(.stop 191 t13363 t13169))
(.left true 587408447265625000000000000
(.stop 191 t13362 t13168)
(.stop 255 t13363 t13168))))
(.left false 937500000000000000000000000
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13383 t13164)
(.stop 191 t13384 t13164))
(.left false 906250000000000000000000000
(.stop 255 t13354 t13164)
(.stop 255 t13355 t13164)))
(.left true 587408447265625000000000000
(.right true 51562500000000000000000000
(.stop 255 t13352 t13254)
(.stop 255 t13352 t13253))
(.left false 906250000000000000000000000
(.stop 319 t13354 t13165)
(.stop 255 t13355 t13165))))
(.right false 331250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13362 t13164)
(.stop 319 t13363 t13164))
(.left true 587408447265625000000000000
(.stop 255 t13362 t13165)
(.right true 51562500000000000000000000
(.stop 255 t13363 t13254)
(.stop 255 t13363 t13253))))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 159 t13358 t13169)
(.stop 159 t13359 t13169))
(.left false 906250000000000000000000000
(.stop 159 t13360 t13169)
(.stop 159 t13361 t13169)))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t13168)
(.stop 191 t13359 t13168))
(.left false 906250000000000000000000000
(.stop 191 t13360 t13168)
(.stop 191 t13361 t13168))))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t13164)
(.stop 255 t13359 t13164))
(.left false 906250000000000000000000000
(.stop 255 t13360 t13164)
(.stop 191 t13361 t13164)))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t13165)
(.stop 255 t13359 t13165))
(.left false 906250000000000000000000000
(.stop 255 t13360 t13165)
(.stop 191 t13361 t13165)))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t13372 t13169)
(.stop 191 t13371 t13169))
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 191 t13367 t13168)
(.stop 159 t13368 t13168))
(.stop 319 t13371 t13168)))
(.right false 331250000000000000000000000
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 191 t13367 t13164)
(.stop 191 t13368 t13164))
(.stop 319 t13371 t13164))
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 255 t13367 t13165)
(.stop 191 t13368 t13165))
(.left false 968750000000000000000000000
(.stop 191 t13369 t13165)
(.stop 191 t13370 t13165)))))))
(.left true 639321289062500000000000000
(.right true 41250000000000000000000000
(.left false 937500000000000000000000000
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13352 t13177)
(.stop 255 t13353 t13177))
(.left true 587408447265625000000000000
(.stop 191 t13352 t13176)
(.left false 906250000000000000000000000
(.stop 191 t13354 t13176)
(.stop 191 t13355 t13176))))
(.right true 24062500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13362 t13177)
(.stop 159 t13363 t13177))
(.left true 587408447265625000000000000
(.stop 191 t13362 t13176)
(.stop 191 t13363 t13176))))
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.right true 51562500000000000000000000
(.stop 319 t13352 t13248)
(.right false 463750000000000000000000000
(.stop 255 t13352 t13265)
(.stop 255 t13352 t13267)))
(.right true 51562500000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t13354 t13248)
(.stop 255 t13355 t13248))
(.left false 906250000000000000000000000
(.stop 359 t13354 t13247)
(.stop 319 t13355 t13247))))
(.left true 587408447265625000000000000
(.right true 51562500000000000000000000
(.stop 255 t13362 t13248)
(.stop 255 t13362 t13247))
(.right true 51562500000000000000000000
(.stop 319 t13363 t13248)
(.left false 968750000000000000000000000
(.stop 255 t13385 t13247)
(.stop 255 t13386 t13247))))))
(.left false 937500000000000000000000000
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 159 t13358 t13177)
(.stop 159 t13359 t13177))
(.left false 906250000000000000000000000
(.stop 159 t13360 t13177)
(.stop 159 t13361 t13177)))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 191 t13358 t13176)
(.stop 191 t13359 t13176))
(.left false 906250000000000000000000000
(.stop 191 t13360 t13176)
(.stop 159 t13361 t13176))))
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13358 t13248)
(.stop 359 t13358 t13247))
(.right true 51562500000000000000000000
(.stop 255 t13359 t13248)
(.stop 319 t13359 t13247)))
(.left false 906250000000000000000000000
(.right true 51562500000000000000000000
(.stop 255 t13360 t13248)
(.stop 319 t13360 t13247))
(.right true 51562500000000000000000000
(.stop 255 t13361 t13248)
(.stop 255 t13361 t13247)))))
(.right true 41250000000000000000000000
(.right true 24062500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t13372 t13177)
(.stop 159 t13371 t13177))
(.left true 693648681640625000000000000
(.stop 255 t13372 t13176)
(.stop 255 t13371 t13176)))
(.left true 693648681640625000000000000
(.right true 51562500000000000000000000
(.stop 319 t13372 t13248)
(.left false 968750000000000000000000000
(.stop 255 t13367 t13247)
(.stop 255 t13368 t13247)))
(.left false 968750000000000000000000000
(.stop 319 t13369 t12973)
(.stop 255 t13370 t12973))))))))))
(.left false 875000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.left true 809547119140625000000000000
(.right false 66250000000000000000000000
(.stop 127 t13387 t13126)
(.stop 127 t13387 t13127))
(.stop 95 t13388 t12959))
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t13387 t13048)
(.stop 95 t13388 t13048))
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 159 t13387 t13131)
(.stop 159 t13387 t13130))
(.stop 127 t13388 t13049))))
(.right false 132500000000000000000000000
(.stop 95 t13389 t12959)
(.stop 95 t13389 t12960)))
(.right false 132500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13390 t13126)
(.stop 95 t13391 t13126))
(.left true 809547119140625000000000000
(.stop 159 t13390 t13127)
(.stop 95 t13391 t13127)))
(.stop 95 t13392 t12959))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13393 t13048)
(.stop 159 t13394 t13048))
(.stop 127 t13391 t13048))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13390 t13131)
(.stop 127 t13391 t13131))
(.left true 809547119140625000000000000
(.stop 191 t13390 t13130)
(.stop 127 t13391 t13130))))
(.stop 127 t13392 t12960))))
(.left true 871118164062500000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 159 t13395 t12972)
(.stop 159 t13396 t12972))
(.stop 127 t13388 t12972))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 191 t13387 t13164)
(.stop 191 t13387 t13165))
(.stop 127 t13388 t12971)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13393 t12972)
(.stop 191 t13394 t12972))
(.stop 127 t13391 t12972))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 255 t13390 t13164)
(.stop 319 t13390 t13165))
(.stop 159 t13391 t12971))))
(.left false 812500000000000000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 159 t13395 t12974)
(.stop 159 t13396 t12974))
(.stop 127 t13388 t12974))
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 191 t13395 t12973)
(.stop 191 t13396 t12973))
(.stop 159 t13388 t12973)))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13393 t12974)
(.stop 159 t13394 t12974))
(.stop 127 t13391 t12974))
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 191 t13393 t12973)
(.stop 255 t13394 t12973))
(.stop 159 t13391 t12973)))))
(.left false 812500000000000000000000000
(.right false 397500000000000000000000000
(.stop 127 t13389 t12964)
(.stop 127 t13389 t12965))
(.right false 397500000000000000000000000
(.stop 127 t13392 t12964)
(.stop 159 t13392 t12965)))))
(.right false 265000000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t13397 t12957)
(.stop 95 t13398 t12957))
(.left false 812500000000000000000000000
(.stop 95 t13397 t12962)
(.left true 1141547851562500000000000000
(.stop 63 t13399 t12962)
(.stop 47 t13400 t12962)))))
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13401 t13126)
(.stop 95 t13402 t13126))
(.left true 809547119140625000000000000
(.stop 191 t13401 t13127)
(.stop 127 t13402 t13127)))
(.stop 95 t13403 t12959))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t13404 t13126)
(.stop 127 t13405 t13126))
(.left false 968750000000000000000000000
(.stop 159 t13404 t13127)
(.stop 159 t13405 t13127)))
(.stop 127 t13406 t12959)))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.left true 809547119140625000000000000
(.right true 41250000000000000000000000
(.stop 159 t13401 t13145)
(.stop 191 t13401 t13144))
(.stop 127 t13402 t13048))
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t13401 t13131)
(.stop 127 t13402 t13131))
(.left true 809547119140625000000000000
(.stop 255 t13401 t13130)
(.stop 127 t13402 t13130))))
(.right false 198750000000000000000000000
(.stop 95 t13403 t13048)
(.stop 127 t13403 t13049)))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t13404 t13145)
(.stop 159 t13405 t13145))
(.left true 809547119140625000000000000
(.stop 159 t13407 t13144)
(.stop 127 t13408 t13144)))
(.right true 41250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t13404 t13131)
(.stop 159 t13405 t13131))
(.left true 809547119140625000000000000
(.stop 191 t13407 t13130)
(.stop 159 t13408 t13130))))
(.right false 198750000000000000000000000
(.stop 127 t13406 t13048)
(.stop 127 t13406 t13049)))))
(.left false 937500000000000000000000000
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 191 t13409 t12972)
(.stop 191 t13410 t12972))
(.stop 159 t13402 t12972))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 255 t13401 t13164)
(.stop 319 t13401 t13165))
(.stop 191 t13402 t12971)))
(.right true 41250000000000000000000000
(.stop 127 t13403 t12972)
(.stop 127 t13403 t12971)))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 159 t13401 t13177)
(.stop 191 t13401 t13176))
(.stop 159 t13402 t12974))
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13409 t12973)
(.stop 191 t13410 t12973))
(.stop 191 t13402 t12973)))
(.right true 41250000000000000000000000
(.stop 127 t13403 t12974)
(.stop 159 t13403 t12973))))
(.right false 397500000000000000000000000
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 159 t13407 t13169)
(.stop 191 t13407 t13168))
(.stop 159 t13408 t12972))
(.left true 809547119140625000000000000
(.right false 331250000000000000000000000
(.stop 255 t13407 t13164)
(.stop 255 t13407 t13165))
(.stop 255 t13408 t12971)))
(.right true 41250000000000000000000000
(.stop 127 t13406 t12972)
(.stop 159 t13406 t12971)))
(.left true 871118164062500000000000000
(.right true 41250000000000000000000000
(.left true 809547119140625000000000000
(.right true 24062500000000000000000000
(.stop 159 t13407 t13177)
(.stop 191 t13407 t13176))
(.stop 159 t13408 t12974))
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t13411 t12973)
(.stop 191 t13412 t12973))
(.stop 191 t13408 t12973)))
(.right true 41250000000000000000000000
(.stop 127 t13406 t12974)
(.stop 159 t13406 t12973))))))
(.right false 265000000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t13413 t12957)
(.stop 47 t13414 t12957))
(.left true 1141547851562500000000000000
(.stop 95 t13415 t12957)
(.stop 47 t13416 t12957)))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 95 t13413 t12962)
(.stop 47 t13414 t12962))
(.left true 1141547851562500000000000000
(.stop 127 t13415 t12962)
(.stop 47 t13416 t12962))))))))
(.left true 2836562500000000000000000000
(.left false 875000000000000000000000000
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t13417 t13043)
(.stop 31 t13418 t13043))
(.stop 31 t13419 t13043))
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t13420 t13043)
(.stop 47 t13421 t13043))
(.stop 31 t13422 t13043))
(.left true 2392285156250000000000000000
(.stop 23 t13423 t13043)
(.stop 23 t13424 t13043))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t13425 t13043)
(.stop 15 t13426 t13043))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t13427 t13043)
(.stop 15 t13428 t13043))
(.left true 4401191406250000000000000000
(.stop 11 t13429 t13043)
(.stop 11 t13430 t13043))))))))

theorem tree01_ok : Route.test 92 359 62786558739394 tree01 x0 y1 = true := by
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
(.stop 127 t13024 t12975)
(.right true 76250000000000000000000000
(.stop 95 t13024 t12977)
(.stop 127 t13024 t12978)))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13024 t12980)
(.left false 62500000000000000000000000
(.stop 127 t13431 t12981)
(.stop 319 t13432 t12981)))
(.left false 62500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13431 t12983)
(.stop 127 t13431 t12985))
(.right true 76250000000000000000000000
(.stop 95 t13432 t12983)
(.left true 74316406250000000000000000
(.stop 95 t13433 t12985)
(.stop 127 t13434 t12985))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.stop 95 t13025 t12975)
(.left false 62500000000000000000000000
(.stop 95 t13435 t12976)
(.stop 95 t13436 t12976)))
(.stop 95 t13026 t13437))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t13435 t12979)
(.stop 159 t13436 t12979))
(.left false 62500000000000000000000000
(.stop 127 t13435 t12982)
(.left true 175727539062500000000000000
(.stop 127 t13438 t12982)
(.stop 95 t13439 t12982))))
(.left false 62500000000000000000000000
(.stop 127 t13440 t13441)
(.left true 291625976562500000000000000
(.stop 95 t13442 t13441)
(.stop 95 t13443 t13441))))))
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13027 t13008)
(.stop 127 t13027 t13009))
(.right true 76250000000000000000000000
(.stop 95 t13027 t12977)
(.left false 187500000000000000000000000
(.stop 127 t13028 t12978)
(.stop 159 t13029 t12978))))
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13028 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13028 t12987)
(.stop 127 t13028 t12988)))
(.right true 76250000000000000000000000
(.stop 95 t13029 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13029 t12987)
(.stop 127 t13029 t12988))))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13028 t12983)
(.left true 74316406250000000000000000
(.stop 127 t13444 t12985)
(.stop 159 t13445 t12985)))
(.right true 76250000000000000000000000
(.stop 95 t13029 t12983)
(.right true 102812500000000000000000000
(.stop 95 t13029 t12989)
(.stop 127 t13029 t12990))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 66250000000000000000000000
(.stop 95 t13033 t12975)
(.right true 76250000000000000000000000
(.stop 95 t13033 t12977)
(.stop 95 t13033 t12978)))
(.right false 66250000000000000000000000
(.stop 127 t13034 t12975)
(.right true 76250000000000000000000000
(.stop 95 t13034 t12977)
(.stop 127 t13034 t12978))))
(.left false 187500000000000000000000000
(.stop 95 t13031 t13437)
(.left true 291625976562500000000000000
(.stop 127 t13446 t13437)
(.stop 95 t13447 t13437))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13033 t12980)
(.stop 159 t13033 t12981))
(.right true 76250000000000000000000000
(.stop 95 t13034 t12980)
(.left true 175727539062500000000000000
(.stop 127 t13448 t12981)
(.stop 127 t13449 t12981))))
(.left false 187500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13033 t12983)
(.left true 175727539062500000000000000
(.stop 127 t13450 t12985)
(.stop 95 t13451 t12985)))
(.right true 76250000000000000000000000
(.stop 95 t13034 t12983)
(.left true 175727539062500000000000000
(.stop 127 t13448 t12985)
(.stop 127 t13449 t12985)))))
(.left false 187500000000000000000000000
(.right false 198750000000000000000000000
(.stop 127 t13031 t12979)
(.left true 291625976562500000000000000
(.stop 95 t13452 t12982)
(.stop 95 t13453 t12982)))
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t13446 t12979)
(.stop 95 t13447 t12979))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13446 t12983)
(.stop 127 t13446 t12985))
(.stop 127 t13447 t12982))))))))
(.left false 125000000000000000000000000
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13431 t12993)
(.stop 159 t13431 t12994))
(.left true 74316406250000000000000000
(.stop 127 t13454 t12992)
(.stop 127 t13455 t12992)))
(.right false 331250000000000000000000000
(.left true 74316406250000000000000000
(.stop 127 t13433 t12991)
(.right true 76250000000000000000000000
(.stop 95 t13434 t12993)
(.stop 127 t13434 t12994)))
(.left true 74316406250000000000000000
(.stop 127 t13433 t12992)
(.right true 76250000000000000000000000
(.stop 95 t13434 t12995)
(.stop 127 t13434 t12996)))))
(.left false 62500000000000000000000000
(.left true 74316406250000000000000000
(.stop 127 t13454 t12997)
(.right true 76250000000000000000000000
(.stop 95 t13455 t12998)
(.stop 127 t13455 t12999)))
(.left true 74316406250000000000000000
(.stop 159 t13433 t12997)
(.right true 76250000000000000000000000
(.stop 95 t13434 t12998)
(.left true 98461914062500000000000000
(.stop 127 t13456 t12999)
(.stop 127 t13457 t12999))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.right false 331250000000000000000000000
(.stop 127 t13435 t12991)
(.left true 175727539062500000000000000
(.stop 95 t13458 t12992)
(.stop 95 t13459 t12992)))
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t13438 t12991)
(.stop 95 t13439 t12991))
(.left true 175727539062500000000000000
(.stop 127 t13438 t12992)
(.stop 127 t13439 t12992))))
(.left false 62500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13460 t13461)
(.stop 95 t13462 t13461))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t13442 t12991)
(.stop 95 t13442 t12992))
(.stop 127 t13443 t13461))))
(.left true 228847656250000000000000000
(.left false 62500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t13458 t12997)
(.stop 127 t13459 t12997))
(.left true 175727539062500000000000000
(.stop 159 t13438 t12997)
(.right true 76250000000000000000000000
(.stop 95 t13439 t12998)
(.stop 127 t13439 t12999))))
(.left false 62500000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13460 t12997)
(.stop 95 t13462 t12997))
(.left true 291625976562500000000000000
(.right false 463750000000000000000000000
(.stop 95 t13442 t13463)
(.stop 127 t13442 t13464))
(.right false 463750000000000000000000000
(.stop 95 t13443 t13463)
(.stop 95 t13443 t13464)))))))
(.left true 132265625000000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13444 t12993)
(.stop 127 t13444 t12994))
(.right true 76250000000000000000000000
(.stop 95 t13445 t12993)
(.stop 159 t13445 t12994)))
(.left true 74316406250000000000000000
(.stop 159 t13444 t12992)
(.right true 76250000000000000000000000
(.stop 95 t13445 t12995)
(.stop 191 t13445 t12996))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13029 t12993)
(.left true 74316406250000000000000000
(.stop 127 t13465 t12994)
(.right true 102812500000000000000000000
(.stop 95 t13466 t13011)
(.stop 127 t13466 t13012))))
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13465 t12995)
(.stop 127 t13465 t12996))
(.right true 76250000000000000000000000
(.stop 95 t13466 t12995)
(.left true 98461914062500000000000000
(.stop 127 t13467 t12996)
(.stop 127 t13468 t12996))))))
(.left false 187500000000000000000000000
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13444 t12998)
(.stop 159 t13444 t12999))
(.right true 76250000000000000000000000
(.stop 95 t13445 t12998)
(.left true 98461914062500000000000000
(.stop 127 t13469 t12999)
(.stop 127 t13470 t12999))))
(.left true 74316406250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13465 t12998)
(.stop 159 t13465 t12999))
(.right true 76250000000000000000000000
(.stop 95 t13466 t12998)
(.left true 98461914062500000000000000
(.stop 159 t13467 t12999)
(.stop 159 t13468 t12999))))))
(.right false 397500000000000000000000000
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.stop 159 t13450 t12991)
(.stop 191 t13451 t12991))
(.left true 175727539062500000000000000
(.stop 159 t13450 t12992)
(.right true 76250000000000000000000000
(.stop 95 t13451 t12995)
(.stop 127 t13451 t12996))))
(.right false 331250000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13448 t12993)
(.stop 127 t13448 t12994))
(.right true 76250000000000000000000000
(.stop 95 t13449 t12993)
(.stop 159 t13449 t12994)))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13448 t12995)
(.stop 127 t13448 t12996))
(.right true 76250000000000000000000000
(.stop 95 t13449 t12995)
(.stop 159 t13449 t12996)))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t13452 t12991)
(.right true 76250000000000000000000000
(.stop 95 t13452 t12995)
(.stop 127 t13452 t12996)))
(.right false 331250000000000000000000000
(.stop 95 t13453 t12991)
(.stop 127 t13453 t12992)))
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13446 t12993)
(.right true 102812500000000000000000000
(.stop 95 t13446 t13011)
(.stop 127 t13446 t13012)))
(.right true 76250000000000000000000000
(.stop 95 t13446 t12995)
(.left false 218750000000000000000000000
(.stop 127 t13471 t12996)
(.stop 159 t13472 t12996))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13447 t12993)
(.stop 127 t13447 t12994))
(.right true 76250000000000000000000000
(.stop 95 t13447 t12995)
(.left false 218750000000000000000000000
(.stop 95 t13473 t12996)
(.stop 127 t13474 t12996)))))))
(.left true 228847656250000000000000000
(.left false 187500000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13450 t12998)
(.stop 159 t13450 t12999))
(.right true 76250000000000000000000000
(.stop 95 t13451 t12998)
(.right false 463750000000000000000000000
(.stop 127 t13451 t13475)
(.stop 127 t13451 t13476))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13448 t12998)
(.right false 463750000000000000000000000
(.stop 127 t13448 t13475)
(.stop 127 t13448 t13476)))
(.right true 76250000000000000000000000
(.stop 95 t13449 t12998)
(.right false 463750000000000000000000000
(.stop 159 t13449 t13475)
(.stop 159 t13449 t13476)))))
(.left false 187500000000000000000000000
(.left true 291625976562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13452 t13477)
(.stop 127 t13452 t13475))
(.right true 76250000000000000000000000
(.stop 95 t13452 t13478)
(.stop 159 t13452 t13476)))
(.right false 463750000000000000000000000
(.stop 127 t13453 t13463)
(.right true 76250000000000000000000000
(.stop 63 t13453 t13478)
(.stop 127 t13453 t13476))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13446 t12998)
(.right false 463750000000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t13471 t13475)
(.stop 159 t13472 t13475))
(.left false 218750000000000000000000000
(.stop 127 t13471 t13476)
(.stop 159 t13472 t13476))))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13447 t13477)
(.left false 218750000000000000000000000
(.stop 127 t13473 t13475)
(.stop 159 t13474 t13475)))
(.left false 218750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13473 t13478)
(.stop 127 t13473 t13476))
(.right true 76250000000000000000000000
(.stop 95 t13474 t13478)
(.left true 326636962890625000000000000
(.stop 127 t13479 t13476)
(.stop 127 t13480 t13476))))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13035 t13437)
(.left false 62500000000000000000000000
(.stop 63 t13481 t13441)
(.stop 95 t13482 t13441)))
(.stop 63 t13036 t13483))
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t13037 t13437)
(.stop 95 t13038 t13437))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13484 t13441)
(.stop 63 t13485 t13441))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t13486 t12979)
(.stop 95 t13486 t12982))
(.stop 63 t13487 t13441))))
(.left false 187500000000000000000000000
(.stop 63 t13040 t13483)
(.stop 63 t13041 t13483))))
(.left false 125000000000000000000000000
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t13481 t13461)
(.left true 446157226562500000000000000
(.stop 95 t13488 t13461)
(.stop 63 t13489 t13461)))
(.left false 62500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13490 t12997)
(.stop 63 t13491 t12997))
(.left true 446157226562500000000000000
(.stop 95 t13488 t12997)
(.stop 63 t13489 t12997))))
(.right false 397500000000000000000000000
(.stop 63 t13036 t13461)
(.stop 63 t13036 t12997)))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 95 t13484 t12991)
(.stop 95 t13484 t12992))
(.stop 63 t13485 t13461))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.stop 127 t13486 t12991)
(.right true 76250000000000000000000000
(.stop 63 t13486 t12995)
(.stop 127 t13486 t12996)))
(.stop 95 t13487 t13461)))
(.left false 187500000000000000000000000
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.stop 95 t13484 t13463)
(.stop 127 t13484 t13464))
(.stop 95 t13485 t12997))
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13486 t13477)
(.left false 218750000000000000000000000
(.stop 95 t13492 t13475)
(.stop 127 t13493 t13475)))
(.left false 218750000000000000000000000
(.stop 127 t13492 t13464)
(.right true 76250000000000000000000000
(.stop 95 t13493 t13478)
(.stop 159 t13493 t13476))))
(.right false 463750000000000000000000000
(.stop 95 t13487 t13463)
(.stop 95 t13487 t13464)))))
(.right false 397500000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t13040 t13461)
(.stop 63 t13041 t13461))
(.left false 187500000000000000000000000
(.stop 63 t13040 t12997)
(.stop 95 t13041 t12997))))))
(.left false 125000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t13042 t13483)
(.stop 47 t13044 t13483))
(.left true 1001503906250000000000000000
(.stop 47 t13042 t13494)
(.stop 47 t13044 t13494)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.stop 47 t13045 t13483)
(.stop 47 t13046 t13483))
(.left true 1001503906250000000000000000
(.stop 95 t13045 t13494)
(.stop 47 t13046 t13494))))))
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.left false 375000000000000000000000000
(.left true 132265625000000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13047 t13008)
(.stop 159 t13047 t13009))
(.right true 76250000000000000000000000
(.stop 95 t13047 t12977)
(.right true 102812500000000000000000000
(.stop 95 t13047 t13495)
(.stop 127 t13047 t13496))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13047 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13047 t12987)
(.left false 312500000000000000000000000
(.stop 127 t13057 t12988)
(.stop 127 t13058 t12988))))
(.right true 76250000000000000000000000
(.stop 95 t13047 t12983)
(.left false 312500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13057 t12989)
(.stop 159 t13057 t12990))
(.right true 102812500000000000000000000
(.stop 95 t13058 t12989)
(.stop 159 t13058 t12990))))))
(.right false 132500000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13051 t13008)
(.stop 127 t13051 t13009))
(.right true 76250000000000000000000000
(.stop 95 t13052 t13008)
(.stop 127 t13052 t13009)))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13051 t12977)
(.right true 102812500000000000000000000
(.stop 95 t13051 t13495)
(.stop 95 t13051 t13496)))
(.right true 76250000000000000000000000
(.stop 95 t13052 t12977)
(.right true 102812500000000000000000000
(.stop 95 t13052 t13495)
(.stop 127 t13052 t13496)))))
(.left false 312500000000000000000000000
(.right false 66250000000000000000000000
(.stop 159 t13053 t12975)
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13497 t12977)
(.stop 95 t13497 t12978))
(.stop 95 t13498 t12976)))
(.right false 66250000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t13055 t12975)
(.stop 127 t13056 t12975))
(.right true 76250000000000000000000000
(.stop 95 t13054 t12977)
(.left true 291625976562500000000000000
(.stop 159 t13055 t12978)
(.stop 127 t13056 t12978))))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13051 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13051 t12987)
(.left true 175727539062500000000000000
(.stop 95 t13499 t12988)
(.stop 95 t13500 t12988))))
(.right true 76250000000000000000000000
(.stop 95 t13052 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13052 t12987)
(.left true 175727539062500000000000000
(.stop 95 t13501 t12988)
(.stop 127 t13502 t12988)))))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13051 t12983)
(.left true 175727539062500000000000000
(.stop 159 t13499 t12985)
(.right true 102812500000000000000000000
(.stop 95 t13500 t12989)
(.stop 127 t13500 t12990))))
(.right true 76250000000000000000000000
(.stop 95 t13052 t12983)
(.right true 102812500000000000000000000
(.stop 127 t13052 t12989)
(.left true 175727539062500000000000000
(.stop 127 t13501 t12990)
(.stop 127 t13502 t12990))))))
(.left false 312500000000000000000000000
(.right false 198750000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13497 t12980)
(.stop 191 t13497 t12981))
(.right true 76250000000000000000000000
(.stop 95 t13498 t12980)
(.stop 127 t13498 t12981)))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13497 t12983)
(.right true 102812500000000000000000000
(.stop 95 t13497 t12989)
(.stop 127 t13497 t12990)))
(.right true 76250000000000000000000000
(.stop 95 t13498 t12983)
(.right true 102812500000000000000000000
(.stop 95 t13498 t12989)
(.stop 95 t13498 t12990)))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13054 t12980)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13055 t12987)
(.stop 127 t13055 t12988))
(.right true 102812500000000000000000000
(.stop 95 t13056 t12987)
(.stop 127 t13056 t12988))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13055 t12983)
(.right true 102812500000000000000000000
(.stop 95 t13055 t12989)
(.right false 231875000000000000000000000
(.stop 127 t13055 t13503)
(.stop 159 t13055 t13504))))
(.right true 76250000000000000000000000
(.stop 95 t13056 t12983)
(.right true 102812500000000000000000000
(.stop 95 t13056 t12989)
(.left true 326636962890625000000000000
(.stop 127 t13505 t12990)
(.stop 127 t13506 t12990))))))))))
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13059 t13008)
(.stop 127 t13059 t13009))
(.right true 76250000000000000000000000
(.stop 95 t13059 t12977)
(.right true 102812500000000000000000000
(.stop 95 t13059 t13495)
(.stop 127 t13059 t13496))))
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13060 t13008)
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13507 t13508)
(.stop 95 t13507 t13509))
(.right true 102812500000000000000000000
(.stop 95 t13510 t13508)
(.stop 127 t13510 t13509))))
(.right true 76250000000000000000000000
(.stop 95 t13060 t12977)
(.right true 102812500000000000000000000
(.stop 127 t13060 t13495)
(.left false 437500000000000000000000000
(.stop 127 t13507 t13496)
(.stop 159 t13510 t13496)))))
(.right false 66250000000000000000000000
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13061 t13008)
(.left true 291625976562500000000000000
(.stop 127 t13067 t13009)
(.stop 127 t13068 t13009)))
(.right true 76250000000000000000000000
(.stop 127 t13062 t13008)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13063 t13508)
(.stop 95 t13063 t13509))
(.right true 102812500000000000000000000
(.stop 95 t13064 t13508)
(.stop 95 t13064 t13509)))))
(.right true 76250000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t13061 t12977)
(.stop 127 t13062 t12977))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13067 t13495)
(.stop 127 t13067 t13496))
(.right true 102812500000000000000000000
(.stop 95 t13068 t13495)
(.stop 127 t13068 t13496)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13063 t13495)
(.stop 159 t13063 t13496))
(.right true 102812500000000000000000000
(.stop 95 t13064 t13495)
(.right false 99375000000000000000000000
(.stop 127 t13064 t13511)
(.stop 127 t13064 t13512)))))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13059 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13059 t12987)
(.stop 191 t13059 t12988)))
(.right true 76250000000000000000000000
(.stop 95 t13059 t12983)
(.right true 102812500000000000000000000
(.stop 127 t13059 t12989)
(.right false 231875000000000000000000000
(.stop 159 t13059 t13503)
(.stop 159 t13059 t13504)))))
(.left true 228847656250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13060 t12980)
(.right true 102812500000000000000000000
(.stop 127 t13060 t12987)
(.left false 437500000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t13507 t13513)
(.stop 159 t13507 t13514))
(.right false 165625000000000000000000000
(.stop 127 t13510 t13513)
(.stop 159 t13510 t13514)))))
(.right true 76250000000000000000000000
(.stop 127 t13060 t12983)
(.right true 102812500000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t13507 t12989)
(.stop 127 t13510 t12989))
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t13515 t12990)
(.stop 159 t13516 t12990))
(.left true 175727539062500000000000000
(.stop 127 t13517 t12990)
(.stop 159 t13518 t12990))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t13061 t12980)
(.left true 291625976562500000000000000
(.stop 95 t13063 t12980)
(.stop 95 t13064 t12980)))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13067 t12987)
(.right false 165625000000000000000000000
(.stop 127 t13067 t13513)
(.stop 127 t13067 t13514)))
(.right true 102812500000000000000000000
(.stop 95 t13068 t12987)
(.right false 165625000000000000000000000
(.stop 127 t13068 t13513)
(.stop 159 t13068 t13514))))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13063 t12987)
(.right false 165625000000000000000000000
(.stop 127 t13063 t13513)
(.stop 159 t13063 t13514)))
(.right true 102812500000000000000000000
(.stop 127 t13064 t12987)
(.right false 165625000000000000000000000
(.left true 326636962890625000000000000
(.stop 127 t13519 t13513)
(.stop 127 t13520 t13513))
(.left true 326636962890625000000000000
(.stop 127 t13519 t13514)
(.stop 159 t13520 t13514)))))))
(.left false 437500000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13067 t12983)
(.stop 95 t13068 t12983))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13067 t12989)
(.right false 231875000000000000000000000
(.stop 159 t13067 t13503)
(.stop 159 t13067 t13504)))
(.right true 102812500000000000000000000
(.stop 127 t13068 t12989)
(.left true 326636962890625000000000000
(.right false 231875000000000000000000000
(.stop 127 t13521 t13503)
(.stop 159 t13521 t13504))
(.right false 231875000000000000000000000
(.stop 127 t13522 t13503)
(.stop 159 t13522 t13504))))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13063 t12983)
(.stop 127 t13064 t12983))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13063 t12989)
(.right false 231875000000000000000000000
(.stop 159 t13063 t13503)
(.stop 191 t13063 t13504)))
(.right true 102812500000000000000000000
(.stop 127 t13064 t12989)
(.right false 231875000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13519 t13503)
(.stop 191 t13520 t13503))
(.left true 326636962890625000000000000
(.stop 159 t13519 t13504)
(.stop 319 t13520 t13504))))))))))))
(.left false 375000000000000000000000000
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13047 t12993)
(.left false 312500000000000000000000000
(.left true 74316406250000000000000000
(.stop 159 t13523 t12994)
(.right true 102812500000000000000000000
(.stop 95 t13524 t13011)
(.stop 127 t13524 t13012)))
(.right true 102812500000000000000000000
(.stop 127 t13058 t13011)
(.stop 191 t13058 t13012))))
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13057 t12995)
(.left true 74316406250000000000000000
(.stop 127 t13523 t12996)
(.right true 102812500000000000000000000
(.stop 95 t13524 t13014)
(.stop 159 t13524 t13015))))
(.right true 76250000000000000000000000
(.stop 95 t13058 t12995)
(.left true 74316406250000000000000000
(.stop 159 t13525 t12996)
(.right true 102812500000000000000000000
(.stop 95 t13526 t13014)
(.stop 159 t13526 t13015))))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13051 t12993)
(.left true 175727539062500000000000000
(.stop 159 t13499 t12994)
(.right true 102812500000000000000000000
(.stop 95 t13500 t13011)
(.stop 127 t13500 t13012))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13499 t12995)
(.stop 159 t13499 t12996))
(.right true 76250000000000000000000000
(.stop 95 t13500 t12995)
(.right true 102812500000000000000000000
(.stop 95 t13500 t13014)
(.stop 127 t13500 t13015)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13052 t12993)
(.left true 175727539062500000000000000
(.stop 255 t13501 t12994)
(.right true 102812500000000000000000000
(.stop 95 t13502 t13011)
(.stop 159 t13502 t13012))))
(.right true 76250000000000000000000000
(.stop 127 t13052 t12995)
(.left true 175727539062500000000000000
(.stop 191 t13501 t12996)
(.right true 102812500000000000000000000
(.stop 95 t13502 t13014)
(.stop 159 t13502 t13015))))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13497 t12993)
(.right true 102812500000000000000000000
(.stop 95 t13497 t13011)
(.stop 191 t13497 t13012)))
(.right true 76250000000000000000000000
(.stop 95 t13497 t12995)
(.right true 102812500000000000000000000
(.stop 95 t13497 t13014)
(.left false 281250000000000000000000000
(.stop 127 t13527 t13015)
(.stop 159 t13528 t13015)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13498 t12993)
(.right true 102812500000000000000000000
(.stop 95 t13498 t13011)
(.stop 159 t13498 t13012)))
(.right true 76250000000000000000000000
(.stop 95 t13498 t12995)
(.left false 281250000000000000000000000
(.stop 255 t13529 t12996)
(.right true 102812500000000000000000000
(.stop 95 t13530 t13014)
(.stop 159 t13530 t13015))))))
(.right false 331250000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13055 t12993)
(.right true 102812500000000000000000000
(.stop 95 t13055 t13011)
(.left true 259029541015625000000000000
(.stop 127 t13531 t13012)
(.stop 159 t13532 t13012))))
(.right true 76250000000000000000000000
(.stop 95 t13056 t12993)
(.right true 102812500000000000000000000
(.stop 95 t13056 t13011)
(.left true 326636962890625000000000000
(.stop 255 t13505 t13012)
(.left false 343750000000000000000000000
(.stop 127 t13533 t13012)
(.stop 159 t13534 t13012))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13055 t12995)
(.right true 102812500000000000000000000
(.stop 95 t13055 t13014)
(.left true 259029541015625000000000000
(.stop 127 t13531 t13015)
(.stop 159 t13532 t13015))))
(.right true 76250000000000000000000000
(.stop 95 t13056 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13056 t13014)
(.left true 326636962890625000000000000
(.left false 343750000000000000000000000
(.stop 159 t13535 t13015)
(.stop 159 t13536 t13015))
(.left false 343750000000000000000000000
(.stop 159 t13533 t13015)
(.stop 255 t13534 t13015))))))))))
(.left true 132265625000000000000000000
(.left false 312500000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13057 t12998)
(.left true 74316406250000000000000000
(.stop 191 t13523 t12999)
(.right false 463750000000000000000000000
(.left true 98461914062500000000000000
(.stop 127 t13537 t13475)
(.stop 159 t13538 t13475))
(.stop 191 t13524 t13476))))
(.right true 76250000000000000000000000
(.stop 127 t13058 t12998)
(.left true 74316406250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13525 t13006)
(.stop 127 t13525 t13007))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13526 t13539)
(.stop 159 t13526 t13018))
(.stop 191 t13526 t13476)))))
(.left true 228847656250000000000000000
(.left false 312500000000000000000000000
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13499 t12998)
(.right false 463750000000000000000000000
(.stop 159 t13499 t13475)
(.stop 159 t13499 t13476)))
(.right true 76250000000000000000000000
(.stop 95 t13500 t12998)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13500 t13539)
(.stop 159 t13500 t13018))
(.stop 255 t13500 t13476))))
(.left true 175727539062500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13501 t12998)
(.right false 463750000000000000000000000
(.stop 159 t13501 t13475)
(.stop 159 t13501 t13476)))
(.right true 76250000000000000000000000
(.stop 95 t13502 t12998)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13502 t13539)
(.stop 159 t13502 t13018))
(.right true 102812500000000000000000000
(.stop 95 t13502 t13540)
(.stop 159 t13502 t13019))))))
(.left false 312500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13497 t12998)
(.right false 463750000000000000000000000
(.left false 281250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13527 t13539)
(.stop 127 t13527 t13018))
(.right true 102812500000000000000000000
(.stop 95 t13528 t13539)
(.stop 159 t13528 t13018)))
(.left false 281250000000000000000000000
(.stop 319 t13527 t13476)
(.left true 259029541015625000000000000
(.stop 127 t13541 t13476)
(.stop 159 t13542 t13476)))))
(.right true 76250000000000000000000000
(.stop 95 t13498 t12998)
(.right false 463750000000000000000000000
(.left false 281250000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13543 t13475)
(.stop 127 t13544 t13475))
(.left true 326636962890625000000000000
(.stop 255 t13545 t13475)
(.right true 102812500000000000000000000
(.stop 95 t13546 t13539)
(.stop 127 t13546 t13018))))
(.left false 281250000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13543 t13476)
(.stop 191 t13544 t13476))
(.left true 326636962890625000000000000
(.stop 255 t13545 t13476)
(.right true 102812500000000000000000000
(.stop 95 t13546 t13540)
(.stop 191 t13546 t13019)))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13055 t12998)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13055 t13539)
(.left true 259029541015625000000000000
(.stop 159 t13531 t13018)
(.stop 191 t13532 t13018)))
(.left true 259029541015625000000000000
(.stop 191 t13531 t13476)
(.right true 102812500000000000000000000
(.stop 95 t13532 t13540)
(.stop 191 t13532 t13019)))))
(.right true 76250000000000000000000000
(.stop 95 t13056 t12998)
(.right false 463750000000000000000000000
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t13505 t13539)
(.left false 343750000000000000000000000
(.stop 159 t13535 t13018)
(.stop 191 t13536 t13018)))
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13533 t13539)
(.stop 255 t13533 t13018))
(.right true 102812500000000000000000000
(.stop 95 t13534 t13539)
(.right true 120078125000000000000000000
(.stop 127 t13534 t13547)
(.stop 255 t13534 t13548)))))
(.left true 326636962890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13535 t13540)
(.stop 159 t13535 t13019))
(.right true 102812500000000000000000000
(.stop 95 t13536 t13540)
(.stop 191 t13536 t13019)))
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13533 t13540)
(.right true 120078125000000000000000000
(.stop 95 t13533 t13549)
(.stop 191 t13533 t13550)))
(.right true 102812500000000000000000000
(.stop 95 t13534 t13540)
(.right true 120078125000000000000000000
(.stop 127 t13534 t13549)
(.stop 319 t13534 t13550))))))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13059 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13059 t13011)
(.left true 74316406250000000000000000
(.stop 127 t13551 t13012)
(.stop 191 t13552 t13012))))
(.right true 76250000000000000000000000
(.stop 127 t13059 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13059 t13014)
(.left true 74316406250000000000000000
(.stop 127 t13551 t13015)
(.stop 191 t13552 t13015)))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13060 t12993)
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13515 t13011)
(.stop 127 t13515 t13012))
(.right true 102812500000000000000000000
(.stop 95 t13516 t13011)
(.stop 159 t13516 t13012)))
(.right true 102812500000000000000000000
(.stop 127 t13510 t13011)
(.left true 175727539062500000000000000
(.stop 127 t13517 t13012)
(.stop 159 t13518 t13012)))))
(.right true 76250000000000000000000000
(.stop 159 t13060 t12995)
(.left false 437500000000000000000000000
(.left true 175727539062500000000000000
(.stop 191 t13515 t12996)
(.right true 102812500000000000000000000
(.stop 127 t13516 t13014)
(.stop 159 t13516 t13015)))
(.left true 175727539062500000000000000
(.stop 191 t13517 t12996)
(.right true 102812500000000000000000000
(.stop 127 t13518 t13014)
(.stop 159 t13518 t13015))))))
(.right false 331250000000000000000000000
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13067 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13067 t13011)
(.left true 259029541015625000000000000
(.stop 159 t13553 t13012)
(.stop 191 t13554 t13012))))
(.right true 76250000000000000000000000
(.stop 95 t13068 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13068 t13011)
(.left true 326636962890625000000000000
(.left false 406250000000000000000000000
(.stop 159 t13555 t13012)
(.stop 191 t13556 t13012))
(.left false 406250000000000000000000000
(.stop 191 t13557 t13012)
(.right false 298125000000000000000000000
(.stop 159 t13558 t13559)
(.stop 159 t13558 t13560)))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13063 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13063 t13011)
(.right false 298125000000000000000000000
(.stop 255 t13063 t13559)
(.stop 255 t13063 t13560))))
(.right true 76250000000000000000000000
(.stop 127 t13064 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13064 t13011)
(.left true 326636962890625000000000000
(.right false 298125000000000000000000000
(.stop 191 t13519 t13559)
(.stop 255 t13519 t13560))
(.left false 468750000000000000000000000
(.right false 298125000000000000000000000
(.stop 159 t13561 t13559)
(.stop 191 t13561 t13560))
(.right false 298125000000000000000000000
(.stop 191 t13562 t13559)
(.stop 255 t13562 t13560))))))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13067 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13067 t13014)
(.left true 259029541015625000000000000
(.stop 159 t13553 t13015)
(.stop 191 t13554 t13015))))
(.right true 76250000000000000000000000
(.stop 127 t13068 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13068 t13014)
(.left true 326636962890625000000000000
(.left false 406250000000000000000000000
(.stop 191 t13555 t13015)
(.stop 255 t13556 t13015))
(.left false 406250000000000000000000000
(.right false 364375000000000000000000000
(.stop 159 t13557 t13563)
(.stop 191 t13557 t13564))
(.right false 364375000000000000000000000
(.stop 191 t13558 t13563)
(.stop 255 t13558 t13564)))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13063 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13063 t13014)
(.left true 259029541015625000000000000
(.stop 159 t13565 t13015)
(.stop 255 t13566 t13015))))
(.right true 76250000000000000000000000
(.stop 127 t13064 t12995)
(.right true 102812500000000000000000000
(.stop 159 t13064 t13014)
(.left true 326636962890625000000000000
(.left false 468750000000000000000000000
(.stop 255 t13567 t13015)
(.stop 255 t13568 t13015))
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13561 t13569)
(.stop 319 t13561 t13570))
(.right true 120078125000000000000000000
(.stop 127 t13562 t13569)
(.stop 255 t13562 t13570)))))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13059 t12998)
(.left true 74316406250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13551 t13006)
(.stop 159 t13551 t13007))
(.right true 102812500000000000000000000
(.stop 127 t13552 t13006)
(.right false 463750000000000000000000000
(.stop 191 t13552 t13018)
(.stop 159 t13552 t13019)))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.left true 175727539062500000000000000
(.stop 127 t13065 t12998)
(.stop 127 t13066 t12998))
(.left true 175727539062500000000000000
(.left false 437500000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t13515 t13475)
(.stop 159 t13515 t13476))
(.right false 463750000000000000000000000
(.stop 159 t13517 t13475)
(.stop 159 t13517 t13476)))
(.left false 437500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13516 t13539)
(.stop 159 t13516 t13018))
(.stop 255 t13516 t13476))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13518 t13539)
(.stop 159 t13518 t13018))
(.stop 191 t13518 t13476)))))
(.left false 437500000000000000000000000
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13067 t12998)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13067 t13539)
(.left true 259029541015625000000000000
(.stop 159 t13553 t13018)
(.stop 255 t13554 t13018)))
(.right true 102812500000000000000000000
(.stop 127 t13067 t13540)
(.left true 259029541015625000000000000
(.stop 159 t13553 t13019)
(.stop 191 t13554 t13019)))))
(.right true 76250000000000000000000000
(.stop 127 t13068 t12998)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13068 t13539)
(.left true 326636962890625000000000000
(.left false 406250000000000000000000000
(.stop 191 t13555 t13018)
(.stop 255 t13556 t13018))
(.left false 406250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13557 t13547)
(.stop 255 t13557 t13548))
(.right true 120078125000000000000000000
(.stop 127 t13558 t13547)
(.right false 430625000000000000000000000
(.stop 191 t13558 t13571)
(.stop 255 t13558 t13572))))))
(.left true 326636962890625000000000000
(.right true 102812500000000000000000000
(.stop 127 t13521 t13540)
(.left false 406250000000000000000000000
(.stop 255 t13555 t13019)
(.stop 255 t13556 t13019)))
(.right true 102812500000000000000000000
(.stop 127 t13522 t13540)
(.left false 406250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13557 t13549)
(.right false 496875000000000000000000000
(.stop 255 t13557 t13573)
(.stop 255 t13557 t13574)))
(.right true 120078125000000000000000000
(.stop 127 t13558 t13549)
(.right false 496875000000000000000000000
(.stop 255 t13558 t13573)
(.stop 255 t13558 t13574)))))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13063 t12998)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13063 t13539)
(.left true 259029541015625000000000000
(.stop 159 t13565 t13018)
(.stop 191 t13566 t13018)))
(.right true 102812500000000000000000000
(.stop 127 t13063 t13540)
(.left true 259029541015625000000000000
(.stop 159 t13565 t13019)
(.stop 191 t13566 t13019)))))
(.right true 76250000000000000000000000
(.stop 159 t13064 t12998)
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13064 t13539)
(.left true 326636962890625000000000000
(.left false 468750000000000000000000000
(.stop 255 t13567 t13018)
(.stop 255 t13568 t13018))
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13561 t13547)
(.stop 319 t13561 t13548))
(.right true 120078125000000000000000000
(.stop 127 t13562 t13547)
(.stop 255 t13562 t13548)))))
(.right true 102812500000000000000000000
(.stop 191 t13064 t13540)
(.left true 326636962890625000000000000
(.left false 468750000000000000000000000
(.stop 255 t13567 t13019)
(.stop 191 t13568 t13019))
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13561 t13549)
(.stop 319 t13561 t13550))
(.right true 120078125000000000000000000
(.stop 127 t13562 t13549)
(.stop 319 t13562 t13550))))))))))))))
(.left true 750390625000000000000000000
(.left false 375000000000000000000000000
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.stop 95 t13069 t13437)
(.stop 63 t13070 t13437))
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 95 t13072 t12975)
(.stop 159 t13072 t12976))
(.stop 95 t13073 t13437)))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.stop 95 t13069 t12979)
(.right true 76250000000000000000000000
(.stop 95 t13069 t12983)
(.stop 127 t13069 t12985)))
(.stop 95 t13070 t13441))
(.left true 446157226562500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13072 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13072 t12987)
(.stop 95 t13072 t12988)))
(.right true 76250000000000000000000000
(.stop 95 t13072 t12983)
(.right true 102812500000000000000000000
(.stop 95 t13072 t12989)
(.stop 359 t13072 t12990))))
(.right false 198750000000000000000000000
(.stop 95 t13073 t12979)
(.stop 255 t13073 t12982)))))
(.left false 312500000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13075 t13437)
(.stop 95 t13075 t13441))
(.right false 132500000000000000000000000
(.stop 95 t13575 t13437)
(.left true 639321289062500000000000000
(.stop 95 t13076 t13441)
(.stop 63 t13077 t13441)))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13069 t12993)
(.left false 281250000000000000000000000
(.stop 95 t13576 t12994)
(.stop 127 t13577 t12994)))
(.right true 76250000000000000000000000
(.stop 95 t13069 t12995)
(.left false 281250000000000000000000000
(.stop 127 t13576 t12996)
(.left true 403902587890625000000000000
(.stop 127 t13578 t12996)
(.stop 95 t13579 t12996)))))
(.right false 331250000000000000000000000
(.stop 95 t13070 t12991)
(.stop 159 t13070 t12992)))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13072 t12993)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t13580 t13011)
(.stop 255 t13580 t13012))
(.right true 102812500000000000000000000
(.stop 95 t13581 t13011)
(.stop 127 t13581 t13012))))
(.right true 76250000000000000000000000
(.stop 95 t13072 t12995)
(.left true 403902587890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13582 t13014)
(.stop 127 t13582 t13015))
(.right true 102812500000000000000000000
(.stop 95 t13583 t13014)
(.stop 159 t13583 t13015)))
(.left false 343750000000000000000000000
(.stop 127 t13584 t12996)
(.right true 102812500000000000000000000
(.stop 95 t13585 t13014)
(.stop 127 t13585 t13015))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13073 t12993)
(.left true 490826416015625000000000000
(.stop 127 t13586 t12994)
(.stop 95 t13587 t12994)))
(.right true 76250000000000000000000000
(.stop 95 t13073 t12995)
(.left true 490826416015625000000000000
(.stop 255 t13586 t12996)
(.stop 95 t13587 t12996))))))
(.left false 312500000000000000000000000
(.left true 446157226562500000000000000
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13069 t13477)
(.left false 281250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t13588 t13475)
(.stop 95 t13589 t13475))
(.left true 403902587890625000000000000
(.stop 255 t13578 t13475)
(.stop 127 t13579 t13475))))
(.left false 281250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13576 t13478)
(.left true 403902587890625000000000000
(.stop 159 t13588 t13476)
(.stop 127 t13589 t13476)))
(.right true 76250000000000000000000000
(.stop 95 t13577 t13478)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 95 t13578 t13540)
(.stop 159 t13578 t13019))
(.right true 102812500000000000000000000
(.stop 95 t13579 t13540)
(.stop 127 t13579 t13019))))))
(.right false 463750000000000000000000000
(.left false 281250000000000000000000000
(.stop 95 t13590 t13463)
(.stop 127 t13591 t13463))
(.left false 281250000000000000000000000
(.stop 127 t13590 t13464)
(.left true 490826416015625000000000000
(.stop 127 t13592 t13464)
(.stop 95 t13593 t13464)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13072 t12998)
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13582 t13539)
(.stop 159 t13582 t13018))
(.right true 102812500000000000000000000
(.stop 95 t13583 t13539)
(.right false 430625000000000000000000000
(.stop 159 t13583 t13594)
(.stop 255 t13583 t13595))))
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13584 t13539)
(.stop 127 t13584 t13018))
(.right true 102812500000000000000000000
(.stop 95 t13585 t13539)
(.right false 430625000000000000000000000
(.stop 127 t13585 t13594)
(.stop 191 t13585 t13595)))))
(.left true 403902587890625000000000000
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13582 t13540)
(.left true 383680725097656250000000000
(.stop 255 t13596 t13019)
(.stop 255 t13597 t13019)))
(.right true 102812500000000000000000000
(.stop 95 t13583 t13540)
(.right true 120078125000000000000000000
(.stop 127 t13583 t13549)
(.left true 383680725097656250000000000
(.stop 319 t13598 t13550)
(.right false 496875000000000000000000000
(.stop 159 t13599 t13573)
(.stop 191 t13599 t13574))))))
(.left false 343750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13584 t13540)
(.left true 424728088378906250000000000
(.stop 159 t13600 t13019)
(.stop 127 t13601 t13019)))
(.right true 102812500000000000000000000
(.stop 95 t13585 t13540)
(.left true 424728088378906250000000000
(.right true 120078125000000000000000000
(.stop 95 t13602 t13549)
(.stop 359 t13602 t13550))
(.right false 496875000000000000000000000
(.stop 159 t13603 t13604)
(.stop 191 t13603 t13605))))))))
(.right false 463750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13073 t13477)
(.left true 490826416015625000000000000
(.left false 343750000000000000000000000
(.stop 127 t13606 t13475)
(.stop 159 t13607 t13475))
(.stop 95 t13587 t13475)))
(.left true 490826416015625000000000000
(.right true 76250000000000000000000000
(.stop 95 t13586 t13478)
(.left false 343750000000000000000000000
(.stop 159 t13606 t13476)
(.right true 102812500000000000000000000
(.stop 95 t13607 t13540)
(.stop 159 t13607 t13019))))
(.right true 76250000000000000000000000
(.stop 95 t13587 t13478)
(.stop 159 t13587 t13476)))))))
(.right false 397500000000000000000000000
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 63 t13078 t13461)
(.stop 63 t13079 t13461))
(.left true 639321289062500000000000000
(.stop 95 t13076 t13461)
(.stop 63 t13077 t13461)))
(.left false 312500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13078 t12997)
(.stop 63 t13079 t12997))
(.left true 639321289062500000000000000
(.right false 463750000000000000000000000
(.stop 95 t13076 t13463)
(.stop 95 t13076 t13464))
(.stop 63 t13077 t12997))))))
(.right false 265000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.stop 159 t13080 t12975)
(.right true 76250000000000000000000000
(.stop 95 t13080 t12977)
(.right true 102812500000000000000000000
(.stop 95 t13080 t13495)
(.stop 95 t13080 t13496))))
(.right false 66250000000000000000000000
(.stop 95 t13081 t12975)
(.stop 127 t13081 t12976)))
(.left true 446157226562500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13082 t13008)
(.stop 159 t13082 t13009))
(.right true 76250000000000000000000000
(.stop 95 t13082 t12977)
(.right true 102812500000000000000000000
(.stop 95 t13082 t13495)
(.left true 403902587890625000000000000
(.stop 127 t13608 t13496)
(.stop 95 t13609 t13496)))))
(.right false 66250000000000000000000000
(.stop 159 t13083 t12975)
(.right true 76250000000000000000000000
(.stop 95 t13083 t12977)
(.right true 102812500000000000000000000
(.stop 95 t13083 t13495)
(.stop 95 t13083 t13496))))))
(.left false 437500000000000000000000000
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13080 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13080 t12987)
(.left true 403902587890625000000000000
(.stop 127 t13610 t12988)
(.stop 95 t13611 t12988))))
(.right true 76250000000000000000000000
(.stop 95 t13081 t12980)
(.stop 127 t13081 t12981)))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 95 t13080 t12983)
(.right true 102812500000000000000000000
(.stop 127 t13080 t12989)
(.left true 403902587890625000000000000
(.left false 406250000000000000000000000
(.stop 127 t13612 t12990)
(.stop 159 t13613 t12990))
(.stop 159 t13611 t12990))))
(.right true 76250000000000000000000000
(.stop 95 t13081 t12983)
(.left true 490826416015625000000000000
(.stop 159 t13088 t12985)
(.stop 95 t13089 t12985)))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13082 t12980)
(.right true 102812500000000000000000000
(.stop 127 t13082 t12987)
(.right false 165625000000000000000000000
(.stop 255 t13082 t13513)
(.left true 403902587890625000000000000
(.stop 159 t13608 t13514)
(.stop 127 t13609 t13514)))))
(.right true 76250000000000000000000000
(.stop 127 t13083 t12980)
(.right true 102812500000000000000000000
(.stop 95 t13083 t12987)
(.left true 490826416015625000000000000
(.stop 127 t13090 t12988)
(.stop 95 t13091 t12988)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13082 t12983)
(.right true 102812500000000000000000000
(.stop 159 t13082 t12989)
(.left true 403902587890625000000000000
(.right false 231875000000000000000000000
(.stop 191 t13608 t13503)
(.left false 468750000000000000000000000
(.stop 127 t13614 t13504)
(.stop 159 t13615 t13504)))
(.left false 468750000000000000000000000
(.stop 159 t13616 t12990)
(.right false 231875000000000000000000000
(.stop 127 t13617 t13503)
(.stop 159 t13617 t13504))))))
(.right true 76250000000000000000000000
(.stop 159 t13083 t12983)
(.right true 102812500000000000000000000
(.stop 127 t13083 t12989)
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.stop 127 t13618 t12990)
(.stop 127 t13619 t12990))
(.stop 95 t13091 t12990))))))))
(.right false 132500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.stop 95 t13084 t13437)
(.stop 63 t13085 t13437))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t13086 t12975)
(.stop 255 t13086 t12976))
(.stop 127 t13087 t13437)))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.stop 95 t13084 t12979)
(.stop 95 t13084 t12982))
(.stop 95 t13085 t13441))
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13086 t12980)
(.stop 95 t13086 t12981))
(.right true 76250000000000000000000000
(.stop 127 t13086 t12983)
(.stop 127 t13086 t12985)))
(.right false 198750000000000000000000000
(.stop 95 t13087 t12979)
(.stop 127 t13087 t12982))))))
(.left true 537910156250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13080 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13080 t13011)
(.left true 403902587890625000000000000
(.left false 406250000000000000000000000
(.stop 159 t13612 t13012)
(.stop 319 t13613 t13012))
(.left false 406250000000000000000000000
(.stop 127 t13620 t13012)
(.stop 191 t13621 t13012)))))
(.right true 76250000000000000000000000
(.stop 127 t13080 t12995)
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 127 t13610 t13014)
(.left false 406250000000000000000000000
(.right false 364375000000000000000000000
(.stop 159 t13612 t13563)
(.stop 191 t13612 t13564))
(.right false 364375000000000000000000000
(.stop 191 t13613 t13563)
(.right true 120078125000000000000000000
(.stop 127 t13613 t13622)
(.stop 191 t13613 t13623)))))
(.right true 102812500000000000000000000
(.stop 127 t13611 t13014)
(.left false 406250000000000000000000000
(.stop 255 t13620 t13015)
(.right false 364375000000000000000000000
(.stop 159 t13621 t13563)
(.stop 255 t13621 t13564)))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13081 t12993)
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 95 t13088 t13011)
(.stop 159 t13088 t13012))
(.stop 127 t13089 t12994)))
(.right true 76250000000000000000000000
(.stop 127 t13081 t12995)
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.stop 191 t13624 t12996)
(.right true 102812500000000000000000000
(.stop 95 t13625 t13014)
(.stop 159 t13625 t13015)))
(.stop 159 t13089 t12996)))))
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13082 t12993)
(.right true 102812500000000000000000000
(.stop 255 t13082 t13011)
(.left true 403902587890625000000000000
(.left false 468750000000000000000000000
(.right false 298125000000000000000000000
(.stop 159 t13614 t13559)
(.stop 255 t13614 t13560))
(.right false 298125000000000000000000000
(.stop 191 t13615 t13559)
(.stop 255 t13615 t13560)))
(.left false 468750000000000000000000000
(.right false 298125000000000000000000000
(.stop 159 t13616 t13559)
(.stop 191 t13616 t13560))
(.right false 298125000000000000000000000
(.stop 159 t13617 t13559)
(.stop 255 t13617 t13560))))))
(.right true 76250000000000000000000000
(.stop 159 t13082 t12995)
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t13608 t13014)
(.stop 159 t13609 t13014))
(.left true 403902587890625000000000000
(.left false 468750000000000000000000000
(.right false 364375000000000000000000000
(.stop 359 t13614 t13563)
(.right true 120078125000000000000000000
(.stop 127 t13614 t13622)
(.stop 255 t13614 t13623)))
(.right true 120078125000000000000000000
(.stop 127 t13615 t13569)
(.right false 364375000000000000000000000
(.stop 191 t13615 t13626)
(.stop 255 t13615 t13623))))
(.left false 468750000000000000000000000
(.right false 364375000000000000000000000
(.stop 255 t13616 t13563)
(.right true 120078125000000000000000000
(.stop 127 t13616 t13622)
(.stop 191 t13616 t13623)))
(.right false 364375000000000000000000000
(.stop 319 t13617 t13563)
(.right true 120078125000000000000000000
(.stop 127 t13617 t13622)
(.stop 255 t13617 t13623))))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13083 t12993)
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 127 t13090 t13011)
(.left false 468750000000000000000000000
(.stop 159 t13618 t13012)
(.stop 255 t13619 t13012)))
(.right true 102812500000000000000000000
(.stop 127 t13091 t13011)
(.stop 127 t13091 t13012))))
(.right true 76250000000000000000000000
(.stop 255 t13083 t12995)
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13090 t13014)
(.left false 468750000000000000000000000
(.right false 364375000000000000000000000
(.stop 159 t13618 t13563)
(.stop 191 t13618 t13564))
(.right false 364375000000000000000000000
(.stop 191 t13619 t13563)
(.stop 255 t13619 t13564))))
(.right true 102812500000000000000000000
(.stop 127 t13091 t13014)
(.stop 255 t13091 t13015)))))))
(.left false 437500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t13080 t12998)
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 127 t13610 t13539)
(.left false 406250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13612 t13547)
(.right false 430625000000000000000000000
(.stop 191 t13612 t13571)
(.stop 255 t13612 t13572)))
(.right true 120078125000000000000000000
(.stop 127 t13613 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13613 t13571)
(.left true 383680725097656250000000000
(.stop 191 t13627 t13572)
(.stop 255 t13628 t13572))))))
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13620 t13539)
(.right false 430625000000000000000000000
(.stop 255 t13620 t13594)
(.left true 424728088378906250000000000
(.stop 255 t13629 t13595)
(.stop 159 t13630 t13595))))
(.right true 102812500000000000000000000
(.stop 127 t13621 t13539)
(.right true 120078125000000000000000000
(.stop 127 t13621 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13621 t13571)
(.left true 424728088378906250000000000
(.stop 255 t13631 t13572)
(.stop 191 t13632 t13572)))))))
(.left true 403902587890625000000000000
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13612 t13540)
(.right true 120078125000000000000000000
(.stop 127 t13612 t13549)
(.left true 383680725097656250000000000
(.right false 496875000000000000000000000
(.stop 191 t13633 t13573)
(.stop 255 t13633 t13574))
(.right false 496875000000000000000000000
(.stop 255 t13634 t13573)
(.stop 359 t13634 t13574)))))
(.right true 102812500000000000000000000
(.stop 127 t13613 t13540)
(.right true 120078125000000000000000000
(.stop 127 t13613 t13549)
(.left true 383680725097656250000000000
(.right false 496875000000000000000000000
(.stop 255 t13627 t13573)
(.stop 255 t13627 t13574))
(.right false 496875000000000000000000000
(.stop 319 t13628 t13573)
(.left false 421875000000000000000000000
(.stop 255 t13635 t13574)
(.stop 255 t13636 t13574)))))))
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13620 t13540)
(.left true 424728088378906250000000000
(.right true 120078125000000000000000000
(.stop 127 t13629 t13549)
(.right false 496875000000000000000000000
(.stop 255 t13629 t13573)
(.stop 319 t13629 t13574)))
(.right true 120078125000000000000000000
(.stop 127 t13630 t13549)
(.right false 496875000000000000000000000
(.stop 191 t13630 t13573)
(.stop 255 t13630 t13574)))))
(.right true 102812500000000000000000000
(.stop 127 t13621 t13540)
(.left true 424728088378906250000000000
(.right true 120078125000000000000000000
(.stop 127 t13631 t13549)
(.right false 496875000000000000000000000
(.stop 255 t13631 t13573)
(.left false 421875000000000000000000000
(.stop 255 t13637 t13574)
(.stop 255 t13638 t13574))))
(.right true 120078125000000000000000000
(.stop 127 t13632 t13549)
(.right false 496875000000000000000000000
(.stop 255 t13632 t13573)
(.left false 421875000000000000000000000
(.stop 255 t13639 t13574)
(.stop 255 t13640 t13574))))))))))
(.right true 76250000000000000000000000
(.stop 255 t13081 t12998)
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13624 t13539)
(.stop 159 t13624 t13018))
(.right true 102812500000000000000000000
(.stop 95 t13625 t13539)
(.left true 468190002441406250000000000
(.stop 255 t13641 t13018)
(.stop 159 t13642 t13018))))
(.left false 406250000000000000000000000
(.stop 127 t13643 t13475)
(.stop 159 t13644 t13475)))
(.left true 490826416015625000000000000
(.left false 406250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13624 t13540)
(.left true 468190002441406250000000000
(.right true 120078125000000000000000000
(.stop 95 t13645 t13549)
(.stop 191 t13645 t13550))
(.stop 159 t13646 t13019)))
(.right true 102812500000000000000000000
(.stop 127 t13625 t13540)
(.left true 468190002441406250000000000
(.right true 120078125000000000000000000
(.stop 127 t13641 t13549)
(.right false 496875000000000000000000000
(.stop 191 t13641 t13573)
(.stop 255 t13641 t13574)))
(.stop 255 t13642 t13019))))
(.left false 406250000000000000000000000
(.stop 127 t13643 t13476)
(.right true 102812500000000000000000000
(.stop 95 t13644 t13540)
(.stop 159 t13644 t13019)))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t13608 t12998)
(.stop 159 t13609 t12998))
(.right false 463750000000000000000000000
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13608 t13539)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13614 t13547)
(.right false 430625000000000000000000000
(.stop 319 t13614 t13571)
(.left true 383680725097656250000000000
(.stop 255 t13647 t13572)
(.stop 255 t13648 t13572))))
(.right true 120078125000000000000000000
(.stop 159 t13615 t13547)
(.right false 430625000000000000000000000
(.stop 359 t13615 t13571)
(.left true 383680725097656250000000000
(.stop 255 t13649 t13572)
(.stop 255 t13650 t13572))))))
(.right true 102812500000000000000000000
(.stop 159 t13609 t13539)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13616 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13616 t13571)
(.left true 424728088378906250000000000
(.stop 255 t13651 t13572)
(.stop 255 t13652 t13572))))
(.right true 120078125000000000000000000
(.stop 159 t13617 t13547)
(.right false 430625000000000000000000000
(.stop 319 t13617 t13571)
(.left true 424728088378906250000000000
(.stop 255 t13653 t13572)
(.stop 255 t13654 t13572)))))))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13608 t13540)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13614 t13549)
(.left true 383680725097656250000000000
(.right false 496875000000000000000000000
(.stop 255 t13647 t13573)
(.stop 255 t13647 t13574))
(.right false 496875000000000000000000000
(.stop 319 t13648 t13573)
(.left false 453125000000000000000000000
(.stop 255 t13655 t13574)
(.stop 255 t13656 t13574)))))
(.right true 120078125000000000000000000
(.stop 159 t13615 t13549)
(.left true 383680725097656250000000000
(.stop 319 t13649 t13550)
(.right false 496875000000000000000000000
(.stop 319 t13650 t13573)
(.stop 319 t13650 t13574))))))
(.right true 102812500000000000000000000
(.stop 191 t13609 t13540)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13616 t13549)
(.left true 424728088378906250000000000
(.right false 496875000000000000000000000
(.stop 319 t13651 t13573)
(.left false 453125000000000000000000000
(.stop 319 t13657 t13574)
(.stop 319 t13658 t13574)))
(.right false 496875000000000000000000000
(.stop 319 t13652 t13573)
(.left false 453125000000000000000000000
(.stop 255 t13659 t13574)
(.stop 319 t13660 t13574)))))
(.right true 120078125000000000000000000
(.stop 191 t13617 t13549)
(.left true 424728088378906250000000000
(.right false 496875000000000000000000000
(.left false 484375000000000000000000000
(.stop 255 t13661 t13573)
(.stop 255 t13662 t13573))
(.left false 484375000000000000000000000
(.stop 319 t13661 t13574)
(.stop 255 t13662 t13574)))
(.right false 496875000000000000000000000
(.stop 359 t13654 t13573)
(.left false 484375000000000000000000000
(.stop 255 t13663 t13574)
(.stop 255 t13664 t13574))))))))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13090 t12998)
(.stop 255 t13091 t12998))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13090 t13539)
(.left false 468750000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13618 t13547)
(.right false 430625000000000000000000000
(.stop 191 t13618 t13571)
(.stop 255 t13618 t13572)))
(.right true 120078125000000000000000000
(.stop 159 t13619 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13619 t13571)
(.stop 255 t13619 t13572)))))
(.left false 468750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13665 t13539)
(.stop 159 t13665 t13018))
(.right true 102812500000000000000000000
(.stop 127 t13666 t13539)
(.stop 191 t13666 t13018))))
(.left true 490826416015625000000000000
(.left false 468750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13618 t13540)
(.left true 468190002441406250000000000
(.right true 120078125000000000000000000
(.stop 127 t13667 t13549)
(.right false 496875000000000000000000000
(.stop 255 t13667 t13573)
(.stop 319 t13667 t13574)))
(.right true 120078125000000000000000000
(.stop 127 t13668 t13549)
(.stop 255 t13668 t13550))))
(.right true 102812500000000000000000000
(.stop 159 t13619 t13540)
(.left true 468190002441406250000000000
(.right true 120078125000000000000000000
(.stop 159 t13669 t13549)
(.right false 496875000000000000000000000
(.stop 255 t13669 t13573)
(.left false 484375000000000000000000000
(.stop 255 t13670 t13574)
(.stop 255 t13671 t13574))))
(.right true 120078125000000000000000000
(.stop 159 t13672 t13549)
(.stop 255 t13672 t13550)))))
(.left false 468750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13665 t13540)
(.stop 191 t13665 t13019))
(.right true 102812500000000000000000000
(.stop 127 t13666 t13540)
(.stop 359 t13666 t13019)))))))))
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t13084 t12991)
(.stop 127 t13084 t12992))
(.stop 95 t13085 t13461))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13086 t12993)
(.stop 191 t13086 t12994))
(.right true 76250000000000000000000000
(.stop 159 t13086 t12995)
(.left true 587408447265625000000000000
(.stop 127 t13092 t12996)
(.stop 95 t13093 t12996))))
(.right false 331250000000000000000000000
(.stop 159 t13087 t12991)
(.left true 693648681640625000000000000
(.stop 127 t13096 t12992)
(.stop 95 t13097 t12992)))))
(.left false 437500000000000000000000000
(.left true 639321289062500000000000000
(.left true 587408447265625000000000000
(.right true 76250000000000000000000000
(.stop 95 t13673 t12998)
(.right false 463750000000000000000000000
(.stop 95 t13673 t13475)
(.stop 127 t13673 t13476)))
(.stop 127 t13674 t12997))
(.stop 127 t13085 t12997))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t13092 t12998)
(.stop 159 t13093 t12998))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13092 t13475)
(.stop 127 t13093 t13475))
(.left true 587408447265625000000000000
(.stop 255 t13092 t13476)
(.stop 127 t13093 t13476))))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 127 t13096 t12998)
(.stop 95 t13096 t12999))
(.stop 95 t13097 t12997))))))))
(.left false 375000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 265000000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t13099 t13483)
(.stop 63 t13100 t13483))
(.left false 312500000000000000000000000
(.stop 63 t13099 t13494)
(.right false 397500000000000000000000000
(.stop 63 t13100 t13461)
(.stop 63 t13100 t12997))))
(.right false 265000000000000000000000000
(.stop 47 t13101 t13483)
(.stop 47 t13101 t13494)))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.left false 437500000000000000000000000
(.left true 871118164062500000000000000
(.stop 63 t13105 t13483)
(.stop 47 t13106 t13483))
(.left true 871118164062500000000000000
(.right false 132500000000000000000000000
(.stop 63 t13103 t13437)
(.stop 63 t13103 t13441))
(.stop 47 t13104 t13483)))
(.stop 47 t13107 t13483))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t13102 t13461)
(.left true 871118164062500000000000000
(.stop 95 t13103 t13461)
(.stop 47 t13104 t13461)))
(.left false 437500000000000000000000000
(.stop 95 t13102 t12997)
(.left true 871118164062500000000000000
(.stop 95 t13103 t12997)
(.stop 47 t13104 t12997))))
(.stop 47 t13107 t13494)))))))
(.left true 2836562500000000000000000000
(.left false 250000000000000000000000000
(.left true 1986640625000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t13108 t13675)
(.stop 47 t13109 t13675))
(.stop 31 t13110 t13675))
(.left true 1986640625000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t13111 t13675)
(.left true 1619628906250000000000000000
(.stop 31 t13676 t13675)
(.stop 23 t13677 t13675)))
(.stop 31 t13113 t13675)))
(.left false 250000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t13114 t13675)
(.stop 15 t13115 t13675))
(.left true 3841015625000000000000000000
(.stop 23 t13116 t13675)
(.stop 15 t13117 t13675)))))
(.left false 750000000000000000000000000
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13118 t13008)
(.left false 625000000000000000000000000
(.stop 127 t13132 t13009)
(.stop 127 t13133 t13009)))
(.right true 76250000000000000000000000
(.stop 95 t13118 t12977)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13132 t13495)
(.stop 127 t13132 t13496))
(.right true 102812500000000000000000000
(.stop 95 t13133 t13495)
(.stop 95 t13133 t13496)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13119 t13008)
(.right true 102812500000000000000000000
(.stop 95 t13119 t13508)
(.stop 127 t13119 t13509)))
(.right true 76250000000000000000000000
(.stop 95 t13119 t12977)
(.right true 102812500000000000000000000
(.stop 127 t13119 t13495)
(.right false 99375000000000000000000000
(.stop 127 t13119 t13511)
(.stop 191 t13119 t13512)))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13120 t13008)
(.stop 127 t13121 t13008))
(.left false 562500000000000000000000000
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13678 t13508)
(.stop 127 t13678 t13509))
(.right true 102812500000000000000000000
(.stop 95 t13122 t13508)
(.stop 127 t13122 t13509)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13679 t13508)
(.stop 127 t13679 t13509))
(.right true 102812500000000000000000000
(.stop 95 t13123 t13508)
(.right false 33125000000000000000000000
(.stop 127 t13123 t13680)
(.stop 127 t13123 t13681))))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13120 t12977)
(.stop 127 t13121 t12977))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13120 t13495)
(.left false 562500000000000000000000000
(.stop 255 t13678 t13496)
(.right false 99375000000000000000000000
(.stop 127 t13679 t13511)
(.stop 127 t13679 t13512))))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13122 t13495)
(.right false 99375000000000000000000000
(.stop 159 t13122 t13511)
(.left true 326636962890625000000000000
(.stop 127 t13682 t13512)
(.stop 127 t13683 t13512))))
(.right true 102812500000000000000000000
(.stop 127 t13123 t13495)
(.right false 99375000000000000000000000
(.left true 326636962890625000000000000
(.stop 127 t13684 t13511)
(.stop 127 t13685 t13511))
(.left true 326636962890625000000000000
(.stop 127 t13684 t13512)
(.stop 159 t13685 t13512)))))))))
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13124 t13008)
(.right true 102812500000000000000000000
(.stop 95 t13124 t13508)
(.stop 127 t13124 t13509)))
(.right true 76250000000000000000000000
(.stop 191 t13125 t13008)
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 95 t13128 t13508)
(.left false 687500000000000000000000000
(.stop 127 t13686 t13509)
(.stop 127 t13687 t13509)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13134 t13508)
(.right false 33125000000000000000000000
(.stop 127 t13134 t13680)
(.stop 159 t13134 t13681)))
(.right true 102812500000000000000000000
(.stop 127 t13135 t13508)
(.right false 33125000000000000000000000
(.stop 127 t13135 t13680)
(.stop 159 t13135 t13681)))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13124 t12977)
(.right true 102812500000000000000000000
(.stop 127 t13124 t13495)
(.right false 99375000000000000000000000
(.stop 127 t13124 t13511)
(.stop 159 t13124 t13512))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12977)
(.stop 127 t13129 t12977))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t13495)
(.left false 687500000000000000000000000
(.stop 127 t13134 t13495)
(.stop 127 t13135 t13495)))
(.left true 291625976562500000000000000
(.left false 687500000000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t13686 t13511)
(.stop 127 t13686 t13512))
(.stop 191 t13687 t13496))
(.left false 687500000000000000000000000
(.right false 99375000000000000000000000
(.left true 326636962890625000000000000
(.stop 127 t13688 t13511)
(.stop 127 t13689 t13511))
(.left true 326636962890625000000000000
(.stop 127 t13688 t13512)
(.stop 159 t13689 t13512)))
(.right false 99375000000000000000000000
(.left true 326636962890625000000000000
(.stop 127 t13690 t13511)
(.stop 127 t13691 t13511))
(.right true 120078125000000000000000000
(.stop 127 t13135 t13692)
(.stop 159 t13135 t13693)))))))))))
(.left true 132265625000000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13118 t12980)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13132 t12987)
(.stop 159 t13132 t12988))
(.right true 102812500000000000000000000
(.stop 95 t13133 t12987)
(.stop 127 t13133 t12988))))
(.right true 76250000000000000000000000
(.stop 127 t13118 t12983)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13132 t12989)
(.stop 191 t13132 t12990))
(.right true 102812500000000000000000000
(.stop 127 t13133 t12989)
(.stop 159 t13133 t12990)))))
(.left false 625000000000000000000000000
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13119 t12980)
(.right true 102812500000000000000000000
(.stop 127 t13119 t12987)
(.right false 165625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t13694 t13513)
(.stop 127 t13695 t13513))
(.left true 175727539062500000000000000
(.stop 127 t13696 t13514)
(.stop 159 t13697 t13514)))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13120 t12980)
(.stop 191 t13121 t12980))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13120 t12987)
(.left false 562500000000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t13678 t13513)
(.stop 159 t13678 t13514))
(.right false 165625000000000000000000000
(.stop 159 t13679 t13513)
(.stop 159 t13679 t13514))))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13122 t12987)
(.right false 165625000000000000000000000
(.left true 326636962890625000000000000
(.stop 127 t13682 t13513)
(.stop 159 t13683 t13513))
(.left true 326636962890625000000000000
(.stop 159 t13682 t13514)
(.stop 191 t13683 t13514))))
(.right true 102812500000000000000000000
(.stop 127 t13123 t12987)
(.right false 165625000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13684 t13513)
(.stop 191 t13685 t13513))
(.left true 326636962890625000000000000
(.stop 159 t13684 t13514)
(.stop 255 t13685 t13514))))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13119 t12983)
(.right true 102812500000000000000000000
(.stop 159 t13119 t12989)
(.left true 175727539062500000000000000
(.stop 159 t13696 t12990)
(.right false 231875000000000000000000000
(.stop 191 t13697 t13503)
(.stop 191 t13697 t13504)))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13120 t12983)
(.left false 562500000000000000000000000
(.stop 127 t13122 t12983)
(.stop 127 t13123 t12983)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t13120 t12989)
(.left false 562500000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t13678 t13503)
(.stop 191 t13678 t13504))
(.right false 231875000000000000000000000
(.stop 191 t13679 t13503)
(.stop 191 t13679 t13504))))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13122 t12989)
(.right false 231875000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13682 t13503)
(.stop 255 t13683 t13503))
(.left true 326636962890625000000000000
(.stop 191 t13682 t13504)
(.left false 531250000000000000000000000
(.stop 191 t13698 t13504)
(.stop 191 t13699 t13504)))))
(.right true 102812500000000000000000000
(.stop 159 t13123 t12989)
(.right false 231875000000000000000000000
(.left true 326636962890625000000000000
(.stop 191 t13684 t13503)
(.right true 120078125000000000000000000
(.stop 127 t13685 t13700)
(.stop 159 t13685 t13701)))
(.left true 326636962890625000000000000
(.stop 191 t13684 t13504)
(.right true 120078125000000000000000000
(.stop 127 t13685 t13702)
(.stop 191 t13685 t13703))))))))))
(.right false 198750000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13124 t12980)
(.right true 102812500000000000000000000
(.stop 127 t13124 t12987)
(.right false 165625000000000000000000000
(.stop 159 t13124 t13513)
(.stop 191 t13124 t13514))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12980)
(.stop 191 t13129 t12980))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12987)
(.left false 687500000000000000000000000
(.stop 159 t13134 t12987)
(.stop 127 t13135 t12987)))
(.left true 291625976562500000000000000
(.right false 165625000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t13686 t13513)
(.stop 127 t13687 t13513))
(.left false 687500000000000000000000000
(.stop 159 t13686 t13514)
(.stop 159 t13687 t13514)))
(.left false 687500000000000000000000000
(.right false 165625000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13688 t13513)
(.stop 191 t13689 t13513))
(.left true 326636962890625000000000000
(.stop 159 t13688 t13514)
(.stop 255 t13689 t13514)))
(.right false 165625000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13135 t13704)
(.stop 159 t13135 t13705))
(.right true 120078125000000000000000000
(.stop 127 t13135 t13706)
(.stop 159 t13135 t13707))))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13124 t12983)
(.right true 102812500000000000000000000
(.stop 127 t13124 t12989)
(.right false 231875000000000000000000000
(.stop 255 t13124 t13503)
(.stop 255 t13124 t13504))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12983)
(.stop 191 t13129 t12983))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t13128 t12989)
(.left false 687500000000000000000000000
(.stop 159 t13134 t12989)
(.stop 159 t13135 t12989)))
(.left true 291625976562500000000000000
(.right false 231875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t13686 t13503)
(.stop 159 t13687 t13503))
(.left false 687500000000000000000000000
(.stop 159 t13686 t13504)
(.stop 159 t13687 t13504)))
(.left false 687500000000000000000000000
(.right false 231875000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13688 t13503)
(.stop 255 t13689 t13503))
(.left true 326636962890625000000000000
(.stop 159 t13688 t13504)
(.stop 255 t13689 t13504)))
(.right false 231875000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13135 t13700)
(.stop 159 t13135 t13701))
(.stop 255 t13135 t13504)))))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13118 t12993)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13132 t13011)
(.stop 191 t13132 t13012))
(.right true 102812500000000000000000000
(.stop 127 t13133 t13011)
(.stop 159 t13133 t13012))))
(.right true 76250000000000000000000000
(.stop 127 t13118 t12995)
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13132 t13014)
(.stop 191 t13132 t13015))
(.right true 102812500000000000000000000
(.stop 127 t13133 t13014)
(.stop 159 t13133 t13015)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13119 t12993)
(.right true 102812500000000000000000000
(.stop 159 t13119 t13011)
(.left true 175727539062500000000000000
(.stop 159 t13696 t13012)
(.left false 562500000000000000000000000
(.stop 159 t13708 t13012)
(.stop 159 t13709 t13012)))))
(.right true 76250000000000000000000000
(.stop 127 t13119 t12995)
(.right true 102812500000000000000000000
(.stop 159 t13119 t13014)
(.left true 175727539062500000000000000
(.stop 159 t13696 t13015)
(.left false 562500000000000000000000000
(.stop 159 t13708 t13015)
(.stop 159 t13709 t13015))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13120 t12993)
(.left false 562500000000000000000000000
(.stop 127 t13122 t12993)
(.stop 127 t13123 t12993)))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t13120 t13011)
(.left false 562500000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t13678 t13559)
(.stop 255 t13678 t13560))
(.right false 298125000000000000000000000
(.stop 191 t13679 t13559)
(.stop 191 t13679 t13560))))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13122 t13011)
(.left true 326636962890625000000000000
(.right false 298125000000000000000000000
(.stop 191 t13682 t13559)
(.stop 255 t13682 t13560))
(.right false 298125000000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t13698 t13559)
(.stop 191 t13699 t13559))
(.left false 531250000000000000000000000
(.stop 255 t13698 t13560)
(.stop 255 t13699 t13560)))))
(.right true 102812500000000000000000000
(.stop 159 t13123 t13011)
(.left true 326636962890625000000000000
(.right false 298125000000000000000000000
(.stop 191 t13684 t13559)
(.stop 191 t13684 t13560))
(.right false 298125000000000000000000000
(.stop 359 t13685 t13559)
(.stop 319 t13685 t13560)))))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13120 t12995)
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13678 t13014)
(.left true 259029541015625000000000000
(.stop 159 t13710 t13015)
(.stop 191 t13711 t13015)))
(.right true 102812500000000000000000000
(.stop 127 t13679 t13014)
(.stop 255 t13679 t13015))))
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t13122 t12995)
(.stop 127 t13123 t12995))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13122 t13014)
(.left true 326636962890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t13682 t13569)
(.stop 255 t13682 t13570))
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13698 t13569)
(.stop 255 t13698 t13570))
(.right true 120078125000000000000000000
(.stop 127 t13699 t13569)
(.stop 255 t13699 t13570)))))
(.right true 102812500000000000000000000
(.stop 159 t13123 t13014)
(.left true 326636962890625000000000000
(.stop 255 t13684 t13015)
(.right true 120078125000000000000000000
(.stop 159 t13685 t13569)
(.stop 255 t13685 t13570)))))))))
(.left true 228847656250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13124 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13124 t13011)
(.left true 175727539062500000000000000
(.stop 159 t13712 t13012)
(.stop 255 t13713 t13012))))
(.right true 76250000000000000000000000
(.stop 127 t13124 t12995)
(.right true 102812500000000000000000000
(.stop 159 t13124 t13014)
(.left true 175727539062500000000000000
(.stop 159 t13712 t13015)
(.stop 191 t13713 t13015)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12993)
(.stop 191 t13129 t12993))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t13128 t13011)
(.left false 687500000000000000000000000
(.stop 255 t13686 t13012)
(.stop 191 t13687 t13012)))
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t13134 t13011)
(.stop 159 t13135 t13011))
(.left false 687500000000000000000000000
(.right false 298125000000000000000000000
(.left true 326636962890625000000000000
(.stop 159 t13688 t13559)
(.stop 191 t13689 t13559))
(.left true 326636962890625000000000000
(.stop 159 t13688 t13560)
(.stop 191 t13689 t13560)))
(.right false 298125000000000000000000000
(.stop 255 t13135 t13559)
(.stop 255 t13135 t13560))))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13128 t12995)
(.stop 255 t13129 t12995))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t13128 t13014)
(.left false 687500000000000000000000000
(.stop 191 t13686 t13015)
(.stop 159 t13687 t13015)))
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t13134 t13014)
(.stop 159 t13135 t13014))
(.left false 687500000000000000000000000
(.left true 326636962890625000000000000
(.stop 191 t13688 t13015)
(.stop 255 t13689 t13015))
(.stop 319 t13135 t13015)))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t13132 t12998)
(.stop 127 t13133 t12998))
(.left false 625000000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13132 t13006)
(.right false 463750000000000000000000000
(.stop 191 t13132 t13018)
(.stop 159 t13132 t13019)))
(.right true 102812500000000000000000000
(.stop 127 t13133 t13006)
(.right false 463750000000000000000000000
(.stop 159 t13133 t13018)
(.stop 159 t13133 t13019)))))
(.left false 625000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13119 t12998)
(.left true 175727539062500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13696 t13006)
(.right false 463750000000000000000000000
(.stop 159 t13696 t13018)
(.stop 159 t13696 t13019)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13697 t13539)
(.stop 255 t13697 t13018))
(.right true 102812500000000000000000000
(.stop 127 t13697 t13540)
(.stop 191 t13697 t13019)))))
(.left true 291625976562500000000000000
(.right true 76250000000000000000000000
(.stop 159 t13120 t12998)
(.left false 562500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13678 t13539)
(.stop 255 t13678 t13018))
(.right true 102812500000000000000000000
(.stop 127 t13678 t13540)
(.stop 255 t13678 t13019)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13679 t13539)
(.stop 191 t13679 t13018))
(.right true 102812500000000000000000000
(.stop 127 t13679 t13540)
(.stop 191 t13679 t13019)))))
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t13122 t12998)
(.stop 191 t13123 t12998))
(.left false 562500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13122 t13539)
(.left true 326636962890625000000000000
(.stop 319 t13682 t13018)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13698 t13547)
(.stop 255 t13698 t13548))
(.stop 319 t13699 t13018))))
(.right true 102812500000000000000000000
(.stop 191 t13122 t13540)
(.left true 326636962890625000000000000
(.stop 255 t13682 t13019)
(.left false 531250000000000000000000000
(.stop 359 t13698 t13019)
(.stop 255 t13699 t13019)))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13123 t13539)
(.left true 326636962890625000000000000
(.stop 191 t13684 t13018)
(.right true 120078125000000000000000000
(.stop 159 t13685 t13547)
(.stop 255 t13685 t13548))))
(.right true 102812500000000000000000000
(.stop 191 t13123 t13540)
(.left true 326636962890625000000000000
(.stop 191 t13684 t13019)
(.stop 319 t13685 t13019))))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13124 t12998)
(.right true 102812500000000000000000000
(.stop 159 t13124 t13006)
(.right false 463750000000000000000000000
(.stop 255 t13124 t13018)
(.stop 255 t13124 t13019))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t13128 t12998)
(.left false 687500000000000000000000000
(.stop 159 t13134 t12998)
(.stop 159 t13135 t12998)))
(.left true 291625976562500000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13128 t13539)
(.stop 319 t13128 t13018))
(.right true 102812500000000000000000000
(.stop 159 t13128 t13540)
(.stop 255 t13128 t13019)))
(.right false 463750000000000000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13134 t13539)
(.left true 326636962890625000000000000
(.stop 159 t13688 t13018)
(.stop 255 t13689 t13018)))
(.right true 102812500000000000000000000
(.stop 159 t13135 t13539)
(.stop 255 t13135 t13018)))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13134 t13540)
(.left true 326636962890625000000000000
(.stop 159 t13688 t13019)
(.stop 191 t13689 t13019)))
(.right true 102812500000000000000000000
(.stop 159 t13135 t13540)
(.stop 191 t13135 t13019)))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 625000000000000000000000000
(.left true 537910156250000000000000000
(.right false 132500000000000000000000000
(.right false 66250000000000000000000000
(.left false 562500000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13136 t13008)
(.right true 102812500000000000000000000
(.stop 95 t13136 t13508)
(.stop 127 t13136 t13509)))
(.right true 76250000000000000000000000
(.stop 127 t13138 t13008)
(.right true 102812500000000000000000000
(.stop 95 t13138 t13508)
(.stop 95 t13138 t13509))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.stop 127 t13137 t13008)
(.right true 102812500000000000000000000
(.stop 127 t13137 t13508)
(.left true 403902587890625000000000000
(.stop 127 t13170 t13509)
(.stop 127 t13171 t13509))))
(.right true 76250000000000000000000000
(.stop 191 t13139 t13008)
(.right true 102812500000000000000000000
(.stop 127 t13139 t13508)
(.left true 490826416015625000000000000
(.stop 127 t13140 t13509)
(.stop 95 t13141 t13509))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t13136 t12977)
(.stop 127 t13137 t12977))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13136 t13495)
(.right false 99375000000000000000000000
(.stop 127 t13136 t13511)
(.left true 403902587890625000000000000
(.stop 127 t13714 t13512)
(.stop 127 t13715 t13512))))
(.right true 102812500000000000000000000
(.stop 159 t13137 t13495)
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t13170 t13511)
(.stop 127 t13171 t13511))
(.left true 403902587890625000000000000
(.stop 159 t13170 t13512)
(.stop 159 t13171 t13512))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 159 t13138 t12977)
(.right true 102812500000000000000000000
(.stop 127 t13138 t13495)
(.left true 490826416015625000000000000
(.stop 127 t13142 t13496)
(.stop 95 t13143 t13496))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13140 t12977)
(.stop 159 t13141 t12977))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13140 t13495)
(.stop 127 t13141 t13495))
(.left true 490826416015625000000000000
(.right false 99375000000000000000000000
(.stop 127 t13140 t13511)
(.stop 127 t13140 t13512))
(.stop 127 t13141 t13496)))))))
(.right false 198750000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t13136 t12980)
(.stop 159 t13137 t12980))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t13136 t12987)
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13714 t13513)
(.stop 159 t13715 t13513))
(.left true 403902587890625000000000000
(.stop 319 t13714 t13514)
(.stop 255 t13715 t13514))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t13137 t13716)
(.stop 159 t13137 t13717))
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.left false 593750000000000000000000000
(.stop 159 t13718 t13513)
(.stop 159 t13719 t13513))
(.stop 255 t13171 t13513))
(.left true 403902587890625000000000000
(.left false 593750000000000000000000000
(.stop 159 t13718 t13514)
(.stop 159 t13719 t13514))
(.left false 593750000000000000000000000
(.stop 159 t13720 t13514)
(.stop 159 t13721 t13514)))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13142 t12980)
(.stop 127 t13143 t12980))
(.right true 102812500000000000000000000
(.stop 159 t13138 t12987)
(.left true 490826416015625000000000000
(.right false 165625000000000000000000000
(.stop 127 t13142 t13513)
(.stop 127 t13142 t13514))
(.stop 127 t13143 t12988))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13140 t12980)
(.stop 255 t13141 t12980))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13140 t12987)
(.stop 159 t13141 t12987))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13140 t13513)
(.stop 127 t13141 t13513))
(.left true 490826416015625000000000000
(.stop 191 t13140 t13514)
(.stop 127 t13141 t13514)))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t13136 t12983)
(.stop 191 t13137 t12983))
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t13714 t12989)
(.stop 127 t13715 t12989))
(.left true 403902587890625000000000000
(.right false 231875000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t13722 t13503)
(.stop 159 t13723 t13503))
(.left false 531250000000000000000000000
(.stop 191 t13722 t13504)
(.stop 191 t13723 t13504)))
(.right false 231875000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t13724 t13503)
(.stop 159 t13725 t13503))
(.left false 531250000000000000000000000
(.stop 159 t13724 t13504)
(.stop 191 t13725 t13504)))))
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13170 t12989)
(.stop 159 t13171 t12989))
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.left false 593750000000000000000000000
(.stop 191 t13718 t13503)
(.stop 191 t13719 t13503))
(.left false 593750000000000000000000000
(.stop 159 t13720 t13503)
(.stop 159 t13721 t13503)))
(.left true 403902587890625000000000000
(.left false 593750000000000000000000000
(.stop 255 t13718 t13504)
(.stop 255 t13719 t13504))
(.left false 593750000000000000000000000
(.stop 191 t13720 t13504)
(.stop 191 t13721 t13504)))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13142 t12983)
(.stop 159 t13143 t12983))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13142 t12989)
(.stop 127 t13143 t12989))
(.left true 490826416015625000000000000
(.left false 531250000000000000000000000
(.stop 159 t13726 t12990)
(.right false 231875000000000000000000000
(.stop 127 t13727 t13503)
(.stop 159 t13727 t13504)))
(.stop 159 t13143 t12990))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13140 t12983)
(.stop 255 t13141 t12983))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13140 t12989)
(.stop 191 t13141 t12989))
(.left true 490826416015625000000000000
(.right false 231875000000000000000000000
(.stop 255 t13140 t13503)
(.left false 593750000000000000000000000
(.stop 159 t13728 t13504)
(.stop 159 t13729 t13504)))
(.left false 593750000000000000000000000
(.stop 127 t13166 t12990)
(.stop 159 t13167 t12990)))))))))
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13730 t13008)
(.stop 95 t13730 t13009))
(.right true 76250000000000000000000000
(.stop 127 t13730 t12977)
(.stop 159 t13730 t12978)))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13150 t13008)
(.stop 95 t13150 t13009))
(.right true 76250000000000000000000000
(.stop 127 t13150 t12977)
(.stop 95 t13150 t12978))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13154 t13008)
(.stop 127 t13155 t13008))
(.left true 587408447265625000000000000
(.stop 127 t13154 t13009)
(.stop 95 t13155 t13009)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 127 t13158 t12977)
(.stop 127 t13159 t12977))
(.stop 191 t13155 t12977))
(.right true 102812500000000000000000000
(.stop 159 t13153 t13495)
(.stop 95 t13153 t13496))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13156 t13008)
(.stop 95 t13157 t13008))
(.stop 95 t13731 t13009))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13156 t12977)
(.stop 95 t13157 t12977))
(.stop 127 t13731 t12978)))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 359 t13730 t12980)
(.right true 102812500000000000000000000
(.stop 127 t13730 t12987)
(.stop 95 t13730 t12988)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13146 t12983)
(.stop 159 t13147 t12983))
(.left true 587408447265625000000000000
(.stop 255 t13146 t12985)
(.stop 127 t13147 t12985))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13150 t12980)
(.stop 95 t13150 t12981))
(.right true 76250000000000000000000000
(.stop 255 t13150 t12983)
(.stop 95 t13150 t12985))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 127 t13158 t12980)
(.stop 191 t13159 t12980))
(.left false 593750000000000000000000000
(.stop 127 t13160 t12980)
(.stop 159 t13161 t12980)))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13154 t12987)
(.stop 127 t13155 t12987))
(.stop 159 t13153 t12988)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 319 t13156 t12980)
(.stop 127 t13157 t12980))
(.left true 693648681640625000000000000
(.stop 127 t13156 t12981)
(.stop 95 t13157 t12981))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 159 t13158 t12983)
(.stop 191 t13159 t12983))
(.left false 593750000000000000000000000
(.stop 159 t13160 t12983)
(.stop 191 t13161 t12983)))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13154 t12989)
(.stop 159 t13155 t12989))
(.left true 587408447265625000000000000
(.stop 127 t13154 t12990)
(.stop 95 t13155 t12990))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 127 t13162 t12983)
(.stop 159 t13163 t12983))
(.stop 127 t13157 t12983))
(.left true 693648681640625000000000000
(.stop 127 t13156 t12985)
(.stop 95 t13157 t12985))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 127 t13188 t13008)
(.stop 127 t13189 t13008))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13191 t13008)
(.stop 127 t13192 t13008))
(.left true 490826416015625000000000000
(.stop 127 t13193 t13008)
(.stop 159 t13194 t13008))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13188 t13508)
(.left true 403902587890625000000000000
(.right false 33125000000000000000000000
(.stop 127 t13241 t13680)
(.stop 127 t13241 t13681))
(.right false 33125000000000000000000000
(.stop 127 t13242 t13680)
(.stop 127 t13242 t13681))))
(.right true 102812500000000000000000000
(.stop 127 t13189 t13508)
(.right false 33125000000000000000000000
(.stop 159 t13189 t13680)
(.left true 403902587890625000000000000
(.stop 127 t13243 t13681)
(.stop 127 t13244 t13681)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13190 t13508)
(.left true 490826416015625000000000000
(.stop 127 t13191 t13509)
(.stop 95 t13192 t13509)))
(.right true 102812500000000000000000000
(.stop 159 t13732 t13508)
(.left true 490826416015625000000000000
(.right false 33125000000000000000000000
(.stop 127 t13193 t13680)
(.stop 127 t13193 t13681))
(.stop 127 t13194 t13509))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 159 t13188 t12977)
(.stop 159 t13189 t12977))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13191 t12977)
(.stop 191 t13192 t12977))
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13193 t13733)
(.stop 159 t13194 t13733))
(.left true 490826416015625000000000000
(.stop 127 t13193 t13734)
(.stop 159 t13194 t13734)))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13188 t13495)
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13241 t13511)
(.stop 159 t13242 t13511))
(.left true 403902587890625000000000000
(.stop 255 t13241 t13512)
(.stop 191 t13242 t13512))))
(.right true 102812500000000000000000000
(.stop 255 t13189 t13495)
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13243 t13511)
(.stop 159 t13244 t13511))
(.left true 403902587890625000000000000
(.stop 255 t13243 t13512)
(.stop 191 t13244 t13512)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13191 t13495)
(.stop 127 t13192 t13495))
(.left true 490826416015625000000000000
(.right false 99375000000000000000000000
(.stop 127 t13191 t13511)
(.stop 159 t13191 t13512))
(.stop 127 t13192 t13496)))
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13732 t13735)
(.stop 159 t13732 t13736))
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13193 t13511)
(.stop 127 t13194 t13511))
(.left true 490826416015625000000000000
(.stop 159 t13193 t13512)
(.stop 127 t13194 t13512))))))))
(.left true 639321289062500000000000000
(.right false 66250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 127 t13201 t13008)
(.stop 127 t13202 t13008))
(.left false 656250000000000000000000000
(.stop 127 t13203 t13008)
(.stop 127 t13204 t13008)))
(.right true 102812500000000000000000000
(.stop 127 t13737 t13508)
(.stop 95 t13737 t13509)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 159 t13208 t13008)
(.stop 159 t13211 t13008))
(.left false 718750000000000000000000000
(.stop 159 t13206 t13008)
(.stop 159 t13207 t13008)))
(.right true 102812500000000000000000000
(.stop 159 t13738 t13508)
(.stop 127 t13738 t13509))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 159 t13201 t12977)
(.right false 99375000000000000000000000
(.stop 127 t13202 t13733)
(.stop 159 t13202 t13734)))
(.left false 656250000000000000000000000
(.stop 159 t13203 t12977)
(.stop 255 t13204 t12977)))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13199 t13495)
(.stop 127 t13200 t13495))
(.stop 127 t13737 t13496)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 99375000000000000000000000
(.stop 255 t13205 t13733)
(.left false 718750000000000000000000000
(.stop 159 t13208 t13734)
(.stop 159 t13211 t13734)))
(.left false 718750000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13206 t13733)
(.stop 159 t13206 t13734))
(.right false 99375000000000000000000000
(.stop 159 t13207 t13733)
(.stop 191 t13207 t13734))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13205 t13495)
(.stop 159 t13739 t13495))
(.stop 319 t13738 t13496)))))
(.left false 687500000000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 127 t13213 t13008)
(.stop 127 t13214 t13008))
(.stop 127 t13215 t13008))
(.left true 693648681640625000000000000
(.stop 95 t13212 t13009)
(.stop 95 t13215 t13009)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 127 t13213 t12977)
(.stop 159 t13214 t12977))
(.stop 159 t13215 t12977))
(.left true 693648681640625000000000000
(.stop 159 t13212 t12978)
(.stop 95 t13215 t12978))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.stop 159 t13216 t13008)
(.stop 159 t13217 t13008))
(.stop 191 t13218 t13008))
(.left true 693648681640625000000000000
(.stop 159 t13740 t13009)
(.stop 95 t13218 t13009)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13216 t13733)
(.stop 159 t13216 t13734))
(.right false 99375000000000000000000000
(.stop 159 t13217 t13733)
(.stop 159 t13217 t13734)))
(.left false 718750000000000000000000000
(.stop 127 t13219 t12977)
(.stop 159 t13220 t12977)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13740 t13495)
(.stop 95 t13218 t13495))
(.stop 95 t13741 t13496)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 255 t13188 t12980)
(.stop 255 t13189 t12980))
(.left false 687500000000000000000000000
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13191 t13742)
(.stop 159 t13192 t13742))
(.left true 490826416015625000000000000
(.stop 159 t13191 t13743)
(.stop 191 t13192 t13743)))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13193 t13742)
(.stop 191 t13194 t13742))
(.left true 490826416015625000000000000
(.stop 159 t13193 t13743)
(.stop 191 t13194 t13743)))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13188 t13716)
(.stop 159 t13188 t13717))
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t13241 t13704)
(.stop 159 t13241 t13705))
(.left false 656250000000000000000000000
(.stop 159 t13744 t13513)
(.stop 159 t13745 t13513)))
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t13241 t13706)
(.stop 159 t13241 t13707))
(.left false 656250000000000000000000000
(.stop 159 t13744 t13514)
(.stop 159 t13745 t13514)))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13189 t13716)
(.stop 159 t13189 t13717))
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t13243 t13704)
(.stop 159 t13243 t13705))
(.left false 718750000000000000000000000
(.stop 159 t13746 t13513)
(.stop 159 t13747 t13513)))
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t13243 t13706)
(.stop 159 t13243 t13707))
(.stop 319 t13244 t13514)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t13190 t13716)
(.stop 255 t13190 t13717))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13191 t13513)
(.stop 127 t13192 t13513))
(.left true 490826416015625000000000000
(.stop 255 t13191 t13514)
(.stop 127 t13192 t13514))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 255 t13732 t13716)
(.left true 490826416015625000000000000
(.stop 159 t13193 t13717)
(.stop 159 t13194 t13717)))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13193 t13513)
(.stop 127 t13194 t13513))
(.left true 490826416015625000000000000
(.stop 255 t13193 t13514)
(.stop 159 t13194 t13514)))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.stop 255 t13188 t12983)
(.stop 191 t13189 t12983))
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13191 t12983)
(.left false 656250000000000000000000000
(.stop 191 t13237 t12983)
(.stop 191 t13238 t12983)))
(.left true 490826416015625000000000000
(.stop 191 t13193 t12983)
(.left false 718750000000000000000000000
(.stop 255 t13197 t12983)
(.stop 255 t13198 t12983)))))
(.left true 446157226562500000000000000
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t13188 t13748)
(.stop 191 t13188 t13749))
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t13241 t13700)
(.stop 191 t13241 t13701))
(.left false 656250000000000000000000000
(.stop 191 t13744 t13503)
(.stop 159 t13745 t13503)))
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 127 t13241 t13702)
(.stop 191 t13241 t13703))
(.left false 656250000000000000000000000
(.stop 191 t13744 t13504)
(.stop 191 t13745 t13504)))))
(.right true 102812500000000000000000000
(.right false 231875000000000000000000000
(.stop 159 t13189 t13748)
(.stop 191 t13189 t13749))
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.stop 255 t13243 t13503)
(.stop 255 t13244 t13503))
(.left true 403902587890625000000000000
(.stop 255 t13243 t13504)
(.stop 255 t13244 t13504)))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13191 t12989)
(.stop 255 t13192 t12989))
(.left true 490826416015625000000000000
(.right false 231875000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13245 t13503)
(.stop 159 t13246 t13503))
(.left false 656250000000000000000000000
(.stop 159 t13245 t13504)
(.stop 159 t13246 t13504)))
(.right false 231875000000000000000000000
(.stop 159 t13192 t13503)
(.stop 159 t13192 t13504))))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13193 t12989)
(.right false 231875000000000000000000000
(.stop 159 t13194 t13748)
(.stop 191 t13194 t13749)))
(.right false 231875000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13193 t13503)
(.stop 159 t13194 t13503))
(.left true 490826416015625000000000000
(.stop 255 t13193 t13504)
(.stop 159 t13194 t13504))))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 165625000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t13201 t13742)
(.stop 159 t13202 t13742))
(.left false 656250000000000000000000000
(.stop 159 t13201 t13743)
(.stop 191 t13202 t13743)))
(.left false 656250000000000000000000000
(.stop 255 t13203 t12980)
(.right false 165625000000000000000000000
(.stop 159 t13204 t13742)
(.stop 191 t13204 t13743))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.right false 165625000000000000000000000
(.stop 127 t13199 t13716)
(.stop 159 t13199 t13717))
(.stop 191 t13200 t12987))
(.left true 587408447265625000000000000
(.stop 127 t13199 t12988)
(.stop 95 t13200 t12988))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 165625000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t13208 t13742)
(.stop 191 t13211 t13742))
(.left false 718750000000000000000000000
(.stop 191 t13208 t13743)
(.stop 255 t13211 t13743)))
(.right false 165625000000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t13206 t13742)
(.stop 191 t13207 t13742))
(.left false 718750000000000000000000000
(.stop 255 t13206 t13743)
(.stop 255 t13207 t13743))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.right false 165625000000000000000000000
(.stop 159 t13205 t13716)
(.stop 159 t13205 t13717))
(.right false 165625000000000000000000000
(.stop 127 t13739 t13716)
(.stop 159 t13739 t13717)))
(.right false 165625000000000000000000000
(.stop 127 t13738 t13513)
(.stop 159 t13738 t13514)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 159 t13213 t12980)
(.right false 165625000000000000000000000
(.stop 159 t13214 t13742)
(.stop 159 t13214 t13743)))
(.left false 656250000000000000000000000
(.stop 127 t13231 t12980)
(.stop 127 t13232 t12980)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13212 t12987)
(.stop 95 t13215 t12987))
(.stop 95 t13750 t12988)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t13216 t13742)
(.stop 191 t13216 t13743))
(.right false 165625000000000000000000000
(.stop 191 t13217 t13742)
(.stop 191 t13217 t13743)))
(.left false 718750000000000000000000000
(.stop 159 t13219 t12980)
(.stop 191 t13220 t12980)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t13740 t12987)
(.stop 95 t13218 t12987))
(.stop 95 t13741 t12988)))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t13201 t13751)
(.stop 191 t13201 t13752))
(.right false 231875000000000000000000000
(.stop 191 t13202 t13751)
(.stop 255 t13202 t13752)))
(.left false 656250000000000000000000000
(.stop 255 t13203 t12983)
(.right false 231875000000000000000000000
(.stop 191 t13204 t13751)
(.stop 255 t13204 t13752))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 159 t13201 t12989)
(.stop 159 t13202 t12989))
(.stop 255 t13200 t12989))
(.left true 587408447265625000000000000
(.stop 159 t13199 t12990)
(.stop 127 t13200 t12990))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13208 t13751)
(.stop 255 t13208 t13752))
(.right false 231875000000000000000000000
(.stop 255 t13211 t13751)
(.stop 255 t13211 t13752)))
(.left false 718750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13206 t13751)
(.stop 255 t13206 t13752))
(.right false 231875000000000000000000000
(.stop 255 t13207 t13751)
(.stop 319 t13207 t13752))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 191 t13208 t12989)
(.stop 191 t13211 t12989))
(.left false 718750000000000000000000000
(.stop 159 t13206 t12989)
(.stop 159 t13207 t12989)))
(.left true 587408447265625000000000000
(.stop 159 t13205 t12990)
(.stop 127 t13739 t12990)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 191 t13213 t12983)
(.right false 231875000000000000000000000
(.stop 191 t13214 t13751)
(.stop 191 t13214 t13752)))
(.left false 656250000000000000000000000
(.stop 127 t13231 t12983)
(.stop 159 t13232 t12983)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13212 t12989)
(.stop 95 t13212 t12990))
(.stop 127 t13215 t12985)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13216 t13751)
(.stop 255 t13216 t13752))
(.right false 231875000000000000000000000
(.stop 255 t13217 t13751)
(.stop 255 t13217 t13752)))
(.left false 718750000000000000000000000
(.stop 191 t13219 t12983)
(.stop 191 t13220 t12983)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t13740 t12989)
(.stop 127 t13218 t12989))
(.stop 127 t13741 t12990)))))))))
(.left false 625000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right false 331250000000000000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t13136 t12993)
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13714 t13011)
(.stop 159 t13715 t13011))
(.left true 403902587890625000000000000
(.right false 298125000000000000000000000
(.left false 531250000000000000000000000
(.stop 255 t13722 t13559)
(.stop 255 t13723 t13559))
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 127 t13722 t13753)
(.stop 191 t13722 t13754))
(.stop 359 t13723 t13560)))
(.left false 531250000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t13724 t13559)
(.stop 255 t13724 t13560))
(.right false 298125000000000000000000000
(.stop 191 t13725 t13559)
(.stop 255 t13725 t13560))))))
(.right true 76250000000000000000000000
(.stop 255 t13137 t12993)
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13170 t13011)
(.stop 191 t13171 t13011))
(.left true 403902587890625000000000000
(.right false 298125000000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t13718 t13559)
(.stop 255 t13719 t13559))
(.left false 593750000000000000000000000
(.stop 255 t13718 t13560)
(.stop 255 t13719 t13560)))
(.right false 298125000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t13720 t13559)
(.stop 191 t13721 t13559))
(.left false 593750000000000000000000000
(.stop 255 t13720 t13560)
(.stop 255 t13721 t13560)))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t13136 t12995)
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13714 t13014)
(.stop 191 t13715 t13014))
(.left true 403902587890625000000000000
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13722 t13569)
(.right false 364375000000000000000000000
(.stop 255 t13722 t13626)
(.stop 255 t13722 t13623)))
(.right true 120078125000000000000000000
(.stop 159 t13723 t13569)
(.right false 364375000000000000000000000
(.stop 191 t13723 t13626)
(.stop 255 t13723 t13623))))
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13724 t13569)
(.right false 364375000000000000000000000
(.stop 191 t13724 t13626)
(.stop 255 t13724 t13623)))
(.right true 120078125000000000000000000
(.stop 159 t13725 t13569)
(.right false 364375000000000000000000000
(.stop 191 t13725 t13626)
(.stop 255 t13725 t13623)))))))
(.right true 76250000000000000000000000
(.stop 255 t13137 t12995)
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13170 t13014)
(.stop 255 t13171 t13014))
(.left true 403902587890625000000000000
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13718 t13569)
(.stop 319 t13718 t13570))
(.right true 120078125000000000000000000
(.stop 159 t13719 t13569)
(.stop 255 t13719 t13570)))
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13720 t13569)
(.stop 359 t13720 t13570))
(.right true 120078125000000000000000000
(.stop 159 t13721 t13569)
(.stop 255 t13721 t13570))))))))
(.left false 562500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13142 t12993)
(.stop 191 t13143 t12993))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13142 t13011)
(.stop 159 t13143 t13011))
(.left true 490826416015625000000000000
(.left false 531250000000000000000000000
(.right false 298125000000000000000000000
(.stop 159 t13726 t13559)
(.stop 159 t13726 t13560))
(.right false 298125000000000000000000000
(.stop 159 t13727 t13559)
(.stop 191 t13727 t13560)))
(.left false 531250000000000000000000000
(.stop 127 t13172 t13012)
(.stop 159 t13173 t13012)))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13142 t12995)
(.stop 191 t13143 t12995))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 191 t13142 t13014)
(.left false 531250000000000000000000000
(.right false 364375000000000000000000000
(.stop 255 t13726 t13563)
(.stop 319 t13726 t13564))
(.right true 120078125000000000000000000
(.stop 159 t13727 t13569)
(.right false 364375000000000000000000000
(.stop 191 t13727 t13626)
(.stop 191 t13727 t13623)))))
(.right true 102812500000000000000000000
(.stop 191 t13143 t13014)
(.left false 531250000000000000000000000
(.stop 159 t13172 t13015)
(.stop 191 t13173 t13015))))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13140 t12993)
(.stop 319 t13141 t12993))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13140 t13011)
(.stop 255 t13141 t13011))
(.left true 490826416015625000000000000
(.left false 593750000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t13728 t13559)
(.stop 255 t13728 t13560))
(.right false 298125000000000000000000000
(.stop 191 t13729 t13559)
(.stop 191 t13729 t13560)))
(.left false 593750000000000000000000000
(.stop 159 t13166 t13012)
(.stop 191 t13167 t13012)))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13140 t12995)
(.stop 319 t13141 t12995))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13140 t13014)
(.stop 255 t13141 t13014))
(.left true 490826416015625000000000000
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13728 t13569)
(.stop 255 t13728 t13570))
(.right true 120078125000000000000000000
(.stop 159 t13729 t13569)
(.stop 255 t13729 t13570)))
(.left false 593750000000000000000000000
(.stop 255 t13166 t13015)
(.stop 255 t13167 t13015))))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t13146 t12993)
(.stop 159 t13147 t12993))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 127 t13146 t13011)
(.stop 127 t13146 t13012))
(.stop 159 t13147 t12994)))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13146 t12995)
(.stop 191 t13147 t12995))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13146 t13014)
(.stop 159 t13146 t13015))
(.stop 191 t13147 t12996))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13151 t12993)
(.stop 95 t13152 t12993))
(.stop 127 t13150 t12994))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.stop 159 t13151 t12995)
(.stop 127 t13151 t12996))
(.stop 127 t13152 t12992))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 191 t13158 t12993)
(.stop 255 t13159 t12993))
(.left false 593750000000000000000000000
(.stop 159 t13160 t12993)
(.stop 191 t13161 t12993)))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 191 t13154 t13011)
(.stop 159 t13154 t13012))
(.right true 102812500000000000000000000
(.stop 191 t13155 t13011)
(.stop 127 t13155 t13012))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.stop 191 t13158 t12995)
(.stop 319 t13159 t12995))
(.left false 593750000000000000000000000
(.stop 191 t13160 t12995)
(.stop 255 t13161 t12995)))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13154 t13014)
(.stop 191 t13154 t13015))
(.right true 102812500000000000000000000
(.stop 191 t13155 t13014)
(.stop 127 t13155 t13015)))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 127 t13162 t12993)
(.stop 159 t13163 t12993))
(.stop 159 t13157 t12993))
(.left true 693648681640625000000000000
(.stop 159 t13156 t12994)
(.stop 95 t13157 t12994)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.stop 159 t13162 t12995)
(.stop 191 t13163 t12995))
(.stop 159 t13157 t12995))
(.left true 693648681640625000000000000
(.stop 191 t13156 t12996)
(.stop 95 t13157 t12996)))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13714 t12998)
(.stop 191 t13715 t12998))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13714 t13539)
(.stop 191 t13715 t13539))
(.left true 403902587890625000000000000
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13722 t13547)
(.right false 430625000000000000000000000
(.stop 319 t13722 t13571)
(.stop 319 t13722 t13572)))
(.right true 120078125000000000000000000
(.stop 159 t13723 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13723 t13571)
(.stop 255 t13723 t13572))))
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13724 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13724 t13571)
(.left true 424728088378906250000000000
(.stop 255 t13755 t13572)
(.stop 255 t13756 t13572))))
(.right true 120078125000000000000000000
(.stop 191 t13725 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13725 t13571)
(.stop 319 t13725 t13572))))))
(.left true 403902587890625000000000000
(.right true 102812500000000000000000000
(.stop 191 t13714 t13540)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13722 t13549)
(.left true 383680725097656250000000000
(.stop 255 t13757 t13550)
(.stop 319 t13758 t13550)))
(.right true 120078125000000000000000000
(.stop 159 t13723 t13549)
(.stop 359 t13723 t13550))))
(.right true 102812500000000000000000000
(.stop 255 t13715 t13540)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13724 t13549)
(.left true 424728088378906250000000000
(.right false 496875000000000000000000000
(.stop 319 t13755 t13573)
(.stop 319 t13755 t13574))
(.right false 496875000000000000000000000
(.stop 319 t13756 t13573)
(.stop 359 t13756 t13574))))
(.right true 120078125000000000000000000
(.stop 191 t13725 t13549)
(.left true 424728088378906250000000000
(.stop 319 t13759 t13550)
(.right false 496875000000000000000000000
(.stop 255 t13760 t13573)
(.stop 255 t13760 t13574)))))))))
(.right true 76250000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13170 t12998)
(.stop 255 t13171 t12998))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13170 t13539)
(.stop 255 t13171 t13539))
(.left true 403902587890625000000000000
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13718 t13547)
(.stop 319 t13718 t13548))
(.stop 359 t13719 t13018))
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13720 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13720 t13571)
(.stop 255 t13720 t13572)))
(.right true 120078125000000000000000000
(.stop 191 t13721 t13547)
(.stop 319 t13721 t13548)))))
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 191 t13170 t13540)
(.stop 255 t13171 t13540))
(.left true 403902587890625000000000000
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13718 t13549)
(.stop 255 t13718 t13550))
(.stop 319 t13719 t13019))
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13720 t13549)
(.left true 424728088378906250000000000
(.stop 255 t13761 t13550)
(.stop 255 t13762 t13550)))
(.right true 120078125000000000000000000
(.stop 191 t13721 t13549)
(.stop 319 t13721 t13550))))))))
(.left false 562500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.right false 463750000000000000000000000
(.stop 191 t13142 t13477)
(.stop 191 t13142 t13478))
(.left false 531250000000000000000000000
(.stop 191 t13172 t12998)
(.stop 255 t13173 t12998)))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13142 t13539)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13726 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13726 t13571)
(.stop 319 t13726 t13572)))
(.right true 120078125000000000000000000
(.stop 191 t13727 t13547)
(.right false 430625000000000000000000000
(.stop 255 t13727 t13571)
(.stop 319 t13727 t13572)))))
(.right true 102812500000000000000000000
(.stop 191 t13143 t13539)
(.left false 531250000000000000000000000
(.stop 255 t13172 t13018)
(.stop 255 t13173 t13018))))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13142 t13540)
(.left false 531250000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13726 t13549)
(.left true 468190002441406250000000000
(.right false 496875000000000000000000000
(.stop 255 t13763 t13573)
(.stop 319 t13763 t13574))
(.stop 359 t13764 t13550)))
(.right true 120078125000000000000000000
(.stop 191 t13727 t13549)
(.left true 468190002441406250000000000
(.stop 359 t13765 t13550)
(.stop 319 t13766 t13550)))))
(.left false 531250000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13172 t13540)
(.left true 514066467285156250000000000
(.stop 255 t13767 t13019)
(.stop 159 t13768 t13019)))
(.right true 102812500000000000000000000
(.stop 159 t13173 t13540)
(.left true 514066467285156250000000000
(.stop 255 t13769 t13019)
(.stop 191 t13770 t13019)))))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.right false 463750000000000000000000000
(.stop 255 t13140 t13477)
(.stop 255 t13140 t13478))
(.right false 463750000000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t13166 t13477)
(.stop 191 t13167 t13477))
(.left false 593750000000000000000000000
(.stop 191 t13166 t13478)
(.stop 255 t13167 t13478))))
(.right false 463750000000000000000000000
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 319 t13140 t13539)
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13728 t13547)
(.stop 319 t13728 t13548))
(.right true 120078125000000000000000000
(.stop 191 t13729 t13547)
(.stop 255 t13729 t13548))))
(.right true 102812500000000000000000000
(.stop 319 t13141 t13539)
(.left false 593750000000000000000000000
(.stop 319 t13166 t13018)
(.stop 255 t13167 t13018))))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t13728 t13540)
(.stop 255 t13729 t13540))
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 255 t13728 t13549)
(.stop 319 t13728 t13550))
(.right true 120078125000000000000000000
(.stop 255 t13729 t13549)
(.stop 255 t13729 t13550))))
(.right true 102812500000000000000000000
(.stop 359 t13141 t13540)
(.left false 593750000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13166 t13549)
(.stop 255 t13166 t13550))
(.stop 319 t13167 t13019))))))))
(.left false 562500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 191 t13148 t12998)
(.right false 463750000000000000000000000
(.stop 159 t13149 t13477)
(.stop 191 t13149 t13478)))
(.left false 531250000000000000000000000
(.stop 159 t13178 t12998)
(.stop 255 t13179 t12998)))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t13148 t13475)
(.stop 191 t13149 t13475))
(.left false 531250000000000000000000000
(.stop 127 t13178 t13475)
(.stop 159 t13179 t13475)))
(.left true 587408447265625000000000000
(.left false 531250000000000000000000000
(.stop 159 t13148 t13476)
(.stop 191 t13149 t13476))
(.left false 531250000000000000000000000
(.stop 127 t13178 t13476)
(.stop 159 t13179 t13476)))))
(.left true 693648681640625000000000000
(.right true 76250000000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t13180 t12998)
(.stop 159 t13181 t12998))
(.right false 463750000000000000000000000
(.stop 127 t13151 t13475)
(.stop 127 t13151 t13476)))
(.right true 76250000000000000000000000
(.stop 127 t13152 t12998)
(.stop 95 t13152 t12999))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13158 t13477)
(.stop 255 t13158 t13478))
(.right false 463750000000000000000000000
(.stop 319 t13159 t13477)
(.stop 359 t13159 t13478)))
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 191 t13160 t13477)
(.stop 191 t13160 t13478))
(.right false 463750000000000000000000000
(.stop 255 t13161 t13477)
(.stop 319 t13161 t13478))))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t13158 t13539)
(.stop 191 t13159 t13539))
(.stop 255 t13154 t13018))
(.left false 593750000000000000000000000
(.stop 191 t13160 t13475)
(.right true 102812500000000000000000000
(.stop 159 t13161 t13539)
(.stop 127 t13161 t13018))))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t13158 t13540)
(.stop 191 t13159 t13540))
(.stop 319 t13154 t13019))
(.left false 593750000000000000000000000
(.stop 191 t13160 t13476)
(.right true 102812500000000000000000000
(.stop 191 t13161 t13540)
(.stop 127 t13161 t13019))))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 593750000000000000000000000
(.right false 463750000000000000000000000
(.stop 159 t13162 t13477)
(.stop 159 t13162 t13478))
(.right false 463750000000000000000000000
(.stop 255 t13163 t13477)
(.stop 255 t13163 t13478)))
(.left false 593750000000000000000000000
(.stop 127 t13182 t12998)
(.stop 159 t13183 t12998)))
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 319 t13156 t13475)
(.left false 593750000000000000000000000
(.stop 127 t13162 t13476)
(.stop 159 t13163 t13476)))
(.stop 159 t13157 t12999)))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t13188 t12993)
(.stop 255 t13189 t12993))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13241 t13011)
(.stop 191 t13242 t13011))
(.left true 403902587890625000000000000
(.right false 298125000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13241 t13771)
(.stop 191 t13241 t13772))
(.stop 319 t13241 t13560))
(.right false 298125000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t13744 t13559)
(.stop 191 t13745 t13559))
(.left false 656250000000000000000000000
(.stop 255 t13744 t13560)
(.stop 191 t13745 t13560)))))
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13243 t13011)
(.stop 191 t13244 t13011))
(.left true 403902587890625000000000000
(.right false 298125000000000000000000000
(.stop 191 t13243 t13559)
(.stop 191 t13243 t13560))
(.right false 298125000000000000000000000
(.stop 255 t13244 t13559)
(.stop 255 t13244 t13560))))))
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13191 t12993)
(.left false 656250000000000000000000000
(.stop 191 t13237 t12993)
(.stop 255 t13238 t12993)))
(.left true 490826416015625000000000000
(.stop 255 t13193 t12993)
(.left false 718750000000000000000000000
(.stop 255 t13197 t12993)
(.stop 255 t13198 t12993))))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13191 t13011)
(.stop 319 t13192 t13011))
(.left true 490826416015625000000000000
(.right false 298125000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t13245 t13559)
(.stop 159 t13246 t13559))
(.left false 656250000000000000000000000
(.stop 191 t13245 t13560)
(.stop 159 t13246 t13560)))
(.left false 656250000000000000000000000
(.stop 191 t13237 t13012)
(.stop 191 t13238 t13012))))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13193 t13011)
(.stop 319 t13194 t13011))
(.left true 490826416015625000000000000
(.right false 298125000000000000000000000
(.stop 191 t13193 t13559)
(.stop 191 t13193 t13560))
(.left false 718750000000000000000000000
(.stop 191 t13197 t13012)
(.stop 159 t13198 t13012)))))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t13188 t12995)
(.stop 255 t13189 t12995))
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13241 t13014)
(.stop 191 t13242 t13014))
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 159 t13241 t13569)
(.stop 319 t13241 t13570))
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 159 t13744 t13569)
(.stop 255 t13744 t13570))
(.stop 319 t13745 t13015))))
(.right true 102812500000000000000000000
(.stop 319 t13189 t13014)
(.left true 403902587890625000000000000
(.stop 255 t13243 t13015)
(.right true 120078125000000000000000000
(.stop 191 t13244 t13569)
(.stop 255 t13244 t13570))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13191 t12995)
(.left false 656250000000000000000000000
(.stop 255 t13237 t12995)
(.stop 255 t13238 t12995)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13191 t13014)
(.left false 656250000000000000000000000
(.stop 191 t13237 t13014)
(.stop 191 t13238 t13014)))
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 319 t13245 t13015)
(.stop 255 t13246 t13015))
(.left false 656250000000000000000000000
(.stop 255 t13237 t13015)
(.stop 191 t13238 t13015)))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13193 t12995)
(.left false 718750000000000000000000000
(.stop 255 t13197 t12995)
(.stop 255 t13198 t12995)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13193 t13014)
(.stop 319 t13194 t13014))
(.left true 490826416015625000000000000
(.left false 718750000000000000000000000
(.stop 191 t13773 t13015)
(.stop 191 t13774 t13015))
(.stop 319 t13194 t13015)))))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 359 t13201 t12993)
(.left true 562357482910156250000000000
(.stop 255 t13249 t12993)
(.stop 255 t13250 t12993)))
(.left false 656250000000000000000000000
(.stop 319 t13203 t12993)
(.left true 613063049316406250000000000
(.stop 319 t13255 t12993)
(.stop 255 t13256 t12993))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 359 t13199 t13011)
(.stop 255 t13200 t13011))
(.left true 587408447265625000000000000
(.stop 191 t13199 t13012)
(.stop 127 t13200 t13012))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t13208 t13775)
(.stop 319 t13208 t13776))
(.right false 298125000000000000000000000
(.stop 255 t13211 t13775)
(.stop 319 t13211 t13776)))
(.left false 718750000000000000000000000
(.left true 613063049316406250000000000
(.stop 359 t13227 t12993)
(.stop 319 t13228 t12993))
(.left true 613063049316406250000000000
(.right false 298125000000000000000000000
(.stop 255 t13261 t13775)
(.stop 255 t13261 t13776))
(.right false 298125000000000000000000000
(.stop 255 t13262 t13775)
(.stop 255 t13262 t13776)))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 191 t13208 t13011)
(.stop 191 t13211 t13011))
(.left false 718750000000000000000000000
(.stop 191 t13206 t13011)
(.stop 191 t13207 t13011)))
(.left true 587408447265625000000000000
(.stop 191 t13205 t13012)
(.stop 159 t13739 t13012)))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.left true 562357482910156250000000000
(.stop 191 t13251 t12995)
(.stop 255 t13252 t12995))
(.left true 562357482910156250000000000
(.stop 255 t13249 t12995)
(.stop 319 t13250 t12995)))
(.left false 656250000000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13257 t12995)
(.stop 255 t13258 t12995))
(.left true 613063049316406250000000000
(.stop 319 t13255 t12995)
(.stop 319 t13256 t12995))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 656250000000000000000000000
(.stop 191 t13201 t13014)
(.stop 191 t13202 t13014))
(.stop 319 t13200 t13014))
(.left true 587408447265625000000000000
(.stop 255 t13199 t13015)
(.stop 159 t13200 t13015))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.left true 562357482910156250000000000
(.stop 255 t13271 t12995)
(.stop 319 t13272 t12995))
(.left true 562357482910156250000000000
(.stop 255 t13777 t12995)
(.stop 319 t13778 t12995)))
(.left false 718750000000000000000000000
(.left true 613063049316406250000000000
(.stop 359 t13227 t12995)
(.stop 319 t13228 t12995))
(.left true 613063049316406250000000000
(.stop 359 t13261 t12995)
(.right false 364375000000000000000000000
(.stop 319 t13262 t13779)
(.stop 319 t13262 t13780)))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 718750000000000000000000000
(.stop 255 t13208 t13014)
(.stop 255 t13211 t13014))
(.left false 718750000000000000000000000
(.stop 191 t13206 t13014)
(.stop 191 t13207 t13014)))
(.left true 587408447265625000000000000
(.stop 255 t13205 t13015)
(.stop 191 t13739 t13015))))))
(.left false 687500000000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 255 t13213 t12993)
(.left true 666183166503906250000000000
(.stop 255 t13263 t12993)
(.stop 191 t13264 t12993)))
(.left false 656250000000000000000000000
(.stop 159 t13231 t12993)
(.stop 159 t13232 t12993)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 159 t13212 t13011)
(.stop 95 t13212 t13012))
(.stop 127 t13215 t12994)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 319 t13213 t12995)
(.left true 666183166503906250000000000
(.stop 255 t13263 t12995)
(.stop 191 t13264 t12995)))
(.left false 656250000000000000000000000
(.stop 159 t13231 t12995)
(.stop 191 t13232 t12995)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t13212 t13014)
(.stop 95 t13212 t13015))
(.stop 159 t13215 t12996))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13233 t12993)
(.stop 255 t13234 t12993))
(.left true 666183166503906250000000000
(.stop 359 t13235 t12993)
(.stop 255 t13236 t12993)))
(.left false 718750000000000000000000000
(.stop 191 t13219 t12993)
(.stop 255 t13220 t12993)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t13740 t13011)
(.stop 127 t13740 t13012))
(.stop 159 t13218 t12994)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13233 t12995)
(.stop 255 t13234 t12995))
(.left true 666183166503906250000000000
(.stop 359 t13235 t12995)
(.stop 319 t13236 t12995)))
(.left false 718750000000000000000000000
(.stop 191 t13219 t12995)
(.stop 255 t13220 t12995)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13740 t13014)
(.stop 127 t13740 t13015))
(.stop 191 t13218 t12996)))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 687500000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13241 t12998)
(.stop 255 t13242 t12998))
(.left true 403902587890625000000000000
(.stop 159 t13243 t12998)
(.stop 255 t13244 t12998)))
(.left false 687500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13241 t13539)
(.stop 255 t13242 t13539))
(.left true 403902587890625000000000000
(.right true 120078125000000000000000000
(.stop 159 t13241 t13547)
(.stop 255 t13241 t13548))
(.left false 656250000000000000000000000
(.right true 120078125000000000000000000
(.stop 191 t13744 t13547)
(.stop 255 t13744 t13548))
(.stop 255 t13745 t13018))))
(.right true 102812500000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13241 t13540)
(.stop 255 t13242 t13540))
(.left true 403902587890625000000000000
(.stop 359 t13241 t13019)
(.left false 656250000000000000000000000
(.stop 319 t13744 t13019)
(.stop 255 t13745 t13019)))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 319 t13189 t13539)
(.left true 403902587890625000000000000
(.stop 255 t13243 t13018)
(.stop 319 t13244 t13018)))
(.right true 102812500000000000000000000
(.stop 319 t13189 t13540)
(.left true 403902587890625000000000000
(.stop 191 t13243 t13019)
(.stop 319 t13244 t13019))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.right false 463750000000000000000000000
(.stop 255 t13191 t13477)
(.stop 255 t13191 t13478))
(.right false 463750000000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t13237 t13477)
(.stop 255 t13238 t13477))
(.left false 656250000000000000000000000
(.stop 255 t13237 t13478)
(.stop 255 t13238 t13478))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 319 t13191 t13539)
(.left false 656250000000000000000000000
(.stop 191 t13237 t13539)
(.stop 255 t13238 t13539)))
(.left true 490826416015625000000000000
(.left false 656250000000000000000000000
(.stop 319 t13245 t13018)
(.stop 255 t13246 t13018))
(.left false 656250000000000000000000000
(.stop 255 t13237 t13018)
(.stop 191 t13238 t13018))))
(.left true 490826416015625000000000000
(.right true 102812500000000000000000000
(.stop 319 t13191 t13540)
(.left false 656250000000000000000000000
(.stop 319 t13245 t13019)
(.stop 255 t13246 t13019)))
(.right true 102812500000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t13237 t13540)
(.stop 255 t13238 t13540))
(.left false 656250000000000000000000000
(.stop 255 t13237 t13019)
(.stop 255 t13238 t13019))))))
(.right true 76250000000000000000000000
(.left true 490826416015625000000000000
(.right false 463750000000000000000000000
(.stop 255 t13193 t13477)
(.stop 255 t13193 t13478))
(.right false 463750000000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t13197 t13477)
(.stop 255 t13198 t13477))
(.left false 718750000000000000000000000
(.stop 255 t13197 t13478)
(.stop 255 t13198 t13478))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13193 t13539)
(.stop 359 t13194 t13539))
(.left true 490826416015625000000000000
(.left false 718750000000000000000000000
(.stop 255 t13773 t13018)
(.stop 191 t13774 t13018))
(.stop 319 t13194 t13018)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13193 t13540)
(.stop 359 t13194 t13540))
(.left true 490826416015625000000000000
(.stop 319 t13193 t13019)
(.stop 319 t13194 t13019)))))))
(.left true 639321289062500000000000000
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.left false 656250000000000000000000000
(.left true 562357482910156250000000000
(.stop 255 t13251 t13477)
(.stop 255 t13252 t13477))
(.left true 562357482910156250000000000
(.stop 255 t13249 t13477)
(.stop 319 t13250 t13477)))
(.left false 656250000000000000000000000
(.left true 562357482910156250000000000
(.stop 255 t13251 t13478)
(.stop 319 t13252 t13478))
(.left true 562357482910156250000000000
(.stop 255 t13249 t13478)
(.stop 319 t13250 t13478))))
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.left true 613063049316406250000000000
(.stop 319 t13257 t13477)
(.stop 255 t13258 t13477))
(.left true 613063049316406250000000000
(.stop 319 t13257 t13478)
(.stop 319 t13258 t13478)))
(.right false 463750000000000000000000000
(.left true 613063049316406250000000000
(.stop 319 t13255 t13477)
(.stop 319 t13256 t13477))
(.left true 613063049316406250000000000
(.stop 359 t13255 t13478)
(.stop 319 t13256 t13478)))))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t13201 t13539)
(.stop 255 t13202 t13539))
(.stop 255 t13199 t13018))
(.right true 102812500000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t13203 t13539)
(.stop 191 t13204 t13539))
(.stop 191 t13200 t13018)))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t13201 t13540)
(.stop 255 t13202 t13540))
(.stop 319 t13199 t13019))
(.right true 102812500000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t13203 t13540)
(.stop 191 t13204 t13540))
(.stop 191 t13200 t13019)))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.left false 718750000000000000000000000
(.left true 562357482910156250000000000
(.stop 255 t13271 t13477)
(.stop 319 t13272 t13477))
(.left true 562357482910156250000000000
(.stop 255 t13777 t13477)
(.stop 319 t13778 t13477)))
(.left false 718750000000000000000000000
(.left true 562357482910156250000000000
(.stop 255 t13271 t13478)
(.stop 319 t13272 t13478))
(.left true 562357482910156250000000000
(.stop 255 t13777 t13478)
(.stop 319 t13778 t13478))))
(.right false 463750000000000000000000000
(.left false 718750000000000000000000000
(.left true 613063049316406250000000000
(.left false 703125000000000000000000000
(.stop 319 t13781 t13477)
(.stop 319 t13782 t13477))
(.left false 703125000000000000000000000
(.stop 319 t13783 t13477)
(.stop 319 t13784 t13477)))
(.left true 613063049316406250000000000
(.stop 359 t13261 t13477)
(.left false 734375000000000000000000000
(.stop 319 t13785 t13477)
(.stop 319 t13786 t13477))))
(.left false 718750000000000000000000000
(.left true 613063049316406250000000000
(.left false 703125000000000000000000000
(.stop 319 t13781 t13478)
(.stop 319 t13782 t13478))
(.left false 703125000000000000000000000
(.stop 319 t13783 t13478)
(.stop 319 t13784 t13478)))
(.left true 613063049316406250000000000
(.stop 359 t13261 t13478)
(.left false 734375000000000000000000000
(.stop 319 t13785 t13478)
(.stop 319 t13786 t13478))))))
(.right false 463750000000000000000000000
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t13208 t13539)
(.stop 255 t13211 t13539))
(.stop 255 t13205 t13018))
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 191 t13206 t13539)
(.stop 191 t13207 t13539))
(.stop 191 t13739 t13018)))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t13208 t13540)
(.stop 255 t13211 t13540))
(.stop 255 t13205 t13019))
(.right true 102812500000000000000000000
(.left false 718750000000000000000000000
(.stop 255 t13206 t13540)
(.stop 255 t13207 t13540))
(.stop 191 t13739 t13019))))))
(.left false 687500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 255 t13273 t13477)
(.stop 191 t13274 t13477))
(.left true 666183166503906250000000000
(.stop 255 t13273 t13478)
(.stop 191 t13274 t13478)))
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13263 t13477)
(.stop 255 t13264 t13477))
(.left true 666183166503906250000000000
(.stop 319 t13263 t13478)
(.stop 255 t13264 t13478))))
(.left false 656250000000000000000000000
(.stop 319 t13231 t12998)
(.right false 463750000000000000000000000
(.stop 191 t13232 t13477)
(.stop 191 t13232 t13478))))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t13212 t13539)
(.stop 127 t13212 t13018))
(.stop 159 t13215 t13475))
(.left true 693648681640625000000000000
(.left false 656250000000000000000000000
(.stop 191 t13213 t13476)
(.stop 255 t13214 t13476))
(.stop 159 t13215 t13476))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13233 t13477)
(.stop 255 t13234 t13477))
(.left true 666183166503906250000000000
(.stop 359 t13233 t13478)
(.stop 319 t13234 t13478)))
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 359 t13235 t13477)
(.stop 319 t13236 t13477))
(.left true 666183166503906250000000000
(.stop 359 t13235 t13478)
(.stop 319 t13236 t13478))))
(.left false 718750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13219 t13477)
(.stop 255 t13219 t13478))
(.right false 463750000000000000000000000
(.stop 255 t13220 t13477)
(.stop 319 t13220 t13478))))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 319 t13740 t13539)
(.stop 127 t13740 t13018))
(.stop 191 t13218 t13475))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 319 t13740 t13540)
(.stop 159 t13740 t13019))
(.stop 191 t13218 t13476))))))))))
(.left false 625000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 95 t13277 t13437)
(.stop 47 t13278 t13437))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.stop 95 t13279 t12975)
(.stop 95 t13279 t12976))
(.stop 63 t13280 t13437)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 127 t13277 t13441)
(.stop 63 t13278 t13441))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.stop 127 t13279 t12979)
(.stop 191 t13279 t12982))
(.stop 63 t13280 t13441))))
(.stop 95 t13283 t13483))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.stop 95 t13277 t12991)
(.stop 95 t13277 t12992))
(.stop 63 t13278 t13461))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13281 t12991)
(.stop 95 t13282 t12991))
(.left true 809547119140625000000000000
(.stop 127 t13281 t12992)
(.stop 95 t13282 t12992)))
(.stop 63 t13280 t13461)))
(.left false 562500000000000000000000000
(.left true 871118164062500000000000000
(.stop 159 t13277 t12997)
(.stop 63 t13278 t12997))
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 127 t13281 t12998)
(.stop 95 t13281 t12999))
(.stop 95 t13282 t12997))
(.stop 63 t13280 t12997))))
(.left false 562500000000000000000000000
(.stop 47 t13787 t13494)
(.stop 63 t13788 t13494))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13284 t13008)
(.stop 95 t13284 t13009))
(.right true 76250000000000000000000000
(.stop 127 t13284 t12977)
(.stop 95 t13284 t12978)))
(.stop 63 t13287 t13437))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13789 t13008)
(.stop 95 t13789 t13009))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13288 t12977)
(.stop 95 t13289 t12977))
(.stop 95 t13789 t12978)))
(.stop 95 t13290 t13437)))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13284 t12980)
(.stop 95 t13284 t12981))
(.right true 76250000000000000000000000
(.stop 159 t13284 t12983)
(.stop 95 t13284 t12985)))
(.stop 95 t13287 t13441))
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13288 t12980)
(.stop 95 t13289 t12980))
(.stop 95 t13789 t12981))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13288 t12983)
(.stop 95 t13289 t12983))
(.stop 127 t13789 t12985)))
(.stop 159 t13290 t13441))))
(.left false 687500000000000000000000000
(.stop 63 t13293 t13483)
(.stop 95 t13294 t13483)))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 191 t13284 t12993)
(.stop 95 t13284 t12994))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13285 t12995)
(.stop 95 t13286 t12995))
(.stop 95 t13284 t12996)))
(.stop 95 t13287 t13461))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13288 t12993)
(.stop 95 t13289 t12993))
(.stop 127 t13789 t12994))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13288 t12995)
(.stop 127 t13289 t12995))
(.stop 127 t13789 t12996)))
(.stop 127 t13290 t13461)))
(.left false 687500000000000000000000000
(.left true 871118164062500000000000000
(.left true 809547119140625000000000000
(.right true 76250000000000000000000000
(.stop 191 t13285 t12998)
(.stop 127 t13285 t12999))
(.stop 127 t13286 t12997))
(.stop 95 t13287 t12997))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 718750000000000000000000000
(.stop 159 t13291 t12998)
(.stop 159 t13292 t12998))
(.stop 127 t13289 t12998))
(.left true 809547119140625000000000000
(.stop 159 t13288 t12999)
(.stop 95 t13289 t12999)))
(.stop 127 t13290 t12997))))
(.right false 397500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t13293 t13461)
(.stop 63 t13294 t13461))
(.left false 687500000000000000000000000
(.stop 63 t13293 t12997)
(.stop 63 t13294 t12997))))))))
(.left true 2836562500000000000000000000
(.left true 1986640625000000000000000000
(.left false 625000000000000000000000000
(.left true 1619628906250000000000000000
(.stop 47 t13295 t13675)
(.stop 23 t13296 t13675))
(.left true 1619628906250000000000000000
(.stop 47 t13297 t13675)
(.stop 31 t13298 t13675)))
(.left false 625000000000000000000000000
(.stop 23 t13299 t13675)
(.stop 23 t13300 t13675)))
(.left true 3841015625000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t13301 t13675)
(.stop 15 t13302 t13675))
(.left false 625000000000000000000000000
(.stop 15 t13303 t13675)
(.stop 15 t13304 t13675)))))
(.left true 1291250000000000000000000000
(.left true 364062500000000000000000000
(.right false 265000000000000000000000000
(.right false 132500000000000000000000000
(.left true 132265625000000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13305 t13008)
(.left false 875000000000000000000000000
(.stop 127 t13790 t13009)
(.stop 127 t13791 t13009)))
(.right true 76250000000000000000000000
(.stop 95 t13305 t12977)
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13790 t13495)
(.stop 95 t13790 t13496))
(.stop 159 t13791 t12978))))
(.left false 875000000000000000000000000
(.right false 66250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13306 t13008)
(.right true 102812500000000000000000000
(.stop 95 t13306 t13508)
(.stop 127 t13306 t13509)))
(.right true 76250000000000000000000000
(.stop 159 t13307 t13008)
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 95 t13310 t13508)
(.stop 127 t13311 t13508))
(.left false 812500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13792 t13509)
(.right false 33125000000000000000000000
(.stop 127 t13793 t13680)
(.stop 127 t13793 t13681)))
(.left true 291625976562500000000000000
(.stop 127 t13794 t13509)
(.stop 159 t13795 t13509))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13306 t12977)
(.left true 291625976562500000000000000
(.stop 95 t13310 t12977)
(.stop 127 t13311 t12977)))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13306 t13495)
(.stop 191 t13306 t13496))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t13495)
(.stop 159 t13311 t13495))
(.left false 812500000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t13792 t13496)
(.right false 99375000000000000000000000
(.stop 159 t13793 t13511)
(.stop 191 t13793 t13512)))
(.left true 291625976562500000000000000
(.stop 127 t13794 t13496)
(.right false 99375000000000000000000000
(.stop 127 t13795 t13511)
(.stop 159 t13795 t13512))))))))
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13308 t13008)
(.stop 127 t13309 t13008))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13308 t13508)
(.stop 127 t13308 t13509))
(.right true 102812500000000000000000000
(.stop 159 t13309 t13508)
(.left false 937500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13796 t13509)
(.stop 127 t13797 t13509))
(.left true 291625976562500000000000000
(.stop 95 t13798 t13509)
(.stop 127 t13799 t13509))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13308 t12977)
(.stop 159 t13309 t12977))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t13308 t13495)
(.stop 127 t13308 t13496))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t13800 t13495)
(.stop 127 t13801 t13495))
(.left false 937500000000000000000000000
(.right false 99375000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13796 t13511)
(.stop 127 t13797 t13511))
(.left true 291625976562500000000000000
(.stop 127 t13796 t13512)
(.stop 127 t13797 t13512)))
(.right false 99375000000000000000000000
(.stop 159 t13801 t13511)
(.stop 159 t13801 t13512)))))))))
(.right false 198750000000000000000000000
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 95 t13305 t12980)
(.right true 102812500000000000000000000
(.stop 127 t13305 t12987)
(.left false 875000000000000000000000000
(.stop 127 t13790 t12988)
(.stop 127 t13791 t12988))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t13306 t12980)
(.left true 291625976562500000000000000
(.stop 127 t13310 t12980)
(.stop 159 t13311 t12980)))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13306 t12987)
(.right false 165625000000000000000000000
(.stop 127 t13306 t13513)
(.stop 159 t13306 t13514)))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t13716)
(.stop 127 t13311 t13716))
(.left true 291625976562500000000000000
(.stop 127 t13310 t13717)
(.stop 159 t13311 t13717)))
(.right false 165625000000000000000000000
(.left true 291625976562500000000000000
(.stop 191 t13310 t13513)
(.left false 812500000000000000000000000
(.stop 255 t13793 t13513)
(.stop 159 t13795 t13513)))
(.left true 291625976562500000000000000
(.stop 191 t13310 t13514)
(.left false 812500000000000000000000000
(.stop 191 t13793 t13514)
(.stop 159 t13795 t13514)))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 95 t13308 t12980)
(.stop 191 t13309 t12980))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13308 t12987)
(.right false 165625000000000000000000000
(.stop 127 t13308 t13513)
(.stop 127 t13308 t13514)))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13309 t13716)
(.stop 159 t13309 t13717))
(.right false 165625000000000000000000000
(.left false 937500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13796 t13513)
(.stop 127 t13797 t13513))
(.stop 159 t13801 t13513))
(.left false 937500000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13796 t13514)
(.stop 127 t13797 t13514))
(.stop 159 t13801 t13514))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13305 t12983)
(.right true 102812500000000000000000000
(.stop 127 t13305 t12989)
(.left false 875000000000000000000000000
(.stop 159 t13790 t12990)
(.stop 127 t13791 t12990))))
(.left false 875000000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13306 t12983)
(.right true 102812500000000000000000000
(.stop 127 t13306 t12989)
(.right false 231875000000000000000000000
(.stop 159 t13306 t13503)
(.stop 159 t13306 t13504))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t12983)
(.stop 159 t13311 t12983))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t12989)
(.stop 191 t13311 t12989))
(.left true 291625976562500000000000000
(.right false 231875000000000000000000000
(.stop 191 t13310 t13503)
(.stop 191 t13310 t13504))
(.left false 812500000000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t13793 t13503)
(.stop 191 t13793 t13504))
(.right false 231875000000000000000000000
(.stop 159 t13795 t13503)
(.stop 159 t13795 t13504)))))))
(.right true 76250000000000000000000000
(.left true 228847656250000000000000000
(.stop 127 t13308 t12983)
(.stop 159 t13309 t12983))
(.left true 228847656250000000000000000
(.right true 102812500000000000000000000
(.stop 127 t13308 t12989)
(.right false 231875000000000000000000000
(.stop 127 t13308 t13503)
(.stop 159 t13308 t13504)))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13312 t12989)
(.stop 159 t13313 t12989))
(.left true 291625976562500000000000000
(.right false 231875000000000000000000000
(.stop 159 t13312 t13503)
(.stop 159 t13312 t13504))
(.left false 937500000000000000000000000
(.stop 255 t13797 t12990)
(.stop 159 t13799 t12990))))))))))
(.right false 397500000000000000000000000
(.left true 132265625000000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13305 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13305 t13011)
(.left false 875000000000000000000000000
(.stop 159 t13790 t13012)
(.stop 159 t13791 t13012))))
(.right true 76250000000000000000000000
(.stop 127 t13305 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13305 t13014)
(.left false 875000000000000000000000000
(.stop 159 t13790 t13015)
(.stop 159 t13791 t13015)))))
(.left false 875000000000000000000000000
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13306 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13306 t13011)
(.left true 175727539062500000000000000
(.stop 159 t13802 t13012)
(.stop 159 t13803 t13012))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t12993)
(.stop 159 t13311 t12993))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t13011)
(.stop 191 t13311 t13011))
(.left true 291625976562500000000000000
(.left false 812500000000000000000000000
(.stop 159 t13792 t13012)
(.stop 159 t13794 t13012))
(.left false 812500000000000000000000000
(.right false 298125000000000000000000000
(.stop 191 t13793 t13559)
(.stop 159 t13793 t13560))
(.stop 191 t13795 t13012))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13306 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13306 t13014)
(.stop 191 t13306 t13015)))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t12995)
(.stop 159 t13311 t12995))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13310 t13014)
(.stop 191 t13310 t13015))
(.right true 102812500000000000000000000
(.stop 191 t13311 t13014)
(.left false 812500000000000000000000000
(.stop 191 t13793 t13015)
(.stop 159 t13795 t13015)))))))
(.right false 331250000000000000000000000
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13308 t12993)
(.right true 102812500000000000000000000
(.stop 127 t13308 t13011)
(.stop 191 t13308 t13012)))
(.right true 76250000000000000000000000
(.stop 159 t13309 t12993)
(.right true 102812500000000000000000000
(.stop 255 t13309 t13011)
(.left true 291625976562500000000000000
(.stop 191 t13312 t13012)
(.left false 937500000000000000000000000
(.stop 159 t13797 t13012)
(.stop 159 t13799 t13012))))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13308 t12995)
(.right true 102812500000000000000000000
(.stop 127 t13308 t13014)
(.stop 159 t13308 t13015)))
(.right true 76250000000000000000000000
(.stop 191 t13309 t12995)
(.right true 102812500000000000000000000
(.stop 191 t13309 t13014)
(.left true 291625976562500000000000000
(.stop 159 t13312 t13015)
(.stop 191 t13313 t13015))))))))
(.left true 132265625000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13305 t12998)
(.right true 102812500000000000000000000
(.stop 159 t13305 t13006)
(.right false 463750000000000000000000000
(.stop 255 t13305 t13018)
(.stop 191 t13305 t13019))))
(.left true 228847656250000000000000000
(.right true 76250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t13306 t12998)
(.stop 127 t13308 t12998))
(.left false 875000000000000000000000000
(.right true 102812500000000000000000000
(.stop 159 t13306 t13006)
(.right false 463750000000000000000000000
(.stop 191 t13306 t13018)
(.stop 159 t13306 t13019)))
(.right true 102812500000000000000000000
(.stop 127 t13308 t13006)
(.right false 463750000000000000000000000
(.stop 159 t13308 t13018)
(.stop 159 t13308 t13019)))))
(.left false 875000000000000000000000000
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13310 t12998)
(.stop 255 t13311 t12998))
(.left true 291625976562500000000000000
(.right true 102812500000000000000000000
(.stop 159 t13310 t13006)
(.right false 463750000000000000000000000
(.stop 191 t13310 t13018)
(.stop 159 t13310 t13019)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13311 t13539)
(.left false 812500000000000000000000000
(.stop 191 t13793 t13018)
(.stop 159 t13795 t13018)))
(.right true 102812500000000000000000000
(.stop 191 t13311 t13540)
(.stop 319 t13311 t13019)))))
(.right true 76250000000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13312 t12998)
(.stop 159 t13313 t12998))
(.right true 102812500000000000000000000
(.left true 291625976562500000000000000
(.stop 127 t13312 t13006)
(.stop 159 t13313 t13006))
(.right false 463750000000000000000000000
(.left true 291625976562500000000000000
(.stop 159 t13312 t13018)
(.stop 191 t13313 t13018))
(.left true 291625976562500000000000000
(.stop 159 t13312 t13019)
(.stop 159 t13313 t13019))))))))))
(.left true 750390625000000000000000000
(.right false 265000000000000000000000000
(.left false 875000000000000000000000000
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 127 t13316 t13008)
(.stop 127 t13317 t13008))
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13319 t13008)
(.stop 159 t13320 t13008))
(.stop 255 t13321 t13008)))
(.left false 812500000000000000000000000
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13316 t13508)
(.right false 33125000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t13804 t13680)
(.stop 127 t13805 t13680))
(.left true 403902587890625000000000000
(.stop 127 t13804 t13681)
(.stop 127 t13805 t13681))))
(.right true 102812500000000000000000000
(.stop 191 t13318 t13508)
(.left true 490826416015625000000000000
(.right false 33125000000000000000000000
(.stop 127 t13319 t13680)
(.stop 127 t13319 t13681))
(.stop 127 t13320 t13509))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13317 t13508)
(.right false 33125000000000000000000000
(.stop 159 t13317 t13680)
(.left true 403902587890625000000000000
(.stop 127 t13806 t13681)
(.stop 127 t13807 t13681))))
(.right true 102812500000000000000000000
(.stop 159 t13321 t13508)
(.left true 490826416015625000000000000
(.stop 159 t13322 t13509)
(.stop 127 t13323 t13509))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 159 t13316 t12977)
(.stop 127 t13317 t12977))
(.left false 812500000000000000000000000
(.right false 99375000000000000000000000
(.stop 191 t13318 t13733)
(.stop 255 t13318 t13734))
(.right false 99375000000000000000000000
(.stop 159 t13321 t13733)
(.stop 191 t13321 t13734))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t13316 t13495)
(.stop 159 t13317 t13495))
(.left false 812500000000000000000000000
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13804 t13511)
(.stop 159 t13805 t13511))
(.left true 403902587890625000000000000
(.stop 159 t13804 t13512)
(.stop 159 t13805 t13512)))
(.right false 99375000000000000000000000
(.left true 403902587890625000000000000
(.stop 127 t13806 t13511)
(.stop 127 t13807 t13511))
(.left true 403902587890625000000000000
(.stop 159 t13806 t13512)
(.stop 159 t13807 t13512)))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13318 t13735)
(.stop 159 t13318 t13736))
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13319 t13511)
(.stop 127 t13320 t13511))
(.left true 490826416015625000000000000
(.stop 159 t13319 t13512)
(.stop 127 t13320 t13512))))
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t13321 t13735)
(.stop 159 t13321 t13736))
(.right false 99375000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13322 t13511)
(.stop 127 t13323 t13511))
(.left true 490826416015625000000000000
(.stop 127 t13322 t13512)
(.stop 127 t13323 t13512))))))))
(.right false 66250000000000000000000000
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 159 t13324 t13008)
(.stop 159 t13325 t13008))
(.left false 781250000000000000000000000
(.stop 191 t13326 t13008)
(.stop 191 t13327 t13008)))
(.right true 102812500000000000000000000
(.stop 191 t13808 t13508)
(.stop 127 t13808 t13509)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.stop 159 t13331 t13008)
(.stop 159 t13332 t13008))
(.left false 781250000000000000000000000
(.stop 127 t13334 t13008)
(.stop 127 t13335 t13008)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 127 t13809 t13508)
(.stop 95 t13809 t13509))
(.stop 127 t13333 t13009))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13339 t13008)
(.stop 159 t13340 t13008))
(.left false 843750000000000000000000000
(.stop 159 t13337 t13008)
(.stop 159 t13338 t13008)))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13336 t13508)
(.stop 127 t13810 t13508))
(.stop 127 t13811 t13509)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 159 t13341 t13008)
(.stop 159 t13342 t13008))
(.left false 843750000000000000000000000
(.stop 127 t13343 t13008)
(.stop 127 t13344 t13008)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13812 t13508)
(.stop 95 t13813 t13508))
(.stop 95 t13814 t13509)))))
(.left false 812500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 99375000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t13324 t13733)
(.stop 159 t13325 t13733))
(.left false 781250000000000000000000000
(.stop 159 t13324 t13734)
(.stop 159 t13325 t13734)))
(.right false 99375000000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t13326 t13733)
(.stop 159 t13327 t13733))
(.left false 781250000000000000000000000
(.stop 191 t13326 t13734)
(.stop 191 t13327 t13734))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13328 t13495)
(.stop 159 t13815 t13495))
(.left true 587408447265625000000000000
(.stop 127 t13328 t13496)
(.stop 95 t13815 t13496))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13331 t13733)
(.stop 191 t13331 t13734))
(.right false 99375000000000000000000000
(.stop 159 t13332 t13733)
(.stop 159 t13332 t13734)))
(.left false 781250000000000000000000000
(.stop 159 t13334 t12977)
(.stop 191 t13335 t12977)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13809 t13495)
(.stop 95 t13333 t13495))
(.stop 95 t13816 t13496))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13336 t13733)
(.left false 843750000000000000000000000
(.stop 159 t13337 t13733)
(.stop 159 t13338 t13733)))
(.left true 587408447265625000000000000
(.stop 191 t13336 t13734)
(.left false 843750000000000000000000000
(.stop 159 t13337 t13734)
(.stop 159 t13338 t13734))))
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.stop 159 t13811 t13735)
(.stop 159 t13811 t13736))
(.right false 99375000000000000000000000
(.stop 127 t13811 t13511)
(.stop 127 t13811 t13512))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 99375000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t13341 t13733)
(.stop 159 t13342 t13733))
(.left false 843750000000000000000000000
(.stop 159 t13341 t13734)
(.stop 159 t13342 t13734)))
(.left false 843750000000000000000000000
(.stop 191 t13343 t12977)
(.stop 191 t13344 t12977)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t13812 t13495)
(.stop 127 t13813 t13495))
(.stop 95 t13814 t13496)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 191 t13316 t12980)
(.stop 159 t13317 t12980))
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 127 t13319 t13742)
(.stop 159 t13320 t13742))
(.left true 490826416015625000000000000
(.stop 159 t13319 t13743)
(.stop 191 t13320 t13743)))
(.right false 165625000000000000000000000
(.stop 191 t13321 t13742)
(.stop 255 t13321 t13743))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13316 t13716)
(.stop 159 t13316 t13717))
(.stop 255 t13317 t12987))
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.stop 191 t13804 t13513)
(.stop 191 t13805 t13513))
(.left true 403902587890625000000000000
(.stop 191 t13804 t13514)
(.stop 191 t13805 t13514)))
(.right false 165625000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13806 t13513)
(.stop 159 t13807 t13513))
(.stop 191 t13317 t13514))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t13318 t13716)
(.stop 255 t13318 t13717))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13319 t13513)
(.stop 127 t13320 t13513))
(.left true 490826416015625000000000000
(.stop 159 t13319 t13514)
(.stop 159 t13320 t13514))))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13321 t13716)
(.stop 159 t13321 t13717))
(.right false 165625000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13322 t13513)
(.stop 127 t13323 t13513))
(.stop 191 t13321 t13514))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 191 t13316 t12983)
(.stop 159 t13317 t12983))
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t12983)
(.right false 231875000000000000000000000
(.stop 191 t13320 t13751)
(.stop 255 t13320 t13752)))
(.left true 490826416015625000000000000
(.stop 159 t13322 t12983)
(.stop 255 t13323 t12983))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t13316 t12989)
(.stop 159 t13317 t12989))
(.left false 812500000000000000000000000
(.right false 231875000000000000000000000
(.left true 403902587890625000000000000
(.stop 159 t13804 t13503)
(.stop 191 t13805 t13503))
(.left true 403902587890625000000000000
(.stop 159 t13804 t13504)
(.stop 191 t13805 t13504)))
(.right false 231875000000000000000000000
(.stop 191 t13317 t13503)
(.stop 191 t13317 t13504))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t12989)
(.stop 255 t13320 t12989))
(.right false 231875000000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13319 t13503)
(.stop 159 t13320 t13503))
(.stop 255 t13318 t13504)))
(.right true 102812500000000000000000000
(.right false 231875000000000000000000000
(.stop 191 t13321 t13748)
(.stop 191 t13321 t13749))
(.right false 231875000000000000000000000
(.stop 191 t13321 t13503)
(.stop 159 t13321 t13504)))))))
(.right false 198750000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 191 t13324 t13742)
(.stop 191 t13325 t13742))
(.left false 781250000000000000000000000
(.stop 255 t13326 t13742)
(.stop 191 t13327 t13742)))
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 191 t13324 t13743)
(.stop 191 t13325 t13743))
(.left false 781250000000000000000000000
(.stop 255 t13326 t13743)
(.stop 255 t13327 t13743))))
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13336 t13742)
(.left false 843750000000000000000000000
(.stop 191 t13337 t13742)
(.stop 191 t13338 t13742)))
(.left true 587408447265625000000000000
(.stop 255 t13336 t13743)
(.left false 843750000000000000000000000
(.stop 255 t13337 t13743)
(.stop 191 t13338 t13743)))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 255 t13808 t13716)
(.left true 587408447265625000000000000
(.stop 159 t13328 t13717)
(.stop 159 t13815 t13717)))
(.right false 165625000000000000000000000
(.stop 127 t13808 t13513)
(.stop 159 t13808 t13514)))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 191 t13811 t13716)
(.stop 255 t13811 t13717))
(.right false 165625000000000000000000000
(.stop 127 t13811 t13513)
(.stop 127 t13811 t13514)))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 165625000000000000000000000
(.left false 781250000000000000000000000
(.stop 191 t13331 t13742)
(.stop 191 t13332 t13742))
(.left false 781250000000000000000000000
(.stop 255 t13331 t13743)
(.stop 255 t13332 t13743)))
(.left false 781250000000000000000000000
(.stop 359 t13334 t12980)
(.right false 165625000000000000000000000
(.stop 159 t13335 t13742)
(.stop 159 t13335 t13743))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13809 t12987)
(.stop 127 t13333 t12987))
(.stop 127 t13816 t12988)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 165625000000000000000000000
(.left false 843750000000000000000000000
(.stop 191 t13341 t13742)
(.stop 159 t13342 t13742))
(.left false 843750000000000000000000000
(.stop 191 t13341 t13743)
(.stop 191 t13342 t13743)))
(.left false 843750000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13343 t13742)
(.stop 191 t13343 t13743))
(.right false 165625000000000000000000000
(.stop 159 t13344 t13742)
(.stop 159 t13344 t13743))))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13812 t12987)
(.stop 127 t13813 t12987))
(.stop 127 t13814 t12988)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13324 t13751)
(.stop 255 t13324 t13752))
(.right false 231875000000000000000000000
(.stop 255 t13325 t13751)
(.stop 255 t13325 t13752)))
(.left false 781250000000000000000000000
(.right false 231875000000000000000000000
(.stop 319 t13326 t13751)
(.stop 319 t13326 t13752))
(.right false 231875000000000000000000000
(.stop 255 t13327 t13751)
(.stop 319 t13327 t13752))))
(.left true 587408447265625000000000000
(.right false 231875000000000000000000000
(.stop 255 t13336 t13751)
(.stop 319 t13336 t13752))
(.left false 843750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13337 t13751)
(.stop 255 t13337 t13752))
(.right false 231875000000000000000000000
(.stop 255 t13338 t13751)
(.stop 255 t13338 t13752)))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.right false 231875000000000000000000000
(.stop 191 t13328 t13748)
(.stop 191 t13328 t13749))
(.left false 781250000000000000000000000
(.stop 159 t13326 t12989)
(.stop 159 t13327 t12989)))
(.left true 587408447265625000000000000
(.stop 159 t13328 t12990)
(.stop 127 t13815 t12990)))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13336 t12989)
(.stop 255 t13810 t12989))
(.stop 319 t13811 t12990))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13331 t13751)
(.stop 255 t13331 t13752))
(.right false 231875000000000000000000000
(.stop 255 t13332 t13751)
(.stop 255 t13332 t13752)))
(.left false 781250000000000000000000000
(.stop 255 t13334 t12983)
(.stop 255 t13335 t12983)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13809 t12989)
(.stop 127 t13333 t12989))
(.stop 127 t13816 t12990)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.right false 231875000000000000000000000
(.stop 255 t13341 t13751)
(.stop 255 t13341 t13752))
(.stop 319 t13342 t12983))
(.left false 843750000000000000000000000
(.stop 255 t13343 t12983)
(.stop 255 t13344 t12983)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13812 t12989)
(.stop 159 t13813 t12989))
(.stop 127 t13814 t12990))))))))
(.right false 132500000000000000000000000
(.left true 537910156250000000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13347 t13008)
(.stop 159 t13348 t13008))
(.left true 446157226562500000000000000
(.stop 127 t13349 t13008)
(.stop 127 t13350 t13008)))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13347 t13508)
(.right false 33125000000000000000000000
(.stop 127 t13347 t13680)
(.stop 127 t13347 t13681)))
(.right true 102812500000000000000000000
(.stop 127 t13348 t13508)
(.left true 490826416015625000000000000
(.stop 127 t13381 t13509)
(.stop 127 t13382 t13509))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13349 t13508)
(.stop 127 t13349 t13509))
(.right true 102812500000000000000000000
(.stop 127 t13350 t13508)
(.stop 127 t13350 t13509)))))
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13347 t12977)
(.right false 99375000000000000000000000
(.stop 159 t13348 t13733)
(.stop 159 t13348 t13734)))
(.left true 446157226562500000000000000
(.stop 127 t13349 t12977)
(.stop 159 t13350 t12977)))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 127 t13347 t13495)
(.right false 99375000000000000000000000
(.stop 159 t13347 t13511)
(.stop 159 t13347 t13512)))
(.right true 102812500000000000000000000
(.stop 255 t13348 t13495)
(.right false 99375000000000000000000000
(.stop 159 t13348 t13511)
(.stop 159 t13348 t13512))))
(.right true 102812500000000000000000000
(.left true 446157226562500000000000000
(.stop 127 t13349 t13495)
(.stop 159 t13350 t13495))
(.left true 446157226562500000000000000
(.right false 99375000000000000000000000
(.stop 127 t13349 t13511)
(.stop 127 t13349 t13512))
(.right false 99375000000000000000000000
(.stop 127 t13350 t13511)
(.stop 127 t13350 t13512)))))))
(.right false 66250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13352 t13008)
(.left false 906250000000000000000000000
(.stop 159 t13354 t13008)
(.stop 127 t13355 t13008)))
(.right true 102812500000000000000000000
(.stop 159 t13817 t13508)
(.stop 127 t13817 t13509)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 159 t13358 t13008)
(.stop 127 t13359 t13008))
(.left false 906250000000000000000000000
(.stop 127 t13360 t13008)
(.stop 127 t13361 t13008)))
(.right true 102812500000000000000000000
(.stop 191 t13818 t13508)
(.stop 95 t13818 t13509))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.stop 127 t13362 t13008)
(.stop 159 t13363 t13008))
(.right true 102812500000000000000000000
(.stop 127 t13364 t13508)
(.stop 127 t13364 t13509)))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t13365 t13008)
(.stop 127 t13366 t13008))
(.right true 102812500000000000000000000
(.stop 127 t13819 t13508)
(.stop 95 t13819 t13509)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.right false 99375000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13352 t13733)
(.stop 191 t13353 t13733))
(.left true 587408447265625000000000000
(.stop 159 t13352 t13734)
(.stop 191 t13353 t13734)))
(.left true 693648681640625000000000000
(.right false 99375000000000000000000000
(.stop 191 t13356 t13733)
(.stop 191 t13356 t13734))
(.left false 906250000000000000000000000
(.stop 159 t13360 t12977)
(.stop 159 t13361 t12977))))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.right false 99375000000000000000000000
(.stop 127 t13817 t13735)
(.stop 159 t13817 t13736))
(.stop 159 t13817 t13496))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 127 t13356 t13495)
(.stop 127 t13357 t13495))
(.stop 95 t13818 t13496))))
(.right true 76250000000000000000000000
(.left true 639321289062500000000000000
(.right false 99375000000000000000000000
(.stop 191 t13364 t13733)
(.stop 255 t13364 t13734))
(.right false 99375000000000000000000000
(.stop 191 t13819 t13733)
(.stop 255 t13819 t13734)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.stop 159 t13364 t13495)
(.stop 127 t13364 t13496))
(.right true 102812500000000000000000000
(.stop 159 t13819 t13495)
(.stop 95 t13819 t13496)))))))
(.left true 537910156250000000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 127 t13347 t12980)
(.stop 127 t13349 t12980))
(.left false 937500000000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13348 t13742)
(.stop 159 t13348 t13743))
(.stop 191 t13350 t12980)))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.stop 159 t13347 t12987)
(.right false 165625000000000000000000000
(.stop 127 t13348 t13716)
(.stop 159 t13348 t13717)))
(.left true 446157226562500000000000000
(.stop 127 t13349 t12987)
(.stop 159 t13350 t12987)))
(.left false 937500000000000000000000000
(.left true 446157226562500000000000000
(.right false 165625000000000000000000000
(.stop 159 t13347 t13513)
(.stop 159 t13347 t13514))
(.right false 165625000000000000000000000
(.stop 159 t13348 t13513)
(.stop 159 t13348 t13514)))
(.left true 446157226562500000000000000
(.right false 165625000000000000000000000
(.stop 127 t13349 t13513)
(.stop 127 t13349 t13514))
(.right false 165625000000000000000000000
(.stop 127 t13350 t13513)
(.stop 127 t13350 t13514))))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 255 t13351 t12983)
(.left false 937500000000000000000000000
(.stop 319 t13348 t12983)
(.stop 191 t13350 t12983)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t13347 t12989)
(.stop 127 t13349 t12989))
(.left false 937500000000000000000000000
(.right false 231875000000000000000000000
(.stop 159 t13347 t13503)
(.stop 159 t13347 t13504))
(.stop 191 t13349 t12990)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13348 t12989)
(.right false 231875000000000000000000000
(.stop 159 t13348 t13503)
(.stop 159 t13348 t13504)))
(.right true 102812500000000000000000000
(.stop 159 t13350 t12989)
(.stop 159 t13350 t12990))))))
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right false 165625000000000000000000000
(.left true 587408447265625000000000000
(.stop 159 t13352 t13742)
(.stop 255 t13353 t13742))
(.left true 587408447265625000000000000
(.stop 191 t13352 t13743)
(.stop 255 t13353 t13743)))
(.right false 165625000000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13356 t13742)
(.stop 255 t13357 t13742))
(.left true 693648681640625000000000000
(.stop 255 t13356 t13743)
(.stop 255 t13357 t13743))))
(.left true 639321289062500000000000000
(.right false 165625000000000000000000000
(.stop 255 t13364 t13742)
(.stop 319 t13364 t13743))
(.right false 165625000000000000000000000
(.stop 255 t13819 t13742)
(.stop 319 t13819 t13743))))
(.left false 937500000000000000000000000
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13817 t13716)
(.stop 191 t13817 t13717))
(.right false 165625000000000000000000000
(.stop 127 t13817 t13513)
(.stop 127 t13817 t13514)))
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 159 t13818 t13716)
(.stop 159 t13818 t13717))
(.stop 127 t13818 t12988)))
(.left true 639321289062500000000000000
(.right true 102812500000000000000000000
(.right false 165625000000000000000000000
(.stop 127 t13364 t13716)
(.stop 159 t13364 t13717))
(.stop 159 t13364 t12988))
(.right true 102812500000000000000000000
(.stop 255 t13819 t12987)
(.stop 127 t13819 t12988)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.stop 319 t13352 t12983)
(.left false 906250000000000000000000000
(.stop 255 t13354 t12983)
(.stop 255 t13355 t12983)))
(.left true 587408447265625000000000000
(.stop 191 t13362 t12983)
(.stop 319 t13363 t12983)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t13352 t12989)
(.stop 191 t13353 t12989))
(.stop 159 t13817 t12990))
(.right true 102812500000000000000000000
(.stop 255 t13364 t12989)
(.stop 159 t13364 t12990))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t12983)
(.stop 255 t13359 t12983))
(.left false 906250000000000000000000000
(.stop 255 t13360 t12983)
(.stop 191 t13361 t12983)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 159 t13356 t12989)
(.stop 159 t13357 t12989))
(.stop 127 t13818 t12990)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 968750000000000000000000000
(.stop 191 t13367 t12983)
(.stop 191 t13368 t12983))
(.stop 319 t13371 t12983))
(.right true 102812500000000000000000000
(.stop 191 t13819 t12989)
(.stop 127 t13819 t12990)))))))))
(.left false 875000000000000000000000000
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 812500000000000000000000000
(.stop 191 t13316 t12993)
(.stop 159 t13317 t12993))
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t12993)
(.stop 319 t13320 t12993))
(.left true 490826416015625000000000000
(.stop 159 t13322 t12993)
(.stop 255 t13323 t12993))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t13316 t13011)
(.stop 159 t13317 t13011))
(.left false 812500000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t13316 t13559)
(.stop 255 t13316 t13560))
(.right false 298125000000000000000000000
(.stop 191 t13317 t13559)
(.stop 191 t13317 t13560))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t13011)
(.stop 255 t13320 t13011))
(.left true 490826416015625000000000000
(.stop 255 t13319 t13012)
(.stop 255 t13320 t13012)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13322 t13011)
(.stop 191 t13323 t13011))
(.stop 319 t13321 t13012)))))
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t13316 t12995)
(.stop 159 t13317 t12995))
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t13316 t13014)
(.stop 159 t13317 t13014))
(.left false 812500000000000000000000000
(.left true 403902587890625000000000000
(.stop 191 t13804 t13015)
(.stop 191 t13805 t13015))
(.stop 255 t13317 t13015))))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t12995)
(.stop 319 t13320 t12995))
(.left true 490826416015625000000000000
(.stop 191 t13322 t12995)
(.stop 255 t13323 t12995)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t13014)
(.stop 255 t13320 t13014))
(.left true 490826416015625000000000000
(.stop 255 t13319 t13015)
(.stop 191 t13320 t13015)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13322 t13014)
(.stop 191 t13323 t13014))
(.stop 255 t13321 t13015))))))
(.left true 639321289062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t13324 t13775)
(.stop 255 t13324 t13776))
(.stop 319 t13325 t12993))
(.left false 781250000000000000000000000
(.right false 298125000000000000000000000
(.stop 359 t13326 t13775)
(.left true 613063049316406250000000000
(.stop 255 t13375 t13776)
(.stop 255 t13376 t13776)))
(.right false 298125000000000000000000000
(.stop 319 t13327 t13775)
(.stop 359 t13327 t13776))))
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 255 t13339 t12993)
(.stop 255 t13340 t12993))
(.left false 843750000000000000000000000
(.right false 298125000000000000000000000
(.stop 255 t13337 t13775)
(.stop 255 t13337 t13776))
(.stop 319 t13338 t12993))))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 191 t13324 t13011)
(.stop 191 t13325 t13011))
(.stop 319 t13815 t13011))
(.left true 587408447265625000000000000
(.stop 159 t13328 t13012)
(.stop 159 t13815 t13012)))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13336 t13011)
(.stop 255 t13810 t13011))
(.stop 191 t13811 t13012))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.left true 562357482910156250000000000
(.stop 255 t13820 t12995)
(.stop 255 t13821 t12995))
(.stop 319 t13325 t12995))
(.left false 781250000000000000000000000
(.left true 613063049316406250000000000
(.stop 319 t13375 t12995)
(.stop 359 t13376 t12995))
(.left true 613063049316406250000000000
(.stop 319 t13377 t12995)
(.stop 319 t13378 t12995))))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 255 t13324 t13014)
(.stop 191 t13325 t13014))
(.stop 319 t13815 t13014))
(.left true 587408447265625000000000000
(.stop 191 t13328 t13015)
(.stop 159 t13815 t13015))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.left false 843750000000000000000000000
(.stop 255 t13339 t12995)
(.stop 255 t13340 t12995))
(.left false 843750000000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13822 t12995)
(.stop 255 t13823 t12995))
(.stop 319 t13338 t12995)))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13336 t13014)
(.stop 255 t13810 t13014))
(.stop 191 t13811 t13015)))))
(.right false 331250000000000000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.left true 666183166503906250000000000
(.stop 359 t13345 t12993)
(.stop 319 t13346 t12993))
(.left true 666183166503906250000000000
(.stop 319 t13824 t12993)
(.stop 255 t13825 t12993)))
(.left false 781250000000000000000000000
(.stop 255 t13334 t12993)
(.stop 255 t13335 t12993)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13809 t13011)
(.stop 159 t13333 t13011))
(.stop 159 t13816 t13012)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 359 t13341 t12993)
(.stop 255 t13342 t12993))
(.left false 843750000000000000000000000
(.stop 255 t13343 t12993)
(.stop 255 t13344 t12993)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13812 t13011)
(.stop 159 t13813 t13011))
(.stop 159 t13814 t13012))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13345 t12995)
(.stop 319 t13346 t12995))
(.left true 666183166503906250000000000
(.stop 319 t13824 t12995)
(.stop 319 t13825 t12995)))
(.left false 781250000000000000000000000
(.stop 319 t13334 t12995)
(.stop 319 t13335 t12995)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13809 t13014)
(.stop 127 t13809 t13015))
(.right true 102812500000000000000000000
(.stop 159 t13333 t13014)
(.stop 95 t13333 t13015))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 843750000000000000000000000
(.stop 319 t13341 t12995)
(.stop 319 t13342 t12995))
(.left false 843750000000000000000000000
(.stop 255 t13343 t12995)
(.stop 255 t13344 t12995)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 255 t13812 t13014)
(.stop 159 t13813 t13014))
(.stop 159 t13814 t13015)))))))
(.left true 537910156250000000000000000
(.left true 446157226562500000000000000
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13316 t13477)
(.stop 255 t13316 t13478))
(.stop 255 t13317 t12998))
(.right false 463750000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t13316 t13539)
(.left true 403902587890625000000000000
(.stop 159 t13804 t13018)
(.stop 191 t13805 t13018)))
(.right true 102812500000000000000000000
(.stop 159 t13317 t13539)
(.stop 191 t13317 t13018)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t13316 t13540)
(.stop 319 t13316 t13019))
(.right true 102812500000000000000000000
(.stop 159 t13317 t13540)
(.stop 191 t13317 t13019)))))
(.right true 76250000000000000000000000
(.left false 812500000000000000000000000
(.left true 490826416015625000000000000
(.stop 319 t13319 t12998)
(.right false 463750000000000000000000000
(.stop 319 t13320 t13477)
(.stop 319 t13320 t13478)))
(.left true 490826416015625000000000000
(.stop 255 t13322 t12998)
(.right false 463750000000000000000000000
(.stop 255 t13323 t13477)
(.stop 255 t13323 t13478))))
(.left false 812500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13319 t13539)
(.stop 255 t13320 t13539))
(.left true 490826416015625000000000000
(.stop 255 t13319 t13018)
(.stop 255 t13320 t13018)))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 255 t13319 t13540)
(.stop 255 t13320 t13540))
(.left true 490826416015625000000000000
(.stop 191 t13319 t13019)
(.stop 255 t13320 t13019))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13322 t13539)
(.stop 255 t13323 t13539))
(.stop 255 t13321 t13018))
(.right true 102812500000000000000000000
(.left true 490826416015625000000000000
(.stop 159 t13322 t13540)
(.stop 255 t13323 t13540))
(.stop 255 t13321 t13019))))))
(.left true 639321289062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.left false 781250000000000000000000000
(.left true 562357482910156250000000000
(.stop 255 t13820 t13477)
(.stop 255 t13821 t13477))
(.stop 319 t13325 t13477))
(.left false 781250000000000000000000000
(.stop 359 t13324 t13478)
(.stop 319 t13325 t13478)))
(.right false 463750000000000000000000000
(.left false 781250000000000000000000000
(.left true 613063049316406250000000000
(.stop 319 t13375 t13477)
(.stop 359 t13376 t13477))
(.left true 613063049316406250000000000
(.stop 319 t13377 t13477)
(.stop 319 t13378 t13477)))
(.left false 781250000000000000000000000
(.left true 613063049316406250000000000
(.stop 319 t13375 t13478)
(.stop 359 t13376 t13478))
(.left true 613063049316406250000000000
(.stop 319 t13377 t13478)
(.stop 319 t13378 t13478)))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.left false 781250000000000000000000000
(.stop 255 t13324 t13539)
(.stop 255 t13325 t13539))
(.stop 319 t13815 t13539))
(.left true 587408447265625000000000000
(.stop 191 t13328 t13018)
(.stop 191 t13815 t13018)))
(.left true 587408447265625000000000000
(.right true 102812500000000000000000000
(.left false 781250000000000000000000000
(.stop 255 t13324 t13540)
(.stop 255 t13325 t13540))
(.stop 255 t13328 t13019))
(.right true 102812500000000000000000000
(.stop 359 t13815 t13540)
(.stop 191 t13815 t13019)))))
(.right true 76250000000000000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.left false 843750000000000000000000000
(.stop 255 t13339 t13477)
(.stop 255 t13340 t13477))
(.left false 843750000000000000000000000
(.stop 255 t13339 t13478)
(.stop 255 t13340 t13478)))
(.right false 463750000000000000000000000
(.left false 843750000000000000000000000
(.left true 613063049316406250000000000
(.stop 255 t13822 t13477)
(.stop 319 t13823 t13477))
(.stop 319 t13338 t13477))
(.left false 843750000000000000000000000
(.stop 359 t13337 t13478)
(.stop 319 t13338 t13478))))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13336 t13539)
(.stop 255 t13810 t13539))
(.stop 255 t13811 t13018))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13336 t13540)
(.stop 255 t13810 t13540))
(.stop 255 t13811 t13019)))))
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13345 t13477)
(.stop 319 t13346 t13477))
(.left true 666183166503906250000000000
(.stop 319 t13345 t13478)
(.stop 319 t13346 t13478)))
(.right false 463750000000000000000000000
(.left true 666183166503906250000000000
(.stop 319 t13824 t13477)
(.stop 319 t13825 t13477))
(.left true 666183166503906250000000000
(.stop 319 t13824 t13478)
(.stop 319 t13825 t13478))))
(.left false 781250000000000000000000000
(.right false 463750000000000000000000000
(.stop 319 t13334 t13477)
(.stop 319 t13334 t13478))
(.right false 463750000000000000000000000
(.stop 319 t13335 t13477)
(.stop 319 t13335 t13478))))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13809 t13539)
(.stop 159 t13809 t13018))
(.right true 102812500000000000000000000
(.stop 159 t13333 t13539)
(.stop 95 t13333 t13018)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 319 t13809 t13540)
(.stop 159 t13809 t13019))
(.stop 319 t13333 t13476))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.left false 843750000000000000000000000
(.stop 319 t13341 t13477)
(.stop 319 t13342 t13477))
(.left false 843750000000000000000000000
(.stop 319 t13341 t13478)
(.stop 319 t13342 t13478)))
(.left false 843750000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13343 t13477)
(.stop 319 t13343 t13478))
(.right false 463750000000000000000000000
(.stop 255 t13344 t13477)
(.stop 255 t13344 t13478))))
(.right false 463750000000000000000000000
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13812 t13539)
(.stop 127 t13812 t13018))
(.right true 102812500000000000000000000
(.stop 191 t13813 t13539)
(.stop 127 t13813 t13018)))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 255 t13812 t13540)
(.stop 159 t13812 t13019))
(.stop 319 t13813 t13476))))))))
(.right false 397500000000000000000000000
(.left true 537910156250000000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 255 t13351 t12993)
(.left false 937500000000000000000000000
(.stop 319 t13348 t12993)
(.stop 191 t13350 t12993)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 319 t13351 t13011)
(.left false 937500000000000000000000000
(.stop 191 t13347 t13012)
(.stop 159 t13349 t13012)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13348 t13011)
(.stop 159 t13348 t13012))
(.right true 102812500000000000000000000
(.stop 159 t13350 t13011)
(.stop 159 t13350 t13012)))))
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.stop 255 t13351 t12995)
(.left false 937500000000000000000000000
(.stop 319 t13348 t12995)
(.stop 255 t13350 t12995)))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.stop 255 t13351 t13014)
(.left false 937500000000000000000000000
(.stop 159 t13347 t13015)
(.stop 159 t13349 t13015)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t13348 t13014)
(.stop 159 t13348 t13015))
(.right true 102812500000000000000000000
(.stop 159 t13350 t13014)
(.stop 159 t13350 t13015))))))
(.right false 331250000000000000000000000
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13352 t12993)
(.left false 906250000000000000000000000
(.stop 255 t13354 t12993)
(.stop 255 t13355 t12993)))
(.left true 587408447265625000000000000
(.stop 255 t13362 t12993)
(.stop 255 t13363 t12993)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t13352 t13011)
(.stop 191 t13353 t13011))
(.stop 159 t13817 t13012))
(.right true 102812500000000000000000000
(.stop 255 t13364 t13011)
(.stop 127 t13364 t13012))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t12993)
(.stop 255 t13359 t12993))
(.left false 906250000000000000000000000
(.stop 255 t13360 t12993)
(.stop 191 t13361 t12993)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t13356 t13011)
(.stop 159 t13357 t13011))
(.stop 127 t13818 t13012)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 319 t13372 t12993)
(.stop 255 t13371 t12993))
(.right true 102812500000000000000000000
(.stop 191 t13819 t13011)
(.stop 127 t13819 t13012)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13352 t12995)
(.left false 906250000000000000000000000
(.stop 255 t13354 t12995)
(.stop 255 t13355 t12995)))
(.left true 587408447265625000000000000
(.stop 255 t13362 t12995)
(.stop 255 t13363 t12995)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 191 t13352 t13014)
(.stop 255 t13353 t13014))
(.stop 159 t13817 t13015))
(.right true 102812500000000000000000000
(.stop 255 t13364 t13014)
(.stop 159 t13364 t13015))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t12995)
(.stop 255 t13359 t12995))
(.left false 906250000000000000000000000
(.stop 255 t13360 t12995)
(.stop 191 t13361 t12995)))
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t13356 t13014)
(.stop 159 t13357 t13014))
(.stop 159 t13818 t13015)))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.stop 319 t13372 t12995)
(.stop 255 t13371 t12995))
(.right true 102812500000000000000000000
(.stop 255 t13819 t13014)
(.stop 127 t13819 t13015)))))))
(.left true 537910156250000000000000000
(.right true 76250000000000000000000000
(.left true 446157226562500000000000000
(.left false 937500000000000000000000000
(.stop 191 t13347 t12998)
(.stop 159 t13349 t12998))
(.left false 937500000000000000000000000
(.left true 490826416015625000000000000
(.stop 191 t13381 t12998)
(.stop 319 t13382 t12998))
(.right false 463750000000000000000000000
(.stop 255 t13350 t13477)
(.stop 255 t13350 t13478))))
(.left true 446157226562500000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t13347 t13006)
(.stop 159 t13349 t13006))
(.right false 463750000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t13347 t13018)
(.stop 159 t13349 t13018))
(.stop 319 t13351 t13019)))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t13348 t13539)
(.stop 191 t13348 t13018))
(.right true 102812500000000000000000000
(.stop 255 t13348 t13540)
(.stop 191 t13348 t13019)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 191 t13350 t13539)
(.stop 159 t13350 t13018))
(.stop 319 t13350 t13476)))))
(.left true 639321289062500000000000000
(.right true 76250000000000000000000000
(.left false 937500000000000000000000000
(.left true 587408447265625000000000000
(.right false 463750000000000000000000000
(.stop 255 t13352 t13477)
(.stop 255 t13352 t13478))
(.right false 463750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t13354 t13477)
(.stop 255 t13355 t13477))
(.left false 906250000000000000000000000
(.stop 255 t13354 t13478)
(.stop 255 t13355 t13478))))
(.left true 587408447265625000000000000
(.stop 319 t13362 t12998)
(.right false 463750000000000000000000000
(.stop 255 t13363 t13477)
(.stop 255 t13363 t13478))))
(.left false 937500000000000000000000000
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13352 t13539)
(.stop 255 t13353 t13539))
(.stop 191 t13817 t13018))
(.right true 102812500000000000000000000
(.left true 587408447265625000000000000
(.stop 255 t13352 t13540)
(.stop 255 t13353 t13540))
(.stop 191 t13817 t13019)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t13364 t13539)
(.stop 159 t13364 t13018))
(.right true 102812500000000000000000000
(.stop 255 t13364 t13540)
(.stop 159 t13364 t13019)))))
(.left false 937500000000000000000000000
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.left false 906250000000000000000000000
(.stop 255 t13358 t13477)
(.stop 255 t13359 t13477))
(.left false 906250000000000000000000000
(.stop 255 t13358 t13478)
(.stop 255 t13359 t13478)))
(.left false 906250000000000000000000000
(.right false 463750000000000000000000000
(.stop 255 t13360 t13477)
(.stop 255 t13360 t13478))
(.stop 319 t13361 t12998)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.left true 693648681640625000000000000
(.stop 191 t13356 t13539)
(.stop 191 t13357 t13539))
(.stop 159 t13818 t13018))
(.left true 693648681640625000000000000
(.right true 102812500000000000000000000
(.stop 191 t13356 t13540)
(.stop 127 t13356 t13019))
(.stop 255 t13357 t13476))))
(.right true 76250000000000000000000000
(.left true 693648681640625000000000000
(.right false 463750000000000000000000000
(.stop 319 t13372 t13477)
(.stop 319 t13372 t13478))
(.left false 968750000000000000000000000
(.stop 255 t13369 t12998)
(.stop 255 t13370 t12998)))
(.right false 463750000000000000000000000
(.right true 102812500000000000000000000
(.stop 255 t13819 t13539)
(.stop 127 t13819 t13018))
(.right true 102812500000000000000000000
(.stop 255 t13819 t13540)
(.stop 127 t13819 t13019))))))))))
(.left false 875000000000000000000000000
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13387 t13008)
(.stop 95 t13388 t13008))
(.stop 95 t13826 t13009))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13387 t12977)
(.stop 95 t13388 t12977))
(.stop 95 t13826 t12978)))
(.stop 127 t13389 t13437))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13390 t13008)
(.stop 95 t13391 t13008))
(.stop 95 t13827 t13009))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13390 t12977)
(.stop 95 t13391 t12977))
(.stop 127 t13827 t12978)))
(.right false 66250000000000000000000000
(.stop 95 t13392 t12975)
(.stop 127 t13392 t12976))))
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 198750000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 159 t13387 t12980)
(.stop 95 t13388 t12980))
(.stop 127 t13826 t12981))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t13387 t12983)
(.stop 127 t13388 t12983))
(.stop 127 t13826 t12985)))
(.right false 198750000000000000000000000
(.stop 95 t13389 t12979)
(.stop 95 t13389 t12982)))
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 127 t13393 t12980)
(.stop 159 t13394 t12980))
(.stop 127 t13391 t12980))
(.stop 191 t13827 t12981))
(.stop 127 t13392 t12979))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13390 t12983)
(.stop 127 t13391 t12983))
(.stop 191 t13827 t12985))
(.stop 127 t13392 t12982)))))
(.left false 812500000000000000000000000
(.right false 132500000000000000000000000
(.stop 63 t13397 t13437)
(.stop 63 t13397 t13441))
(.right false 132500000000000000000000000
(.stop 95 t13398 t13437)
(.left true 1141547851562500000000000000
(.stop 63 t13399 t13441)
(.stop 47 t13400 t13441)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t13387 t12993)
(.stop 127 t13388 t12993))
(.stop 159 t13826 t12994))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13387 t12995)
(.stop 127 t13388 t12995))
(.stop 159 t13826 t12996)))
(.right false 331250000000000000000000000
(.stop 127 t13389 t12991)
(.stop 127 t13389 t12992)))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13390 t12993)
(.stop 127 t13391 t12993))
(.stop 191 t13827 t12994))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 319 t13390 t12995)
(.stop 159 t13391 t12995))
(.stop 191 t13827 t12996)))
(.right false 331250000000000000000000000
(.stop 127 t13392 t12991)
(.stop 127 t13392 t12992))))
(.left true 871118164062500000000000000
(.left false 812500000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 781250000000000000000000000
(.stop 191 t13395 t12998)
(.stop 255 t13396 t12998))
(.stop 159 t13388 t12998))
(.left true 809547119140625000000000000
(.stop 191 t13387 t12999)
(.stop 95 t13388 t12999)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 843750000000000000000000000
(.stop 255 t13393 t12998)
(.stop 255 t13394 t12998))
(.stop 159 t13391 t12998))
(.right false 463750000000000000000000000
(.stop 255 t13827 t13475)
(.stop 255 t13827 t13476))))
(.left false 812500000000000000000000000
(.stop 159 t13389 t12997)
(.right true 76250000000000000000000000
(.stop 127 t13392 t12998)
(.stop 95 t13392 t12999)))))
(.right false 397500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t13397 t13461)
(.stop 127 t13398 t13461))
(.left false 812500000000000000000000000
(.stop 95 t13397 t12997)
(.stop 95 t13398 t12997)))))
(.right false 265000000000000000000000000
(.left true 1001503906250000000000000000
(.right false 132500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 127 t13401 t13008)
(.stop 127 t13402 t13008))
(.stop 127 t13828 t13009))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 191 t13401 t12977)
(.stop 127 t13402 t12977))
(.stop 159 t13828 t12978)))
(.right false 66250000000000000000000000
(.stop 127 t13403 t12975)
(.stop 159 t13403 t12976)))
(.left true 871118164062500000000000000
(.right false 66250000000000000000000000
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t13404 t13008)
(.stop 127 t13405 t13008))
(.stop 127 t13829 t13009))
(.right true 76250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t13404 t12977)
(.stop 127 t13405 t12977))
(.stop 159 t13829 t12978)))
(.right false 66250000000000000000000000
(.stop 127 t13406 t12975)
(.right true 76250000000000000000000000
(.stop 95 t13406 t12977)
(.stop 95 t13406 t12978)))))
(.left false 937500000000000000000000000
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 159 t13409 t12980)
(.stop 159 t13410 t12980))
(.stop 127 t13402 t12980))
(.right true 102812500000000000000000000
(.stop 127 t13828 t12987)
(.stop 95 t13828 t12988)))
(.right true 76250000000000000000000000
(.stop 95 t13403 t12980)
(.stop 95 t13403 t12981)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13401 t12983)
(.stop 159 t13402 t12983))
(.right true 102812500000000000000000000
(.stop 127 t13828 t12989)
(.stop 95 t13828 t12990)))
(.right true 76250000000000000000000000
(.stop 127 t13403 t12983)
(.stop 95 t13403 t12985))))
(.right false 198750000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13407 t12980)
(.stop 127 t13408 t12980))
(.right true 102812500000000000000000000
(.stop 127 t13829 t12987)
(.stop 95 t13829 t12988)))
(.right true 76250000000000000000000000
(.stop 127 t13406 t12980)
(.stop 95 t13406 t12981)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13407 t12983)
(.stop 159 t13408 t12983))
(.right true 102812500000000000000000000
(.stop 127 t13829 t12989)
(.stop 95 t13829 t12990)))
(.right true 76250000000000000000000000
(.stop 127 t13406 t12983)
(.stop 95 t13406 t12985))))))
(.left false 937500000000000000000000000
(.right false 132500000000000000000000000
(.stop 127 t13830 t13437)
(.left true 1141547851562500000000000000
(.stop 63 t13413 t13441)
(.stop 47 t13414 t13441)))
(.right false 132500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t13415 t13437)
(.stop 47 t13416 t13437))
(.left true 1141547851562500000000000000
(.stop 95 t13415 t13441)
(.stop 47 t13416 t13441)))))
(.left true 1001503906250000000000000000
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13401 t12993)
(.stop 159 t13402 t12993))
(.right true 102812500000000000000000000
(.stop 159 t13828 t13011)
(.stop 95 t13828 t13012)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13401 t12995)
(.stop 159 t13402 t12995))
(.left true 809547119140625000000000000
(.stop 159 t13401 t12996)
(.stop 95 t13402 t12996))))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13403 t12993)
(.stop 95 t13403 t12994))
(.stop 159 t13403 t12992)))
(.left true 871118164062500000000000000
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13407 t12993)
(.stop 159 t13408 t12993))
(.right true 102812500000000000000000000
(.stop 159 t13829 t13011)
(.stop 95 t13829 t13012)))
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.stop 255 t13407 t12995)
(.stop 159 t13408 t12995))
(.stop 255 t13829 t12996)))
(.right false 331250000000000000000000000
(.right true 76250000000000000000000000
(.stop 127 t13406 t12993)
(.stop 95 t13406 t12994))
(.right true 76250000000000000000000000
(.stop 127 t13406 t12995)
(.stop 95 t13406 t12996)))))
(.left false 937500000000000000000000000
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 906250000000000000000000000
(.stop 255 t13409 t12998)
(.stop 191 t13410 t12998))
(.stop 191 t13402 t12998))
(.right false 463750000000000000000000000
(.stop 255 t13828 t13475)
(.stop 255 t13828 t13476)))
(.right true 76250000000000000000000000
(.stop 159 t13403 t12998)
(.stop 95 t13403 t12999)))
(.left true 871118164062500000000000000
(.right true 76250000000000000000000000
(.left true 809547119140625000000000000
(.left false 968750000000000000000000000
(.stop 191 t13411 t12998)
(.stop 191 t13412 t12998))
(.stop 191 t13408 t12998))
(.right false 463750000000000000000000000
(.stop 191 t13829 t13475)
(.stop 191 t13829 t13476)))
(.right true 76250000000000000000000000
(.stop 159 t13406 t12998)
(.stop 127 t13406 t12999)))))
(.right false 397500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t13413 t13461)
(.stop 47 t13414 t13461))
(.left true 1141547851562500000000000000
(.stop 95 t13415 t13461)
(.stop 47 t13416 t13461)))
(.left false 937500000000000000000000000
(.left true 1141547851562500000000000000
(.stop 63 t13413 t12997)
(.stop 47 t13414 t12997))
(.left true 1141547851562500000000000000
(.stop 95 t13415 t12997)
(.stop 47 t13416 t12997)))))))))
(.left true 2836562500000000000000000000
(.left false 875000000000000000000000000
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 47 t13417 t13483)
(.stop 47 t13417 t13494))
(.stop 31 t13418 t13675))
(.stop 31 t13419 t13675))
(.left true 1986640625000000000000000000
(.left true 1619628906250000000000000000
(.right false 265000000000000000000000000
(.stop 95 t13831 t13483)
(.left false 937500000000000000000000000
(.stop 47 t13420 t13494)
(.stop 47 t13421 t13494)))
(.stop 31 t13422 t13675))
(.left true 2392285156250000000000000000
(.stop 23 t13423 t13675)
(.stop 23 t13424 t13675))))
(.left false 875000000000000000000000000
(.left true 3841015625000000000000000000
(.stop 23 t13425 t13675)
(.stop 15 t13426 t13675))
(.left true 3841015625000000000000000000
(.left true 3319472656250000000000000000
(.stop 15 t13427 t13675)
(.stop 15 t13428 t13675))
(.left true 4401191406250000000000000000
(.stop 11 t13429 t13675)
(.stop 11 t13430 t13675))))))))

theorem tree00_ok : Route.test 92 359 62786558739394 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R029
